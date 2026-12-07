"""12-07-2026 (AT-3889, ub9sc): plan-usage gate and pause helper for the Opus and Carbon legs.

No model scoring happens here. It only reads plan usage (agy /usage text; one Claude Code one-word limit read) and decides
whether a lane may call. Plan usage only: a lane pauses at 80% used (20% reserve), on a rejected status, on overage, or on a quota error.
"""
import datetime, json, os, re, subprocess, tempfile, threading, time

CLAUDE_WRAPPER = '/lfs/skampere1/0/brando9/.local/bin/claude-stanford-guarded'
USED_LIMIT = 80.0  # percent used at which a lane pauses (Brando: 80% gate)
QUOTA_WORDS = ['quota', 'usage limit', 'resource_exhausted', 'rate limit', 'hit your limit', 'weekly limit', 'rate_limit', 'usage_limit', 'third-party quota']


def _clean_env():
    drop = {'OPENAI_API_KEY', 'ANTHROPIC_API_KEY', 'ANTHROPIC_AUTH_TOKEN', 'ANTHROPIC_BASE_URL', 'GEMINI_API_KEY', 'GOOGLE_API_KEY', 'XAI_API_KEY', 'CLAUDE_CODE_OAUTH_TOKEN'}
    return {k: v for k, v in os.environ.items() if k not in drop}


def read_agy(group='Gemini Models'):
    """Returns {'weekly': (used_percent, reset_epoch), 'short': (...)} from `agy -p /usage`, or None when unreadable."""
    with tempfile.TemporaryDirectory(prefix='at3889_usage_') as d:
        r = subprocess.run(['agy', '-p', '/usage'], cwd=d, env=_clean_env(), capture_output=True, text=True, timeout=60)
    out = {}
    for line in r.stdout.splitlines():
        p = line.split('\t')
        if len(p) != 4 or p[0] != group:
            continue
        window = {'Weekly Limit Remaining': 'weekly', 'Five Hour Limit Remaining': 'short'}.get(p[1])
        if not window:
            continue
        if p[2].strip().lower() == 'disabled':
            out[window] = (100.0, time.time() + 900)
            continue
        try:
            reset = datetime.datetime.fromisoformat(p[3].strip().replace('Z', '+00:00')).timestamp()
            out[window] = (100.0 - float(p[2].rstrip('%')), reset)
        except ValueError:
            return None
    return out if set(out) == {'weekly', 'short'} else None


def read_claude():
    """One Claude Code one-word limit read (no scored call). Returns list of (kind, used_percent|None, status, reset_epoch|None, overage)."""
    with tempfile.TemporaryDirectory(prefix='at3889_usage_') as d:
        r = subprocess.run([CLAUDE_WRAPPER, '-p', '--permission-mode', 'bypassPermissions', '--model', 'claude-opus-5-5', '--max-turns', '1',
                            '--output-format', 'stream-json', '--verbose', 'Reply with the single word OK.'],
                           cwd=d, env=_clean_env(), capture_output=True, text=True, timeout=120)
    found = []
    for line in r.stdout.splitlines():
        try:
            e = json.loads(line)
        except ValueError:
            continue
        info = e.get('rate_limit_info') if e.get('type') == 'rate_limit_event' else None
        if isinstance(info, dict):
            kind = str(info.get('rateLimitType') or 'unknown')
            used = info.get('utilization')
            w = (info.get('unifiedWindows') or {}).get(kind)
            if used is None and isinstance(w, dict):
                used = w.get('utilization')
            if isinstance(used, (int, float)) and not isinstance(used, bool):
                used = used * 100 if used <= 1 else used
            else:
                used = None
            found.append((kind, used, str(info.get('status')), info.get('resetsAt'), info.get('isUsingOverage') is True))
        elif e.get('error') == 'rate_limit' or e.get('api_error_status') == 429:
            found.append(('error', None, 'rejected', None, False))
    return found


class Lane:
    """One model lane in one process: workers call wait_ok() before each call and report quota errors with quota_hit()."""

    def __init__(self, kind, until_epoch, log):
        self.kind, self.until, self.log = kind, until_epoch, log  # kind: 'agy' or 'claude'
        self.lock = threading.Lock()
        self.last_check = 0.0
        self.paused_until = 0.0
        self.force = False
        self.dead = False  # weekly window blocked beyond the job's end, or fatal condition
        self.checks = 0

    def _say(self, *a):
        self.log(datetime.datetime.now().astimezone().isoformat(), 'LANE', self.kind, *a)

    def quota_hit(self, message=''):
        with self.lock:
            self.force = True
            m = re.search(r'resets? in (?:(\d+)h)?(?:(\d+)m)?(?:(\d+)s)?', message.lower())
            wait = 1800
            if m and any(m.groups()):
                wait = int(m.group(1) or 0) * 3600 + int(m.group(2) or 0) * 60 + int(m.group(3) or 0) + 60
            self.paused_until = max(self.paused_until, time.time() + min(wait, 1800))
            self._say('quota error; pause, next usage read forced')

    def _check(self):
        """Usage read under the lock; sets paused_until / dead."""
        self.checks += 1
        now = time.time()
        if self.kind == 'agy':
            u = read_agy()
            if u is None:
                self.paused_until = now + 300
                self._say('usage unreadable; pause 5 min')
                return
            blocked = [(k, v) for k, v in u.items() if v[0] >= USED_LIMIT]
            self._say('usage', json.dumps({k: round(v[0], 1) for k, v in u.items()}))
            if blocked:
                reset = max(v[1] for k, v in blocked)
                if any(k == 'weekly' for k, v in blocked) and reset > self.until:
                    self.dead = True
                    self._say('weekly window blocked past the end of this job; lane stops')
                self.paused_until = min(reset + 60, now + 3600) if not self.dead else now
                self._say('paused: window at or above 80% used or disabled')
        else:
            items = read_claude()
            if not items:
                self.paused_until = now + 300
                self._say('limit read empty; pause 5 min')
                return
            self._say('usage', json.dumps([(k, None if u is None else round(u, 1), s) for k, u, s, r, o in items]))
            bad = [(k, u, s, r, o) for k, u, s, r, o in items if o or s in ('rejected',) or (u is not None and u >= USED_LIMIT) or s not in ('allowed', 'allowed_warning')]
            if bad:
                resets = [float(r) for k, u, s, r, o in bad if isinstance(r, (int, float))]
                until = max(resets) + 60 if resets else now + 1800
                if until > self.until + 36000:
                    self.dead = True
                self.paused_until = min(until, now + 3600)
                self._say('paused: at or above 80% used, rejected or overage')

    def wait_ok(self):
        """Blocks until the lane may call; False when the job should stop (deadline or dead lane)."""
        while True:
            if time.time() > self.until or self.dead:
                return False
            sleep = 0.0
            with self.lock:
                now = time.time()
                if now < self.paused_until:
                    sleep = min(60.0, self.paused_until - now)
                elif self.force or now - self.last_check > 600:
                    self.last_check = now
                    self.force = False
                    try:
                        self._check()
                    except Exception as ex:  # a failed read pauses, never lets calls through unchecked
                        self.paused_until = time.time() + 300
                        self._say('usage read failed', type(ex).__name__)
                    continue
                else:
                    return True
            time.sleep(sleep)


def is_quota(text):
    t = text.lower()
    return any(k in t for k in QUOTA_WORDS)
