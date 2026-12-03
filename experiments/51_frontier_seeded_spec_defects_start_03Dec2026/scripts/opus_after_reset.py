"""12-03-2026: one bounded Opus smoke after observed shared quota reset."""
from run_judges import *
TARGET=datetime.datetime(2026,12,3,20,55,tzinfo=datetime.timezone.utc).timestamp()
# Explicit absolute task status avoids any dependency on repository nesting.
from pathlib import Path
STATUS=Path('/lfs/skampere1/0/brando9/at3871/STATUS_T.txt')
print(stamp(),'WAITING until 12:55 PST; end condition one 210-call smoke or quota/deadline/status stop',flush=True)
while time.time()<TARGET:
 if time.time()>DEADLINE or any(line.startswith(('DONE ','BLOCKED ')) for line in STATUS.read_text().splitlines()):
  print(stamp(),'STOP before launch: task closed/deadline',flush=True);raise SystemExit(0)
 time.sleep(min(30,TARGET-time.time()))
print(stamp(),'LAUNCH Opus fixed smoke; max 210 spec calls, 2 workers',flush=True)
try:
 r=subprocess.run(['python3',str(E/'scripts/run_judges.py'),'--model','opus','--smoke','--workers','2','--max-calls','210'],timeout=max(1,int(DEADLINE-time.time())))
 print(stamp(),'END child returncode',r.returncode,flush=True)
except subprocess.TimeoutExpired:print(stamp(),'END deadline',flush=True)
