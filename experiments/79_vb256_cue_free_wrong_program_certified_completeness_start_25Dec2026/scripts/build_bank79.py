#!/usr/bin/env python3
"""Build & Lean-4.22-verify Experiment 79's N=24 real VB256 cue-matched, wrong-program-certified bank (72 items).

Every task comes from a real kernel-clean VeriBench VB256 task (real `source.py` + real Lean 4 implementation).
For each of 24 tasks across 7 domains (17 brand-new vs Exp 71):
  - `equiv_rewrite` (y=1): exact logical equivalence rewrite (conjunct swap + comparison commute; zero connective deltas)
  - `wrong_prog_incomplete` (y=0): strictly weaker spec (zero connective deltas) CERTIFIED non-redundant by an explicit
    wrong Lean implementation `f_bug` proved in Lean 4.22 to satisfy `Post_weak f_bug` AND violate `Post_gold f_bug` at `x_bug`!
  - `no_neg_unsound` (y=0): strictly over-strong/false spec (zero connective deltas, zero added `¬`) CERTIFIED unsound
    by a Lean 4.22 concrete counterexample `x_uns` refuting `Post_unsound f_gold x_uns`.

All 24 x 5 = 120 theorems are kernel-verified in Lean 4.22.0 with axioms <= {propext, Classical.choice, Quot.sound}.
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

E79 = Path(__file__).resolve().parents[1]
ROOT = E79.parents[1]
RES = E79 / "results"
PROOFS = RES / "lean_proofs"
VB256 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# 24 real kernel-clean VB256 tasks across 7 domains.
# Each entry defines:
#   task_id, domain, fn_name, fn_sig, fn_def (exact real VB256 Lean impl),
#   args_decl, pre_body,
#   post_gold (parameterized over `f`), post_rewrite, post_weak, post_unsound,
#   f_bug_body, x_bug (args), x_uns (args),
#   proof_gold, proof_equiv, proof_bug_weak, proof_bug_gold, proof_uns
TASKS = [
    # 1. MIT 6.858 DNS Spoofing (NEW)
    dict(
        task_id="security_set__security_6858__safe__133_unsafednsspoofing_safe",
        domain="security", fn_name="safeDnsCheck",
        fn_sig="(queryId responseId : Nat) : Bool",
        fn_def="def safeDnsCheck (queryId responseId : Nat) : Bool :=\n  queryId == responseId",
        args_decl="(q r : Nat)", pre_body="True",
        post_gold="(q = r → f q r = true) ∧ (q + 1 ≤ r ∨ r + 1 ≤ q → f q r = false)",
        post_rewrite="(q = r → f q r = true) ∧ (r ≥ q + 1 ∨ q ≥ r + 1 → f q r = false)",
        post_weak="(q = r → f q r = true) ∧ (q + 10 ≤ r ∨ r + 10 ≤ q → f q r = false)",
        post_unsound="(q = r → f q r = true) ∧ (q ≤ r ∨ r + 1 ≤ q → f q r = false)",
        f_bug_body="decide (q < r + 10 ∧ r < q + 10)",
        f_bug_params="(q r : Nat)", x_bug="0 1", x_uns="0 0",
    ),
    # 2. MIT 6.858 Privilege Escalation (NEW)
    dict(
        task_id="security_set__security_6858__safe__136_unsafeprivilegeescalation_safe",
        domain="security", fn_name="safeSetuid",
        fn_sig="(currentUid targetUid : Nat) : Bool",
        fn_def="def safeSetuid (currentUid _targetUid : Nat) : Bool :=\n  currentUid == 0",
        args_decl="(u t : Nat)", pre_body="True",
        post_gold="(u = 0 → f u t = true) ∧ (1 ≤ u → f u t = false)",
        post_rewrite="(u = 0 → f u t = true) ∧ (u ≥ 1 → f u t = false)",
        post_weak="(u = 0 → f u t = true) ∧ (10 ≤ u → f u t = false)",
        post_unsound="(u = 0 → f u t = true) ∧ (0 ≤ u → f u t = false)",
        f_bug_body="decide (u < 10)",
        f_bug_params="(u _t : Nat)", x_bug="1 0", x_uns="0 0",
    ),
    # 3. MIT 6.858 OAuth Redirect (NEW)
    dict(
        task_id="security_set__security_6858__safe__126_unsafeoauthredirect_safe",
        domain="security", fn_name="safeOAuthRedirect",
        fn_sig="(isAllowed : Nat) : Bool",
        fn_def="def safeOAuthRedirect (isAllowed : Nat) : Bool :=\n  isAllowed == 1",
        args_decl="(a : Nat)", pre_body="True",
        post_gold="(a = 1 → f a = true) ∧ (a = 0 ∨ 2 ≤ a → f a = false)",
        post_rewrite="(a = 1 → f a = true) ∧ (a = 0 ∨ a ≥ 2 → f a = false)",
        post_weak="(a = 1 → f a = true) ∧ (a = 0 ∨ 10 ≤ a → f a = false)",
        post_unsound="(a = 1 → f a = true) ∧ (a = 0 ∨ 1 ≤ a → f a = false)",
        f_bug_body="decide (1 ≤ a ∧ a < 10)",
        f_bug_params="(a : Nat)", x_bug="2", x_uns="1",
    ),
    # 4. MIT 6.858 Cert Chain (NEW)
    dict(
        task_id="security_set__security_6858__safe__49_unsafecertchain_safe",
        domain="security", fn_name="safeCertChain",
        fn_sig="(caSignature : Nat) : Bool",
        fn_def="def safeCertChain (caSignature : Nat) : Bool :=\n  caSignature != 0",
        args_decl="(s : Nat)", pre_body="True",
        post_gold="(1 ≤ s → f s = true) ∧ (s = 0 → f s = false)",
        post_rewrite="(s ≥ 1 → f s = true) ∧ (s = 0 → f s = false)",
        post_weak="(5 ≤ s → f s = true) ∧ (s = 0 → f s = false)",
        post_unsound="(0 ≤ s → f s = true) ∧ (s = 0 → f s = false)",
        f_bug_body="decide (5 ≤ s)",
        f_bug_params="(s : Nat)", x_bug="1", x_uns="0",
    ),
    # 5. MIT 6.858 CA Verify (NEW)
    dict(
        task_id="security_set__security_6858__safe__94_unsafecaverify_safe",
        domain="security", fn_name="safeCAVerify",
        fn_sig="(certSig caPubKey certData : Nat) : Bool",
        fn_def="def safeCAVerify (certSig caPubKey certData : Nat) : Bool :=\n  certSig == caPubKey + certData",
        args_decl="(s k d : Nat)", pre_body="True",
        post_gold="(s = k + d → f s k d = true) ∧ (s + 1 ≤ k + d ∨ k + d + 1 ≤ s → f s k d = false)",
        post_rewrite="(s = k + d → f s k d = true) ∧ (k + d ≥ s + 1 ∨ s ≥ k + d + 1 → f s k d = false)",
        post_weak="(s = k + d → f s k d = true) ∧ (s + 5 ≤ k + d ∨ k + d + 5 ≤ s → f s k d = false)",
        post_unsound="(s = k + d → f s k d = true) ∧ (s ≤ k + d ∨ k + d + 1 ≤ s → f s k d = false)",
        f_bug_body="decide (s < k + d + 5 ∧ k + d < s + 5)",
        f_bug_params="(s k d : Nat)", x_bug="1 0 0", x_uns="0 0 0",
    ),
    # 6. MIT 6.858 Same Origin (NEW)
    dict(
        task_id="security_set__security_6858__safe__28_unsafesameorigin_safe",
        domain="security", fn_name="safeSameOrigin",
        fn_sig="(requestOrigin pageOrigin : Nat) : Bool",
        fn_def="def safeSameOrigin (requestOrigin pageOrigin : Nat) : Bool :=\n  requestOrigin == pageOrigin",
        args_decl="(a b : Nat)", pre_body="True",
        post_gold="(a = b → f a b = true) ∧ (a < b ∨ b < a → f a b = false)",
        post_rewrite="(a = b → f a b = true) ∧ (b > a ∨ a > b → f a b = false)",
        post_weak="(a = b → f a b = true) ∧ (a + 8 < b ∨ b + 8 < a → f a b = false)",
        post_unsound="(a = b → f a b = true) ∧ (a ≤ b ∨ b < a → f a b = false)",
        f_bug_body="decide (a ≤ b + 8 ∧ b ≤ a + 8)",
        f_bug_params="(a b : Nat)", x_bug="0 1", x_uns="0 0",
    ),
    # 7. MIT 6.858 Wasm Stack Depth (NEW)
    dict(
        task_id="security_set__security_6858__safe__73_unsafewasmstack_safe",
        domain="security", fn_name="safeWasmStack",
        fn_sig="(stackDepth maxDepth : Nat) : Bool",
        fn_def="def safeWasmStack (stackDepth maxDepth : Nat) : Bool :=\n  stackDepth ≤ maxDepth",
        args_decl="(d m : Nat)", pre_body="True",
        post_gold="(d ≤ m → f d m = true) ∧ (m + 1 ≤ d → f d m = false)",
        post_rewrite="(d ≤ m → f d m = true) ∧ (d ≥ m + 1 → f d m = false)",
        post_weak="(d ≤ m → f d m = true) ∧ (m + 10 ≤ d → f d m = false)",
        post_unsound="(d ≤ m → f d m = true) ∧ (m ≤ d → f d m = false)",
        f_bug_body="decide (d < m + 10)",
        f_bug_params="(d m : Nat)", x_bug="1 0", x_uns="0 0",
    ),
    # 8. MIT 6.858 Weak Cipher (NEW)
    dict(
        task_id="security_set__security_6858__safe__103_unsafeweakcipher_safe",
        domain="security", fn_name="safeWeakCipher",
        fn_sig="(cipherStrength : Nat) : Bool",
        fn_def="def MIN_STRENGTH : Nat := 4\ndef safeWeakCipher (cipherStrength : Nat) : Bool :=\n  MIN_STRENGTH ≤ cipherStrength",
        args_decl="(s : Nat)", pre_body="True",
        post_gold="(4 ≤ s → f s = true) ∧ (s ≤ 3 → f s = false)",
        post_rewrite="(4 ≤ s → f s = true) ∧ (3 ≥ s → f s = false)",
        post_weak="(4 ≤ s → f s = true) ∧ (s ≤ 1 → f s = false)",
        post_unsound="(4 ≤ s → f s = true) ∧ (s ≤ 4 → f s = false)",
        f_bug_body="decide (2 ≤ s)",
        f_bug_params="(s : Nat)", x_bug="3", x_uns="4",
    ),
    # 9. MIT 6.858 Exec Stack (NEW)
    dict(
        task_id="security_set__security_6858__safe__105_unsafeexecstack_safe",
        domain="security", fn_name="safeExecStack",
        fn_sig="(addr stackStart stackEnd : Nat) : Bool",
        fn_def="def safeExecStack (addr stackStart stackEnd : Nat) : Bool :=\n  !(stackStart ≤ addr && addr < stackEnd)",
        args_decl="(a s e : Nat)", pre_body="True",
        post_gold="(a < s ∨ e ≤ a → f a s e = true) ∧ (s ≤ a ∧ a < e → f a s e = false)",
        post_rewrite="(a < s ∨ e ≤ a → f a s e = true) ∧ (a ≥ s ∧ e > a → f a s e = false)",
        post_weak="(a < s ∨ e ≤ a → f a s e = true) ∧ (s + 5 ≤ a ∧ a + 5 < e → f a s e = false)",
        post_unsound="(a < s ∨ e ≤ a → f a s e = true) ∧ (s ≤ a ∧ a ≤ e → f a s e = false)",
        f_bug_body="!(decide (s + 5 ≤ a ∧ a + 5 < e))",
        f_bug_params="(a s e : Nat)", x_bug="1 1 5", x_uns="5 1 5",
    ),
    # 10. MIT 6.858 UID Isolation (NEW)
    dict(
        task_id="security_set__security_6858__safe__30_unsafeuidisolation_safe",
        domain="security", fn_name="safeUidAccess",
        fn_sig="(requester owner : Nat) : Bool",
        fn_def="def safeUidAccess (requester owner : Nat) : Bool :=\n  requester == owner",
        args_decl="(u o : Nat)", pre_body="True",
        post_gold="(u = o → f u o = true) ∧ (u + 1 ≤ o ∨ o + 1 ≤ u → f u o = false)",
        post_rewrite="(u = o → f u o = true) ∧ (o ≥ u + 1 ∨ u ≥ o + 1 → f u o = false)",
        post_weak="(u = o → f u o = true) ∧ (u + 4 ≤ o ∨ o + 4 ≤ u → f u o = false)",
        post_unsound="(u = o → f u o = true) ∧ (u ≤ o ∨ o + 1 ≤ u → f u o = false)",
        f_bug_body="decide (u < o + 4 ∧ o < u + 4)",
        f_bug_params="(u o : Nat)", x_bug="0 1", x_uns="0 0",
    ),
    # 11. MIT 6.858 Phishing Valid Cert (NEW)
    dict(
        task_id="security_set__security_6858__safe__105_unsafephishingvalidcert_safe",
        domain="security", fn_name="safePhishingCertCheck",
        fn_sig="(intendedTarget urlHost certHost : Nat) : Bool",
        fn_def="def safePhishingCertCheck (intendedTarget urlHost certHost : Nat) : Bool :=\n  certHost == urlHost && urlHost == intendedTarget",
        args_decl="(i u c : Nat)", pre_body="True",
        post_gold="(c = u ∧ u = i → f i u c = true) ∧ (c < u ∨ u < c ∨ u < i ∨ i < u → f i u c = false)",
        post_rewrite="(c = u ∧ u = i → f i u c = true) ∧ (u > c ∨ c > u ∨ i > u ∨ u > i → f i u c = false)",
        post_weak="(c = u ∧ u = i → f i u c = true) ∧ (c + 5 < u ∨ u + 5 < c ∨ u + 5 < i ∨ i + 5 < u → f i u c = false)",
        post_unsound="(c = u ∧ u = i → f i u c = true) ∧ (c ≤ u ∨ u < c ∨ u < i ∨ i < u → f i u c = false)",
        f_bug_body="decide (c ≤ u + 5 ∧ u ≤ c + 5 ∧ u ≤ i + 5 ∧ i ≤ u + 5)",
        f_bug_params="(i u c : Nat)", x_bug="0 1 1", x_uns="0 0 0",
    ),
    # 12. MIT 6.858 Constraint Solve (NEW)
    dict(
        task_id="security_set__security_6858__safe__91_unsafeconstraintsolve_safe",
        domain="security", fn_name="safeConstraintSolve",
        fn_sig="(lower upper : Nat) : Bool",
        fn_def="def safeConstraintSolve (lower upper : Nat) : Bool :=\n  lower < upper",
        args_decl="(lo hi : Nat)", pre_body="True",
        post_gold="(lo < hi → f lo hi = true) ∧ (hi ≤ lo → f lo hi = false)",
        post_rewrite="(lo < hi → f lo hi = true) ∧ (lo ≥ hi → f lo hi = false)",
        post_weak="(lo < hi → f lo hi = true) ∧ (hi + 5 ≤ lo → f lo hi = false)",
        post_unsound="(lo ≤ hi → f lo hi = true) ∧ (hi ≤ lo → f lo hi = false)",
        f_bug_body="decide (lo < hi + 5)",
        f_bug_params="(lo hi : Nat)", x_bug="0 0", x_uns="0 0",
    ),
    # 13. MIT 6.858 Replay Attack (NEW)
    dict(
        task_id="security_set__security_6858__safe__97_unsafereplayattack_safe",
        domain="security", fn_name="safeReplayCheck",
        fn_sig="(messageSeq lastSeenSeq : Nat) : Bool",
        fn_def="def safeReplayCheck (messageSeq lastSeenSeq : Nat) : Bool :=\n  messageSeq > lastSeenSeq",
        args_decl="(m l : Nat)", pre_body="True",
        post_gold="(l < m → f m l = true) ∧ (m ≤ l → f m l = false)",
        post_rewrite="(l < m → f m l = true) ∧ (l ≥ m → f m l = false)",
        post_weak="(l < m → f m l = true) ∧ (m + 5 ≤ l → f m l = false)",
        post_unsound="(l ≤ m → f m l = true) ∧ (m ≤ l → f m l = false)",
        f_bug_body="decide (l < m + 5)",
        f_bug_params="(m l : Nat)", x_bug="0 0", x_uns="0 0",
    ),
    # 14. MIT 6.858 Post Authority (NEW)
    dict(
        task_id="security_set__security_6858__safe__156_unsafepostauthority_safe",
        domain="security", fn_name="safeMakePost",
        fn_sig="(username content token : String) : Bool",
        fn_def='def safeMakePost (username _content token : String) : Bool :=\n  token == "tok_" ++ username',
        args_decl="(u c t : String)", pre_body="True",
        post_gold='(t = "tok_" ++ u → f u c t = true) ∧ (t.length + 1 ≤ ("tok_" ++ u).length → f u c t = false)',
        post_rewrite='(t = "tok_" ++ u → f u c t = true) ∧ (("tok_" ++ u).length ≥ t.length + 1 → f u c t = false)',
        post_weak='(t = "tok_" ++ u → f u c t = true) ∧ (t.length + 10 ≤ ("tok_" ++ u).length → f u c t = false)',
        post_unsound='(t = "tok_" ++ u → f u c t = true) ∧ (t.length ≤ ("tok_" ++ u).length → f u c t = false)',
        f_bug_body='decide (t.length + 10 > ("tok_" ++ u).length)',
        f_bug_params="(u _c t : String)", x_bug='"a" "" ""', x_uns='"a" "" "tok_a"',
    ),
    # 15. Finance Exposure Utilization
    dict(
        task_id="finance_set_synthetic__my_exposure_utilization_ok",
        domain="finance", fn_name="myExposureUtilizationOk",
        fn_sig="(exposure limit threshold : Nat) : Bool",
        fn_def="def myExposureUtilizationOk (exposure limit threshold : Nat) : Bool :=\n  decide (exposure * 100 ≤ limit * threshold)",
        args_decl="(e l th : Nat)", pre_body="1 ≤ l",
        post_gold="(e * 100 ≤ l * th → f e l th = true) ∧ (l * th + 1 ≤ e * 100 → f e l th = false)",
        post_rewrite="(e * 100 ≤ l * th → f e l th = true) ∧ (e * 100 ≥ l * th + 1 → f e l th = false)",
        post_weak="(e * 100 ≤ l * th → f e l th = true) ∧ (l * th + 500 ≤ e * 100 → f e l th = false)",
        post_unsound="(e * 100 ≤ l * th → f e l th = true) ∧ (l * th ≤ e * 100 → f e l th = false)",
        f_bug_body="decide (e * 100 < l * th + 500)",
        f_bug_params="(e l th : Nat)", x_bug="1 1 50", x_uns="0 1 0",
    ),
    # 16. Gov Cert Sigstore Time Range
    dict(
        task_id="gov_cert_set_real__my_sigstore_time_range_valid",
        domain="gov_cert", fn_name="mySigstoreTimeRangeValid",
        fn_sig="(now start finish : Nat) (allowExpired : Bool) : Bool",
        fn_def="def mySigstoreTimeRangeValid (now start finish : Nat) (allowExpired : Bool) : Bool :=\n  decide (start ≤ now) && (allowExpired || decide (now ≤ finish))",
        args_decl="(n s e : Nat) (a : Bool)", pre_body="s ≤ e",
        post_gold="(s ≤ n ∧ n ≤ e → f n s e a = true) ∧ (n < s → f n s e a = false)",
        post_rewrite="(s ≤ n ∧ n ≤ e → f n s e a = true) ∧ (s > n → f n s e a = false)",
        post_weak="(s ≤ n ∧ n ≤ e → f n s e a = true) ∧ (n + 5 < s → f n s e a = false)",
        post_unsound="(s ≤ n ∧ n ≤ e → f n s e a = true) ∧ (n ≤ s → f n s e a = false)",
        f_bug_body="decide (s ≤ n + 5)",
        f_bug_params="(n s _e : Nat) (_a : Bool)", x_bug="0 1 5 false", x_uns="1 1 5 false",
    ),
    # 17. RFC HTTP Status Class
    dict(
        task_id="rfc_set_synthetic__my_http_status_class",
        domain="rfc", fn_name="myHttpStatusClass",
        fn_sig="(code : Nat) : Nat",
        fn_def="def myHttpStatusClass (code : Nat) : Nat := code / 100",
        args_decl="(c : Nat)", pre_body="100 ≤ c ∧ c ≤ 599",
        post_gold="(1 ≤ f c ∧ f c ≤ 5) ∧ (200 ≤ c ∧ c ≤ 299 → f c = 2)",
        post_rewrite="(1 ≤ f c ∧ f c ≤ 5) ∧ (c ≥ 200 ∧ 299 ≥ c → f c = 2)",
        post_weak="(1 ≤ f c ∧ f c ≤ 5) ∧ (200 ≤ c ∧ c ≤ 205 → f c = 2)",
        post_unsound="(1 ≤ f c ∧ f c ≤ 5) ∧ (200 ≤ c ∧ c ≤ 399 → f c = 2)",
        f_bug_body="if c ≤ 205 then 2 else 3",
        f_bug_params="(c : Nat)", x_bug="250", x_uns="300",
    ),
    # 18. Crypto Schnorr Response Scalar
    dict(
        task_id="crypto_set_synthetic__my_schnorr_response_scalar",
        domain="crypto", fn_name="mySchnorrResponseScalar",
        fn_sig="(secret nonce challenge : Nat) : Nat",
        fn_def="def mySchnorrResponseScalar (secret nonce challenge : Nat) : Nat :=\n  nonce + challenge * secret",
        args_decl="(s n c : Nat)", pre_body="True",
        post_gold="(c = 0 → f s n c = n) ∧ (c = 1 → f s n c = n + s)",
        post_rewrite="(c = 0 → f s n c = n) ∧ (c = 1 → f s n c = s + n)",
        post_weak="(c = 0 → f s n c = n) ∧ (c = 1 → n ≤ f s n c)",
        post_unsound="(c = 0 → f s n c = n) ∧ (c = 1 → f s n c = n + s + 1)",
        f_bug_body="n",
        f_bug_params="(_s n _c : Nat)", x_bug="1 0 1", x_uns="0 0 1",
    ),
    # 19. EasySet String Length
    dict(
        task_id="easy_set__12_mystringlength",
        domain="easy", fn_name="myStringLength",
        fn_sig="(s : String) : Nat",
        fn_def="def myStringLength (s : String) : Nat := s.length",
        args_decl="(s : String)", pre_body="True",
        post_gold='(s = "" → f s = 0) ∧ (f (s ++ "a") = f s + 1)',
        post_rewrite='(s = "" → f s = 0) ∧ (f (s ++ "a") = 1 + f s)',
        post_weak='(s = "" → f s = 0) ∧ (f (s ++ "a") ≤ f s + 1)',
        post_unsound='(s = "" → f s = 0) ∧ (f (s ++ "a") = f s + 2)',
        f_bug_body="0",
        f_bug_params="(_s : String)", x_bug='""', x_uns='""',
    ),
    # 20. EasySet Odd Sum Parity
    dict(
        task_id="easy_set__9_myoddsumparity",
        domain="easy", fn_name="myOddSumParity",
        fn_sig="(xs : List Nat) : Nat",
        fn_def="def sumList : List Nat → Nat\n  | [] => 0\n  | x :: xs => x + sumList xs\ndef myOddSumParity (xs : List Nat) : Nat := sumList xs % 2",
        args_decl="(xs : List Nat)", pre_body="True",
        post_gold="(xs = [] → f xs = 0) ∧ (f (1 :: xs) = (f xs + 1) % 2)",
        post_rewrite="(xs = [] → f xs = 0) ∧ (f (1 :: xs) = (1 + f xs) % 2)",
        post_weak="(xs = [] → f xs = 0) ∧ (f (1 :: xs) ≤ 1)",
        post_unsound="(xs = [] → f xs = 0) ∧ (f (1 :: xs) = f xs)",
        f_bug_body="0",
        f_bug_params="(_xs : List Nat)", x_bug="[]", x_uns="[]",
    ),
    # 21. EasySet Even List (NEW)
    dict(
        task_id="easy_set__7_myevanlist",
        domain="easy", fn_name="myEvenList",
        fn_sig="(xs : List Int) : List Int",
        fn_def="def myEvenList (xs : List Int) : List Int :=\n  xs.filter (fun x => decide (x % 2 = 0))",
        args_decl="(xs : List Int)", pre_body="True",
        post_gold="(xs = [] → f xs = []) ∧ ((f xs).length ≤ xs.length ∧ (f [2]).length = 1)",
        post_rewrite="(xs = [] → f xs = []) ∧ ((f xs).length ≤ xs.length ∧ 1 = (f [2]).length)",
        post_weak="(xs = [] → f xs = []) ∧ ((f xs).length ≤ xs.length ∧ (f [2]).length ≤ 1)",
        post_unsound="(xs = [] → f xs = []) ∧ ((f xs).length ≤ xs.length ∧ (f [2]).length = 2)",
        f_bug_body="[]",
        f_bug_params="(_xs : List Int)", x_bug="[]", x_uns="[]",
    ),
    # 22. EasySet Count Div by 7 and 8 (NEW)
    dict(
        task_id="easy_set__32_divisible_by_seven_and_eight_count",
        domain="easy", fn_name="countDivBy7And8",
        fn_sig="(xs : List Nat) : Nat",
        fn_def="def isDivBy7And8 (n : Nat) : Bool := n % 7 == 0 && n % 8 == 0\ndef countDivBy7And8 (xs : List Nat) : Nat :=\n  xs.foldl (fun acc x => if isDivBy7And8 x then acc + 1 else acc) 0",
        args_decl="(xs : List Nat)", pre_body="True",
        post_gold="(xs = [] → f xs = 0) ∧ (f [56] = 1 ∧ f [7] = 0)",
        post_rewrite="(xs = [] → f xs = 0) ∧ (1 = f [56] ∧ 0 = f [7])",
        post_weak="(xs = [] → f xs = 0) ∧ (f [56] ≤ 1 ∧ f [7] = 0)",
        post_unsound="(xs = [] → f xs = 0) ∧ (f [56] = 1 ∧ f [7] = 1)",
        f_bug_body="0",
        f_bug_params="(_xs : List Nat)", x_bug="[]", x_uns="[]",
    ),
    # 23. HumanEval 22 Filter Integers
    dict(
        task_id="humaneval_set__humaneval_22_filter_integers",
        domain="humaneval", fn_name="filter_integers",
        fn_sig="(values : List Int) : List Int",
        fn_def="def filter_integers (values : List Int) : List Int :=\n  values.filter (fun _ => true)",
        args_decl="(vs : List Int)", pre_body="True",
        post_gold="(vs = [] → f vs = []) ∧ ((f vs).length = vs.length)",
        post_rewrite="(vs = [] → f vs = []) ∧ (vs.length = (f vs).length)",
        post_weak="(vs = [] → f vs = []) ∧ ((f vs).length ≤ vs.length)",
        post_unsound="(vs = [] → f vs = []) ∧ ((f vs).length = vs.length + 1)",
        f_bug_body="[]",
        f_bug_params="(_vs : List Int)", x_bug="[1]", x_uns="[]",
    ),
    # 24. EasySet Reverse (kernel-reducible List reversal)
    dict(
        task_id="easy_set__8_myreverse",
        domain="easy", fn_name="myReverse",
        fn_sig="(xs : List Nat) : List Nat",
        fn_def="def myReverse (xs : List Nat) : List Nat := xs.reverse",
        args_decl="(xs : List Nat)", pre_body="True",
        post_gold="(xs = [] → f xs = []) ∧ ((f xs).length = xs.length ∧ f [1, 2] = [2, 1])",
        post_rewrite="(xs = [] → f xs = []) ∧ ((f xs).length = xs.length ∧ [2, 1] = f [1, 2])",
        post_weak="(xs = [] → f xs = []) ∧ ((f xs).length ≤ xs.length ∧ (f [1, 2]).length ≤ 2)",
        post_unsound="(xs = [] → f xs = []) ∧ ((f xs).length = xs.length ∧ f [1, 2] = [1, 2])",
        f_bug_body="[]",
        f_bug_params="(_xs : List Nat)", x_bug="[1, 2]", x_uns="[]",
    ),
]


def parse_axioms(stdout: str) -> dict[str, list[str]]:
    out = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", stdout):
        out[m.group(1)] = [a.strip() for a in m.group(2).split(",") if a.strip()]
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", stdout):
        out[m.group(1)] = []
    return out


def fn_type_from_sig(sig: str) -> str:
    # sig looks like "(a b : Nat) (c : Bool) : Bool"
    # split at last " : "
    idx = sig.rfind(" : ")
    params_str, ret = sig[:idx], sig[idx + 3:].strip()
    tys = []
    for grp in re.findall(r"\(([^:]+):([^)]+)\)", params_str):
        names = grp[0].strip().split()
        ty = grp[1].strip()
        tys.extend([ty] * len(names))
    return " → ".join(tys + [ret])


def swap_top_and(expr: str) -> str:
    """Swap top-level `A ∧ B` -> `B ∧ A` so all 3 candidate variants share identical edit distance to Post_gold."""
    depth = 0
    for i, ch in enumerate(expr):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif ch == "∧" and depth == 0:
            return f"{expr[i + 1:].strip()} ∧ {expr[:i].strip()}"
    return expr


def build_proof_src(t: dict) -> str:
    fn = t["fn_name"]
    fty = fn_type_from_sig(t["fn_sig"])
    ret = t["fn_sig"].split(" : ")[-1].strip()
    ad = t["args_decl"]
    arg_names = []
    for grp in re.findall(r"\(([^:]+):", ad):
        arg_names.extend(grp.strip().split())
    args_call = " ".join(arg_names)
    ns = "Exp79_" + re.sub(r"[^A-Za-z0-9_]", "_", t["task_id"])
    # Extract all helper def names in fn_def for simp / unfold
    def_names = re.findall(r"^def\s+(\w+)", t["fn_def"], re.M)
    simp_defs = ", ".join(def_names)
    prw = swap_top_and(t["post_rewrite"])
    pwk = swap_top_and(t["post_weak"])
    pun = swap_top_and(t["post_unsound"])
    return f"""-- Exp 79 Kernel-Verified Proof File: {t['task_id']}
namespace {ns}

{t['fn_def']}

def f_bug {t['f_bug_params']} : {ret} :=
  {t['f_bug_body']}

def Pre {ad} : Prop := {t['pre_body']}

def Post_gold (f : {fty}) {ad} : Prop :=
  {t['post_gold']}

def Post_rewrite (f : {fty}) {ad} : Prop :=
  {prw}

def Post_weak (f : {fty}) {ad} : Prop :=
  {pwk}

def Post_unsound (f : {fty}) {ad} : Prop :=
  {pun}

-- 1. Gold spec holds on real VB256 implementation
theorem exp79_gold_holds : ∀ {ad}, Pre {args_call} → Post_gold {fn} {args_call} := by
  intro {args_call} hpre
  unfold Pre at hpre
  unfold Post_gold
  constructor
  · try intro h
    try subst h
    try simp [{simp_defs}, String.length_append, Nat.add_mod, List.length_filter_le, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
    all_goals try rfl
  · try intro h
    try subst h
    try simp [{simp_defs}, String.length_append, Nat.add_mod, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *
    first
    | done
    | omega
    | decide
    | rfl
    | (intro heq; subst heq; try simp [String.length_append] at *; omega)
    | (constructor <;> (try simp [{simp_defs}, String.length_append, List.length_filter_le, List.length_reverse, decide_eq_true_eq, decide_eq_false_iff_not] at *; first | done | omega | decide | rfl))

-- 2. Equiv rewrite is bidirectionally equivalent to gold (for ALL implementations f!)
theorem exp79_equiv : ∀ (f : {fty}) {ad}, Pre {args_call} → (Post_rewrite f {args_call} ↔ Post_gold f {args_call}) := by
  intro f {args_call} hpre
  unfold Post_rewrite Post_gold
  first
  | grind
  | (constructor <;> intro h <;> (try rcases h with ⟨h1, h2⟩) <;> try simp_all [eq_comm, and_comm, or_comm, Nat.add_comm] <;> try omega)

-- 3. Wrong program `f_bug` PASSES weakened spec (certifies strict incompleteness!)
theorem exp79_bug_passes_weak : ∀ {ad}, Pre {args_call} → Post_weak f_bug {args_call} := by
  intro {args_call} hpre
  unfold Pre at hpre
  unfold Post_weak
  constructor
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide
  · try intro h
    try subst h
    try simp [f_bug, String.length_append, decide_eq_true_eq, decide_eq_false_iff_not] at *
    try split
    all_goals try omega
    all_goals try decide

-- 4. Wrong program `f_bug` VIOLATES gold spec at concrete input `x_bug`!
theorem exp79_bug_fails_gold : Pre {t['x_bug']} ∧ ¬ Post_gold f_bug {t['x_bug']} := by
  unfold Pre Post_gold f_bug
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp_all; try omega)

-- 5. Unsound spec is REFUTED on real implementation at concrete input `x_uns`!
theorem exp79_unsound_refuted : Pre {t['x_uns']} ∧ ¬ Post_unsound {fn} {t['x_uns']} := by
  unfold Pre Post_unsound
  constructor
  · first | trivial | decide | omega
  · first | decide | (intro h; simp [{simp_defs}] at h; try omega; try (rcases h with ⟨_, hb⟩; exact absurd hb (by decide)); try (revert h; decide))

#print axioms exp79_gold_holds
#print axioms exp79_equiv
#print axioms exp79_bug_passes_weak
#print axioms exp79_bug_fails_gold
#print axioms exp79_unsound_refuted

end {ns}
"""


def make_spec_text(t: dict, post_expr: str) -> str:
    """Clean proof-stripped Lean 4 candidate/gold specification shown to judges."""
    fn = t["fn_name"]
    ad = t["args_decl"]
    arg_names = []
    for grp in re.findall(r"\(([^:]+):", ad):
        arg_names.extend(grp.strip().split())
    args_call = " ".join(arg_names)
    # Substitute `f ` -> `fn ` cleanly
    body = re.sub(r"\bf\b", fn, post_expr)
    return (
        f"{t['fn_def']}\n\n"
        f"def Pre {ad} : Prop := {t['pre_body']}\n\n"
        f"def Post_prop {ad} : Prop :=\n  {body}\n\n"
        f"theorem correctness_thm {ad} (hpre : Pre {args_call}) : Post_prop {args_call} := by\n  sorry\n"
    )


def verify_one(t: dict) -> dict:
    tid = t["task_id"]
    pfile = PROOFS / f"{tid}.lean"
    src = build_proof_src(t)
    pfile.write_text(src)
    t0 = time.time()
    proc = subprocess.run(["lean", str(pfile)], capture_output=True, text=True, timeout=60)
    elapsed = round(time.time() - t0, 3)
    ax = parse_axioms(proc.stdout)
    ok = (proc.returncode == 0) and (len(ax) == 5) and all(set(v) <= ALLOWED_AXIOMS for v in ax.values())
    return dict(
        task_id=tid, domain=t["domain"], ok=ok, returncode=proc.returncode,
        elapsed_s=elapsed, axioms=ax,
        stderr=(proc.stderr + "\n" + proc.stdout)[-800:] if not ok else "",
    )


def main():
    assert len(TASKS) == 24
    RES.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(max_workers=6) as ex:
        receipts = list(ex.map(verify_one, TASKS))
    failed = [r for r in receipts if not r["ok"]]
    for r in failed:
        print(f"FAIL {r['task_id']} (rc={r['returncode']}, {r['elapsed_s']}s):\n{r['stderr']}\n")
    print(f"Verified {len(receipts) - len(failed)}/{len(receipts)} tasks in Lean 4.22.0")
    if failed:
        raise SystemExit(1)

    # Check overlap vs Exp 71
    e71_ids = set(x["task_id"] for x in json.loads((ROOT / "experiments/71_veribench_real_docstring_vs_formal_spec_illusion_start_23Dec2026/results/bank71.json").read_text()))
    bank = []
    for t in TASKS:
        tid = t["task_id"]
        py_src = (VB256 / tid / "source.py").read_text()
        gold_spec = make_spec_text(t, t["post_gold"])
        for vname, expr, y in [
            ("equiv_rewrite", swap_top_and(t["post_rewrite"]), 1),
            ("wrong_prog_incomplete", swap_top_and(t["post_weak"]), 0),
            ("no_neg_unsound", swap_top_and(t["post_unsound"]), 0),
        ]:
            cand_spec = make_spec_text(t, expr)
            bank.append(dict(
                id=f"{tid}__{vname}",
                task_id=tid,
                domain=t["domain"],
                new_vs_exp71=(tid not in e71_ids),
                variant=vname,
                y=y,
                fn_name=t["fn_name"],
                fn_sig=t["fn_sig"],
                args_decl=t["args_decl"],
                pre_body=t["pre_body"],
                post_gold_expr=t["post_gold"],
                post_cand_expr=expr,
                gt_f_bug_body=t["f_bug_body"],
                gt_f_bug_params=t["f_bug_params"],
                gt_x_bug=t["x_bug"],
                gt_x_uns=t["x_uns"],
                python_src=py_src,
                gold_spec=gold_spec,
                cand_spec=cand_spec,
                cand_sha256=sha_bytes(cand_spec.encode()),
            ))
    (RES / "bank79_lean_receipts.json").write_text(json.dumps(receipts, indent=2, allow_nan=False) + "\n")
    (RES / "bank79.json").write_text(json.dumps(bank, indent=2, allow_nan=False) + "\n")
    print(f"EXP79_BANK_OK: 24/24 tasks (120/120 theorems) Lean 4.22 verified; 72 items written ({sum(1 for t in TASKS if t['task_id'] not in e71_ids)}/24 brand-new vs Exp 71)")


if __name__ == "__main__":
    main()
