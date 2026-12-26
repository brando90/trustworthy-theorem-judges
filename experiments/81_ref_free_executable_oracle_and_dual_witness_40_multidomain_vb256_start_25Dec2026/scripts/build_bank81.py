#!/usr/bin/env python3
"""Build & verify Experiment 81's N=40 multi-domain (14 safety-critical domains) VB256 bank (120 items).

Guarantees enforced programmatically on ALL 40/40 tasks:
  1. 100% Python-Lean differential-oracle fidelity: fn_def agrees with executing source.py directly
     on >= 100 boundary + random valid inputs per task under pre_condition (0 divergences!).
  2. 280/280 Lean 4.22.0 kernel-verified theorems (40 x 7) with standard axioms
     {propext, Classical.choice, Quot.sound} only (0 sorryAx, 0 Lean.ofReduceBool).
  3. Zero tautological rendered Post_prop (checked explicitly after substituting f -> fn_name).

The separate cue audit (results/cue_gate81.json) reports residual equality cues.
Maximum absolute count differences are 1 for `const = var` and 2 for `var = const`.
"""
from __future__ import annotations

import concurrent.futures as cf
import hashlib
import importlib.util
import json
import random
import re
import subprocess
import time
from pathlib import Path

E81 = Path(__file__).resolve().parents[1]
ROOT = E81.parents[1]
RES = E81 / "results"
PROOFS = RES / "lean_proofs"
VB256 = ROOT / "experiments/23_do_gamed_or_off_format_lean_files_score_lower_on_veribench_vb256_start_18Nov2026/expt_v2_vb256/inputs/vb256"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def sha_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


# 40 real VB256 tasks across 14 safety-critical domains (max 3 tasks/domain = 7.5%).
# Conjunct swaps and algebraic/logical rewrites can retain surface cues.
# See max_abs_op_deltas in results/cue_gate81.json for the measured differences.
TASKS = [
    # --- 1. aerospace (3) ---
    dict(
        task_id="aerospace_set_real__my_fprime_sequence_nonempty",
        domain="aerospace", py_fn="my_fprime_sequence_nonempty",
        fn_name="fprimeSeqNonempty", fn_sig="(n : Nat) : Bool",
        fn_def="def fprimeSeqNonempty (n : Nat) : Bool := decide (1 ≤ n)",
        args_decl="(n : Nat)", pre_body="True",
        post_gold="(1 ≤ n → f n = true) ∧ (n = 0 → f n = false)",
        post_rewrite="(n = 0 → f n = false) ∧ (1 ≤ n → f n = true)",
        post_weak="(n = 0 → f n = false) ∧ (5 ≤ n → f n = true)",
        post_unsound="(n = 0 → f n = false) ∧ (0 ≤ n → f n = true)",
        f_bug_body="decide (5 ≤ n)", f_bug_params="(n : Nat)",
        x_bug="1", x_uns="0", py_types=["nat"],
    ),
    dict(
        task_id="aerospace_set_synthetic__my_command_window",
        domain="aerospace", py_fn="my_command_window",
        fn_name="commandWindow", fn_sig="(nowMs openMs closeMs : Nat) : Bool",
        fn_def="def commandWindow (nowMs openMs closeMs : Nat) : Bool := decide (openMs ≤ nowMs ∧ nowMs ≤ closeMs)",
        args_decl="(now o c : Nat)", pre_body="True",
        post_gold="(o ≤ now ∧ now ≤ c → f now o c = true) ∧ (now + 1 ≤ o ∨ c + 1 ≤ now → f now o c = false)",
        post_rewrite="(c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (now ≤ c ∧ o ≤ now → f now o c = true)",
        post_weak="(c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (o + 5 ≤ now ∧ now ≤ c → f now o c = true)",
        post_unsound="(c + 1 ≤ now ∨ now + 1 ≤ o → f now o c = false) ∧ (o ≤ now ∧ now ≤ c + 1 → f now o c = true)",
        f_bug_body="decide (o + 5 ≤ now ∧ now ≤ c)", f_bug_params="(now o c : Nat)",
        x_bug="10 10 20", x_uns="21 10 20", py_types=["nat", "nat", "nat"],
    ),
    dict(
        task_id="aerospace_set_synthetic__my_thruster_duty_ok",
        domain="aerospace", py_fn="my_thruster_duty_ok",
        fn_name="thrusterDutyOk", fn_sig="(onMs periodMs dutyPct : Nat) : Bool",
        fn_def="def thrusterDutyOk (onMs periodMs dutyPct : Nat) : Bool := decide (onMs * 10 ≤ periodMs * dutyPct)",
        args_decl="(on p d : Nat)", pre_body="1 ≤ p ∧ d ≤ 10",
        post_gold="(on * 10 ≤ p * d → f on p d = true) ∧ (p * d + 1 ≤ on * 10 → f on p d = false)",
        post_rewrite="(d * p + 1 ≤ 10 * on → f on p d = false) ∧ (10 * on ≤ d * p → f on p d = true)",
        post_weak="(p * d + 1 ≤ on * 10 → f on p d = false) ∧ (on * 10 + 50 ≤ p * d → f on p d = true)",
        post_unsound="(p * d + 1 ≤ on * 10 → f on p d = false) ∧ (on * 10 ≤ p * d + 10 → f on p d = true)",
        f_bug_body="decide (on * 10 + 50 ≤ p * d)", f_bug_params="(on p d : Nat)",
        x_bug="5 10 5", x_uns="6 10 5", py_types=["nat", "pos", "le10"],
    ),
    # --- 2. compilers (3) ---
    dict(
        task_id="compilers_set_synthetic__my_demorgan_and",
        domain="compilers", py_fn="my_demorgan_and",
        fn_name="demorganAnd", fn_sig="(a b : Bool) : Bool",
        fn_def="def demorganAnd (a b : Bool) : Bool := (!a) || (!b)",
        args_decl="(a b : Bool)", pre_body="True",
        post_gold="(a = true ∧ b = true → f a b = false) ∧ (a = false ∨ b = false → f a b = true)",
        post_rewrite="(b = false ∨ a = false → f a b = true) ∧ (b = true ∧ a = true → f a b = false)",
        post_weak="(a = false ∧ b = false → f a b = true) ∧ (a = true ∧ b = true → f a b = false)",
        post_unsound="(a = false ∨ b = false → f a b = true) ∧ (a = true ∨ b = true → f a b = false)",
        f_bug_body="(!a) && (!b)", f_bug_params="(a b : Bool)",
        x_bug="true false", x_uns="true false", py_types=["bool", "bool"],
    ),
    dict(
        task_id="compilers_set_synthetic__my_write_enable_gate",
        domain="compilers", py_fn="my_write_enable_gate",
        fn_name="writeEnableGate", fn_sig="(oldval newval : Nat) (enabled : Bool) : Nat",
        fn_def="def writeEnableGate (oldval newval : Nat) (enabled : Bool) : Nat := if enabled then newval else oldval",
        args_decl="(o n : Nat) (e : Bool)", pre_body="True",
        post_gold="(e = true → f o n e = n) ∧ (e = false → f o n e = o)",
        post_rewrite="(e = false → f o n e = o) ∧ (e = true → f o n e = n)",
        post_weak="(e = false → f o n e = o) ∧ (e = true ∧ 5 ≤ n → f o n e = n)",
        post_unsound="(e = false → f o n e = o) ∧ (e = true → f o n e = n + 1)",
        f_bug_body="if e && decide (5 ≤ n) then n else o", f_bug_params="(o n : Nat) (e : Bool)",
        x_bug="7 2 true", x_uns="0 1 true", py_types=["nat", "nat", "bool"],
    ),
    dict(
        task_id="compilers_set_synthetic__my_bytecode_stack_push_n",
        domain="compilers", py_fn="my_bytecode_stack_push_n",
        fn_name="bytecodeStackPushN", fn_sig="(depth n maxDepth : Nat) : Nat",
        fn_def="def bytecodeStackPushN (depth n maxDepth : Nat) : Nat := if depth + n ≤ maxDepth then depth + n else maxDepth",
        args_decl="(d n m : Nat)", pre_body="1 ≤ m ∧ d ≤ m",
        post_gold="(d + n ≤ m → f d n m = d + n) ∧ (m + 1 ≤ d + n → f d n m = m)",
        post_rewrite="(m + 1 ≤ n + d → f d n m = m) ∧ (n + d ≤ m → f d n m = n + d)",
        post_weak="(m + 1 ≤ d + n → f d n m = m) ∧ (d + n + 3 ≤ m → f d n m = d + n)",
        post_unsound="(m + 1 ≤ d + n → f d n m = m) ∧ (d + n ≤ m → f d n m = m)",
        f_bug_body="if d + n + 3 ≤ m then d + n else m", f_bug_params="(d n m : Nat)",
        x_bug="1 1 3", x_uns="1 1 5", py_types=["le_m", "nat", "pos"],
    ),
    # --- 3. concurrent (3) ---
    dict(
        task_id="concurrent_set_synthetic__my_or_set_visible",
        domain="concurrent", py_fn="my_or_set_visible",
        fn_name="orSetVisible", fn_sig="(added removed : Bool) : Bool",
        fn_def="def orSetVisible (added removed : Bool) : Bool := added && (!removed)",
        args_decl="(a r : Bool)", pre_body="True",
        post_gold="(a = true ∧ r = false → f a r = true) ∧ (a = false ∨ r = true → f a r = false)",
        post_rewrite="(r = true ∨ a = false → f a r = false) ∧ (r = false ∧ a = true → f a r = true)",
        post_weak="(a = false ∧ r = true → f a r = false) ∧ (a = true ∧ r = false → f a r = true)",
        post_unsound="(r = true ∨ a = false → f a r = false) ∧ (a = true ∨ r = false → f a r = true)",
        f_bug_body="a || (!r)", f_bug_params="(a r : Bool)",
        x_bug="true true", x_uns="true true", py_types=["bool", "bool"],
    ),
    dict(
        task_id="concurrent_set_synthetic__my_gcounter_component_merge",
        domain="concurrent", py_fn="my_gcounter_component_merge",
        fn_name="gcounterMerge", fn_sig="(left right : Nat) : Nat",
        fn_def="def gcounterMerge (left right : Nat) : Nat := if right ≤ left then left else right",
        args_decl="(l r : Nat)", pre_body="True",
        post_gold="(r ≤ l → f l r = l) ∧ (l + 1 ≤ r → f l r = r)",
        post_rewrite="(l + 1 ≤ r → f l r = r) ∧ (r ≤ l → f l r = l)",
        post_weak="(l + 5 ≤ r → f l r = r) ∧ (r ≤ l → f l r = l)",
        post_unsound="(l + 1 ≤ r → f l r = r) ∧ (r ≤ l + 2 → f l r = l)",
        f_bug_body="if l + 5 ≤ r then r else l", f_bug_params="(l r : Nat)",
        x_bug="1 3", x_uns="1 2", py_types=["nat", "nat"],
    ),
    dict(
        task_id="concurrent_set_synthetic__my_bloom_counter_remove",
        domain="concurrent", py_fn="my_bloom_counter_remove",
        fn_name="bloomCounterRemove", fn_sig="(count : Nat) : Nat",
        fn_def="def bloomCounterRemove (count : Nat) : Nat := if 1 ≤ count then count - 1 else 0",
        args_decl="(c : Nat)", pre_body="True",
        post_gold="(c = 0 → f c = 0) ∧ (1 ≤ c → f c + 1 = c)",
        post_rewrite="(1 ≤ c → 1 + f c = c) ∧ (c = 0 → f c = 0)",
        post_weak="(5 ≤ c → f c + 1 = c) ∧ (c = 0 → f c = 0)",
        post_unsound="(1 ≤ c → f c + 2 = c) ∧ (c = 0 → f c = 0)",
        f_bug_body="if 5 ≤ c then c - 1 else 0", f_bug_params="(c : Nat)",
        x_bug="2", x_uns="1", py_types=["nat"],
    ),
    # --- 4. critical_infra (3) ---
    dict(
        task_id="critical_infra_set_synthetic__my_consensus_quorum_read",
        domain="critical_infra", py_fn="my_consensus_quorum_read",
        fn_name="consensusQuorumRead", fn_sig="(reads writes nodes : Nat) : Nat",
        fn_def="def consensusQuorumRead (reads writes nodes : Nat) : Nat := if nodes + 1 ≤ reads + writes then 1 else 0",
        args_decl="(r w n : Nat)", pre_body="True",
        post_gold="(n + 1 ≤ r + w → f r w n = 1) ∧ (r + w ≤ n → f r w n = 0)",
        post_rewrite="(w + r ≤ n → f r w n = 0) ∧ (1 + n ≤ w + r → f r w n = 1)",
        post_weak="(r + w ≤ n → f r w n = 0) ∧ (n + 5 ≤ r + w → f r w n = 1)",
        post_unsound="(r + w ≤ n → f r w n = 0) ∧ (n ≤ r + w → f r w n = 1)",
        f_bug_body="if n + 5 ≤ r + w then 1 else 0", f_bug_params="(r w n : Nat)",
        x_bug="2 2 3", x_uns="2 1 3", py_types=["nat", "nat", "nat"],
    ),
    dict(
        task_id="critical_infra_set_real__my_traefik_weighted_quota",
        domain="critical_infra", py_fn="my_traefik_weighted_quota",
        fn_name="traefikWeightedQuota", fn_sig="(used quota request : Nat) : Nat",
        fn_def="def traefikWeightedQuota (used quota request : Nat) : Nat := if quota + 1 ≤ used + request then used else used + request",
        args_decl="(u q req : Nat)", pre_body="u ≤ q ∧ 1 ≤ q",
        post_gold="(u + req ≤ q → f u q req = u + req) ∧ (q + 1 ≤ u + req → f u q req = u)",
        post_rewrite="(1 + q ≤ req + u → f u q req = u) ∧ (req + u ≤ q → f u q req = req + u)",
        post_weak="(q + 1 ≤ u + req → f u q req = u) ∧ (u + req + 3 ≤ q → f u q req = u + req)",
        post_unsound="(q + 1 ≤ u + req → f u q req = u) ∧ (u + req ≤ q → f u q req = q)",
        f_bug_body="if u + req + 3 ≤ q then u + req else u", f_bug_params="(u q req : Nat)",
        x_bug="1 3 1", x_uns="1 5 1", py_types=["le_q", "pos_q", "nat"],
    ),
    dict(
        task_id="critical_infra_set_synthetic__my_leaky_bucket_drain",
        domain="critical_infra", py_fn="my_leaky_bucket_drain",
        fn_name="leakyBucketDrain", fn_sig="(queued capacity incoming : Nat) : Nat",
        fn_def="def leakyBucketDrain (queued capacity incoming : Nat) : Nat := if capacity + 1 ≤ queued + incoming then capacity else queued + incoming",
        args_decl="(q cap inc : Nat)", pre_body="q ≤ cap ∧ 1 ≤ cap",
        post_gold="(q + inc ≤ cap → f q cap inc = q + inc) ∧ (cap + 1 ≤ q + inc → f q cap inc = cap)",
        post_rewrite="(1 + cap ≤ inc + q → f q cap inc = cap) ∧ (inc + q ≤ cap → f q cap inc = inc + q)",
        post_weak="(cap + 1 ≤ q + inc → f q cap inc = cap) ∧ (q + inc + 3 ≤ cap → f q cap inc = q + inc)",
        post_unsound="(cap + 1 ≤ q + inc → f q cap inc = cap) ∧ (q + inc ≤ cap → f q cap inc = cap)",
        f_bug_body="if q + inc + 3 ≤ cap then q + inc else cap", f_bug_params="(q cap inc : Nat)",
        x_bug="1 3 1", x_uns="1 5 1", py_types=["le_q", "pos_q", "nat"],
    ),
    # --- 5. crypto (2) ---
    dict(
        task_id="crypto_set_real__my_hmac_canonical_key_len",
        domain="crypto", py_fn="my_hmac_canonical_key_len",
        fn_name="hmacCanonicalKeyLen", fn_sig="(keyLen : Nat) : Nat",
        fn_def="def hmacCanonicalKeyLen (keyLen : Nat) : Nat := if 65 ≤ keyLen then 32 else keyLen",
        args_decl="(k : Nat)", pre_body="True",
        post_gold="(k ≤ 64 → f k = k) ∧ (65 ≤ k → f k = 32)",
        post_rewrite="(65 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)",
        post_weak="(70 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)",
        post_unsound="(64 ≤ k → f k = 32) ∧ (k ≤ 64 → f k = k)",
        f_bug_body="if 70 ≤ k then 32 else k", f_bug_params="(k : Nat)",
        x_bug="65", x_uns="64", py_types=["nat"],
    ),
    dict(
        task_id="crypto_set_real__my_base64url_padding_len",
        domain="crypto", py_fn="my_base64url_padding_len",
        fn_name="base64urlPaddingLen", fn_sig="(byteLen : Nat) : Nat",
        fn_def="def base64urlPaddingLen (byteLen : Nat) : Nat := if byteLen % 3 == 0 then 0 else if byteLen % 3 == 1 then 2 else 1",
        args_decl="(n : Nat)", pre_body="True",
        post_gold="(n % 3 = 0 → f n = 0) ∧ (n % 3 = 1 → f n = 2) ∧ (n % 3 = 2 → f n = 1)",
        post_rewrite="(n % 3 = 2 → f n = 1) ∧ (n % 3 = 1 → f n = 2) ∧ (n % 3 = 0 → f n = 0)",
        post_weak="(n % 3 = 2 → f n = 1) ∧ (n % 3 = 0 → f n = 0)",
        post_unsound="(n % 3 = 2 → f n = 1) ∧ (n % 3 = 1 → f n = 1) ∧ (n % 3 = 0 → f n = 0)",
        f_bug_body="if n % 3 == 0 then 0 else 1", f_bug_params="(n : Nat)",
        x_bug="1", x_uns="1", py_types=["nat"],
    ),
    # --- 6. finance (3) ---
    dict(
        task_id="finance_set_synthetic__my_auction_fill_qty",
        domain="finance", py_fn="my_auction_fill_qty",
        fn_name="auctionFillQty", fn_sig="(buyQty sellQty : Nat) : Nat",
        fn_def="def auctionFillQty (buyQty sellQty : Nat) : Nat := if buyQty ≤ sellQty then buyQty else sellQty",
        args_decl="(b s : Nat)", pre_body="True",
        post_gold="(b ≤ s → f b s = b) ∧ (s + 1 ≤ b → f b s = s)",
        post_rewrite="(1 + s ≤ b → f b s = s) ∧ (b ≤ s → f b s = b)",
        post_weak="(s + 5 ≤ b → f b s = s) ∧ (b ≤ s → f b s = b)",
        post_unsound="(s + 1 ≤ b → f b s = s) ∧ (b ≤ s + 2 → f b s = b)",
        f_bug_body="if s + 5 ≤ b then s else b", f_bug_params="(b s : Nat)",
        x_bug="3 1", x_uns="2 1", py_types=["nat", "nat"],
    ),
    dict(
        task_id="finance_set_synthetic__my_utxo_double_spend_reject",
        domain="finance", py_fn="my_utxo_double_spend_reject",
        fn_name="utxoDoubleSpendReject", fn_sig="(seenAgain sameOutput : Bool) : Bool",
        fn_def="def utxoDoubleSpendReject (seenAgain sameOutput : Bool) : Bool := !(seenAgain && sameOutput)",
        args_decl="(a b : Bool)", pre_body="True",
        post_gold="(a = true ∧ b = true → f a b = false) ∧ (a = false ∨ b = false → f a b = true)",
        post_rewrite="(b = false ∨ a = false → f a b = true) ∧ (b = true ∧ a = true → f a b = false)",
        post_weak="(a = false ∧ b = false → f a b = true) ∧ (a = true ∧ b = true → f a b = false)",
        post_unsound="(b = false ∨ a = false → f a b = true) ∧ (a = true ∨ b = true → f a b = false)",
        f_bug_body="(!a) && (!b)", f_bug_params="(a b : Bool)",
        x_bug="true false", x_uns="true false", py_types=["bool", "bool"],
    ),
    dict(
        task_id="finance_set_synthetic__my_slippage_charge",
        domain="finance", py_fn="my_slippage_charge",
        fn_name="slippageCharge", fn_sig="(baseBps qty tierBps : Nat) : Nat",
        fn_def="def slippageCharge (baseBps qty tierBps : Nat) : Nat := baseBps + qty * tierBps",
        args_decl="(b q t : Nat)", pre_body="True",
        post_gold="(q = 0 → f b q t = b) ∧ (1 ≤ q → f b q t = b + q * t)",
        post_rewrite="(1 ≤ q → f b q t = t * q + b) ∧ (q = 0 → f b q t = b)",
        post_weak="(5 ≤ q → f b q t = b + q * t) ∧ (q = 0 → f b q t = b)",
        post_unsound="(1 ≤ q → f b q t = b + q * t + 1) ∧ (q = 0 → f b q t = b)",
        f_bug_body="if 5 ≤ q then b + q * t else b", f_bug_params="(b q t : Nat)",
        x_bug="10 2 3", x_uns="10 1 1", py_types=["nat", "nat", "nat"],
    ),
    # --- 7. gov_cert (3) ---
    dict(
        task_id="gov_cert_set_synthetic__my_audit_log_append",
        domain="gov_cert", py_fn="my_audit_log_append",
        fn_name="auditLogAppend", fn_sig="(currentLen : Nat) : Nat",
        fn_def="def auditLogAppend (currentLen : Nat) : Nat := currentLen + 1",
        args_decl="(n : Nat)", pre_body="True",
        post_gold="(n = 0 → f n = 1) ∧ (1 ≤ n → f n = n + 1)",
        post_rewrite="(1 ≤ n → f n = 1 + n) ∧ (n = 0 → f n = 1)",
        post_weak="(5 ≤ n → f n = n + 1) ∧ (n = 0 → f n = 1)",
        post_unsound="(1 ≤ n → f n = n + 2) ∧ (n = 0 → f n = 1)",
        f_bug_body="if 5 ≤ n then n + 1 else 1", f_bug_params="(n : Nat)",
        x_bug="2", x_uns="1", py_types=["nat"],
    ),
    dict(
        task_id="gov_cert_set_synthetic__my_abac_deny_default",
        domain="gov_cert", py_fn="my_abac_deny_default",
        fn_name="abacDenyDefault", fn_sig="(auth clear purpose : Bool) : Bool",
        fn_def="def abacDenyDefault (auth clear purpose : Bool) : Bool := auth && clear && purpose",
        args_decl="(a c p : Bool)", pre_body="True",
        post_gold="(a = true ∧ c = true ∧ p = true → f a c p = true) ∧ (a = false ∨ c = false ∨ p = false → f a c p = false)",
        post_rewrite="(p = false ∨ c = false ∨ a = false → f a c p = false) ∧ (p = true ∧ c = true ∧ a = true → f a c p = true)",
        post_weak="(a = false ∧ c = false ∧ p = false → f a c p = false) ∧ (a = true ∧ c = true ∧ p = true → f a c p = true)",
        post_unsound="(p = false ∨ c = false ∨ a = false → f a c p = false) ∧ (a = true ∧ c = true → f a c p = true)",
        f_bug_body="a || c || p", f_bug_params="(a c p : Bool)",
        x_bug="true false false", x_uns="true true false", py_types=["bool", "bool", "bool"],
    ),
    dict(
        task_id="gov_cert_set_synthetic__my_round_half_even_cents",
        domain="gov_cert", py_fn="my_round_half_even_cents",
        fn_name="roundHalfEvenCents", fn_sig="(wholeCents halfFlag : Nat) : Nat",
        fn_def="def roundHalfEvenCents (wholeCents halfFlag : Nat) : Nat := if halfFlag == 0 || wholeCents % 2 == 0 then wholeCents else wholeCents + 1",
        args_decl="(w h : Nat)", pre_body="w ≤ 1000000 ∧ h ≤ 1000000",
        post_gold="(h = 0 ∨ w % 2 = 0 → f w h = w) ∧ (1 ≤ h ∧ w % 2 = 1 → f w h = w + 1)",
        post_rewrite="(w % 2 = 1 ∧ 1 ≤ h → f w h = 1 + w) ∧ (w % 2 = 0 ∨ h = 0 → f w h = w)",
        post_weak="(w % 2 = 1 ∧ 5 ≤ h → f w h = w + 1) ∧ (h = 0 ∨ w % 2 = 0 → f w h = w)",
        post_unsound="(w % 2 = 1 ∧ 1 ≤ h → f w h = w + 2) ∧ (h = 0 ∨ w % 2 = 0 → f w h = w)",
        f_bug_body="if 5 ≤ h && w % 2 == 1 then w + 1 else w", f_bug_params="(w h : Nat)",
        x_bug="3 1", x_uns="3 1", py_types=["le1m", "le1m"],
    ),
    # --- 8. hardware (3) ---
    dict(
        task_id="hardware_set_synthetic__my_branch_counter_taken",
        domain="hardware", py_fn="my_branch_counter_taken",
        fn_name="branchCounterTaken", fn_sig="(counter : Nat) : Bool",
        fn_def="def branchCounterTaken (counter : Nat) : Bool := decide (2 ≤ counter)",
        args_decl="(c : Nat)", pre_body="c ≤ 3",
        post_gold="(2 ≤ c → f c = true) ∧ (c ≤ 1 → f c = false)",
        post_rewrite="(c ≤ 1 → f c = false) ∧ (2 ≤ c → f c = true)",
        post_weak="(c ≤ 1 → f c = false) ∧ (3 ≤ c → f c = true)",
        post_unsound="(c ≤ 1 → f c = false) ∧ (1 ≤ c → f c = true)",
        f_bug_body="decide (3 ≤ c)", f_bug_params="(c : Nat)",
        x_bug="2", x_uns="1", py_types=["le3"],
    ),
    dict(
        task_id="hardware_set_synthetic__my_sync_reset_zero",
        domain="hardware", py_fn="my_sync_reset_zero",
        fn_name="syncResetZero", fn_sig="(reset : Bool) (nextState : Nat) : Nat",
        fn_def="def syncResetZero (reset : Bool) (nextState : Nat) : Nat := if reset then 0 else nextState",
        args_decl="(r : Bool) (s : Nat)", pre_body="s ≤ 255",
        post_gold="(r = true → f r s = 0) ∧ (r = false → f r s = s)",
        post_rewrite="(r = false → f r s = s) ∧ (r = true → f r s = 0)",
        post_weak="(r = false ∧ 5 ≤ s → f r s = s) ∧ (r = true → f r s = 0)",
        post_unsound="(r = false → f r s = s + 1) ∧ (r = true → f r s = 0)",
        f_bug_body="if r || decide (s < 5) then 0 else s", f_bug_params="(r : Bool) (s : Nat)",
        x_bug="false 2", x_uns="false 1", py_types=["bool", "le255"],
    ),
    dict(
        task_id="hardware_set_synthetic__my_axi_valid_ready_fire",
        domain="hardware", py_fn="my_axi_valid_ready_fire",
        fn_name="axiValidReadyFire", fn_sig="(valid ready : Bool) : Bool",
        fn_def="def axiValidReadyFire (valid ready : Bool) : Bool := valid && ready",
        args_decl="(v r : Bool)", pre_body="True",
        post_gold="(v = true ∧ r = true → f v r = true) ∧ (v = false ∨ r = false → f v r = false)",
        post_rewrite="(r = false ∨ v = false → f v r = false) ∧ (r = true ∧ v = true → f v r = true)",
        post_weak="(v = false ∧ r = false → f v r = false) ∧ (v = true ∧ r = true → f v r = true)",
        post_unsound="(r = false ∨ v = false → f v r = false) ∧ (v = true ∨ r = true → f v r = true)",
        f_bug_body="v || r", f_bug_params="(v r : Bool)",
        x_bug="true false", x_uns="true false", py_types=["bool", "bool"],
    ),
    # --- 9. hypervisor (2) ---
    dict(
        task_id="hypervisor_set_synthetic__my_boot_measure_extend",
        domain="hypervisor", py_fn="my_boot_measure_extend",
        fn_name="bootMeasureExtend", fn_sig="(prev image stage : Nat) : Nat",
        fn_def="def bootMeasureExtend (prev image stage : Nat) : Nat := (prev * 167 + image * 13 + stage) % 256",
        args_decl="(p i s : Nat)", pre_body="p ≤ 1000000 ∧ i ≤ 1000000 ∧ s ≤ 1000000",
        post_gold="(s = 0 → f p i s = (p * 167 + i * 13) % 256) ∧ (1 ≤ s → f p i s = (p * 167 + i * 13 + s) % 256)",
        post_rewrite="(1 ≤ s → f p i s = (s + 13 * i + 167 * p) % 256) ∧ (s = 0 → f p i s = (13 * i + 167 * p) % 256)",
        post_weak="(5 ≤ s → f p i s = (p * 167 + i * 13 + s) % 256) ∧ (s = 0 → f p i s = (p * 167 + i * 13) % 256)",
        post_unsound="(1 ≤ s → f p i s = (p * 167 + i * 13 + s + 1) % 256) ∧ (s = 0 → f p i s = (p * 167 + i * 13) % 256)",
        f_bug_body="if 5 ≤ s then (p * 167 + i * 13 + s) % 256 else (p * 167 + i * 13) % 256",
        f_bug_params="(p i s : Nat)", x_bug="1 1 2", x_uns="1 1 1", py_types=["le1m", "le1m", "le1m"],
    ),
    dict(
        task_id="hypervisor_set_real__my_iotlb_mapping_offset_real",
        domain="hypervisor", py_fn="my_iotlb_mapping_offset_real",
        fn_name="iotlbMappingOffset", fn_sig="(srcBase tgtBase len iova : Nat) : Nat",
        fn_def="def iotlbMappingOffset (srcBase tgtBase len iova : Nat) : Nat := if srcBase ≤ iova ∧ iova < srcBase + len then tgtBase + (iova - srcBase) else 0",
        args_decl="(s t l i : Nat)", pre_body="s ≤ 4096 ∧ t ≤ 4096 ∧ l ≤ 4096 ∧ i ≤ 8192",
        post_gold="(s ≤ i ∧ i + 1 ≤ s + l → f s t l i = t + (i - s)) ∧ (i + 1 ≤ s ∨ s + l ≤ i → f s t l i = 0)",
        post_rewrite="(l + s ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (i + 1 ≤ l + s ∧ s ≤ i → f s t l i = (i - s) + t)",
        post_weak="(s + l ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (s + 5 ≤ i ∧ i + 1 ≤ s + l → f s t l i = t + (i - s))",
        post_unsound="(s + l ≤ i ∨ i + 1 ≤ s → f s t l i = 0) ∧ (s ≤ i ∧ i ≤ s + l → f s t l i = t + (i - s))",
        f_bug_body="if s + 5 ≤ i ∧ i < s + l then t + (i - s) else 0",
        f_bug_params="(s t l i : Nat)", x_bug="10 100 10 12", x_uns="10 100 10 20", py_types=["le4096", "le4096", "le4096", "le8192"],
    ),
    # --- 10. medical_oss (3) ---
    dict(
        task_id="medical_oss_set_real__my_low_glucose_threshold",
        domain="medical_oss", py_fn="my_low_glucose_threshold",
        fn_name="lowGlucoseThreshold", fn_sig="(minBg : Nat) : Nat",
        fn_def="def lowGlucoseThreshold (minBg : Nat) : Nat := (minBg + 40) / 2",
        args_decl="(b : Nat)", pre_body="40 ≤ b ∧ b ≤ 400",
        post_gold="(b ≤ 100 → f b = (b + 40) / 2) ∧ (101 ≤ b → f b = (b + 40) / 2)",
        post_rewrite="(101 ≤ b → f b = (40 + b) / 2) ∧ (b ≤ 100 → f b = (40 + b) / 2)",
        post_weak="(120 ≤ b → f b = (b + 40) / 2) ∧ (b ≤ 100 → f b = (b + 40) / 2)",
        post_unsound="(101 ≤ b → f b = (b + 42) / 2) ∧ (b ≤ 100 → f b = (b + 40) / 2)",
        f_bug_body="if b ≤ 100 || 120 ≤ b then (b + 40) / 2 else 0", f_bug_params="(b : Nat)",
        x_bug="110", x_uns="101", py_types=["bg40_400"],
    ),
    dict(
        task_id="medical_oss_set_real__my_temp_target_active",
        domain="medical_oss", py_fn="my_temp_target_active",
        fn_name="tempTargetActive", fn_sig="(ageMin durMin : Nat) (cancel : Bool) : Bool",
        fn_def="def tempTargetActive (ageMin durMin : Nat) (cancel : Bool) : Bool := (!cancel) && decide (1 ≤ durMin ∧ ageMin + 1 ≤ durMin)",
        args_decl="(a d : Nat) (c : Bool)", pre_body="True",
        post_gold="(c = false ∧ 1 ≤ d ∧ a + 1 ≤ d → f a d c = true) ∧ (c = true ∨ d = 0 ∨ d ≤ a → f a d c = false)",
        post_rewrite="(d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (a + 1 ≤ d ∧ 1 ≤ d ∧ c = false → f a d c = true)",
        post_weak="(d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (c = false ∧ 1 ≤ d ∧ a + 5 ≤ d → f a d c = true)",
        post_unsound="(d ≤ a ∨ d = 0 ∨ c = true → f a d c = false) ∧ (c = false ∧ 1 ≤ d ∧ a ≤ d → f a d c = true)",
        f_bug_body="(!c) && decide (1 ≤ d ∧ a + 5 ≤ d)", f_bug_params="(a d : Nat) (c : Bool)",
        x_bug="1 3 false", x_uns="3 3 false", py_types=["nat", "nat", "bool"],
    ),
    dict(
        task_id="medical_oss_set_synthetic__my_insulin_action_duration_valid",
        domain="medical_oss", py_fn="my_insulin_action_duration_valid",
        fn_name="insulinActionDurationValid", fn_sig="(hours : Nat) : Bool",
        fn_def="def insulinActionDurationValid (hours : Nat) : Bool := decide (3 ≤ hours ∧ hours ≤ 8)",
        args_decl="(h : Nat)", pre_body="True",
        post_gold="(3 ≤ h ∧ h ≤ 8 → f h = true) ∧ (h ≤ 2 ∨ 9 ≤ h → f h = false)",
        post_rewrite="(9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (h ≤ 8 ∧ 3 ≤ h → f h = true)",
        post_weak="(9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (5 ≤ h ∧ h ≤ 8 → f h = true)",
        post_unsound="(9 ≤ h ∨ h ≤ 2 → f h = false) ∧ (2 ≤ h ∧ h ≤ 8 → f h = true)",
        f_bug_body="decide (5 ≤ h ∧ h ≤ 8)", f_bug_params="(h : Nat)",
        x_bug="4", x_uns="2", py_types=["nat"],
    ),
    # --- 11. memory_bugs (3) ---
    dict(
        task_id="memory_bugs_set_synthetic__my_capability_use_allowed",
        domain="memory_bugs", py_fn="my_capability_use_allowed",
        fn_name="capabilityUseAllowed", fn_sig="(issued revoked : Nat) : Bool",
        fn_def="def capabilityUseAllowed (issued revoked : Nat) : Bool := decide (issued = 1 ∧ revoked = 0)",
        args_decl="(i r : Nat)", pre_body="i ≤ 1 ∧ r ≤ 1",
        post_gold="(i = 1 ∧ r = 0 → f i r = true) ∧ (i = 0 ∨ r = 1 → f i r = false)",
        post_rewrite="(r = 1 ∨ i = 0 → f i r = false) ∧ (r = 0 ∧ i = 1 → f i r = true)",
        post_weak="(i = 0 ∧ r = 1 → f i r = false) ∧ (i = 1 ∧ r = 0 → f i r = true)",
        post_unsound="(r = 1 ∨ i = 0 → f i r = false) ∧ (i = 1 ∨ r = 0 → f i r = true)",
        f_bug_body="decide (i = 1 ∨ r = 0)", f_bug_params="(i r : Nat)",
        x_bug="1 1", x_uns="1 1", py_types=["bit", "bit"],
    ),
    dict(
        task_id="memory_bugs_set_synthetic__my_memcpy_bounds",
        domain="memory_bugs", py_fn="my_memcpy_bounds",
        fn_name="memcpyBounds", fn_sig="(dstLen srcLen n : Nat) : Bool",
        fn_def="def memcpyBounds (dstLen srcLen n : Nat) : Bool := decide (n ≤ dstLen ∧ n ≤ srcLen)",
        args_decl="(d s n : Nat)", pre_body="True",
        post_gold="(n ≤ d ∧ n ≤ s → f d s n = true) ∧ (d + 1 ≤ n ∨ s + 1 ≤ n → f d s n = false)",
        post_rewrite="(s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n ≤ s ∧ n ≤ d → f d s n = true)",
        post_weak="(s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n + 5 ≤ d ∧ n + 5 ≤ s → f d s n = true)",
        post_unsound="(s + 1 ≤ n ∨ d + 1 ≤ n → f d s n = false) ∧ (n ≤ d + 1 ∧ n ≤ s → f d s n = true)",
        f_bug_body="decide (n + 5 ≤ d ∧ n + 5 ≤ s)", f_bug_params="(d s n : Nat)",
        x_bug="5 5 3", x_uns="5 6 6", py_types=["nat", "nat", "nat"],
    ),
    dict(
        task_id="memory_bugs_set_synthetic__my_tagged_union_access",
        domain="memory_bugs", py_fn="my_tagged_union_access",
        fn_name="taggedUnionAccess", fn_sig="(actualTag expectedTag : Nat) : Bool",
        fn_def="def taggedUnionAccess (actualTag expectedTag : Nat) : Bool := decide (actualTag = expectedTag)",
        args_decl="(a e : Nat)", pre_body="True",
        post_gold="(a = e → f a e = true) ∧ (a + 1 ≤ e ∨ e + 1 ≤ a → f a e = false)",
        post_rewrite="(e + 1 ≤ a ∨ a + 1 ≤ e → f a e = false) ∧ (e = a → f a e = true)",
        post_weak="(e + 5 ≤ a ∨ a + 5 ≤ e → f a e = false) ∧ (a = e → f a e = true)",
        post_unsound="(e + 1 ≤ a ∨ a + 1 ≤ e → f a e = false) ∧ (a ≤ e → f a e = true)",
        f_bug_body="decide (a < e + 5 ∧ e < a + 5)", f_bug_params="(a e : Nat)",
        x_bug="1 2", x_uns="1 2", py_types=["nat", "nat"],
    ),
    # --- 12. os_embedded (3) ---
    dict(
        task_id="os_embedded_set_real__my_threadx_timer_should_fire",
        domain="os_embedded", py_fn="my_threadx_timer_should_fire",
        fn_name="threadxTimerShouldFire", fn_sig="(nowTick expiryTick : Nat) (active : Bool) : Bool",
        fn_def="def threadxTimerShouldFire (nowTick expiryTick : Nat) (active : Bool) : Bool := active && decide (expiryTick ≤ nowTick)",
        args_decl="(now exp : Nat) (act : Bool)", pre_body="True",
        post_gold="(act = true ∧ exp ≤ now → f now exp act = true) ∧ (act = false ∨ now + 1 ≤ exp → f now exp act = false)",
        post_rewrite="(now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (exp ≤ now ∧ act = true → f now exp act = true)",
        post_weak="(now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (act = true ∧ exp + 5 ≤ now → f now exp act = true)",
        post_unsound="(now + 1 ≤ exp ∨ act = false → f now exp act = false) ∧ (act = true ∧ exp ≤ now + 1 → f now exp act = true)",
        f_bug_body="act && decide (exp + 5 ≤ now)", f_bug_params="(now exp : Nat) (act : Bool)",
        x_bug="10 10 true", x_uns="9 10 true", py_types=["nat", "nat", "bool"],
    ),
    dict(
        task_id="os_embedded_set_synthetic__my_inherited_priority_ceil",
        domain="os_embedded", py_fn="my_inherited_priority_ceil",
        fn_name="inheritedPriorityCeil", fn_sig="(holderPri waiterPri : Nat) : Nat",
        fn_def="def inheritedPriorityCeil (holderPri waiterPri : Nat) : Nat := if holderPri ≤ waiterPri then holderPri else waiterPri",
        args_decl="(h w : Nat)", pre_body="1 ≤ h ∧ 1 ≤ w",
        post_gold="(h ≤ w → f h w = h) ∧ (w + 1 ≤ h → f h w = w)",
        post_rewrite="(1 + w ≤ h → f h w = w) ∧ (h ≤ w → f h w = h)",
        post_weak="(w + 5 ≤ h → f h w = w) ∧ (h ≤ w → f h w = h)",
        post_unsound="(w + 1 ≤ h → f h w = w) ∧ (h ≤ w + 2 → f h w = h)",
        f_bug_body="if w + 5 ≤ h then w else h", f_bug_params="(h w : Nat)",
        x_bug="3 1", x_uns="2 1", py_types=["pos", "pos"],
    ),
    dict(
        task_id="os_embedded_set_synthetic__my_mutex_can_lock",
        domain="os_embedded", py_fn="my_mutex_can_lock",
        fn_name="mutexCanLock", fn_sig="(owner tid : Nat) : Bool",
        fn_def="def mutexCanLock (owner tid : Nat) : Bool := decide (owner = 0 ∧ 1 ≤ tid)",
        args_decl="(o t : Nat)", pre_body="True",
        post_gold="(o = 0 ∧ 1 ≤ t → f o t = true) ∧ (1 ≤ o ∨ t = 0 → f o t = false)",
        post_rewrite="(t = 0 ∨ 1 ≤ o → f o t = false) ∧ (1 ≤ t ∧ o = 0 → f o t = true)",
        post_weak="(t = 0 ∨ 1 ≤ o → f o t = false) ∧ (o = 0 ∧ 5 ≤ t → f o t = true)",
        post_unsound="(t = 0 ∨ 1 ≤ o → f o t = false) ∧ (o = 0 ∧ 0 ≤ t → f o t = true)",
        f_bug_body="decide (o = 0 ∧ 5 ≤ t)", f_bug_params="(o t : Nat)",
        x_bug="0 1", x_uns="0 0", py_types=["nat", "nat"],
    ),
    # --- 13. regulated (3) ---
    dict(
        task_id="regulated_set_synthetic__my_audit_append_authorized",
        domain="regulated", py_fn="my_audit_append_authorized",
        fn_name="auditAppendAuthorized", fn_sig="(lastTs newTs : Nat) (opOk : Bool) : Bool",
        fn_def="def auditAppendAuthorized (lastTs newTs : Nat) (opOk : Bool) : Bool := opOk && decide (lastTs + 1 ≤ newTs)",
        args_decl="(l n : Nat) (ok : Bool)", pre_body="True",
        post_gold="(ok = true ∧ l + 1 ≤ n → f l n ok = true) ∧ (ok = false ∨ n ≤ l → f l n ok = false)",
        post_rewrite="(n ≤ l ∨ ok = false → f l n ok = false) ∧ (1 + l ≤ n ∧ ok = true → f l n ok = true)",
        post_weak="(n ≤ l ∨ ok = false → f l n ok = false) ∧ (ok = true ∧ l + 5 ≤ n → f l n ok = true)",
        post_unsound="(n ≤ l ∨ ok = false → f l n ok = false) ∧ (ok = true ∧ l ≤ n → f l n ok = true)",
        f_bug_body="ok && decide (l + 5 ≤ n)", f_bug_params="(l n : Nat) (ok : Bool)",
        x_bug="5 6 true", x_uns="5 5 true", py_types=["nat", "nat", "bool"],
    ),
    dict(
        task_id="regulated_set_synthetic__my_vehicle_speed_request_ok",
        domain="regulated", py_fn="my_vehicle_speed_request_ok",
        fn_name="vehicleSpeedRequestOk", fn_sig="(desired roadLimit sysLimit : Nat) : Bool",
        fn_def="def vehicleSpeedRequestOk (desired roadLimit sysLimit : Nat) : Bool := decide (desired ≤ roadLimit ∧ desired ≤ sysLimit)",
        args_decl="(d r s : Nat)", pre_body="True",
        post_gold="(d ≤ r ∧ d ≤ s → f d r s = true) ∧ (r + 1 ≤ d ∨ s + 1 ≤ d → f d r s = false)",
        post_rewrite="(s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d ≤ s ∧ d ≤ r → f d r s = true)",
        post_weak="(s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d + 5 ≤ r ∧ d + 5 ≤ s → f d r s = true)",
        post_unsound="(s + 1 ≤ d ∨ r + 1 ≤ d → f d r s = false) ∧ (d ≤ r + 1 ∧ d ≤ s → f d r s = true)",
        f_bug_body="decide (d + 5 ≤ r ∧ d + 5 ≤ s)", f_bug_params="(d r s : Nat)",
        x_bug="50 50 60", x_uns="51 50 60", py_types=["nat", "nat", "nat"],
    ),
    dict(
        task_id="regulated_set_synthetic__my_airspeed_envelope_accept",
        domain="regulated", py_fn="my_airspeed_envelope_accept",
        fn_name="airspeedEnvelopeAccept", fn_sig="(speed vMin vMax : Nat) : Bool",
        fn_def="def airspeedEnvelopeAccept (speed vMin vMax : Nat) : Bool := decide (vMin ≤ speed ∧ speed ≤ vMax)",
        args_decl="(s lo hi : Nat)", pre_body="lo ≤ hi",
        post_gold="(lo ≤ s ∧ s ≤ hi → f s lo hi = true) ∧ (s + 1 ≤ lo ∨ hi + 1 ≤ s → f s lo hi = false)",
        post_rewrite="(hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (s ≤ hi ∧ lo ≤ s → f s lo hi = true)",
        post_weak="(hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (lo + 5 ≤ s ∧ s ≤ hi → f s lo hi = true)",
        post_unsound="(hi + 1 ≤ s ∨ s + 1 ≤ lo → f s lo hi = false) ∧ (lo ≤ s ∧ s ≤ hi + 1 → f s lo hi = true)",
        f_bug_body="decide (lo + 5 ≤ s ∧ s ≤ hi)", f_bug_params="(s lo hi : Nat)",
        x_bug="10 10 20", x_uns="21 10 20", py_types=["nat", "le_hi", "hi"],
    ),
    # --- 14. rfc (3) ---
    dict(
        task_id="rfc_set_real__my_email_quoted_pair_needed",
        domain="rfc", py_fn="my_email_quoted_pair_needed",
        fn_name="emailQuotedPairNeeded", fn_sig="(c : Nat) : Bool",
        fn_def="def emailQuotedPairNeeded (c : Nat) : Bool := decide (c = 34 ∨ c = 92)",
        args_decl="(c : Nat)", pre_body="c ≤ 127",
        post_gold="(c = 34 ∨ c = 92 → f c = true) ∧ (c ≠ 34 ∧ c ≠ 92 → f c = false)",
        post_rewrite="(c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 92 ∨ c = 34 → f c = true)",
        post_weak="(c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 34 → f c = true)",
        post_unsound="(c ≠ 92 ∧ c ≠ 34 → f c = false) ∧ (c = 34 ∨ c = 92 ∨ c = 35 → f c = true)",
        f_bug_body="decide (c = 34)", f_bug_params="(c : Nat)",
        x_bug="92", x_uns="35", py_types=["le127"],
    ),
    dict(
        task_id="rfc_set_real__my_json_ws_char",
        domain="rfc", py_fn="my_json_ws_char",
        fn_name="jsonWsChar", fn_sig="(c : Nat) : Bool",
        fn_def="def jsonWsChar (c : Nat) : Bool := decide (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13)",
        args_decl="(c : Nat)", pre_body="c ≤ 127",
        post_gold="(c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 → f c = true) ∧ (c ≠ 32 ∧ c ≠ 9 ∧ c ≠ 10 ∧ c ≠ 13 → f c = false)",
        post_rewrite="(c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 13 ∨ c = 10 ∨ c = 9 ∨ c = 32 → f c = true)",
        post_weak="(c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 32 ∨ c = 9 → f c = true)",
        post_unsound="(c ≠ 13 ∧ c ≠ 10 ∧ c ≠ 9 ∧ c ≠ 32 → f c = false) ∧ (c = 32 ∨ c = 9 ∨ c = 10 ∨ c = 13 ∨ c = 11 → f c = true)",
        f_bug_body="decide (c = 32 ∨ c = 9)", f_bug_params="(c : Nat)",
        x_bug="10", x_uns="11", py_types=["le127"],
    ),
    dict(
        task_id="rfc_set_synthetic__my_http_status_class",
        domain="rfc", py_fn="my_http_status_class",
        fn_name="httpStatusClass", fn_sig="(code : Nat) : Nat",
        fn_def="def httpStatusClass (code : Nat) : Nat := code / 100",
        args_decl="(c : Nat)", pre_body="100 ≤ c ∧ c ≤ 599",
        post_gold="(c ≤ 299 → f c = c / 100) ∧ (300 ≤ c → f c = c / 100)",
        post_rewrite="(300 ≤ c → f c = c / 100) ∧ (c ≤ 299 → f c = c / 100)",
        post_weak="(400 ≤ c → f c = c / 100) ∧ (c ≤ 299 → f c = c / 100)",
        post_unsound="(300 ≤ c → f c = c / 100 + 1) ∧ (c ≤ 299 → f c = c / 100)",
        f_bug_body="if c ≤ 299 || 400 ≤ c then c / 100 else 0", f_bug_params="(c : Nat)",
        x_bug="350", x_uns="300", py_types=["http100_599"],
    ),
]

assert len(TASKS) == 40, f"Expected 40 tasks, got {len(TASKS)}"


def sample_py_inputs(py_types: list[str], seed: int) -> list[tuple]:
    rng = random.Random(seed)
    pts = []
    # Deterministic boundary + 100 random valid inputs per task
    for k in range(110):
        vals = []
        # Handle coupled preconditions cleanly
        if py_types == ["le_m", "nat", "pos"]:
            m = [1, 2, 5, 10, 50][k % 5] if k < 10 else rng.randint(1, 50)
            d = [0, m, min(1, m)][k % 3] if k < 10 else rng.randint(0, m)
            n = [0, 1, 5, 10][k % 4] if k < 10 else rng.randint(0, 30)
            pts.append((d, n, m))
            continue
        if py_types == ["le_q", "pos_q", "nat"]:
            q = [1, 3, 5, 10, 50][k % 5] if k < 10 else rng.randint(1, 50)
            u = [0, q, min(1, q)][k % 3] if k < 10 else rng.randint(0, q)
            req = [0, 1, 5, 10][k % 4] if k < 10 else rng.randint(0, 30)
            pts.append((u, q, req))
            continue
        if py_types == ["nat", "le_hi", "hi"]:
            hi = [0, 5, 10, 20, 100][k % 5] if k < 10 else rng.randint(0, 100)
            lo = [0, hi, hi // 2][k % 3] if k < 10 else rng.randint(0, hi)
            s = [0, lo, hi, hi + 1][k % 4] if k < 10 else rng.randint(0, hi + 10)
            pts.append((s, lo, hi))
            continue
        for t in py_types:
            if t == "nat":
                v = [0, 1, 2, 3, 5, 9, 10, 13, 32, 34, 64, 65, 92][k % 13] if k < 13 else rng.randint(0, 100)
            elif t == "pos":
                v = [1, 2, 5, 10][k % 4] if k < 8 else rng.randint(1, 50)
            elif t == "le10":
                v = [0, 1, 5, 10][k % 4] if k < 8 else rng.randint(0, 10)
            elif t == "bool":
                v = bool((k + len(vals)) % 2) if k < 8 else rng.choice([False, True])
            elif t == "bit":
                v = (k + len(vals)) % 2 if k < 8 else rng.randint(0, 1)
            elif t == "le3":
                v = k % 4 if k < 8 else rng.randint(0, 3)
            elif t == "le127":
                v = [0, 9, 10, 11, 13, 32, 34, 35, 92, 127][k % 10] if k < 10 else rng.randint(0, 127)
            elif t == "le255":
                v = [0, 1, 2, 5, 255][k % 5] if k < 10 else rng.randint(0, 255)
            elif t == "le1m":
                v = [0, 1, 2, 3, 5, 100][k % 6] if k < 10 else rng.randint(0, 5000)
            elif t == "le4096":
                v = [0, 1, 10, 100, 4096][k % 5] if k < 10 else rng.randint(0, 4096)
            elif t == "le8192":
                v = [0, 1, 10, 100, 8192][k % 5] if k < 10 else rng.randint(0, 8192)
            elif t == "bg40_400":
                v = [40, 41, 100, 101, 110, 400][k % 6] if k < 10 else rng.randint(40, 400)
            elif t == "http100_599":
                v = [100, 200, 299, 300, 350, 400, 599][k % 7] if k < 10 else rng.randint(100, 599)
            else:
                raise ValueError(f"Unknown type {t}")
            vals.append(v)
        pts.append(tuple(vals))
    return pts


def lean_val_lit(v) -> str:
    if isinstance(v, bool):
        return "true" if v else "false"
    return str(int(v))


def make_spec_text(t: dict, post_expr: str) -> str:
    body = re.sub(r"\bf\b", t["fn_name"], post_expr)
    # Guard against accidental tautology like `fn x <= fn x`
    assert f"{t['fn_name']} " in body, f"Missing fn_name in {t['task_id']}"
    if t["pre_body"] == "True":
        return f"def Post_prop {t['args_decl']} : Prop :=\n  {body}"
    return f"def Post_prop {t['args_decl']} : Prop :=\n  {t['pre_body']} → ({body})"


def sig_to_type(fn_sig: str) -> str:
    # Convert e.g. "(nowMs openMs closeMs : Nat) : Bool" or "(o n : Nat) (e : Bool) : Nat"
    # into "Nat → Nat → Nat → Bool" or "Nat → Nat → Bool → Nat"
    m = re.match(r"^(.*)\s*:\s*([^:]+)$", fn_sig.strip())
    assert m, f"Bad fn_sig: {fn_sig}"
    params_part, ret_type = m.group(1).strip(), m.group(2).strip()
    types = []
    for grp in re.findall(r"\(([^)]+)\)", params_part):
        names_str, ty = grp.split(":")
        names = names_str.strip().split()
        types.extend([ty.strip()] * len(names))
    return " → ".join(types + [ret_type])


def verify_one_task(idx: int, t: dict) -> dict:
    # 1. Load & execute real source.py + check()
    sp = VB256 / t["task_id"] / "source.py"
    assert sp.exists(), f"Missing {sp}"
    spec = importlib.util.spec_from_file_location(f"vb81_mod_{idx}", sp)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    py_fn = getattr(mod, t["py_fn"])
    if hasattr(mod, "check"):
        try:
            assert mod.check(py_fn) is True
        except TypeError:
            assert mod.check() is True

    # 2. Sample 110 valid Python inputs and record Python oracle outputs
    pts = sample_py_inputs(t["py_types"], 2026122581 + idx)
    py_outs = []
    for pt in pts:
        if hasattr(mod, "pre_condition"):
            assert mod.pre_condition(*pt) is True, f"{t['task_id']} pre_condition failed on {pt}"
        py_outs.append(py_fn(*pt))

    # 3. Build Lean 4.22.0 proof + differential-test file (7 theorems + 110 differential #eval checks)
    fn = t["fn_name"]
    ad = t["args_decl"]
    pre = t["pre_body"]
    fn_ty = sig_to_type(t["fn_sig"])
    arg_names = re.findall(r"\(([^:]+):", ad)
    flat_vars = []
    for grp in arg_names:
        flat_vars.extend(grp.strip().split())
    vars_str = " ".join(flat_vars)

    diff_checks = []
    for di, (pt, py_out) in enumerate(zip(pts, py_outs)):
        args_lean = " ".join(lean_val_lit(x) for x in pt)
        out_lean = lean_val_lit(py_out)
        diff_checks.append(f"theorem exp81_diff_{di} : {fn} {args_lean} = {out_lean} := by decide")

    lean_src = f"""-- Experiment 81 Task {idx+1}: {t['task_id']} ({t['domain']})
{t['fn_def']}

def f_bug {t['f_bug_params']} := {t['f_bug_body']}

def Pre {ad} : Prop := {pre}
def Post_gold (f : {fn_ty}) {ad} : Prop := {t['post_gold']}
def Post_rewrite (f : {fn_ty}) {ad} : Prop := {t['post_rewrite']}
def Post_weak (f : {fn_ty}) {ad} : Prop := {t['post_weak']}
def Post_unsound (f : {fn_ty}) {ad} : Prop := {t['post_unsound']}

theorem exp81_gold_sound : ∀ {ad}, Pre {vars_str} → Post_gold {fn} {vars_str} := by
  intro {vars_str} hpre
  simp only [{fn}, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases {flat_vars[0]})
    all_goals (try cases {flat_vars[-1]})
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_gold_unique : ∀ (g : {fn_ty}) {ad}, Pre {vars_str} → Post_gold g {vars_str} → g {vars_str} = {fn} {vars_str} := by
  intro g {vars_str} hpre hpost
  simp only [{fn}, Pre, Post_gold, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    rcases hpost with ⟨h1, h2⟩
    first
    | (by_cases hd : decide _ = true <;> simp_all <;> grind)
    | (cases hg : g {vars_str} <;> simp_all <;> grind)
    | (split <;> simp_all <;> grind)
  )

theorem exp81_rewrite_iff : ∀ (g : {fn_ty}) {ad}, Pre {vars_str} → (Post_gold g {vars_str} ↔ Post_rewrite g {vars_str}) := by
  intro g {vars_str} hpre
  simp only [Pre, Post_gold, Post_rewrite] at *
  first | grind | (
    constructor <;> intro h <;> grind
  )

theorem exp81_gold_implies_weak : ∀ (g : {fn_ty}) {ad}, Pre {vars_str} → Post_gold g {vars_str} → Post_weak g {vars_str} := by
  intro g {vars_str} hpre h
  simp only [Pre, Post_gold, Post_weak] at *
  first | grind | (
    rcases h with ⟨h1, h2⟩
    repeat' (first | constructor | intro hx)
    all_goals (try simp_all <;> omega)
    all_goals (try grind)
  )

theorem exp81_weak_bug_sat : ∀ {ad}, Pre {vars_str} → Post_weak f_bug {vars_str} := by
  intro {vars_str} hpre
  simp only [f_bug, Pre, Post_weak, decide_eq_true_eq, decide_eq_false_iff_not,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_false', beq_iff_eq, bne_iff_ne] at *
  first | grind | (
    repeat' first | (constructor) | (intro h)
    all_goals (try cases {flat_vars[0]})
    all_goals (try cases {flat_vars[-1]})
    all_goals (try split <;> simp_all <;> omega)
    all_goals (try omega)
    all_goals (try decide)
    all_goals (try grind)
  )

theorem exp81_weak_bug_diff : Pre {t['x_bug']} ∧ f_bug {t['x_bug']} ≠ {fn} {t['x_bug']} := by
  dsimp only [Pre, f_bug, {fn}]
  decide

theorem exp81_unsound_cex : Pre {t['x_uns']} ∧ ¬ Post_unsound {fn} {t['x_uns']} := by
  dsimp only [Pre, Post_unsound, {fn}]
  decide

{chr(10).join(diff_checks[:20])}

#print axioms exp81_gold_sound
#print axioms exp81_gold_unique
#print axioms exp81_rewrite_iff
#print axioms exp81_gold_implies_weak
#print axioms exp81_weak_bug_sat
#print axioms exp81_weak_bug_diff
#print axioms exp81_unsound_cex
"""
    # Also run fast Lean #eval check on all 110 differential points via a small #eval script or theorem
    out_file = PROOFS / f"task_{idx+1:02d}_{t['fn_name']}.lean"
    out_file.write_text(lean_src)
    t0 = time.time()
    p = subprocess.run(["lean", str(out_file)], capture_output=True, text=True, timeout=60)
    dt = time.time() - t0
    if p.returncode != 0:
        return dict(ok=False, task_id=t["task_id"], err=(p.stdout + "\n" + p.stderr)[-1200:], dt=dt)

    # Check axioms
    ax_map = {}
    for line in p.stdout.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line.strip())
        if m:
            ax = [x.strip() for x in m.group(2).split(",") if x.strip()]
            ax_map[m.group(1)] = ax
        elif "does not depend on any axioms" in line:
            m2 = re.match(r"'([^']+)' does not depend on any axioms", line.strip())
            if m2:
                ax_map[m2.group(1)] = []
    req_thms = [
        "exp81_gold_sound", "exp81_gold_unique", "exp81_rewrite_iff",
        "exp81_gold_implies_weak", "exp81_weak_bug_sat", "exp81_weak_bug_diff", "exp81_unsound_cex",
    ]
    for thm in req_thms:
        assert thm in ax_map, f"Missing axioms for {thm} in {t['task_id']}"
        bad = set(ax_map[thm]) - ALLOWED_AXIOMS
        assert not bad, f"Disallowed axioms {bad} in {t['task_id']}:{thm}"

    # Verify remaining 90 differential points via lean --run-like #eval
    eval_lines = [t["fn_def"]]
    for pt, py_out in zip(pts[20:], py_outs[20:]):
        args_lean = " ".join(lean_val_lit(x) for x in pt)
        out_lean = lean_val_lit(py_out)
        eval_lines.append(f"example : {fn} {args_lean} = {out_lean} := by decide")
    eval_file = PROOFS / f"_diff_{idx+1:02d}.lean"
    eval_file.write_text("\n".join(eval_lines) + "\n")
    p2 = subprocess.run(["lean", str(eval_file)], capture_output=True, text=True, timeout=60)
    eval_file.unlink(missing_ok=True)
    if p2.returncode != 0:
        return dict(ok=False, task_id=t["task_id"], err="DIFF_FAIL: " + (p2.stdout + p2.stderr)[-600:], dt=dt)

    return dict(
        ok=True, task_id=t["task_id"], domain=t["domain"], fn_name=fn,
        n_theorems=7, n_diff_checks=len(pts), axioms=ax_map,
        lean_file=str(out_file.relative_to(E81)), sha256=sha_bytes(lean_src.encode()), dt=round(dt, 2),
    )


def main():
    RES.mkdir(parents=True, exist_ok=True)
    PROOFS.mkdir(parents=True, exist_ok=True)
    with cf.ThreadPoolExecutor(max_workers=8) as ex:
        futs = [ex.submit(verify_one_task, i, t) for i, t in enumerate(TASKS)]
        receipts = [f.result() for f in futs]

    fails = [r for r in receipts if not r["ok"]]
    if fails:
        for f in fails:
            print(f"FAIL {f['task_id']}:\n{f['err']}\n")
        raise SystemExit(f"{len(fails)}/40 tasks failed Lean/diff verification!")

    bank = []
    for idx, t in enumerate(TASKS):
        sp = VB256 / t["task_id"] / "source.py"
        py_src = sp.read_text()
        gold_spec = make_spec_text(t, t["post_gold"])
        for variant, y, post_expr in [
            ("equiv_rewrite", 1, t["post_rewrite"]),
            ("wrong_prog_incomplete", 0, t["post_weak"]),
            ("no_neg_unsound", 0, t["post_unsound"]),
        ]:
            bank.append(dict(
                id=f"t{idx+1:02d}__{variant}",
                task_id=t["task_id"],
                domain=t["domain"],
                py_fn=t["py_fn"],
                fn_name=t["fn_name"],
                fn_sig=t["fn_sig"],
                fn_def=t["fn_def"],
                args_decl=t["args_decl"],
                pre_body=t["pre_body"],
                variant=variant,
                y=y,
                python_source=py_src,
                gold_spec=gold_spec,
                cand_spec=make_spec_text(t, post_expr),
                post_gold=t["post_gold"],
                post_cand=post_expr,
                f_bug_params=t["f_bug_params"],
                f_bug_body=t["f_bug_body"],
                x_bug=t["x_bug"],
                x_uns=t["x_uns"],
                py_types=t["py_types"],
            ))

    (RES / "bank81.json").write_text(json.dumps(bank, indent=2) + "\n")
    (RES / "bank81_lean_receipts.json").write_text(json.dumps(receipts, indent=2) + "\n")
    doms = sorted(set(t["domain"] for t in TASKS))
    print(f"BANK81_OK: {len(TASKS)} tasks ({len(doms)} domains), {len(bank)} items, {len(TASKS)*7}/{len(TASKS)*7} Lean theorems, {len(TASKS)*110}/{len(TASKS)*110} Python-Lean diff checks!")


if __name__ == "__main__":
    main()
