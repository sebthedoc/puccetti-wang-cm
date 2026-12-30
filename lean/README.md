# Lean 4 Formalization: Puccetti-Wang Complete Mixability (n = 3)

Pure Lean 4 core formalization (zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`) of Lemma 1 and the exact rational counterexample evaluations from `PROOF.md` and `verify_exact.py` (Puccetti and Wang 2015, Statistical Science 30(4), pp. 485-517, `arXiv:1512.03232`, Section 5, Open Question (i)).

The larger file, `PuccettiWang.lean` (Lean 4 with Mathlib), is described in `STATEMENT.md`. The rest of this page concerns the core-only file.

File: `PuccettiWangCM.lean`

## Contents

1. Section 1 (`phiScaled` over `Int`): scaled dual witness `(a * L) * Phi_{a,b,L}(v)` with bounds `phiScaled_lower`, `phiScaled_upper`, ordered case `phiScaled_sum_nonneg_ordered`, and full Lemma 1 `phiScaled_sum_nonneg` for all `0 < a <= b`, `0 < L`, `v1 + v2 + v3 = 0`.
2. Section 2 (`phi` over `Rat`): scaling identity `phi_div_eq_phiScaled` and full Lemma 1 `phi_sum_nonneg` for all `a, b, L, v1, v2, v3 : Rat` with `0 < a <= b`, `0 < L`, `v1 + v2 + v3 = 0`, proved by clearing denominators to Section 1.
3. Section 3 (exact rational evaluations via kernel-checked `Q` arithmetic bridged to `Rat` by `Q_eq_toRat` and `Q_lt_zero_toRat`):
   - `F_1 = (1/2) U([0, 1]) + (1/2) U([13/20, 3/4])`, `mu = 3/5`:
     `E[Phi_{7/100, 13/100, 3/10}(X - 3/5)] = -6467/28000 < 0` and
     `E[Phi_{1/20, 3/20, 3/10}(X - 3/5)] = -33/160 < 0`.
   - `F_2 = (3/5) U([0, 1]) + (2/5) U([13/20, 3/4])`, `mu = 29/50`:
     `E[Phi_{9/100, 3/25, 3/10}(X - 29/50)] = -451/9000 < 0`.
   - `f_3(x) = 1/2 + (1/2) tri(x; m = 7/10, h = 1/10)`, `mu = 3/5`, with `Phi_{1/10, 1/10, 3/10}`:
     `E_unif = 7/20`, `E_tri_left = -1/3`, `E_tri_right = -1/3`, `E_tri = -2/3`,
     total `E[Phi(X - 3/5)] = -19/120 < 0`, plus `f3_phi_left_eq` verifying `Phi(v) = -10v` on `[0, 1/10)`.
4. Section 4: additional `verify_exact.py` checks (`p = 3/8` gives `1/128`, narrow `p = 2/5` gives `-149/1500 < 0`) and elementary step-witness checks `F1_step_check` (`9/20 > 1/3`) and `F2_step_check` (`17/50 > 1/3`).

## Compile Command and Exit Code

Tested with Lean 4 (`leanprover/lean4:v4.36.0`):

```sh
lean PuccettiWangCM.lean
```

Exit code: `0` (zero errors, zero warnings).

## Axiom Audit (`#print axioms`)

Every theorem depends only on standard Lean 4 core axioms (a subset of `[propext, Classical.choice, Quot.sound]`):

```
'PuccettiWangCM.phiScaled_lower' depends on axioms: [propext, Quot.sound]
'PuccettiWangCM.phiScaled_upper' depends on axioms: [propext, Quot.sound]
'PuccettiWangCM.phiScaled_sum_nonneg_ordered' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.phiScaled_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.phi_div_eq_phiScaled' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.phi_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_mean_in_range' does not depend on any axioms
'PuccettiWangCM.F1_E_phi_7_13_30_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_E_phi_7_13_30_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_E_phi_5_15_30_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_E_phi_5_15_30_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F2_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F2_E_phi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F2_E_phi_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_mean' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_phi_left_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_unif_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_tri_left_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_tri_right_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_tri_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_phi_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.f3_E_phi_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.extra_p3_8_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.extra_p2_5_narrow_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.extra_p2_5_narrow_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'PuccettiWangCM.F1_step_check' depends on axioms: [propext]
'PuccettiWangCM.F2_step_check' depends on axioms: [propext]
```
