> Priority note (30 December 2026). Prior work: the authors of the question had already observed, from numerical checks, that the known conditions are not sufficient (arXiv:1512.03232v3, Section 5, Open Question (i)). What is added here is the exact characterisation of the uniform-plus-atom family, exact certificates for three densities and Lean checks (the Wang-Wang theorem assumed).

# Complete Mixability of Bounded Unimodal Distributions (n = 3)

This standalone package contains a self-contained proof report, exact rational verification script, Lean 4 core formalization, and independent gate review for three partial and structural results at n = 3 addressing Section 5, Open Question (i) of:

Giovanni Puccetti and Ruodu Wang, "Extremal Dependence Concepts", Statistical Science 30(4), 2015, pp. 485-517 (`arXiv:1512.03232`, PDF p. 32).

The general open problem asking for full necessary and sufficient conditions for complete mixability of bounded unimodal distributions remains open. This package establishes:

1. Lemma 1 and Corollary 1: a three-parameter continuous piecewise-linear universal dual witness `Phi_{a,b,L} : R -> [-1, 2]` satisfying `Phi(v_1) + Phi(v_2) + Phi(v_3) >= 0` whenever `v_1 + v_2 + v_3 = 0`, yielding `E[Phi_{a,b,L}(X - mu)] >= 0` and `E[Phi_{a,b,L}(mu - X)] >= 0` for every 3-CM random variable `X` with finite mean `mu`.
2. Exact rational analytic certificates certifying non-3-CM for explicit bounded step unimodal densities (`F_1`, `F_2`) and a strictly positive continuous piecewise-linear unimodal density (`f_3`) on `[0, 1]` with interior mean `mu in (1/3, 2/3)` that satisfies Wang's (2015) shifted norm inequalities `N_3`.
3. Theorem 2 and Proposition 3: an exact necessary and sufficient 3-CM characterization of the mixed uniform-plus-atom unimodal family `F_{p,m} = (1 - p) U([0, 1]) + p delta_m` (`m = 1/2`, `p <= 1/3`, or `p = 1`), and a constructive logarithmic sufficient condition for the bounded-density family `(1 - p) U([0, 1]) + p U([s, t])`.

## Lean 4 with Mathlib

Lean 4 with Mathlib (v4.36.0; only propext, Classical.choice, Quot.sound) checks, for n = 3: the inequality for Phi_{a,b,L} and the resulting necessary condition for 3-complete mixability of laws with finite mean, which is strictly stronger than the mean condition; that the three bounded unimodal densities F_1, F_2, f_3 satisfy the mean condition and are not 3-completely mixable; that (1-p)U([0,1]) + p delta_m with p > 1/3, p < 1 and m != 1/2 is not 3-completely mixable; and, assuming the published Wang-Wang theorem on monotone densities (a hypothesis, not proved in Lean), the full 'if and only if' of Theorem 2 and the sufficient condition of Proposition 3. It does not solve the open problem of Puccetti and Wang.

Not formalised: the Wang-Wang theorem, the shifted norm inequalities for L-infinity and general law-determined norms, the weak-topology remark without compact support, the Section 5 table except one example, the unimodality of F_{p,m}, and novelty. See `lean/PuccettiWang.lean` and `lean/STATEMENT.md`.

## Files

- `PROOF.md`: complete mathematical statements, proofs, exact certificates, comparison table, and open directions.
- `GATE.md`: independent mathematical, literature, and reproducibility review (verdict: PASS).
- `verify_exact.py`: Python verification script using `fractions.Fraction` for `F_1`, `F_2`, and `E_{U([0,1])}[Phi]`, plus numerical cross-checks for the continuous triangle bump and `w -> 0^+` limit.
- `lean/PuccettiWang.lean`: Lean 4 with Mathlib (the Wang-Wang theorem assumed), described above.
- `lean/PuccettiWangCM.lean`: pure Lean 4 core formalization (zero Mathlib imports, zero `sorry`, zero `admit`, zero `native_decide`) of Lemma 1 over `Int` and `Rat`, and all exact rational counterexample evaluations.
- `lean/README.md`: contents, compilation instructions, and `#print axioms` audit for `lean/PuccettiWangCM.lean`.
- `CITATION.cff`: citation metadata.
- `.zenodo.json`: Zenodo metadata (`Apache-2.0`, `v1.0.0`, `upload_type: software`).
- `LICENSE`: Apache License 2.0.
- `SHA256SUMS.txt`: SHA-256 checksums for all tracked files except `SHA256SUMS.txt`.

## Verification

Run the Python script (requires Python 3 and NumPy):

```sh
python3 verify_exact.py
```

Compile the Lean 4 formalization (tested with `leanprover/lean4:v4.36.0`):

```sh
lean lean/PuccettiWangCM.lean
```

Verify file checksums:

```sh
shasum -a 256 -c SHA256SUMS.txt
```

## License

Licensed under the Apache License, Version 2.0. See `LICENSE`.
