# What to Read: Lean 4 Formalization of Hasse–Weil Holomorphy, GRH for Elliptic Curves, and Strong Artin Reciprocity on GL₂ and GL₃

This guide explains what is proved in this Lean 4 library, what cited analytic and arithmetic inputs are stated as explicit hypotheses, where a Lean proof takes a different route from the paper's exposition, and how the library is verified.

## 1. Layout of the library

- `HasseWeilHolomorphy/Defs/AbelLaplace.lean` — prime-power von Mangoldt weights, weighted prime-power sums `A(x)`, partial exponential sums `S_α(X)`, Fejér sums `P_α(X)`, and `ChenAnalyticInput` (Chen 2026, Theorem 12.1 and eqs. (12.1), (12.3), (12.6)).
- `HasseWeilHolomorphy/Defs/PoleExclusion.lean` — archimedean Gamma factors `Γ_ℝ, Γ_ℂ`, finite tempered Weil–Deligne local Euler factors, omitted-place unitary quotients `Q_{S \ S₀}`, `DedekindZetaData`, `PoleExclusionData`, `FiniteOrderMeromorphic`, `FiniteOrderEntire`, `PreVerticalStripInput`, and `VerticalStripInput`.
- `HasseWeilHolomorphy/Defs/EllipticProducts.lean` — Goel's admissible 1- and 2-block partitions, `HeckeThetaIntegralData`, `ArtinHeckeData`, `characterEigenspace`, `cmSingleMultiplicity`, `EllipticBranch` (all five branches with per-index contribution sums for single-CM and isogenous pairs), and `EllipticTheoremData`.
- `HasseWeilHolomorphy/Defs/ImaginaryQuadraticArtin.lean` — `AngularHeckeData`, `AngularRealization`, `TwistObjectKind`, `UnitaryTwistData` (taking pre-holomorphy `PreVerticalStripInput`), `IrreducibleArtinRep`, and `StrongArtinData` (separating the preselected local-Langlands packet, all-place matching, and converse prerequisites).
- `HasseWeilHolomorphy/Paper/Statements.lean` — all 14 theorem statements matching `CLAIM_MAP.tsv` and `Challenge.lean` signature-for-signature.
- `HasseWeilHolomorphy/Proofs/` — four self-contained proof modules:
  - `AbelLaplace.lean` (`Lemma 2.3`, `Proposition 2.4`),
  - `PoleExclusion.lean` (`Section 3.2`, `Theorem 2.5(a)`, `Theorem 2.5(b)`),
  - `VerticalStrip.lean` (`Lemma 2.6`, `Lemma 3.2`),
  - `EllipticAndArtin.lean` (`Section 3.3` CM & isogenous, `Theorem 3.1`, `Lemma 4.1`, `Theorem 4.2`, `Section 4.3`, `Theorem 4.3`).
- `Supporting.lean` — abstract type-level consistency models (`all_structures_nonvacuous`, 21 public declarations) for all 12 input structures and all five elliptic branches, using `PUnit`, constant twisted functions, `Λ_D(u) = (u(1 - u))⁻¹`, and genuine irreducible `GL₂(ℂ)` and `GL₃(ℂ)` actions. These establish interface consistency and are not arithmetic realizations of elliptic curves, Hecke characters, Artin representations, or automorphic forms.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `formalization.yaml` — standalone Mathlib-only two-target Palomar comparison for Theorem 2.5(a) and (b) (`RegistryChallenge.lean` holds two intentional `sorry` placeholders; `RegistrySolution.lean` privately imports `HasseWeilHolomorphy` with zero `sorry`).
- `Challenge.lean`, `Solution.lean`, `comparator_full.json` — full 14-target library statement-comparison inputs for `lake comparator --config=comparator_full.json` (checked by `./scripts/check.sh`).
- `PrintAxioms.lean`, `Audit.lean`, `AUDIT.md`, `AUDIT_NOTES.md`, `CLAIM_MAP.tsv` — axiom-purity probes and claim mapping.

## 2. What is proved and what enters as explicit hypotheses

All 14 comparison targets and all 21 public declarations in `Supporting.lean` are verified with no custom `axiom` declarations — using only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — and explicit typed hypotheses.

**Results proved directly from their mathematical premises (zero cited inputs):**
- **Lemma 2.6** (`lemma_2_6_bv_strips`): finite-order entire quotients and Phragmén–Lindelöf vertical-strip boundedness (both entire `e = 0` and off-poles `e > 0`), proved from Mathlib's Nevanlinna characteristic function, Blaschke–Poisson–Jensen maximum-modulus inequality, and `PhragmenLindelof.vertical_strip`.
- **Section 3.2** (`section_3_2_local_factors_unit`): holomorphy and nonvanishing on `Re u > 0` for finite lists of unit eigenvalues in normalized blocks and archimedean `Γ_ℝ(u + ε + it)` (`ε ≥ 0`) and `Γ_ℂ(u + |b|/2 + it)` factors.
- **Section 3.3 CM multiplicity** (`section_3_3_cm_multiplicity`): determinant-1 antidiagonal exchange `a^h (-a⁻¹)^h = (-1)^h`, odd-degree vanishing `e(M) = 0`, untwisted split CM (`2 ∣ m`), and untwisted nonsplit CM (`4 ∣ m`).
- **Section 3.3 isogenous Clebsch–Gordan** (`section_3_3_isogenous_clebsch_gordan`): exact dimension identity `∑_{j=0}^{min(m,n)} (m + n - 2j + 1) = (m + 1)(n + 1)` and degree-zero criterion `m = n`.
- **Section 4.3 irreducible Artin invariants** (`section_4_3_irreducible_artin_invariants_zero`): every irreducible complex representation of dimension `n > 1` has zero eigenspace for every 1-dimensional character `ψ`.

**Main theorems and supporting deductions proved from explicit outside cited and arithmetic-interface inputs:**
- **Lemma 2.3 & Proposition 2.4** (`lemma_2_3_fejer_extension`, `proposition_2_4_abel_laplace`): extension of the one-sided Fejér bound to `X ≥ 0` and full three-step Abel–Laplace deduction of the uniform critical-line logarithmic derivative bound, given Chen (2026) Theorem 12.1 and eqs. (12.1), (12.3), (12.6).
- **Theorem 2.5(a) & Theorem 2.5(b)** (`theorem_2_5a_quotient_entire_grh`, `theorem_2_5b_completed_poles_grh`): critical-line pole exclusion, entire normal-form extension of `H(u) = Λ(u) / Λ_D(u + it₀)^e`, exact pole orders `e` at `-it₀` and `1 - it₀`, and GRH, given Chen (2026), OpenAI-ERH Theorem 1.1 / Liu (2026) Proposition 3.1 & eq. (4.1) for `Λ_D`, and meromorphic `(H1)–(H2)`.
- **Lemma 3.2 & Theorem 3.1** (`lemma_3_2_artin_hecke`, `theorem_3_1_elliptic`): order-1 growth bound from the split theta-integral estimate, signed-product finite meromorphic order, and all five elliptic/symmetric-power branches (independent non-CM blocks and mixed pairs deducing `e = 0` from exterior holomorphy, single CM curves and isogenous pairs summing per-index contributions via the unique central index, and arbitrary nonempty CM products deducing order `≤ 1` and exact endpoint orders in terms of the supplied invariant dimension without enumerating CM orbits), given Goel (2026) Theorems A, C, G, Chen (2026), OpenAI-ERH / Liu (2026), Serre–Tate (1968), Tate (1979) Theorem 3.5.3, the split theta estimate, and branch/per-index decomposition data.
- **Lemma 4.1, Theorem 4.2, & Theorem 4.3** (`lemma_4_1_angular_cm_realization`, `theorem_4_2_unitary_twists`, `theorem_4_3_strong_artin`): finite-idèle construction of `W`, `K^×`-triviality, uniformizer formula, and finite-index `d`-th power CM-line identity (with continuity, global reciprocity, and `H¹_ét` cohomology-summand comparison supplied); full deduction of shifted poles, entireness of the pole-cleared function `Q` from Theorem 2.5(b), GRH, and vertical-strip boundedness across Artin and positive elliptic symmetric-power kinds without assuming critical-strip holomorphy; and strong Artin reciprocity in dimensions two and three over every imaginary quadratic field, given Milne CM, Serre–Tate (1968) Theorems 10–11, ray-class finiteness, post-realization Euler and outer-line interfaces, the preselected local-Langlands packet and all-place matching (Scholze 2013, Theorems 1.2 & 14.1), local/global converse prerequisites, zero-or-character-multiplicity twist alternatives, Cogdell–Piatetski-Shapiro (1994) Theorem 1, and Jacquet–Piatetski-Shapiro–Shalika (1979) Theorem 13.6.

Arithmetic-geometry objects absent from pinned Mathlib `v4.35.0` (Frobenius-compatible `H¹_ét` realizations, completed twisted automorphic `L`-function constructions, split theta lattice bounds, global reciprocity with CM comparison, and local Langlands / converse theorems) enter exclusively through these explicit typed hypotheses.

## 3. Alternate proof routes

- **Proposition 2.4 (`Proofs/AbelLaplace.lean`):** Step 1 establishes polynomial growth of `S_α(X)` via exact finite summation by parts on `Finset.Icc 2 ⌊e^X⌋` and the mean-value theorem on `[n, n + 1]` rather than Riemann–Stieltjes integration by parts, then integrates `P_α(X) = ∫_0^X S_α(y) dy`.
- **Theorem 2.5 (`Proofs/PoleExclusion.lean`):** Constructs the entire quotient `H = toMeromorphicNFOn H_raw Set.univ` via Mathlib's meromorphic normal form and a clopen connectedness proof of the meromorphic identity theorem.
- **Lemma 2.6 (`Proofs/VerticalStrip.lean`):** Combines Mathlib's Nevanlinna `ValueDistribution.characteristic`, a Blaschke–Poisson–Jensen inequality via `Complex.Poisson`, and `PhragmenLindelof.vertical_strip`.

## 4. Verification

Checked on Lean `v4.35.0` (Mathlib `v4.35.0`) by distinct, separately recorded checks:
1. **Clean build and axiom audit:** `./scripts/check.sh` from an empty build directory passed, verifying frozen statement digests, scanning for disallowed constructs, typechecking `Supporting.lean`, and confirming that all 14 comparison targets depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), matching `AUDIT.md` row by row. A separate axiom probe independently confirmed that all 21 public declarations in `Supporting.lean` depend only on those same three standard axioms.
2. **Separate native compiled-module replay:** Both native executables (`leanchecker` and `leanchecker-paranoid`) independently replayed all 10 compiled library modules.
3. **Whole-library declaration export:** The all-module export contains 55,386 declaration records (all 797 distinct safe library declarations present). All seven whole-library export checker runs (`leanchecker-paranoid --from-export`, `lean4lean`, bundled `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker --from-export`, and standalone `nanoda 0.4.32`) accepted the export; standalone `nanoda 0.4.32` checked 57,491 expanded entries with zero type errors (one display-only `Unable to print axioms` diagnostic).
4. **Exported target comparisons (`lake comparator`):**
   - **Standalone two-target registry comparison (`comparator.json`, Theorem 2.5(a) and (b)):** compares Mathlib-only `RegistryChallenge` against `RegistrySolution` via `lake comparator --config=comparator.json` (`enable_nanoda: true`).
   - **Full 14-target library comparison (`comparator_full.json`, Sections 2–4):** Standard mode, `--paranoid` mode, and a separate target comparison configured with standalone `nanoda 0.4.32` (`external_kernels.nanoda`, distinct from the bundled NanoDa run inside `--paranoid`), plus a negative-control mutation check.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
