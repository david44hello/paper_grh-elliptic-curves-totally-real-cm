# Lean 4 formalization: Hasse–Weil holomorphy, GRH for elliptic curves, and strong Artin reciprocity on GL₂ and GL₃

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm).

This folder contains a Lean 4 formalization of the analytic, complex-analytic, representation-theoretic, and finite-idèle deductions behind the paper's main theorems: the Abel–Laplace critical-line pole-exclusion engine and GRH, Nevanlinna and Phragmén–Lindelöf vertical-strip boundedness, local tempered Euler and archimedean Gamma unit checks, order-one bounds from split theta-integral estimates, elliptic symmetric-power multiplicity classifications (independent non-CM blocks, single CM and arbitrary CM products in terms of the supplied invariant dimension, geometrically isogenous pairs, and mixed pairs), the finite-idèle angular character realization and finite-index CM-line identity over imaginary quadratic fields, all unitary Hecke twists, and the GL₂ and GL₃ strong Artin converse deductions. Every theorem is checked with no custom `axiom` declarations (using only Lean's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`) and explicit typed hypotheses for cited external results and arithmetic-geometry interfaces outside Mathlib (Chen, OpenAI-ERH, Liu, Goel, Tate, Serre–Tate, Milne, Scholze, Cogdell–Piatetski-Shapiro, and Jacquet–Piatetski-Shapiro–Shalika, together with per-summand decomposition data, split theta estimates, post-realization Euler and outer-line interfaces, and the preselected all-place local-Langlands packet), with abstract type-level consistency models (not arithmetic realizations) checked in `Supporting.lean`.

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for a guided map of the statements, explicit hypotheses, proof routes, and independent checks.

## How to verify

Install [elan](https://github.com/leanprover/elan) and run from this `lean/` directory. This folder provides two distinct Comparator targets:

1. **Standalone two-target registry comparison (Theorem 2.5(a) and (b), Mathlib-only Challenge, default `comparator.json`):**

   ```bash
   lake build RegistryChallenge RegistrySolution
   lake comparator --config=comparator.json
   ```

   `RegistryChallenge.lean` imports Mathlib only and contains two intentional `sorry` placeholders checked by Comparator against `RegistrySolution.lean` (which privately imports `HasseWeilHolomorphy` and has zero `sorry`). Metadata for this two-target comparison lives in `formalization.yaml`.

2. **Full 14-target library check and comparison (Sections 2–4, `comparator_full.json`):**

   ```bash
   ./scripts/check.sh
   lake comparator --config=comparator_full.json
   ```

   `./scripts/check.sh` verifies frozen statement checksums, scans for disallowed constructs, builds the full library together with `Challenge` and `Solution`, typechecks the abstract consistency models in `Supporting.lean`, and checks all 14 theorem axiom reports against `comparator_full.json`, ending with:

   ```text
   Checked 14 comparison targets against the three permitted axioms.
   ```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0. See LICENSE.
