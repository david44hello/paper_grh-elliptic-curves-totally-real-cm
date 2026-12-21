# Grand Riemann Hypothesis Proven for Elliptic Curves over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (December 21, 2026 UTC; adds explicit UTC version chronology in Footnote 1 and end-of-Introduction Remark 1.1; mathematics, Lean 4 formalization, and Palomar registration citation unchanged from `v4`)  
**Preprint:** [Zenodo (`v5`): 10.5281/zenodo.25469082](https://doi.org/10.5281/zenodo.25469082) · [Zenodo (`v4`): 10.5281/zenodo.25467251](https://doi.org/10.5281/zenodo.25467251) · [Zenodo (`v3`): 10.5281/zenodo.25455602](https://doi.org/10.5281/zenodo.25455602) · [Zenodo (`v2`): 10.5281/zenodo.25454102](https://doi.org/10.5281/zenodo.25454102) · [Zenodo (`v1`): 10.5281/zenodo.25453395](https://doi.org/10.5281/zenodo.25453395) · [Latest version (Zenodo): 10.5281/zenodo.25453394](https://doi.org/10.5281/zenodo.25453394)  
**Hexagon preprint:** https://hexagonmath.org/2612.05101  
**GitHub release tag:** [`v5`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v5) · **Lean 4 formalization:** [`lean/`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v5/lean) · **Cryptographic timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps)

[Read the v5 paper](paper/grh_elliptic_curves_totally_real_cm_v5.pdf) · [v5 LaTeX source](paper/grh_elliptic_curves_totally_real_cm_v5.tex)

## Overview

We prove the Hasse–Weil holomorphy conjecture and the Grand Riemann Hypothesis for every elliptic curve `E`, every symmetric power `Sym^m E` (`m ≥ 1`), and every admissible multi-curve tensor product of projectively independent non-CM elliptic curves over every totally real or CM number field `F`, as well as over Goel's cyclic-tower and mixed-signature base fields `Y` (with non-CM curves base-changed from `F`), together with finite Artin twists factoring through finite Galois extensions `P/Y` containing `YR` with `P/YR` abelian (for a finite Galois totally real or CM extension `R/F`). We also treat all complex multiplication (CM) elliptic curves (both split and nonsplit CM), pairs of geometrically isogenous non-CM curves, and mixed non-CM/CM pairs, determining the exact pole multiplicity `e(M)` at the critical endpoints.

Second, for every imaginary quadratic field `K`, we realize every unitary Hecke character after norm shift via CM elliptic lines inside Chen's arithmetic intersection framework, proving full holomorphy away from shifted invariant poles, vertical-strip boundedness, and the Grand Riemann Hypothesis for all unitary Hecke twists of arbitrary Artin representations and elliptic symmetric powers over `K`. Applying the Jacquet–Piatetski-Shapiro–Shalika and Cogdell–Piatetski-Shapiro `GL₂` and `GL₃` converse theorems yields the strong Artin conjecture (cuspidal automorphy on `GL₂(𝔸_K)` and `GL₃(𝔸_K)`) for every irreducible two- and three-dimensional Artin representation over every imaginary quadratic field `K`. These results are verified in Lean.

## Lean 4 Verification & Palomar Registration

- **Full Lean 4 formalization (`v5`, identical to `v3`/`v4`, 14 main targets):** [`lean/`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v5/lean) — verified in Lean 4 given the stated explicit typed hypotheses, checked with `lake comparator` using `nanoda` 0.4.32, zero custom axioms (strictly `[propext, Classical.choice, Quot.sound]`). The formalization covers all `14` checked statements (`5` proved unconditionally and `9` proved from explicitly stated external hypotheses in `lean/HasseWeilHolomorphy/Defs/*.lean`), plus `21` supporting consistency declarations. See [`lean/README.md`](lean/README.md) and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact scope and verification instructions.
- **Palomar registration (`v3.01`, two core conditional analytic statements):** [PALOMAR-2026-12-20-000161 v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000161&version=1) on [`v3.01/lean`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v3.01/lean) — covers **only Theorem 2.5(a)–(b) under its stated analytic hypotheses** (excluding arithmetic realizations, cited analytic inputs, and unconditional elliptic-curve and strong Artin applications).

## Repository Contents

- `paper/grh_elliptic_curves_totally_real_cm_v5.pdf` — Preprint PDF (`v5`, 17 pages, US Letter; MD5 `0b87274cd4733b76d72f5baf52fc084a`)
- `paper/grh_elliptic_curves_totally_real_cm_v5.tex` — Complete standalone LaTeX source (`amsart`; MD5 `05787cca03d90c096a145aa8c92c717a`)
- `lean/` — Verified Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization and `lake comparator` challenge (`nanoda 0.4.32`, byte-identical to `v3`/`v4`)
- `timestamps/` — Cryptographic timestamp proof bundles (RFC 3161 + OpenTimestamps)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v5` release files

## Rights & Licensing

- **Manuscript and LaTeX source (`paper/grh_elliptic_curves_totally_real_cm_v5.pdf` and `paper/grh_elliptic_curves_totally_real_cm_v5.tex`):** Copyright © Dave Goel 2026. All rights reserved.
- **Lean 4 formalization companion (`lean/`) and repository metadata/documentation:** Copyright © Dave Goel 2026. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:50:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980937** (`2026-12-20 14:06:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:23:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:07:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 01:06:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981000** (`2026-12-21 01:20:49 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](timestamps/v5/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 02:38:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
