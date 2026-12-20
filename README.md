# Grand Riemann Hypothesis Proven for Elliptic Curves over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 20, 2026 UTC; exact UTC chronology added, mathematics unchanged from `v1`)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25454102](https://doi.org/10.5281/zenodo.25454102) · [Zenodo (`v1`): 10.5281/zenodo.25453395](https://doi.org/10.5281/zenodo.25453395) · [Latest version (Zenodo): 10.5281/zenodo.25453394](https://doi.org/10.5281/zenodo.25453394)  
**GitHub release tag:** [`v2`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v2) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps)

[Read the v2 paper](paper/grh_elliptic_curves_totally_real_cm_v2.pdf) · [v2 LaTeX source](paper/grh_elliptic_curves_totally_real_cm_v2.tex)

## Overview

We prove the Hasse–Weil holomorphy conjecture and the Grand Riemann Hypothesis for every elliptic curve `E`, every symmetric power `Sym^m E` (`m ≥ 1`), and every admissible multi-curve tensor product of projectively independent non-CM elliptic curves over every totally real or CM number field `F`, as well as over Goel's cyclic-tower and mixed-signature base fields `Y` (with non-CM curves base-changed from `F`), together with finite Artin twists factoring through finite Galois extensions `P/Y` containing `YR` with `P/YR` abelian (for a finite Galois totally real or CM extension `R/F`). We also treat all complex multiplication (CM) elliptic curves (both split and nonsplit CM), pairs of geometrically isogenous non-CM curves, and mixed non-CM/CM pairs, determining the exact pole multiplicity `e(M)` at the critical endpoints.

Second, for every imaginary quadratic field `K`, we realize every unitary Hecke character after norm shift via CM elliptic lines inside Chen's arithmetic intersection framework, proving full holomorphy away from shifted invariant poles, vertical-strip boundedness, and the Grand Riemann Hypothesis for all unitary Hecke twists of arbitrary Artin representations and elliptic symmetric powers over `K`. Applying the Jacquet–Piatetski-Shapiro–Shalika and Cogdell–Piatetski-Shapiro `GL₂` and `GL₃` converse theorems yields the strong Artin conjecture (cuspidal automorphy on `GL₂(𝔸_K)` and `GL₃(𝔸_K)`) for every irreducible two- and three-dimensional Artin representation over every imaginary quadratic field `K`.

## Repository Contents

- `paper/grh_elliptic_curves_totally_real_cm_v2.pdf` — Preprint PDF (`v2`, 16 pages, US Letter; MD5 `820eb10b087bc3d0f204a73d6ac5afeb`)
- `paper/grh_elliptic_curves_totally_real_cm_v2.tex` — Complete standalone LaTeX source (`amsart`; MD5 `3ab5b36c36a087fc892447b8d23d67c9`)
- `timestamps/` — Cryptographic timestamp proof bundles (RFC 3161 + OpenTimestamps)
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v2` release files

## Rights

Copyright © Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:50:53 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-20 13:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:23:35 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-20 14:23 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
