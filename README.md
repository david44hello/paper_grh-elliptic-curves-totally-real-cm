# Grand Riemann Hypothesis Proven for Elliptic Curves over Totally Real and CM Fields

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (v6, 19 pages):** [grh_elliptic_curves_totally_real_cm_v6.pdf](paper/grh_elliptic_curves_totally_real_cm_v6.pdf) · [grh_elliptic_curves_totally_real_cm_v6.tex](paper/grh_elliptic_curves_totally_real_cm_v6.tex)
**Zenodo DOI (latest):** https://doi.org/10.5281/zenodo.25453394 (v6: https://doi.org/10.5281/zenodo.25486802 ; v5: https://doi.org/10.5281/zenodo.25469082 ; v4: https://doi.org/10.5281/zenodo.25467251 ; v3: https://doi.org/10.5281/zenodo.25455602 ; v1: https://doi.org/10.5281/zenodo.25453395 )
**Hexagon preprint:** https://hexagonmath.org/2612.05101
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps)

## Abstract

Over number fields other than $\mathbb{Q}$, Hasse–Weil holomorphy and the Grand Riemann Hypothesis for elliptic curves and their symmetric powers have remained open. We prove both conjectures for every elliptic curve, symmetric power, and admissible multi-curve tensor product over a totally real or complex-multiplication (CM) field, and over cyclic-tower and mixed-signature fields (with non-CM curves base-changed from a totally real or CM subfield) with finite Artin twists. We also cover all CM curves, arbitrary CM products over any number field, and isogenous or mixed pairs, where we fix exact endpoint pole orders from Galois invariants. Over every imaginary quadratic field, we realize all unitary Hecke characters through CM elliptic lines and prove holomorphy away from shifted poles, vertical-strip bounds, and the Grand Riemann Hypothesis for all unitary Hecke twists of Artin representations and elliptic symmetric powers. From the $`\mathrm{GL}_2`$ and $`\mathrm{GL}_3`$ converse theorems, we prove the strong Artin conjecture in dimensions two and three over every imaginary quadratic field.

## Lean 4 Verification & Palomar Registration

Lean 4 source: https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v5/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-20-000161` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-20-000161&version=1 registers 2 selected statements, Theorem 2.5(a)–(b), on tag https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/v3.01/lean ). 5 of 14 checked statements are proved unconditionally (Lemma 2.6, Section 3.2 local factor unit checks, Section 3.3 CM multiplicity and isogenous Clebsch–Gordan classifications, and Section 4.3 irreducible Artin invariant vanishing), and 9 (Lemma 2.3, Proposition 2.4, Theorem 2.5(a)–(b), Theorem 3.1, Lemma 3.2, Lemma 4.1, Theorem 4.2, and Theorem 4.3) are proved from explicit cited results (Chen 2026, OpenAI-ERH, Liu 2026, Goel 2026, Tate 1979, Serre–Tate 1968, Milne CM, Scholze 2013, Cogdell–Piatetski-Shapiro 1994, and Jacquet–Piatetski-Shapiro–Shalika 1979) and arithmetic-geometry interfaces passed as theorem inputs (not formalized in Lean, and not custom Lean axioms).

## Rights

- **Manuscript (`grh_elliptic_curves_totally_real_cm_v6.pdf` and LaTeX source):** All rights reserved.
- **Lean 4 formalization (`lean/`):** See repository license.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v1/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 13:50:53 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980937** (`2026-12-20 14:06:13 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v2/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 14:23:35 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980939** (`2026-12-20 14:43:05 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v3/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 16:07:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980952** (`2026-12-20 16:21:22 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v4/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 01:06:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981000** (`2026-12-21 01:20:49 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v5/SHA256SUMS.txt) (31 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-21 02:38:30 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981009** (`2026-12-21 03:06:20 UTC`)
- **`v6`** — [`timestamps/v6/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v6/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v6/SHA256SUMS.txt`](https://github.com/david44hello/paper_grh-elliptic-curves-totally-real-cm/tree/main/timestamps/v6/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-21 12:44:29 UTC` (verified) | Bitcoin (OpenTimestamps): Pending confirmation (submitted to 4 calendars)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
