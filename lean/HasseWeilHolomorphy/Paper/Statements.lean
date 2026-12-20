-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.AbelLaplace
public import HasseWeilHolomorphy.Defs.PoleExclusion
public import HasseWeilHolomorphy.Defs.EllipticProducts
public import HasseWeilHolomorphy.Defs.ImaginaryQuadraticArtin
import HasseWeilHolomorphy.Proofs.AbelLaplace
import HasseWeilHolomorphy.Proofs.PoleExclusion
import HasseWeilHolomorphy.Proofs.VerticalStrip
import HasseWeilHolomorphy.Proofs.EllipticAndArtin

@[expose] public section

namespace HasseWeilHolomorphy

/-- Lemma 2.3: Extending Chen's one-sided Fejér prime-sum inequality from `X ≥ 1`
to all `X ≥ 0` and all `α ∈ ℝ` with constant `C_M = C_{U'} + ‖c_2‖ / log 2`. -/
theorem lemma_2_3_fejer_extension (d : ChenAnalyticInput) :
    0 < d.extendedConst ∧
    ∀ (X : ℝ), 0 ≤ X → ∀ (α : ℝ),
      (fejerSum d.P d.b α X).re ≤ d.extendedConst * X * Real.log (2 + |α|) :=
  lemma_2_3_fejer_extension_proof d

/-- Proposition 2.4: Uniform critical-line upper bound via the Abel--Laplace transform:
for every `α ∈ ℝ` and every `ε > 0`,
`Re(-F'_{S_0}/F_{S_0}(M, 1/2 + ε + i α)) ≤ C_M log(2 + |α|)`. -/
theorem proposition_2_4_abel_laplace (d : ChenAnalyticInput) :
    ∀ (α : ℝ) (ε : ℝ), 0 < ε →
      (-deriv d.F ((1 : ℝ) / 2 + (ε : ℂ) + Complex.I * (α : ℂ)) /
        d.F ((1 : ℝ) / 2 + (ε : ℂ) + Complex.I * (α : ℂ))).re ≤
        d.extendedConst * Real.log (2 + |α|) :=
  proposition_2_4_abel_laplace_proof d

/-- Theorem 2.5(a) (General pole-exclusion and GRH theorem, quotient part):
the invariant-removed quotient `H(u) = Λ(u) / Λ_D(u + it_0)^e` extends to an entire
function on `ℂ` whose zeros all lie on the critical line `Re u = 1/2`. -/
theorem theorem_2_5a_quotient_entire_grh (d : PoleExclusionData) :
    ∃ H : ℂ → ℂ,
      Differentiable ℂ H ∧
      H =ᶠ[Filter.codiscrete ℂ]
        (fun u => d.Λ u / (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) ∧
      ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → H u ≠ 0 :=
  theorem_2_5a_quotient_entire_grh_proof d

/-- Theorem 2.5(b) (General pole-exclusion and GRH theorem, completed function part):
`Λ(u)` extends holomorphically to `ℂ \ {-it_0, 1 - it_0}`, has poles of exact order `e`
at `-it_0` and `1 - it_0` (is entire if `e = 0`), and all its zeros lie on `Re u = 1/2`. -/
theorem theorem_2_5b_completed_poles_grh (d : PoleExclusionData) :
    ∃ Λ_reg : ℂ → ℂ,
      Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ ∧
      (∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        AnalyticAt ℂ Λ_reg u) ∧
      meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      (d.e = 0 → Differentiable ℂ Λ_reg) ∧
      (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 →
        u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        Λ_reg u ≠ 0) :=
  theorem_2_5b_completed_poles_grh_proof d

/-- Lemma 2.6 (Finite-order entire quotients and Phragmén--Lindelöf):
the pole-cleared entire function `Q(u) = (u + it_0)^e (u - 1 + it_0)^e Λ(u)` has
finite order at most `ρ` and is uniformly bounded on every vertical strip `a ≤ Re u ≤ b`;
in particular, `Λ` is bounded on every vertical strip (for `e = 0`) or outside open disks
of any radius `r > 0` around `-it_0` and `1 - it_0` (for `e > 0`). -/
theorem lemma_2_6_bv_strips (d : VerticalStripInput) :
    FiniteOrderEntire d.Q d.ρ ∧
    (∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
    (d.e = 0 → d.Q =ᶠ[Filter.codiscrete ℂ] d.Λ ∧ ∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
    (∀ a b r : ℝ, 0 < r →
      BoundedInVerticalStripOffPoles
        (fun u => d.Q u /
          ((u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e))
        d.t₀ a b r) :=
  lemma_2_6_bv_strips_proof d

/-- Section 3.2: All finite tempered Weil--Deligne local Euler factors and archimedean
Gamma factors `Γ_ℝ(u + ε + it)` (`ε ≥ 0`) and `Γ_ℂ(u + |b|/2 + it)` are analytic and
nonvanishing on the open right half-plane `Re u > 0`. -/
theorem section_3_2_local_factors_unit :
    (∀ (q k : ℕ) (eigs : List ℂ), 2 ≤ q → (∀ lam ∈ eigs, ‖lam‖ = 1) →
      ∀ u : ℂ, 0 < u.re →
        AnalyticAt ℂ (localTemperedEulerFactor q k eigs) u ∧
        localTemperedEulerFactor q k eigs u ≠ 0) ∧
    (∀ (ε t : ℝ), 0 ≤ ε → ∀ u : ℂ, 0 < u.re →
      AnalyticAt ℂ (fun z => gammaR (z + (ε : ℂ) + Complex.I * (t : ℂ))) u ∧
      gammaR (u + (ε : ℂ) + Complex.I * (t : ℂ)) ≠ 0) ∧
    (∀ (b : ℤ) (t : ℝ), ∀ u : ℂ, 0 < u.re →
      AnalyticAt ℂ (fun z => gammaC (z + ((|b| : ℝ) / 2 : ℂ) + Complex.I * (t : ℂ))) u ∧
      gammaC (u + ((|b| : ℝ) / 2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0) :=
  section_3_2_local_factors_unit_proof

/-- Lemma 3.2 (Artin--Hecke continuation of finite order): a finite signed Brauer product
of completed Hecke L-functions with split theta-integral bounds has finite meromorphic
order at most `1` and satisfies the completed functional equation. -/
theorem lemma_3_2_artin_hecke (d : ArtinHeckeData) :
    FiniteOrderMeromorphic d.Λ 1 ∧
    (∀ u : ℂ, d.Λ u = d.ε_fn u * d.Λ_tilde (1 - u)) :=
  lemma_3_2_artin_hecke_proof d

/-- Section 3.3 (CM symmetric-power multiplicity classification):
antidiagonal determinant-1 exchange acts on the central monomial by `(-1)^h`;
odd symmetric powers have `e(M) = 0`; untwisted split CM has `e(M) = 1` iff `2 ∣ m`,
and untwisted nonsplit CM has `e(M) = 1` iff `4 ∣ m`. -/
theorem section_3_3_cm_multiplicity :
    (∀ (a : ℂ), a ≠ 0 → ∀ h : ℕ, a ^ h * (-a⁻¹) ^ h = (-1 : ℂ) ^ h) ∧
    (∀ (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V]
      (m : ℕ) (η : G →* ℂˣ) (ρ : Representation ℂ G V),
      Odd m → cmSingleMultiplicity m η ρ = 0) ∧
    (∀ (G : Type) [Group G] (m : ℕ),
      cmSingleMultiplicity m (1 : G →* ℂˣ) (Representation.trivial ℂ G ℂ) =
        if 2 ∣ m then 1 else 0) ∧
    (∀ (G : Type) [Group G] (m : ℕ) (η : G →* ℂˣ),
      (∀ g : G, η g ^ 2 = 1) → (∃ g : G, (η g : ℂ) = -1) →
      cmSingleMultiplicity m η (Representation.trivial ℂ G ℂ) =
        if 4 ∣ m then 1 else 0) :=
  section_3_3_cm_multiplicity_proof

/-- Section 3.3 (Geometrically isogenous non-CM pair Clebsch--Gordan classification):
the symmetric-power Clebsch--Gordan sum has exact dimension `(m + 1)(n + 1)` and
produces a degree-zero summand if and only if `m = n`. -/
theorem section_3_3_isogenous_clebsch_gordan (m n : ℕ) :
    (∑ j ∈ Finset.range (min m n + 1), (m + n - 2 * j + 1) = (m + 1) * (n + 1)) ∧
    ((∃ j : ℕ, j ≤ min m n ∧ m + n = 2 * j) ↔ m = n) :=
  section_3_3_isogenous_clebsch_gordan_proof m n

/-- Theorem 3.1 (Hasse--Weil holomorphy and GRH for elliptic curves, symmetric powers,
and multi-curve tensor products): covers independent non-CM admissible blocks,
single CM curves, arbitrary nonempty finite products of CM curves over any number field,
geometrically isogenous non-CM pairs, and mixed non-CM/CM pairs; gives the functional
equation, finite meromorphic order (order `≤ 1` via Lemma 3.2 in CM branches),
holomorphy outside `{0, 1}`, exact endpoint pole multiplicity `e(M)`, GRH, and
branch-specific exact multiplicity formulas. -/
theorem theorem_3_1_elliptic (d : EllipticTheoremData) :
    (∀ u : ℂ, d.pe.Λ u = d.pe.ε_fn u * d.pe.Λ_tilde (1 - u)) ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ FiniteOrderMeromorphic d.pe.Λ ρ) ∧
    (∃ Λ_reg : ℂ → ℂ,
      Λ_reg =ᶠ[Filter.codiscrete ℂ] d.pe.Λ ∧
      (∀ u : ℂ, u ≠ 0 → u ≠ 1 → AnalyticAt ℂ Λ_reg u) ∧
      meromorphicOrderAt d.pe.Λ 0 = -(d.pe.e : ℤ) ∧
      meromorphicOrderAt d.pe.Λ 1 = -(d.pe.e : ℤ) ∧
      (d.pe.e = 0 → Differentiable ℂ Λ_reg) ∧
      (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → u ≠ 0 → u ≠ 1 → Λ_reg u ≠ 0)) ∧
    d.branch.branchConclusion :=
  theorem_3_1_elliptic_of theorem_2_5b_completed_poles_grh lemma_3_2_artin_hecke d

/-- Lemma 4.1 (CM elliptic realization of an angular unitary Hecke character over an
imaginary quadratic field `K`): constructs a character `W : A_{K,f}^× → Qbar_ℓ^×`
trivial on `K^×`, matching `q_v^{d/2} χ_{0,v}(ϖ_v)` at unramified places `v ∤ ℓ`,
and equal on a finite-index subgroup of `A_{H,f}^×` containing `H^×` to the `d`-th
tensor power of the Serre--Tate `H^1` CM cohomology line. -/
theorem lemma_4_1_angular_cm_realization (d : AngularHeckeData) :
    ∃ W : d.A_K →* d.L_barˣ, AngularRealization d W :=
  lemma_4_1_angular_cm_realization_proof d

/-- Theorem 4.2 (All unitary Hecke twists of Artin representations and elliptic
symmetric powers over an imaginary quadratic field `K`): uses Lemma 4.1 to realize
the angular factor and deduces the functional equation, exact poles of order `e` at
`-it` and `1 - it`, GRH (all zeros on `Re u = 1/2`), and vertical-strip boundedness
outside neighborhoods of `-it` and `1 - it`. -/
theorem theorem_4_2_unitary_twists (d : UnitaryTwistData) :
    (∀ u : ℂ, d.Λ u = d.ε_fn u * d.Λ_tilde (1 - u)) ∧
    (∃ Λ_reg : ℂ → ℂ,
      Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ ∧
      (∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        AnalyticAt ℂ Λ_reg u) ∧
      meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      (d.e = 0 → Differentiable ℂ Λ_reg ∧ ∀ a b : ℝ, BoundedInVerticalStrip Λ_reg a b) ∧
      (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 →
        u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        Λ_reg u ≠ 0) ∧
      (∀ a b r : ℝ, 0 < r → BoundedInVerticalStripOffPoles Λ_reg d.t₀ a b r)) :=
  theorem_4_2_unitary_twists_of theorem_2_5b_completed_poles_grh lemma_2_6_bv_strips d

/-- Section 4.3 (Irreducible Artin invariant vanishing): an irreducible complex
representation of dimension `n > 1` has zero eigenspace for every 1-dimensional
character `ψ`, forcing `e(ρ ⊗ χ_0) = 0`. -/
theorem section_4_3_irreducible_artin_invariants_zero {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : IrreducibleArtinRep G V) (ψ : G →* ℂˣ) :
    Module.finrank ℂ (characterEigenspace r.ρ ψ) = 0 :=
  section_4_3_irreducible_artin_invariants_zero_proof r ψ

/-- Theorem 4.3 (Strong Artin conjecture in dimensions `n = 2` and `n = 3` over every
imaginary quadratic field `K`): every irreducible 2- or 3-dimensional complex Artin
representation over `K` corresponds to a cuspidal automorphic representation of
`GL_n(A_K)` matching its local Langlands parameter at every place of `K`. -/
theorem theorem_4_3_strong_artin {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (d : StrongArtinData G V) :
    ∃ π : d.GlobalRep,
      d.IsCuspidalAutomorphic π ∧ ∀ v : d.Place, d.MatchesLocalLanglandsAt π v :=
  theorem_4_3_strong_artin_of theorem_4_2_unitary_twists d

end HasseWeilHolomorphy
