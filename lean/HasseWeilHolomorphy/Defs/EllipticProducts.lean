-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.PoleExclusion
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace HasseWeilHolomorphy

/-- Admissible symmetric-power exponent blocks from Goel (2026), Theorem G:
singletons `(m)` with `m ≥ 1`, pairs `(1, 1)`, and pairs `(1, 2)` in either order. -/
inductive AdmissibleBlock : Type where
  | singleton (m : ℕ) (hm : 1 ≤ m) : AdmissibleBlock
  | pair11 : AdmissibleBlock
  | pair12 : AdmissibleBlock
  | pair21 : AdmissibleBlock

/-- Weight (sum of symmetric-power degrees) of an admissible block. -/
def AdmissibleBlock.weight : AdmissibleBlock → ℕ
  | .singleton m _ => m
  | .pair11 => 2
  | .pair12 => 3
  | .pair21 => 3

/-- Partition into one or two admissible blocks (Theorem 3.1(1)). -/
inductive AdmissiblePartition : Type where
  | one (b : AdmissibleBlock) : AdmissiblePartition
  | two (b₁ b₂ : AdmissibleBlock) : AdmissiblePartition

/-- Total weight `w = ∑ m_i` of an admissible block partition. -/
def AdmissiblePartition.weight : AdmissiblePartition → ℕ
  | .one b => b.weight
  | .two b₁ b₂ => b₁.weight + b₂.weight

/-- Split theta-integral representation of a completed Hecke L-function of degree `d ≥ 1`
(Lemma 3.2, following Tate 1979, pp. 15--16): after clearing at most two simple poles,
the entire function `Q` is bounded by the polar polynomial plus the `t ≥ 1` integral of
`(t^{Re u} + t^{1 - Re u}) C exp(-c t^{2/d}) dt/t`. -/
structure HeckeThetaIntegralData where
  Λ : ℂ → ℂ
  hΛ_mero : Meromorphic Λ
  d : ℕ
  hd : 1 ≤ d
  c : ℝ
  hc : 0 < c
  C_theta : ℝ
  hC_theta : 0 ≤ C_theta
  t₀ : ℝ
  e : ℕ
  he : e ≤ 1
  Q : ℂ → ℂ
  hQ_diff : Differentiable ℂ Q
  hQ_eq : Q =ᶠ[Filter.codiscrete ℂ]
    fun u => (u + Complex.I * (t₀ : ℂ)) ^ e * (u - 1 + Complex.I * (t₀ : ℂ)) ^ e * Λ u
  hQ_theta_bound : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ u : ℂ,
    ‖Q u‖ ≤ A * (1 + ‖u‖) ^ (2 * e) +
      B * (1 + ‖u‖) ^ (2 * e) *
        ∫ t in Set.Ioi (1 : ℝ),
          (t ^ u.re + t ^ (1 - u.re)) * (C_theta * Real.exp (-c * t ^ ((2 : ℝ) / (d : ℝ)))) * t⁻¹

/-- Data for Lemma 3.2 (Artin--Hecke meromorphic continuation of finite order):
Brauer induction expresses `Λ_D(u, ρ ⊗ ξ)` as a finite signed product of completed
Hecke L-functions (Tate 1979, Theorem 3.5.3 and §§2.3, 3.3), each with a split
theta-integral bound, satisfying the completed functional equation. -/
structure ArtinHeckeData where
  J : ℕ
  factors : Fin J → HeckeThetaIntegralData
  exps : Fin J → ℤ
  Λ : ℂ → ℂ
  Λ_tilde : ℂ → ℂ
  ε_fn : ℂ → ℂ
  hΛ_mero : Meromorphic Λ
  hΛ_tilde_mero : Meromorphic Λ_tilde
  hΛ_prod : Λ =ᶠ[Filter.codiscrete ℂ] fun u => ∏ j : Fin J, (factors j).Λ u ^ (exps j)
  hε_diff : Differentiable ℂ ε_fn
  hε_ne : ∀ u : ℂ, ε_fn u ≠ 0
  h_fe : ∀ u : ℂ, Λ u = ε_fn u * Λ_tilde (1 - u)

/-- Subspace of vectors in a complex `G`-representation `ρ` on which every `g ∈ G`
acts via the scalar character `χ(g)` (isomorphic to `Hom_G(χ, ρ)`). -/
def characterEigenspace {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (χ : G →* ℂˣ) : Submodule ℂ V where
  carrier := {v : V | ∀ g : G, ρ g v = (χ g : ℂ) • v}
  add_mem' {x y} hx hy g := by
    rw [map_add, hx g, hy g, smul_add]
  zero_mem' g := by
    rw [map_zero, smul_zero]
  smul_mem' c {x} hx g := by
    rw [map_smul, hx g, smul_comm]

/-- Invariant multiplicity `e(M)` for a single CM elliptic curve symmetric power
`Sym^m U_E ⊗ ρ` with quadratic CM-field character `η` (`η = 1` in the split case):
equals `0` for odd `m`, and `dim Hom_G(η^{m/2}, ρ)` for even `m`. -/
noncomputable def cmSingleMultiplicity {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (m : ℕ) (η : G →* ℂˣ)
    (ρ : Representation ℂ G V) : ℕ :=
  if Even m then Module.finrank ℂ (characterEigenspace ρ (η ^ (m / 2))) else 0

/-- Branch classification of the elliptic curve products in Theorem 3.1. -/
inductive EllipticBranch (pe : PoleExclusionData) : Type 1 where
  /-- Case (1): pairwise geometrically nonisogenous non-CM curves with an admissible
  1- or 2-block partition; Goel (2026) Theorem G gives finite meromorphic order and
  holomorphy on `Re u ≥ 1`. -/
  | independentNonCM
      (part : AdmissiblePartition)
      (ρ_order : ℝ) (hρ : 0 ≤ ρ_order)
      (h_order : FiniteOrderMeromorphic pe.Λ ρ_order)
      (h_holo_ge_one : ∀ u : ℂ, 1 ≤ u.re → AnalyticAt ℂ pe.Λ u)
      : EllipticBranch pe
  /-- Case (2a, single CM curve): `Sym^m U_E ⊗ ρ` over any number field `D`, with
  quadratic CM character `η` (`η = 1` when split), Serre--Tate (1968) and Lemma 3.2
  giving finite order `≤ 1`, and monomial-weight decomposition contributions `contrib j`
  (`0 ≤ j ≤ m`) whose noncentral terms (`2j ≠ m`) vanish by nontrivial infinity type and
  whose central term (`2j = m`) equals `dim Hom_G(η^{m/2}, ρ)`. -/
  | singleCM
      (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V]
      (m : ℕ) (hm : 1 ≤ m) (η : G →* ℂˣ) (ρ : Representation ℂ G V)
      (ah : ArtinHeckeData) (hΛ_eq : ah.Λ = pe.Λ)
      (contrib : Fin (m + 1) → ℕ)
      (h_e_sum : pe.e = ∑ j : Fin (m + 1), contrib j)
      (h_noncentral : ∀ j : Fin (m + 1), 2 * (j : ℕ) ≠ m → contrib j = 0)
      (h_central : ∀ j : Fin (m + 1), 2 * (j : ℕ) = m →
        contrib j = Module.finrank ℂ (characterEigenspace ρ (η ^ (m / 2))))
      : EllipticBranch pe
  /-- Case (2a, arbitrary nonempty finite product of CM curves over any number field `D`):
  with arbitrary finite-image twist and `k ≥ 1` factors; Lemma 3.2 supplies finite order `≤ 1`
  and the exact endpoint pole multiplicity `e(M)` accounts for infinity-type cancellations. -/
  | allCMProduct
      (k : ℕ) (hk : 1 ≤ k)
      (ah : ArtinHeckeData) (hΛ_eq : ah.Λ = pe.Λ)
      : EllipticBranch pe
  /-- Case (2b): pair of geometrically isogenous non-CM curves with degrees `m, n ≥ 1`
  and quadratic sign character `δ` (`δ^2 = 1`), decomposed via Clebsch--Gordan into
  summands `Sym^{m+n-2j} U_{E_1} ⊗ ρ ⊗ δ^n` (`0 ≤ j ≤ min m n`) whose positive-degree
  terms (`2j ≠ m + n`) contribute `0` by Goel (2026) Theorem G and whose degree-zero
  term (`2j = m + n`) contributes `dim Hom_G(δ^n, ρ)`. -/
  | isogenousNonCMPair
      (G : Type) [Group G] (V : Type) [AddCommGroup V] [Module ℂ V]
      (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
      (δ : G →* ℂˣ) (hδ_quad : ∀ g : G, δ g ^ 2 = 1) (ρ : Representation ℂ G V)
      (ρ_order : ℝ) (hρ : 0 ≤ ρ_order)
      (h_order : FiniteOrderMeromorphic pe.Λ ρ_order)
      (cgContrib : Fin (min m n + 1) → ℕ)
      (h_e_sum : pe.e = ∑ j : Fin (min m n + 1), cgContrib j)
      (h_pos_zero : ∀ j : Fin (min m n + 1), 2 * (j : ℕ) ≠ m + n → cgContrib j = 0)
      (h_deg_zero : ∀ j : Fin (min m n + 1), 2 * (j : ℕ) = m + n →
        cgContrib j = Module.finrank ℂ (characterEigenspace ρ (δ ^ n)))
      : EllipticBranch pe
  /-- Case (2c): mixed non-CM and CM pair; projection formula plus Goel (2026) Theorem G
  over `L` and `Y` gives finite order and holomorphy on `Re u ≥ 1`. -/
  | mixedNonCMCM
      (ρ_order : ℝ) (hρ : 0 ≤ ρ_order)
      (h_order : FiniteOrderMeromorphic pe.Λ ρ_order)
      (h_holo_ge_one : ∀ u : ℂ, 1 ≤ u.re → AnalyticAt ℂ pe.Λ u)
      : EllipticBranch pe

/-- Complete data for Theorem 3.1 (Hasse--Weil holomorphy and GRH for elliptic curves,
symmetric powers, and multi-curve tensor products). -/
structure EllipticTheoremData where
  pe : PoleExclusionData
  ht₀ : pe.t₀ = 0
  branch : EllipticBranch pe

/-- Branch-specific multiplicity and order conclusion for Theorem 3.1. -/
def EllipticBranch.branchConclusion {pe : PoleExclusionData} : EllipticBranch pe → Prop
  | .independentNonCM _ _ _ _ _ => pe.e = 0
  | @EllipticBranch.singleCM _ _ _ _ _ _ m _ η ρ _ _ _ _ _ _ =>
      pe.e = cmSingleMultiplicity m η ρ ∧ (Odd m → pe.e = 0) ∧
        FiniteOrderMeromorphic pe.Λ 1
  | .allCMProduct _ _ _ _ => FiniteOrderMeromorphic pe.Λ 1
  | @EllipticBranch.isogenousNonCMPair _ _ _ _ _ _ m n _ _ δ _ ρ _ _ _ _ _ _ _ =>
      (m ≠ n → pe.e = 0) ∧
      (m = n → pe.e = Module.finrank ℂ (characterEigenspace ρ (δ ^ n)))
  | .mixedNonCMCM _ _ _ _ => pe.e = 0

end HasseWeilHolomorphy
