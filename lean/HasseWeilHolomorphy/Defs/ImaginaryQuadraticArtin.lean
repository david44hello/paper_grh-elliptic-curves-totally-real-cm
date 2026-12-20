-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.EllipticProducts
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace HasseWeilHolomorphy

/-- Algebraic and reciprocity data for Lemma 4.1 (CM elliptic realization of an
angular unitary Hecke character `χ_0` of degree `d ≥ 0` over an imaginary quadratic
field `K`, using Milne CM Cor. 7.10 / Prop. 7.11 / Thm. 9.10 and Serre--Tate 1968
Theorems 10--11 over the Hilbert class field `H` of `K`). -/
structure AngularHeckeData where
  K_mul : Type
  H_mul : Type
  A_K : Type
  A_H : Type
  L_bar : Type
  [instK : CommGroup K_mul]
  [instH : CommGroup H_mul]
  [instAK : CommGroup A_K]
  [instAH : CommGroup A_H]
  [instL : Field L_bar]
  /-- Fixed identification `ι : Qbar_ℓ ≃+* ℂ`. -/
  ι : L_bar ≃+* ℂ
  /-- Nonnegative angular frequency `d ∈ ℕ`. -/
  d : ℕ
  /-- Diagonal embeddings `K^× → A_{K,f}^×` and `H^× → A_{H,f}^×`. -/
  incK : K_mul →* A_K
  incH : H_mul →* A_H
  /-- Idele norm `N_{H/K} : A_{H,f}^× → A_{K,f}^×` and field norm `H^× → K^×`. -/
  normHK : A_H →* A_K
  normHK_field : H_mul →* K_mul
  h_norm_comm : ∀ b : H_mul, normHK (incH b) = incK (normHK_field b)
  /-- Chosen embedding `τ : K^× → ℂ^×` (identity or complex conjugation). -/
  τ : K_mul →* ℂˣ
  /-- Local `ℓ`-component extension `τ_ℓ : A_{K,f}^× → Qbar_ℓ^×` matching `ι⁻¹ ∘ τ` on `K^×`. -/
  τ_ell : A_K →* L_barˣ
  h_τ_compat : ∀ b : K_mul, ι (τ_ell (incK b) : L_bar) = (τ b : ℂ)
  /-- Finite-idele component `χ_{0,f}` of the angular unitary Hecke character `χ_0`. -/
  χ₀_f : A_K →* ℂˣ
  /-- Finite-idele norm `|·|_f : A_{K,f}^× → ℝ_{>0}`. -/
  ideleNorm_f : A_K →* ℝˣ
  h_norm_pos : ∀ a : A_K, 0 < (ideleNorm_f a : ℝ)
  /-- Global triviality of `χ_0` on `K^×` implies `ξ_f(b) = τ(b)^d` for `b ∈ K^×`. -/
  h_global_rec : ∀ b : K_mul,
    (χ₀_f (incK b) : ℂ) * (((ideleNorm_f (incK b) : ℝ) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) =
      (τ b : ℂ) ^ d
  /-- Finite integral unit subgroups `U_K ≤ A_{K,f}^×`, `U_H ≤ A_{H,f}^×`. -/
  U_K : Subgroup A_K
  U_H : Subgroup A_H
  h_norm_units : ∀ u : A_H, u ∈ U_H → normHK u ∈ U_K
  /-- Open kernel `ker_χ₀ ≤ U_K` on which `χ_{0,f}` and `|·|_f` are trivial. -/
  ker_χ₀ : Subgroup A_K
  h_ker_χ₀_le : ker_χ₀ ≤ U_K
  h_ker_χ₀ : ∀ u : A_K, u ∈ ker_χ₀ → χ₀_f u = 1 ∧ (ideleNorm_f u : ℝ) = 1
  /-- Serre--Tate CM character `ε : A_{H,f}^× → K^×` of `E_0 / H` (ST68 Thms. 10--11). -/
  ε_ST : A_H →* K_mul
  h_ε_principal : ∀ b : H_mul, ε_ST (incH b) = normHK_field b
  /-- Open kernel `ker_ε ≤ U_H` on which `ε_ST` is trivial. -/
  ker_ε : Subgroup A_H
  h_ker_ε_le : ker_ε ≤ U_H
  h_ker_ε : ∀ u : A_H, u ∈ ker_ε → ε_ST u = 1
  /-- Finiteness of the ray class group `A_{H,f}^× / (H^× · V)` for open `V ≤ U_H`. -/
  h_ray_finite : ∀ V : Subgroup A_H, V ≤ U_H →
    ker_ε ⊓ Subgroup.comap normHK ker_χ₀ ≤ V →
    Finite (A_H ⧸ (incH.range ⊔ V))

attribute [instance] AngularHeckeData.instK AngularHeckeData.instH
  AngularHeckeData.instAK AngularHeckeData.instAH AngularHeckeData.instL

/-- The Serre--Tate `H^1` CM cohomology line character on `A_{H,f}^×`:
`a ↦ ι⁻¹(τ(ε(a))) · τ_ℓ(N_{H/K} a)⁻¹` (Serre--Tate 1968, Theorem 11; dualizing to `H^1`
and passing from arithmetic to geometric reciprocity cancel). -/
noncomputable def AngularHeckeData.cmLineChar (d : AngularHeckeData) : d.A_H →* d.L_barˣ :=
  ((Units.map d.ι.symm.toMonoidHom).comp (d.τ.comp d.ε_ST)) * (d.τ_ell.comp d.normHK)⁻¹

/-- The exact realization property established by Lemma 4.1 for a character `W`. -/
def AngularRealization (d : AngularHeckeData) (W : d.A_K →* d.L_barˣ) : Prop :=
  (∀ b : d.K_mul, W (d.incK b) = 1) ∧
  (∀ (ϖ : d.A_K) (q : ℝ), 0 < q →
    d.τ_ell ϖ = 1 → (d.ideleNorm_f ϖ : ℝ) = q⁻¹ →
    d.ι (W ϖ : d.L_bar) = (((Real.sqrt q) ^ d.d : ℝ) : ℂ) * (d.χ₀_f ϖ : ℂ)) ∧
  (∃ Ω : Subgroup d.A_H,
    d.incH.range ≤ Ω ∧
    Finite (d.A_H ⧸ Ω) ∧
    ∀ a : d.A_H, a ∈ Ω → W (d.normHK a) = (d.cmLineChar a) ^ d.d)

/-- Object `B` being twisted in Theorem 4.2: either a finite-dimensional complex Artin
representation or a positive symmetric power `Sym^m` (`m ≥ 1`) of a non-CM or CM
elliptic curve over an imaginary quadratic field `K`. -/
inductive TwistObjectKind : Type where
  | artin : TwistObjectKind
  | nonCMSymPow (m : ℕ) (hm : 1 ≤ m) : TwistObjectKind
  | cmSymPow (m : ℕ) (hm : 1 ≤ m) : TwistObjectKind

/-- Data for Theorem 4.2 (All unitary Hecke twists over an imaginary quadratic field `K`):
takes the angular character data of Lemma 4.1, the object kind (Artin representation or
positive elliptic symmetric power), and the resulting pole-exclusion and vertical-strip
data produced once Lemma 4.1 constructs the elliptic realization `W`. -/
structure UnitaryTwistData where
  objectKind : TwistObjectKind
  angular : AngularHeckeData
  Λ : ℂ → ℂ
  Λ_tilde : ℂ → ℂ
  ε_fn : ℂ → ℂ
  t₀ : ℝ
  e : ℕ
  /-- Given the angular CM realization `W` from Lemma 4.1, `M = V ⊗ W` lies in `C_{b+d}(K)`
  and supplies the Theorem 2.5 pole-exclusion input together with the pre-holomorphy
  finite-order meromorphic factorization and outer vertical-line bounds (making zero
  holomorphy assumptions inside the critical strip). -/
  h_from_angular : ∀ W : angular.A_K →* angular.L_barˣ,
    AngularRealization angular W →
    ∃ (pe : PoleExclusionData) (pre : PreVerticalStripInput),
      pe.Λ = Λ ∧ pe.Λ_tilde = Λ_tilde ∧ pe.ε_fn = ε_fn ∧
      pe.t₀ = t₀ ∧ pe.e = e ∧
      pre.Λ = Λ ∧ pre.t₀ = t₀ ∧ pre.e = e

/-- Concrete finite-dimensional irreducible complex Artin representation `ρ : G → GL(V)`
of dimension `n > 1` (used in Theorem 4.2 and Theorem 4.3 to prove `e(ρ ⊗ χ_0) = 0`). -/
structure IrreducibleArtinRep (G : Type*) [Group G] (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  ρ : Representation ℂ G V
  h_simple : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule
  h_fin : Module.Finite ℂ V
  n : ℕ
  h_dim : Module.finrank ℂ V = n
  h_n_gt_one : 1 < n

/-- Complete data for Theorem 4.3 (Strong Artin conjecture in dimensions `n = 2` and
`n = 3` over an imaginary quadratic field `K`):
1. Irreducible Artin representation `ρ` of dimension `n ∈ {2, 3}`;
2. Preselected global admissible representation `Π = ⊗'_v Π_v` built from the local
   Langlands correspondence (Scholze 2013, Theorems 1.2 & 14.1, and complex archimedean
   induction) matching `ρ|_{W_{K_v}}` at every place `v`, with its converse-theorem
   prerequisites (admissible/unitary/tempered/generic, central character trivial on `K^×`,
   Euler product convergent on `Re u > 1`);
3. Theorem 4.2 data for all unitary Hecke twists of `Π` and `Π^∨`, plus quasicharacter
   decomposition `χ = χ_unit |·|^{σ_0}`;
4. The `GL_2` converse theorem (Cogdell--Piatetski-Shapiro 1994, Theorem 1, p. 165)
   and `GL_3` converse theorem (Jacquet--Piatetski-Shapiro--Shalika 1979, Theorem 13.6, p. 241). -/
structure StrongArtinData (G : Type*) [Group G] (V : Type*)
    [AddCommGroup V] [Module ℂ V] where
  artin : IrreducibleArtinRep G V
  h_n_2_or_3 : artin.n = 2 ∨ artin.n = 3
  /-- Type of global representations of `GL_n(A_K)` and all places of `K`. -/
  GlobalRep : Type
  Place : Type
  /-- Preselected local-Langlands global packet `Π = ⊗'_v Π_v`. -/
  candidate : GlobalRep
  MatchesLocalLanglandsAt : GlobalRep → Place → Prop
  h_local_match : ∀ v : Place, MatchesLocalLanglandsAt candidate v
  /-- Local/global prerequisites for the converse theorems (independent of twisted niceness). -/
  IsAdmissibleUnitaryTemperedGeneric : GlobalRep → Prop
  CentralCharTrivialOnK : GlobalRep → Prop
  EulerProductAbsConvGtOne : GlobalRep → Prop
  h_admissible : IsAdmissibleUnitaryTemperedGeneric candidate
  h_central : CentralCharTrivialOnK candidate
  h_abs_conv : EulerProductAbsConvGtOne candidate
  /-- Cuspidal automorphy predicate on `GL_n(A_K)`. -/
  IsCuspidalAutomorphic : GlobalRep → Prop
  /-- Unitary Hecke characters and all quasicharacters of `A_K^× / K^×`. -/
  UnitaryChar : Type
  QuasiChar : Type
  decomp : QuasiChar → UnitaryChar × ℝ
  /-- Theorem 4.2 analytic data for `Π ⊗ χ` and `Π^∨ ⊗ χ⁻¹` for every unitary Hecke character `χ`. -/
  twists : UnitaryChar → UnitaryTwistData
  twistsDual : UnitaryChar → UnitaryTwistData
  /-- Invariant multiplicity `e` for each twist: `0` when angular degree `d > 0`, and
  `dim Hom_G(χ_0⁻¹, ρ)` (via `characterEigenspace`) when `d = 0`. -/
  h_e_artin : ∀ χ : UnitaryChar,
    (twists χ).e = 0 ∨
      ∃ ψ : G →* ℂˣ, (twists χ).e = Module.finrank ℂ (characterEigenspace artin.ρ ψ)
  h_e_artin_dual : ∀ χ : UnitaryChar,
    (twistsDual χ).e = 0 ∨
      ∃ ψ : G →* ℂˣ, (twistsDual χ).e = Module.finrank ℂ (characterEigenspace artin.ρ ψ)
  /-- Completed twisted L-functions and epsilon factors for general quasicharacters,
  related to unitary twists by horizontal translation `u ↦ u + σ_0`. -/
  Λ_quasi : QuasiChar → ℂ → ℂ
  Λ_quasi_dual : QuasiChar → ℂ → ℂ
  ε_quasi : QuasiChar → ℂ → ℂ
  hΛ_shift : ∀ χ : QuasiChar,
    Λ_quasi χ =ᶠ[Filter.codiscrete ℂ]
      fun u => (twists (decomp χ).1).Λ (u + ((decomp χ).2 : ℂ))
  hΛ_dual_shift : ∀ χ : QuasiChar,
    Λ_quasi_dual χ =ᶠ[Filter.codiscrete ℂ]
      fun u => (twistsDual (decomp χ).1).Λ (u - ((decomp χ).2 : ℂ))
  h_dual_match : ∀ χ : UnitaryChar,
    (twistsDual χ).Λ = (twists χ).Λ_tilde
  hε_shift : ∀ χ : QuasiChar, ∀ u : ℂ,
    ε_quasi χ u = (twists (decomp χ).1).ε_fn (u + ((decomp χ).2 : ℂ))
  /-- GL_2 converse theorem (Cogdell--Piatetski-Shapiro 1994, Theorem 1, p. 165). -/
  h_converse_gl2 : artin.n = 2 →
    IsAdmissibleUnitaryTemperedGeneric candidate →
    CentralCharTrivialOnK candidate →
    EulerProductAbsConvGtOne candidate →
    (∀ χ : QuasiChar,
      ∃ (L₁ L₂ : ℂ → ℂ),
        Differentiable ℂ L₁ ∧ Differentiable ℂ L₂ ∧
        L₁ =ᶠ[Filter.codiscrete ℂ] Λ_quasi χ ∧
        L₂ =ᶠ[Filter.codiscrete ℂ] Λ_quasi_dual χ ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₁ a b) ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₂ a b) ∧
        (∀ u : ℂ, L₁ u = ε_quasi χ u * L₂ (1 - u))) →
    IsCuspidalAutomorphic candidate
  /-- GL_3 converse theorem (Jacquet--Piatetski-Shapiro--Shalika 1979, Theorem 13.6, p. 241). -/
  h_converse_gl3 : artin.n = 3 →
    IsAdmissibleUnitaryTemperedGeneric candidate →
    CentralCharTrivialOnK candidate →
    EulerProductAbsConvGtOne candidate →
    (∀ χ : QuasiChar,
      ∃ (L₁ L₂ : ℂ → ℂ),
        Differentiable ℂ L₁ ∧ Differentiable ℂ L₂ ∧
        L₁ =ᶠ[Filter.codiscrete ℂ] Λ_quasi χ ∧
        L₂ =ᶠ[Filter.codiscrete ℂ] Λ_quasi_dual χ ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₁ a b) ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₂ a b) ∧
        (∀ u : ℂ, L₁ u = ε_quasi χ u * L₂ (1 - u))) →
    IsCuspidalAutomorphic candidate

end HasseWeilHolomorphy
