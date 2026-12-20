-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.AbelLaplace
public import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace HasseWeilHolomorphy

/-- Real archimedean Gamma factor `Γ_ℝ(u) = π^{-u/2} Γ(u/2)`. -/
noncomputable def gammaR (u : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ (-u / 2) * Complex.Gamma (u / 2)

/-- Complex archimedean Gamma factor `Γ_ℂ(u) = 2 (2π)^{-u} Γ(u)`. -/
noncomputable def gammaC (u : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-u) * Complex.Gamma u

/-- Local finite-place tempered Euler factor
`det(1 - q^{-(u + k/2)} τ(Frob_v))^{-1}` for a monodromy block of length `k + 1`
and unitary eigenvalues `lam ∈ eigs`. -/
noncomputable def localTemperedEulerFactor (q : ℕ) (k : ℕ) (eigs : List ℂ) (u : ℂ) : ℂ :=
  (eigs.map (fun lam => (1 : ℂ) - lam * (q : ℂ) ^ (-(u + (k : ℂ) / 2)))).prod⁻¹

/-- Finite omitted-place quotient `Q_{S \ S_0}(u)` in Step 1 of Theorem 2.5:
`∏_{v ∈ S \ S_0} det(1 - q_v^{-u} T_v(M)) / (1 - q_v^{-u})^e`. -/
noncomputable def omittedPlacesQuotient (places : List (ℕ × List ℂ)) (e : ℕ) (u : ℂ) : ℂ :=
  (places.map (fun p =>
    (p.2.map (fun lam => (1 : ℂ) - lam * (p.1 : ℂ) ^ (-u))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e)).prod

/-- Dual finite omitted-place quotient using inverse eigenvalues `T_v(M^∨) ~ T_v(M)^{-1}`. -/
noncomputable def omittedPlacesQuotientDual (places : List (ℕ × List ℂ)) (e : ℕ) (u : ℂ) : ℂ :=
  (places.map (fun p =>
    (p.2.map (fun lam => (1 : ℂ) - lam⁻¹ * (p.1 : ℂ) ^ (-u))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e)).prod

/-- Completed Dedekind zeta function `Λ_D(u)` of a number field `D`,
incorporating its classical functional equation and simple poles at `0, 1`
together with the Extended Riemann Hypothesis (OpenAI-ERH, Theorem 1.1;
Liu 2026, Proposition 3.1 and eq. (4.1)). -/
structure DedekindZetaData where
  Λ_D : ℂ → ℂ
  h_mero : Meromorphic Λ_D
  h_fe : ∀ u : ℂ, Λ_D (1 - u) = Λ_D u
  h_analytic_off : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → AnalyticAt ℂ Λ_D u
  h_pole_zero : meromorphicOrderAt Λ_D 0 = (-1 : ℤ)
  h_pole_one : meromorphicOrderAt Λ_D 1 = (-1 : ℤ)
  h_erh : ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → u ≠ 0 → u ≠ 1 → Λ_D u ≠ 0

/-- Full hypotheses of Theorem 2.5 (General pole-exclusion and GRH theorem):
a meromorphic pair `(Λ, Λ_tilde)` satisfying (H1) Euler-product factorization
and (H2) functional equation with Chen inputs for `M` and `M^∨`, imaginary norm
shift `t_0 ∈ ℝ`, and invariant multiplicity `e = e(M) = e(M^∨)`. -/
structure PoleExclusionData where
  D_zeta : DedekindZetaData
  chenM : ChenAnalyticInput
  chenDual : ChenAnalyticInput
  t₀ : ℝ
  e : ℕ
  Λ : ℂ → ℂ
  Λ_tilde : ℂ → ℂ
  ε_fn : ℂ → ℂ
  hΛ_mero : Meromorphic Λ
  hΛ_tilde_mero : Meromorphic Λ_tilde
  hε_diff : Differentiable ℂ ε_fn
  hε_ne : ∀ u : ℂ, ε_fn u ≠ 0
  /-- (H2) Completed functional equation `Λ(u) = ε(u) Λ_tilde(1 - u)`. -/
  h_fe : ∀ u : ℂ, Λ u = ε_fn u * Λ_tilde (1 - u)
  /-- Omitted local factor `Φ_S`, dual `Φ_S_tilde`, and Dedekind factor `Φ_{D,S}`. -/
  Φ_S : ℂ → ℂ
  Φ_S_tilde : ℂ → ℂ
  Φ_DS : ℂ → ℂ
  hΦ_S_analytic : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ Φ_S u
  hΦ_S_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → Φ_S u ≠ 0
  hΦ_S_tilde_analytic : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ Φ_S_tilde u
  hΦ_S_tilde_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → Φ_S_tilde u ≠ 0
  hΦ_DS_analytic : ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ Φ_DS u
  hΦ_DS_ne : ∀ u : ℂ, 0 < u.re → Φ_DS u ≠ 0
  /-- Finite set `S \ S_0` with residue norms `q_v ≥ 2` and unitary eigenvalues of `T_v(M)`. -/
  omittedPlaces : List (ℕ × List ℂ)
  h_omitted_valid : ∀ p ∈ omittedPlaces, 2 ≤ p.1 ∧ ∀ lam ∈ p.2, ‖lam‖ = 1
  /-- Incomplete Euler products `L^S(M, u+it_0+w/2)`, `L^S(M^∨, u-it_0-w/2)`, `ζ_D^S(u)`. -/
  L_S : ℂ → ℂ
  L_S_tilde : ℂ → ℂ
  ζ_S : ℂ → ℂ
  /-- (H1) Euler-product factorizations on `Re u > 1`. -/
  hΛ_factor : ∀ u : ℂ, 1 < u.re → Λ u = Φ_S u * L_S u
  hΛ_tilde_factor : ∀ u : ℂ, 1 < u.re → Λ_tilde u = Φ_S_tilde u * L_S_tilde u
  hΛD_factor : ∀ u : ℂ, 1 < u.re → D_zeta.Λ_D u = Φ_DS u * ζ_S u
  hζ_ne : ∀ u : ℂ, 1 < u.re → ζ_S u ≠ 0
  hF_rel : ∀ u : ℂ, 1 < u.re →
    L_S u / (ζ_S (u + Complex.I * (t₀ : ℂ))) ^ e =
      omittedPlacesQuotient omittedPlaces e (u + Complex.I * (t₀ : ℂ)) *
        chenM.F (u + Complex.I * (t₀ : ℂ))
  hF_tilde_rel : ∀ u : ℂ, 1 < u.re →
    L_S_tilde u / (ζ_S (u - Complex.I * (t₀ : ℂ))) ^ e =
      omittedPlacesQuotientDual omittedPlaces e (u - Complex.I * (t₀ : ℂ)) *
        chenDual.F (u - Complex.I * (t₀ : ℂ))

/-- Meromorphic function of finite Nevanlinna order at most `ρ` on `ℂ`,
using Mathlib's Nevanlinna characteristic function `T(r, f)`. -/
def FiniteOrderMeromorphic (f : ℂ → ℂ) (ρ : ℝ) : Prop :=
  Meromorphic f ∧
    ∀ δ : ℝ, 0 < δ →
      ValueDistribution.characteristic f ⊤ =O[Filter.atTop] fun r : ℝ => r ^ (ρ + δ)

/-- Entire function of finite order at most `ρ` on `ℂ`. -/
def FiniteOrderEntire (Q : ℂ → ℂ) (ρ : ℝ) : Prop :=
  Differentiable ℂ Q ∧
    ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, ‖Q u‖ ≤ Real.exp (C * (1 + ‖u‖) ^ (ρ + δ))

/-- Uniform boundedness of `f` on a vertical line `Re u = σ`. -/
def BoundedOnVerticalLine (f : ℂ → ℂ) (σ : ℝ) : Prop :=
  ∃ B : ℝ, ∀ y : ℝ, ‖f ((σ : ℂ) + Complex.I * (y : ℂ))‖ ≤ B

/-- Uniform boundedness of `f` on a closed vertical strip `a ≤ Re u ≤ b`. -/
def BoundedInVerticalStrip (f : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∃ B : ℝ, ∀ u : ℂ, a ≤ u.re → u.re ≤ b → ‖f u‖ ≤ B

/-- Uniform boundedness of `f` on a vertical strip `a ≤ Re u ≤ b` outside
open disks of radius `r` around `-it_0` and `1 - it_0`. -/
def BoundedInVerticalStripOffPoles (f : ℂ → ℂ) (t₀ a b r : ℝ) : Prop :=
  ∃ B : ℝ, ∀ u : ℂ, a ≤ u.re → u.re ≤ b →
    r ≤ ‖u + Complex.I * (t₀ : ℂ)‖ →
    r ≤ ‖u - 1 + Complex.I * (t₀ : ℂ)‖ →
    ‖f u‖ ≤ B

/-- Pre-holomorphy finite-order meromorphic factorization and outer vertical-line bounds
(strictly in the Euler-product and functional-equation regions `Re u ≥ σ_2 > 1` and
`Re u ≤ 1 - σ_2 < 0`, making zero holomorphy assumptions inside the critical strip).
Used in Theorem 4.2 so that entireness of `Q` is proved from Theorem 2.5(b) rather
than assumed. -/
structure PreVerticalStripInput where
  Λ : ℂ → ℂ
  hΛ_mero : Meromorphic Λ
  J : ℕ
  factors : Fin J → ℂ → ℂ
  exps : Fin J → ℤ
  ρ : ℝ
  hρ_nonneg : 0 ≤ ρ
  h_factors_order : ∀ j : Fin J, FiniteOrderMeromorphic (factors j) ρ
  hΛ_prod : Λ =ᶠ[Filter.codiscrete ℂ] fun u => ∏ j : Fin J, (factors j u) ^ (exps j)
  t₀ : ℝ
  e : ℕ
  /-- Outer vertical-line bounds on `Re u = σ` and `Re u = 1 - σ` for all `σ ≥ σ_2 > 1`. -/
  σ₂ : ℝ
  hσ₂ : 1 < σ₂
  h_vert_lines : ∀ σ : ℝ, σ₂ ≤ σ →
    BoundedOnVerticalLine
      (fun u => (u + Complex.I * (t₀ : ℂ)) ^ e * (u - 1 + Complex.I * (t₀ : ℂ)) ^ e * Λ u) σ ∧
    BoundedOnVerticalLine
      (fun u => (u + Complex.I * (t₀ : ℂ)) ^ e * (u - 1 + Complex.I * (t₀ : ℂ)) ^ e * Λ u) (1 - σ)

/-- Hypotheses of Lemma 2.6 (Finite-order entire quotients and Phragmén--Lindelöf). -/
structure VerticalStripInput where
  Λ : ℂ → ℂ
  hΛ_mero : Meromorphic Λ
  J : ℕ
  factors : Fin J → ℂ → ℂ
  exps : Fin J → ℤ
  ρ : ℝ
  hρ_nonneg : 0 ≤ ρ
  h_factors_order : ∀ j : Fin J, FiniteOrderMeromorphic (factors j) ρ
  hΛ_prod : Λ =ᶠ[Filter.codiscrete ℂ] fun u => ∏ j : Fin J, (factors j u) ^ (exps j)
  t₀ : ℝ
  e : ℕ
  /-- Entire polynomial-cleared function `Q(u) = (u + it_0)^e (u - 1 + it_0)^e Λ(u)`. -/
  Q : ℂ → ℂ
  hQ_diff : Differentiable ℂ Q
  hQ_eq : Q =ᶠ[Filter.codiscrete ℂ]
    fun u => (u + Complex.I * (t₀ : ℂ)) ^ e * (u - 1 + Complex.I * (t₀ : ℂ)) ^ e * Λ u
  /-- Vertical-line boundedness on `Re u = σ` and `Re u = 1 - σ` for all `σ ≥ σ_2`. -/
  σ₂ : ℝ
  hσ₂ : 1 < σ₂
  h_vert_lines : ∀ σ : ℝ, σ₂ ≤ σ →
    BoundedOnVerticalLine Q σ ∧ BoundedOnVerticalLine Q (1 - σ)

end HasseWeilHolomorphy
