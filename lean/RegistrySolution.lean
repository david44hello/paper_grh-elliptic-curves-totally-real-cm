-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import HasseWeilHolomorphy

@[expose] public section

namespace HasseWeilHolomorphy.Registry

open scoped Classical

/-- Prime-power von Mangoldt weight restricted to a set `P` of rational primes: equals `log p`
when `n = p^a` with `p ∈ P` prime and `a ≥ 1`, and `0` otherwise. -/
noncomputable def primePowerWeight (P : Set ℕ) (n : ℕ) : ℝ :=
  if IsPrimePow n ∧ n.minFac ∈ P then Real.log (n.minFac : ℝ) else 0

/-- Weighted prime-power sum `A(x) = ∑_{p ∈ P, a ≥ 1, p^a ≤ x} (log p) b(p^a)`. -/
noncomputable def primePowerSum (P : Set ℕ) (b : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor x), (primePowerWeight P n : ℂ) * b n

/-- Normalized Fejér coefficient `c_n = (log p) p^{-a/2} b(p^a)` for `n = p^a`. -/
noncomputable def fejerCoeff (P : Set ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((primePowerWeight P n / Real.sqrt (n : ℝ) : ℝ) : ℂ) * b n

/-- One-sided Fejér-weighted exponential sum `P_α(X) = ∑_{0 < log n < X} c_n e^{-i α log n} (X - log n)`.
At `n = ⌊e^X⌋` with `log n = X`, the factor `X - log n` vanishes automatically. -/
noncomputable def fejerSum (P : Set ℕ) (b : ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp X)),
    fejerCoeff P b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
      ((X - Real.log (n : ℝ) : ℝ) : ℂ)

/-- Finite omitted-place quotient `Q_{S \ S_0}(u) = ∏_{v ∈ S \ S_0} det(1 - q_v^{-u} T_v(M)) / (1 - q_v^{-u})^e`,
where each entry `(q_v, eigs)` records residue norm `q_v ≥ 2` and unitary eigenvalues of `T_v(M)`. -/
noncomputable def omittedPlacesQuotient (places : List (ℕ × List ℂ)) (e : ℕ) (u : ℂ) : ℂ :=
  (places.map (fun p =>
    (p.2.map (fun lam => (1 : ℂ) - lam * (p.1 : ℂ) ^ (-u))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e)).prod

/-- Dual finite omitted-place quotient using inverse eigenvalues `T_v(M^∨) ~ T_v(M)^{-1}`. -/
noncomputable def omittedPlacesQuotientDual (places : List (ℕ × List ℂ)) (e : ℕ) (u : ℂ) : ℂ :=
  (places.map (fun p =>
    (p.2.map (fun lam => (1 : ℂ) - lam⁻¹ * (p.1 : ℂ) ^ (-u))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e)).prod

/-- Explicit analytic prime-power input for one side of the functional equation, modeling
Chen (2026) Theorem 12.1 and eqs. (12.1), (12.3), (12.6). The one-sided Fejér inequality is
assumed only for cutoffs `X ≥ 1`; small cutoffs and the logarithmic-derivative bound are derived
inside the proof. -/
structure ChenAnalyticInput where
  /-- Set of unramified rational primes having no place in `S_0`. -/
  P : Set ℕ
  /-- Every element of `P` is a rational prime. -/
  hP : ∀ p ∈ P, Nat.Prime p
  /-- Unitary trace sequence `b(p^a)` indexed by `n = p^a`. -/
  b : ℕ → ℂ
  /-- Nonnegative uniform coefficient bound `dim U'`. -/
  dimBound : ℝ
  /-- Nonnegativity of `dimBound`. -/
  hdim_nonneg : 0 ≤ dimBound
  /-- Uniform boundedness `‖b n‖ ≤ dimBound`. -/
  hb_bound : ∀ n : ℕ, ‖b n‖ ≤ dimBound
  /-- Positive constant `C_{U'}` in the prime-power and Fejér estimates. -/
  C_U : ℝ
  /-- Positivity of `C_U`. -/
  hC_U_pos : 0 < C_U
  /-- Invariant-removed incomplete function `F_{S_0}(u)`. -/
  F : ℂ → ℂ
  /-- Holomorphy of `F` on the open half-plane `Re u > 1/2`. -/
  hF_diff : DifferentiableOn ℂ F {u : ℂ | (1 : ℝ) / 2 < u.re}
  /-- Nonvanishing of `F` on the open half-plane `Re u > 1/2`. -/
  hF_ne : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → F u ≠ 0
  /-- Exponential prime-power Dirichlet series identity on `Re u > 1`. -/
  hF_exp : ∀ u : ℂ, (1 : ℝ) < u.re →
    F u = Complex.exp (∑' n : ℕ,
      if 2 ≤ n then
        ((primePowerWeight P n / Real.log (n : ℝ) : ℝ) : ℂ) * b n * (n : ℂ) ^ (-u)
      else 0)
  /-- Prime-power cancellation bound for `x ≥ 2`. -/
  h_prime_sum : ∀ x : ℝ, 2 ≤ x →
    ‖primePowerSum P b x‖ ≤ C_U * Real.sqrt x * (Real.log (2 * x)) ^ 2
  /-- One-sided Fejér inequality for cutoffs `X ≥ 1` and all `α ∈ ℝ`. -/
  h_fejer_ge_one : ∀ X : ℝ, 1 ≤ X → ∀ α : ℝ,
    (fejerSum P b α X).re ≤ C_U * X * Real.log (2 + |α|)

/-- Explicit analytic properties of the completed Dedekind-type zeta factor `Λ_D(u)`:
meromorphy, reflection `Λ_D(1 - u) = Λ_D(u)`, analyticity away from `{0, 1}`, simple poles
at `0` and `1`, and off-line nonvanishing away from `{0, 1}` (motivated in the paper by
OpenAI-ERH Theorem 1.1 placing all zeros in `0 < Re u < 1` on `Re u = 1/2`, Liu 2026 eq. (4.1)
with Proposition 3.1 as a reduction giving nonvanishing of `(s - 1) ζ(s)` for `Re s > 1/2`
including its removable value at `1`, and reflection for `Re u < 1/2`). -/
structure DedekindZetaData where
  /-- Completed zeta function `Λ_D(u)`. -/
  Λ_D : ℂ → ℂ
  /-- Global meromorphy of `Λ_D` on `ℂ`. -/
  h_mero : Meromorphic Λ_D
  /-- Functional equation `Λ_D(1 - u) = Λ_D(u)`. -/
  h_fe : ∀ u : ℂ, Λ_D (1 - u) = Λ_D u
  /-- Analyticity of `Λ_D` on `ℂ \ {0, 1}`. -/
  h_analytic_off : ∀ u : ℂ, u ≠ 0 → u ≠ 1 → AnalyticAt ℂ Λ_D u
  /-- Simple pole (`meromorphicOrderAt = -1`) at `u = 0`. -/
  h_pole_zero : meromorphicOrderAt Λ_D 0 = (-1 : ℤ)
  /-- Simple pole (`meromorphicOrderAt = -1`) at `u = 1`. -/
  h_pole_one : meromorphicOrderAt Λ_D 1 = (-1 : ℤ)
  /-- Nonvanishing off the critical line `Re u = 1/2` away from `{0, 1}`. -/
  h_erh : ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → u ≠ 0 → u ≠ 1 → Λ_D u ≠ 0

/-- Full analytic hypotheses of Theorem 2.5: a meromorphic pair `(Λ, Λ_tilde)` with real shift
`t₀`, common natural exponent `e`, entire nonvanishing functional-equation multiplier `ε_fn`,
two-sided Chen analytic inputs `(chenM, chenDual)`, completed zeta factor `D_zeta`, incomplete
local factors `(Φ_S, Φ_S_tilde, Φ_DS)`, finite omitted-place list with unit eigenvalues, and
opposite-shift Euler-product relations on `Re u > 1`. -/
structure PoleExclusionData where
  /-- Completed Dedekind-type zeta factor `Λ_D`. -/
  D_zeta : DedekindZetaData
  /-- Chen analytic input for the primary side `M`. -/
  chenM : ChenAnalyticInput
  /-- Chen analytic input for the dual side `M^∨`. -/
  chenDual : ChenAnalyticInput
  /-- Real imaginary-axis shift parameter `t₀`. -/
  t₀ : ℝ
  /-- Common nonnegative integer invariant multiplicity `e`. -/
  e : ℕ
  /-- Completed meromorphic function `Λ(u)`. -/
  Λ : ℂ → ℂ
  /-- Dual completed meromorphic function `Λ_tilde(u)`. -/
  Λ_tilde : ℂ → ℂ
  /-- Entire nonvanishing functional-equation multiplier `ε(u)`. -/
  ε_fn : ℂ → ℂ
  /-- Meromorphy of `Λ` on `ℂ`. -/
  hΛ_mero : Meromorphic Λ
  /-- Meromorphy of `Λ_tilde` on `ℂ`. -/
  hΛ_tilde_mero : Meromorphic Λ_tilde
  /-- Entireness of `ε_fn`. -/
  hε_diff : Differentiable ℂ ε_fn
  /-- Nonvanishing of `ε_fn` on `ℂ`. -/
  hε_ne : ∀ u : ℂ, ε_fn u ≠ 0
  /-- Completed functional equation `Λ(u) = ε(u) Λ_tilde(1 - u)`. -/
  h_fe : ∀ u : ℂ, Λ u = ε_fn u * Λ_tilde (1 - u)
  /-- Omitted local factor `Φ_S` for `Λ`. -/
  Φ_S : ℂ → ℂ
  /-- Omitted local factor `Φ_S_tilde` for `Λ_tilde`. -/
  Φ_S_tilde : ℂ → ℂ
  /-- Omitted local factor `Φ_{D,S}` for `Λ_D`. -/
  Φ_DS : ℂ → ℂ
  /-- Analyticity of `Φ_S` on `Re u ≥ 1/2`. -/
  hΦ_S_analytic : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ Φ_S u
  /-- Nonvanishing of `Φ_S` on `Re u ≥ 1/2`. -/
  hΦ_S_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → Φ_S u ≠ 0
  /-- Analyticity of `Φ_S_tilde` on `Re u ≥ 1/2`. -/
  hΦ_S_tilde_analytic : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ Φ_S_tilde u
  /-- Nonvanishing of `Φ_S_tilde` on `Re u ≥ 1/2`. -/
  hΦ_S_tilde_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → Φ_S_tilde u ≠ 0
  /-- Analyticity of `Φ_{D,S}` on `Re u > 0`. -/
  hΦ_DS_analytic : ∀ u : ℂ, 0 < u.re → AnalyticAt ℂ Φ_DS u
  /-- Nonvanishing of `Φ_{D,S}` on `Re u > 0`. -/
  hΦ_DS_ne : ∀ u : ℂ, 0 < u.re → Φ_DS u ≠ 0
  /-- Finite omitted-place list `(q_v, eigs_v)` for `S \ S_0`. -/
  omittedPlaces : List (ℕ × List ℂ)
  /-- Residue norms satisfy `q_v ≥ 2` and all omitted-place eigenvalues lie on the unit circle. -/
  h_omitted_valid : ∀ p ∈ omittedPlaces, 2 ≤ p.1 ∧ ∀ lam ∈ p.2, ‖lam‖ = 1
  /-- Incomplete Euler product `L^S` for the primary side. -/
  L_S : ℂ → ℂ
  /-- Incomplete Euler product `L^S_tilde` for the dual side. -/
  L_S_tilde : ℂ → ℂ
  /-- Incomplete zeta product `ζ_D^S`. -/
  ζ_S : ℂ → ℂ
  /-- Factorization `Λ(u) = Φ_S(u) L^S(u)` on `Re u > 1`. -/
  hΛ_factor : ∀ u : ℂ, 1 < u.re → Λ u = Φ_S u * L_S u
  /-- Dual factorization `Λ_tilde(u) = Φ_S_tilde(u) L^S_tilde(u)` on `Re u > 1`. -/
  hΛ_tilde_factor : ∀ u : ℂ, 1 < u.re → Λ_tilde u = Φ_S_tilde u * L_S_tilde u
  /-- Dedekind factorization `Λ_D(u) = Φ_{D,S}(u) ζ_D^S(u)` on `Re u > 1`. -/
  hΛD_factor : ∀ u : ℂ, 1 < u.re → D_zeta.Λ_D u = Φ_DS u * ζ_S u
  /-- Nonvanishing of `ζ_D^S(u)` on `Re u > 1`. -/
  hζ_ne : ∀ u : ℂ, 1 < u.re → ζ_S u ≠ 0
  /-- Primary quotient relation `L^S(u) / ζ_D^S(u + i t₀)^e = Q_{S \ S_0}(u + i t₀) F(u + i t₀)` on `Re u > 1`. -/
  hF_rel : ∀ u : ℂ, 1 < u.re →
    L_S u / (ζ_S (u + Complex.I * (t₀ : ℂ))) ^ e =
      omittedPlacesQuotient omittedPlaces e (u + Complex.I * (t₀ : ℂ)) *
        chenM.F (u + Complex.I * (t₀ : ℂ))
  /-- Dual quotient relation with opposite shift `-i t₀` and inverse eigenvalues on `Re u > 1`. -/
  hF_tilde_rel : ∀ u : ℂ, 1 < u.re →
    L_S_tilde u / (ζ_S (u - Complex.I * (t₀ : ℂ))) ^ e =
      omittedPlacesQuotientDual omittedPlaces e (u - Complex.I * (t₀ : ℂ)) *
        chenDual.F (u - Complex.I * (t₀ : ℂ))

private def ChenAnalyticInput.toInternal (c : ChenAnalyticInput) :
    HasseWeilHolomorphy.ChenAnalyticInput where
  P := c.P
  hP := c.hP
  b := c.b
  dimBound := c.dimBound
  hdim_nonneg := c.hdim_nonneg
  hb_bound := c.hb_bound
  C_U := c.C_U
  hC_U_pos := c.hC_U_pos
  F := c.F
  hF_diff := c.hF_diff
  hF_ne := c.hF_ne
  hF_exp := c.hF_exp
  h_prime_sum := c.h_prime_sum
  h_fejer_ge_one := c.h_fejer_ge_one

private def DedekindZetaData.toInternal (z : DedekindZetaData) :
    HasseWeilHolomorphy.DedekindZetaData where
  Λ_D := z.Λ_D
  h_mero := z.h_mero
  h_fe := z.h_fe
  h_analytic_off := z.h_analytic_off
  h_pole_zero := z.h_pole_zero
  h_pole_one := z.h_pole_one
  h_erh := z.h_erh

private def PoleExclusionData.toInternal (d : PoleExclusionData) :
    HasseWeilHolomorphy.PoleExclusionData where
  D_zeta := d.D_zeta.toInternal
  chenM := d.chenM.toInternal
  chenDual := d.chenDual.toInternal
  t₀ := d.t₀
  e := d.e
  Λ := d.Λ
  Λ_tilde := d.Λ_tilde
  ε_fn := d.ε_fn
  hΛ_mero := d.hΛ_mero
  hΛ_tilde_mero := d.hΛ_tilde_mero
  hε_diff := d.hε_diff
  hε_ne := d.hε_ne
  h_fe := d.h_fe
  Φ_S := d.Φ_S
  Φ_S_tilde := d.Φ_S_tilde
  Φ_DS := d.Φ_DS
  hΦ_S_analytic := d.hΦ_S_analytic
  hΦ_S_ne := d.hΦ_S_ne
  hΦ_S_tilde_analytic := d.hΦ_S_tilde_analytic
  hΦ_S_tilde_ne := d.hΦ_S_tilde_ne
  hΦ_DS_analytic := d.hΦ_DS_analytic
  hΦ_DS_ne := d.hΦ_DS_ne
  omittedPlaces := d.omittedPlaces
  h_omitted_valid := d.h_omitted_valid
  L_S := d.L_S
  L_S_tilde := d.L_S_tilde
  ζ_S := d.ζ_S
  hΛ_factor := d.hΛ_factor
  hΛ_tilde_factor := d.hΛ_tilde_factor
  hΛD_factor := d.hΛD_factor
  hζ_ne := d.hζ_ne
  hF_rel := d.hF_rel
  hF_tilde_rel := d.hF_tilde_rel

/-- Theorem 2.5(a) (General pole-exclusion and GRH theorem, quotient part):
the invariant-removed quotient `H(u) = Λ(u) / Λ_D(u + i t₀)^e` extends to an entire
function on `ℂ` agreeing with the quotient outside a discrete exceptional set and
vanishing nowhere off the critical line `Re u = 1/2`. -/
theorem theorem_2_5a_quotient_entire_grh (d : PoleExclusionData) :
    ∃ H : ℂ → ℂ,
      Differentiable ℂ H ∧
      H =ᶠ[Filter.codiscrete ℂ]
        (fun u => d.Λ u / (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) ∧
      ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → H u ≠ 0 :=
  HasseWeilHolomorphy.theorem_2_5a_quotient_entire_grh d.toInternal

/-- Theorem 2.5(b) (General pole-exclusion and GRH theorem, completed function part):
`Λ(u)` has a representative `Λ_reg` agreeing with `Λ` outside a discrete exceptional set
that is analytic on `ℂ \ {-i t₀, 1 - i t₀}`, entire when `e = 0`, and nonvanishing off
the critical line `Re u = 1/2` away from `{-i t₀, 1 - i t₀}`, while the original function
`Λ` has meromorphic order `-e` at both shifted endpoints `-i t₀` and `1 - i t₀`. -/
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
  HasseWeilHolomorphy.theorem_2_5b_completed_poles_grh d.toInternal

end HasseWeilHolomorphy.Registry
