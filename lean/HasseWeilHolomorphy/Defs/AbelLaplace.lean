-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace HasseWeilHolomorphy

open scoped Classical

/-- Prime-power von Mangoldt weight restricted to a set `P` of rational primes:
equals `log p` when `n = p^a` with `p ∈ P` prime and `a ≥ 1`, and `0` otherwise. -/
noncomputable def primePowerWeight (P : Set ℕ) (n : ℕ) : ℝ :=
  if IsPrimePow n ∧ n.minFac ∈ P then Real.log (n.minFac : ℝ) else 0

/-- Weighted prime-power sum `A(x) = ∑_{p ∈ P, a ≥ 1, p^a ≤ x} (log p) b(p^a)`. -/
noncomputable def primePowerSum (P : Set ℕ) (b : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor x), (primePowerWeight P n : ℂ) * b n

/-- Normalized Fejér coefficient `c_l = (log p) p^{-a/2} b(p^a)` indexed by `n = p^a`. -/
noncomputable def fejerCoeff (P : Set ℕ) (b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((primePowerWeight P n / Real.sqrt (n : ℝ) : ℝ) : ℂ) * b n

/-- Partial exponential sum `S_α(X) = ∑_{0 < log n ≤ X} c_n e^{-i α log n}`. -/
noncomputable def expPartialSum (P : Set ℕ) (b : ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp X)),
    fejerCoeff P b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))

/-- Fejér-weighted sum `P_α(X) = ∑_{0 < log n < X} c_n e^{-i α log n} (X - log n)`.
For `n = floor (exp X)` with `log n = X`, the factor `X - log n` vanishes automatically. -/
noncomputable def fejerSum (P : Set ℕ) (b : ℕ → ℂ) (α X : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 2 (Nat.floor (Real.exp X)),
    fejerCoeff P b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
      ((X - Real.log (n : ℝ) : ℝ) : ℂ)

/-- Explicit analytic input from Chen's arithmetic intersection framework
(Chen 2026, Theorem 12.1 and eqs. (12.1), (12.3), (12.6), (13.2)--(13.5)). -/
structure ChenAnalyticInput where
  /-- Set of unramified rational primes having no place in `S_0`. -/
  P : Set ℕ
  /-- Every element of `P` is prime. -/
  hP : ∀ p ∈ P, Nat.Prime p
  /-- Unitary trace sequence `b(p^a) = E_p Tr U'(k_p^a)` indexed by `n = p^a`. -/
  b : ℕ → ℂ
  /-- Uniform trace bound `dim U'`. -/
  dimBound : ℝ
  hdim_nonneg : 0 ≤ dimBound
  hb_bound : ∀ n : ℕ, ‖b n‖ ≤ dimBound
  /-- Constant `C_{U'} > 0` in Chen's prime-sum and Fejér bounds. -/
  C_U : ℝ
  hC_U_pos : 0 < C_U
  /-- Invariant-removed incomplete L-function `F_{S_0}(M, u)`. -/
  F : ℂ → ℂ
  /-- Holomorphy on the open half-plane `Re u > 1/2` (Chen 2026, Theorem 12.1). -/
  hF_diff : DifferentiableOn ℂ F {u : ℂ | (1 : ℝ) / 2 < u.re}
  /-- Nonvanishing on `Re u > 1/2` (Chen 2026, Theorem 12.1). -/
  hF_ne : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → F u ≠ 0
  /-- Exponential prime-power series on `Re u > 1` (Chen 2026, eq. (12.3)). -/
  hF_exp : ∀ u : ℂ, (1 : ℝ) < u.re →
    F u = Complex.exp (∑' n : ℕ,
      if 2 ≤ n then
        ((primePowerWeight P n / Real.log (n : ℝ) : ℝ) : ℂ) * b n * (n : ℂ) ^ (-u)
      else 0)
  /-- Prime-power sum estimate (Chen 2026, eq. (12.1)). -/
  h_prime_sum : ∀ x : ℝ, 2 ≤ x →
    ‖primePowerSum P b x‖ ≤ C_U * Real.sqrt x * (Real.log (2 * x)) ^ 2
  /-- One-sided Fejér prime-sum inequality for `X ≥ 1` (Chen 2026, eq. (12.6)). -/
  h_fejer_ge_one : ∀ X : ℝ, 1 ≤ X → ∀ α : ℝ,
    (fejerSum P b α X).re ≤ C_U * X * Real.log (2 + |α|)

/-- Extended constant `C_M = C_{U'} + ‖c_{log 2}‖ / log 2` from Lemma 2.3. -/
noncomputable def ChenAnalyticInput.extendedConst (d : ChenAnalyticInput) : ℝ :=
  d.C_U + ‖fejerCoeff d.P d.b 2‖ / Real.log 2

end HasseWeilHolomorphy
