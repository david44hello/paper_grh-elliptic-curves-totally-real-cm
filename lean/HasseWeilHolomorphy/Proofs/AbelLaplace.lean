-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.AbelLaplace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

namespace HasseWeilHolomorphy

open scoped BigOperators
open MeasureTheory Filter Topology

/-! ### Helper lemmas for Lemma 2.3 and Proposition 2.4 -/

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma log_two_le_log_two_add_abs (α : ℝ) : Real.log 2 ≤ Real.log (2 + |α|) :=
  Real.log_le_log (by norm_num) (by linarith [abs_nonneg α])

private lemma norm_exp_neg_I_mul_real (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (-Complex.I * (x : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]

private lemma primePowerWeight_nonneg (P : Set ℕ) (n : ℕ) : 0 ≤ primePowerWeight P n := by
  unfold primePowerWeight
  split_ifs with h
  · have hpos : (1 : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (Nat.minFac_pos n)
    exact Real.log_nonneg hpos
  · exact le_rfl

private lemma primePowerWeight_le_log (P : Set ℕ) (n : ℕ) (hn : 2 ≤ n) :
    primePowerWeight P n ≤ Real.log (n : ℝ) := by
  unfold primePowerWeight
  split_ifs with h
  · have hpos : (0 : ℝ) < (n.minFac : ℝ) := by
      exact_mod_cast (Nat.minFac_pos n)
    have hle : (n.minFac : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.minFac_le (by omega))
    exact Real.log_le_log hpos hle
  · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))

private lemma primePowerWeight_div_log_le_one (P : Set ℕ) (n : ℕ) (hn : 2 ≤ n) :
    primePowerWeight P n / Real.log (n : ℝ) ≤ 1 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [div_le_one hlog]
  exact primePowerWeight_le_log P n hn

private lemma complex_nat_cpow_eq_exp (n : ℕ) (hn : 0 < n) (s : ℂ) :
    (n : ℂ) ^ s = Complex.exp ((Real.log (n : ℝ) : ℂ) * s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcast : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
  rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
    Complex.ofReal_log hn_pos.le]

private lemma norm_nat_cpow_eq_rpow (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [complex_nat_cpow_eq_exp n hn s, Complex.norm_exp]
  have hre : ((Real.log (n : ℝ) : ℂ) * s).re = Real.log (n : ℝ) * s.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre, Real.rpow_def_of_pos hn_pos]

private lemma isPreconnected_re_gt (σ : ℝ) : IsPreconnected {z : ℂ | σ < z.re} := by
  refine Convex.isPreconnected ?_
  intro x hx y hy a b ha hb hab
  show σ < (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : σ < x.re := hx
  have hy' : σ < y.re := hy
  have hσ : a * σ + b * σ = σ := by linear_combination σ * hab
  have h1 : a * σ ≤ a * x.re := mul_le_mul_of_nonneg_left hx'.le ha
  have h2 : b * σ ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
  by_cases ha0 : a = 0
  · subst ha0; simp at hab; subst hab; simpa using hy'
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1' : a * σ < a * x.re := mul_lt_mul_of_pos_left hx' ha_pos
    linarith

/-- Proof of Lemma 2.3: extension of Chen's one-sided Fejér inequality from `X ≥ 1`
to all `X ≥ 0` and `α ∈ ℝ`. -/
theorem lemma_2_3_fejer_extension_proof (d : ChenAnalyticInput) :
    0 < d.extendedConst ∧
    ∀ (X : ℝ), 0 ≤ X → ∀ (α : ℝ),
      (fejerSum d.P d.b α X).re ≤ d.extendedConst * X * Real.log (2 + |α|) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := log_two_pos
  have hC_le : d.C_U ≤ d.extendedConst := by
    unfold ChenAnalyticInput.extendedConst
    linarith [div_nonneg (norm_nonneg (fejerCoeff d.P d.b 2)) hlog2.le]
  have hC_pos : 0 < d.extendedConst := lt_of_lt_of_le d.hC_U_pos hC_le
  refine ⟨hC_pos, fun X hX α => ?_⟩
  have hlogα : Real.log 2 ≤ Real.log (2 + |α|) := log_two_le_log_two_add_abs α
  have hlogα_pos : 0 < Real.log (2 + |α|) := lt_of_lt_of_le hlog2 hlogα
  by_cases hX1 : 1 ≤ X
  · calc (fejerSum d.P d.b α X).re
        ≤ d.C_U * X * Real.log (2 + |α|) := d.h_fejer_ge_one X hX1 α
      _ ≤ d.extendedConst * X * Real.log (2 + |α|) := by gcongr
  · have hX1' : X < 1 := lt_of_not_ge hX1
    by_cases hX2 : X < Real.log 2
    · have hexp : Real.exp X < 2 := by
        calc Real.exp X < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hX2
          _ = 2 := Real.exp_log (by norm_num)
      have hfl : Nat.floor (Real.exp X) < 2 := (Nat.floor_lt (Real.exp_nonneg X)).mpr hexp
      have hempty : Finset.Icc 2 (Nat.floor (Real.exp X)) = ∅ :=
        Finset.Icc_eq_empty (by omega)
      simp only [fejerSum, hempty, Finset.sum_empty, Complex.zero_re]
      positivity
    · have hX2' : Real.log 2 ≤ X := le_of_not_gt hX2
      have hexp_ge : (2 : ℝ) ≤ Real.exp X := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp X := Real.exp_le_exp.mpr hX2'
      have hexp_lt : Real.exp X < 3 := by
        calc Real.exp X < Real.exp 1 := Real.exp_lt_exp.mpr hX1'
          _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hfl : Nat.floor (Real.exp X) = 2 := by
        have h1 : 2 ≤ Nat.floor (Real.exp X) := Nat.le_floor hexp_ge
        have h2 : Nat.floor (Real.exp X) < 3 := (Nat.floor_lt (Real.exp_nonneg X)).mpr hexp_lt
        omega
      have hsing : Finset.Icc 2 (Nat.floor (Real.exp X)) = {2} := by
        rw [hfl]; rfl
      rw [fejerSum, hsing, Finset.sum_singleton]
      have hnorm : ‖fejerCoeff d.P d.b 2 *
          Complex.exp (-Complex.I * (α : ℂ) * (Real.log ((2 : ℕ) : ℝ) : ℂ)) *
          ((X - Real.log ((2 : ℕ) : ℝ) : ℝ) : ℂ)‖ =
          ‖fejerCoeff d.P d.b 2‖ * (X - Real.log 2) := by
        rw [norm_mul, norm_mul, Complex.norm_real]
        have harg : -Complex.I * (α : ℂ) * (Real.log ((2 : ℕ) : ℝ) : ℂ) =
            -Complex.I * ((α * Real.log 2 : ℝ) : ℂ) := by push_cast; ring
        rw [harg, norm_exp_neg_I_mul_real, mul_one]
        have hdiff : 0 ≤ X - Real.log 2 := by linarith
        simp [Real.norm_of_nonneg hdiff]
      have hre_le : (fejerCoeff d.P d.b 2 *
          Complex.exp (-Complex.I * (α : ℂ) * (Real.log ((2 : ℕ) : ℝ) : ℂ)) *
          ((X - Real.log ((2 : ℕ) : ℝ) : ℝ) : ℂ)).re ≤
          ‖fejerCoeff d.P d.b 2‖ * (X - Real.log 2) := by
        rw [← hnorm]; exact Complex.re_le_norm _
      have hX_sub : X - Real.log 2 ≤ X := by linarith
      have hone_le : 1 ≤ Real.log (2 + |α|) / Real.log 2 :=
        (one_le_div hlog2).mpr hlogα
      have hstep : ‖fejerCoeff d.P d.b 2‖ * X ≤
          (‖fejerCoeff d.P d.b 2‖ / Real.log 2) * X * Real.log (2 + |α|) := by
        have hmul : ‖fejerCoeff d.P d.b 2‖ * X * 1 ≤
            ‖fejerCoeff d.P d.b 2‖ * X * (Real.log (2 + |α|) / Real.log 2) := by gcongr
        linarith [show ‖fejerCoeff d.P d.b 2‖ * X * (Real.log (2 + |α|) / Real.log 2) =
          (‖fejerCoeff d.P d.b 2‖ / Real.log 2) * X * Real.log (2 + |α|) by ring]
      calc (fejerCoeff d.P d.b 2 *
            Complex.exp (-Complex.I * (α : ℂ) * (Real.log ((2 : ℕ) : ℝ) : ℂ)) *
            ((X - Real.log ((2 : ℕ) : ℝ) : ℝ) : ℂ)).re
          ≤ ‖fejerCoeff d.P d.b 2‖ * (X - Real.log 2) := hre_le
        _ ≤ ‖fejerCoeff d.P d.b 2‖ * X := by gcongr
        _ ≤ (‖fejerCoeff d.P d.b 2‖ / Real.log 2) * X * Real.log (2 + |α|) := hstep
        _ ≤ d.extendedConst * X * Real.log (2 + |α|) := by
            unfold ChenAnalyticInput.extendedConst
            have hCU : 0 < d.C_U := d.hC_U_pos
            have hnonneg : 0 ≤ d.C_U * X * Real.log (2 + |α|) :=
              mul_nonneg (mul_nonneg hCU.le hX) hlogα_pos.le
            linarith

/-! ### Step 1 of Proposition 2.4: Polynomial growth of `S_α` and `P_α` -/

private lemma fejerSum_eq_sum_max (P : Set ℕ) (b : ℕ → ℂ) (α X : ℝ) (M : ℕ)
    (hM : Nat.floor (Real.exp X) ≤ M) :
    fejerSum P b α X =
      ∑ n ∈ Finset.Icc 2 M,
        fejerCoeff P b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ) := by
  unfold fejerSum
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hM)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn_le : (n : ℝ) ≤ Real.exp X :=
      (Nat.le_floor_iff (Real.exp_nonneg X)).mp (Finset.mem_Icc.mp hn).2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hlog_le : Real.log (n : ℝ) ≤ X := by
      rw [← Real.log_exp X]
      exact Real.log_le_log hn_pos hn_le
    rw [max_eq_right (sub_nonneg.mpr hlog_le)]
  · intro n hn hnot
    have hgt : Nat.floor (Real.exp X) < n := by
      have h1 := (Finset.mem_Icc.mp hn).1
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, le_of_not_gt hle⟩)
    have hexp_lt : Real.exp X < (n : ℝ) := (Nat.floor_lt (Real.exp_nonneg X)).mp hgt
    have hX_lt : X < Real.log (n : ℝ) := by
      rw [← Real.log_exp X]
      exact Real.log_lt_log (Real.exp_pos X) hexp_lt
    rw [max_eq_left (by linarith)]
    simp

private lemma continuous_fejerSum (P : Set ℕ) (b : ℕ → ℂ) (α : ℝ) :
    Continuous (fun X : ℝ => fejerSum P b α X) := by
  rw [continuous_iff_continuousAt]
  intro X₀
  let M := Nat.floor (Real.exp (X₀ + 1)) + 1
  have hcont : Continuous (fun X : ℝ =>
      ∑ n ∈ Finset.Icc 2 M,
        fejerCoeff P b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ)) := by
    refine continuous_finsetSum _ fun n _ => ?_
    refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
    exact continuous_const.max (continuous_id.sub continuous_const)
  refine hcont.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (lt_add_one X₀)] with X hX
  symm
  refine fejerSum_eq_sum_max P b α X M ?_
  have hle : Real.exp X ≤ Real.exp (X₀ + 1) := Real.exp_le_exp.mpr hX.le
  exact le_trans (Nat.floor_mono hle) (Nat.le_succ _)

/-- Summation by parts on `Finset.Icc 2 N`. -/
private lemma sum_by_parts_Icc (a g : ℕ → ℂ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, a n * g n =
      (∑ k ∈ Finset.Icc 2 N, a k) * g N +
        ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1)) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc1 : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
    have hIcc2 : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot2 : m ∉ Finset.Icc 2 (m - 1) := by simp; omega
    have h1 : ∑ n ∈ Finset.Icc 2 (m + 1), a n * g n =
        a (m + 1) * g (m + 1) + ∑ n ∈ Finset.Icc 2 m, a n * g n := by
      rw [hIcc1, Finset.sum_insert hnot]
    have h2 : ∑ k ∈ Finset.Icc 2 (m + 1), a k =
        a (m + 1) + ∑ k ∈ Finset.Icc 2 m, a k := by
      rw [hIcc1, Finset.sum_insert hnot]
    have h3 : ∑ n ∈ Finset.Icc 2 (m + 1 - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1)) =
        (∑ k ∈ Finset.Icc 2 m, a k) * (g m - g (m + 1)) +
          ∑ n ∈ Finset.Icc 2 (m - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1)) := by
      rw [Nat.add_sub_cancel]
      conv_lhs => rw [hIcc2, Finset.sum_insert hnot2]
    rw [h1, ih, h2, h3]
    ring

/-- Mean-value bound on `g(t) = t^{-1/2 - i α}` over `[n, n+1]`. -/
private lemma norm_cpow_step_le (α : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    ‖((n : ℂ) ^ (-(1 : ℂ) / 2 - Complex.I * (α : ℂ))) -
      (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ) / 2 - Complex.I * (α : ℂ)))‖ ≤
      (1 + |α|) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
  let s : ℂ := -(1 : ℂ) / 2 - Complex.I * (α : ℂ)
  let f : ℝ → ℂ := fun t => Complex.exp (s * (Real.log t : ℂ))
  have hfn : f (n : ℝ) = (n : ℂ) ^ s := by
    rw [complex_nat_cpow_eq_exp n (by omega) s]; simp [f, mul_comm]
  have hfn1 : f ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℂ) ^ s := by
    rw [complex_nat_cpow_eq_exp (n + 1) (by omega) s]; simp [f, mul_comm]
  rw [← hfn, ← hfn1]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hderiv : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt f (s * ((t⁻¹ : ℝ) : ℂ) * f t) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    have hlog : HasDerivAt (fun x : ℝ => (Real.log x : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
      (Real.hasDerivAt_log ht_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun x : ℝ => s * (Real.log x : ℂ)) (s * ((t⁻¹ : ℝ) : ℂ)) t :=
      hlog.const_mul s
    simpa [f, mul_comm, mul_left_comm, mul_assoc] using hmul.cexp
  have hbound : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      ‖s * ((t⁻¹ : ℝ) : ℂ) * f t‖ ≤ (1 + |α|) * (n : ℝ) ^ (-(3 : ℝ) / 2) := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hn_pos ht.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht_pos.le)]
    have hs_norm : ‖s‖ ≤ 1 + |α| := by
      have hs_eq : s = (-(1 : ℂ) / 2) + (-(Complex.I * (α : ℂ))) := by simp [s]; ring
      calc ‖s‖ = ‖(-(1 : ℂ) / 2) + (-(Complex.I * (α : ℂ)))‖ := by rw [hs_eq]
        _ ≤ ‖-(1 : ℂ) / 2‖ + ‖-(Complex.I * (α : ℂ))‖ := norm_add_le _ _
        _ = 1 / 2 + |α| := by simp [Complex.norm_real]
        _ ≤ 1 + |α| := by linarith
    have hf_norm : ‖f t‖ = t ^ (-(1 : ℝ) / 2) := by
      simp only [f, Complex.norm_exp]
      have hre : (s * (Real.log t : ℂ)).re = (-(1 : ℝ) / 2) * Real.log t := by simp [s]
      rw [hre, Real.rpow_def_of_pos ht_pos, mul_comm]
    rw [hf_norm]
    have ht_inv : t⁻¹ * t ^ (-(1 : ℝ) / 2) = t ^ (-(3 : ℝ) / 2) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; norm_num
    rw [mul_assoc, ht_inv]
    have hrpow_le : t ^ (-(3 : ℝ) / 2) ≤ (n : ℝ) ^ (-(3 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hn_pos ht.1 (by norm_num)
    exact mul_le_mul hs_norm hrpow_le (Real.rpow_nonneg ht_pos.le _) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => s * ((t⁻¹ : ℝ) : ℂ) * f t)
    (s := Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ))
    (C := (1 + |α|) * (n : ℝ) ^ (-(3 : ℝ) / 2))
    (fun t ht => (hderiv t ht).hasDerivWithinAt)
    hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  have hdist : ‖((n + 1 : ℕ) : ℝ) - (n : ℝ)‖ = 1 := by
    push_cast
    have : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rw [this, norm_one]
  rw [hdist, mul_one] at hmvt
  simpa [norm_sub_rev] using hmvt

/-- Elementary harmonic bound `∑_{n=2}^N 1/n ≤ log N`. -/
private lemma harmonic_Icc_le_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 2 N, ((n : ℝ)⁻¹) ≤ Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 2 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m + 1)
    have hstep : (((m + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
      have hpos_div : 0 < ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := div_pos hm_pos hm1_pos
      have hlog_le := Real.log_le_sub_one_of_pos hpos_div
      have hlog_inv : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
          -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_inv]
      have hdiff : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (((m + 1 : ℕ) : ℝ)⁻¹) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Polynomial growth of `S_α(X)` from Chen's `(12.1)` via discrete summation by parts. -/
private lemma norm_expPartialSum_le (d : ChenAnalyticInput) (α X : ℝ) (hX : 0 ≤ X) :
    ‖expPartialSum d.P d.b α X‖ ≤ 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3 := by
  let N := Nat.floor (Real.exp X)
  by_cases hN2 : N < 2
  · have hempty : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    have hzero : expPartialSum d.P d.b α X = 0 := by
      unfold expPartialSum
      change ∑ n ∈ Finset.Icc 2 N, _ = 0
      rw [hempty, Finset.sum_empty]
    rw [hzero, norm_zero]
    have hCU : 0 < d.C_U := d.hC_U_pos
    have h1 : 0 ≤ 1 + |α| := by positivity
    have h2 : 0 ≤ (1 + X) ^ 3 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCU.le) h1) h2
  · have hN2' : 2 ≤ N := le_of_not_gt hN2
    let a : ℕ → ℂ := fun n => (primePowerWeight d.P n : ℂ) * d.b n
    let g : ℕ → ℂ := fun n => (n : ℂ) ^ (-(1 : ℂ) / 2 - Complex.I * (α : ℂ))
    have hterm : ∀ n ∈ Finset.Icc 2 N,
        fejerCoeff d.P d.b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) =
          a n * g n := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hgn : g n = (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
        simp only [g, complex_nat_cpow_eq_exp n (by omega)]
        have hsplit : (Real.log (n : ℝ) : ℂ) * (-(1 : ℂ) / 2 - Complex.I * (α : ℂ)) =
            ((-(Real.log (n : ℝ) * (1 / 2)) : ℝ) : ℂ) +
              (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) := by push_cast; ring
        rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
          Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
      simp only [fejerCoeff, a, hgn]
      push_cast; ring
    have hsum_eq : expPartialSum d.P d.b α X = ∑ n ∈ Finset.Icc 2 N, a n * g n :=
      Finset.sum_congr rfl hterm
    rw [hsum_eq, sum_by_parts_Icc a g N hN2']
    have hA_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 2 k, a j = primePowerSum d.P d.b (k : ℝ) := by
      intro k; simp [primePowerSum, a, Nat.floor_natCast]
    have hN_le_exp : (N : ℝ) ≤ Real.exp X := Nat.floor_le (Real.exp_nonneg X)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 1 + X := by
      have h1 : 2 * (N : ℝ) ≤ Real.exp (1 + X) := by
        calc 2 * (N : ℝ) ≤ 2 * Real.exp X := by linarith
          _ ≤ Real.exp 1 * Real.exp X := by gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
          _ = Real.exp (1 + X) := (Real.exp_add 1 X).symm
      calc Real.log (2 * (N : ℝ))
          ≤ Real.log (Real.exp (1 + X)) := Real.log_le_log (by positivity) h1
        _ = 1 + X := Real.log_exp _
    have hgN_norm : ‖g N‖ = (Real.sqrt (N : ℝ))⁻¹ := by
      simp only [g, norm_nat_cpow_eq_rpow N (by omega)]
      have hre : (-(1 : ℂ) / 2 - Complex.I * (α : ℂ)).re = -((1 : ℝ) / 2) := by simp; ring
      rw [hre, Real.rpow_neg (Nat.cast_nonneg N), Real.sqrt_eq_rpow]
    have hbdry : ‖(∑ k ∈ Finset.Icc 2 N, a k) * g N‖ ≤ d.C_U * (1 + X) ^ 2 := by
      rw [norm_mul, hA_eq N, hgN_norm]
      have hps := d.h_prime_sum (N : ℝ) (by exact_mod_cast hN2')
      have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
      have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := by
        have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2'
        exact Real.log_nonneg (by linarith)
      have hCU : 0 < d.C_U := d.hC_U_pos
      calc ‖primePowerSum d.P d.b (N : ℝ)‖ * (Real.sqrt (N : ℝ))⁻¹
          ≤ (d.C_U * Real.sqrt (N : ℝ) * (Real.log (2 * (N : ℝ))) ^ 2) * (Real.sqrt (N : ℝ))⁻¹ := by
            gcongr
        _ = d.C_U * (Real.log (2 * (N : ℝ))) ^ 2 := by field_simp [hsqrt_pos.ne']
        _ ≤ d.C_U * (1 + X) ^ 2 := by gcongr
    have hinner : ‖∑ n ∈ Finset.Icc 2 (N - 1),
        (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1))‖ ≤
        d.C_U * (1 + |α|) * (1 + X) ^ 3 := by
      have hCU : 0 < d.C_U := d.hC_U_pos
      calc ‖∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1))‖
          ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
              ‖(∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1))‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
              (d.C_U * (1 + |α|) * (1 + X) ^ 2) * ((n : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnN : n ≤ N := le_trans (Finset.mem_Icc.mp hn).2 (Nat.sub_le N 1)
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            rw [norm_mul, hA_eq n]
            have h1 := d.h_prime_sum (n : ℝ) (by exact_mod_cast hn2)
            have h2 := norm_cpow_step_le α n hn2
            have hlog_n : Real.log (2 * (n : ℝ)) ≤ 1 + X := by
              have hleN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
              calc Real.log (2 * (n : ℝ))
                  ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by positivity) (by linarith)
                _ ≤ 1 + X := hlog2N
            have hlog_nn : 0 ≤ Real.log (2 * (n : ℝ)) := by
              have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
              exact Real.log_nonneg (by linarith)
            have hpow_simp : Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2) = (n : ℝ)⁻¹ := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos,
                show (1 : ℝ) / 2 + -(3 : ℝ) / 2 = -1 by ring, Real.rpow_neg_one]
            calc ‖primePowerSum d.P d.b (n : ℝ)‖ * ‖g n - g (n + 1)‖
                ≤ (d.C_U * Real.sqrt (n : ℝ) * (Real.log (2 * (n : ℝ))) ^ 2) *
                    ((1 + |α|) * (n : ℝ) ^ (-(3 : ℝ) / 2)) :=
                  mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
              _ = d.C_U * (1 + |α|) * (Real.log (2 * (n : ℝ))) ^ 2 *
                    (Real.sqrt (n : ℝ) * (n : ℝ) ^ (-(3 : ℝ) / 2)) := by ring
              _ = d.C_U * (1 + |α|) * (Real.log (2 * (n : ℝ))) ^ 2 * (n : ℝ)⁻¹ := by
                  rw [hpow_simp]
              _ ≤ d.C_U * (1 + |α|) * (1 + X) ^ 2 * (n : ℝ)⁻¹ := by gcongr
        _ = (d.C_U * (1 + |α|) * (1 + X) ^ 2) * ∑ n ∈ Finset.Icc 2 (N - 1), ((n : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
        _ ≤ (d.C_U * (1 + |α|) * (1 + X) ^ 2) * (1 + X) := by
            have hsum_le : ∑ n ∈ Finset.Icc 2 (N - 1), ((n : ℝ)⁻¹) ≤ 1 + X := by
              calc ∑ n ∈ Finset.Icc 2 (N - 1), ((n : ℝ)⁻¹)
                  ≤ ∑ n ∈ Finset.Icc 2 N, ((n : ℝ)⁻¹) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le N 1))
                      (fun _ _ _ => by positivity)
                _ ≤ Real.log (N : ℝ) := harmonic_Icc_le_log N (by omega)
                _ ≤ Real.log (Real.exp X) := Real.log_le_log hN_pos hN_le_exp
                _ = X := Real.log_exp X
                _ ≤ 1 + X := by linarith
            gcongr
        _ = d.C_U * (1 + |α|) * (1 + X) ^ 3 := by ring
    calc ‖(∑ k ∈ Finset.Icc 2 N, a k) * g N +
            ∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1))‖
        ≤ ‖(∑ k ∈ Finset.Icc 2 N, a k) * g N‖ +
            ‖∑ n ∈ Finset.Icc 2 (N - 1), (∑ k ∈ Finset.Icc 2 n, a k) * (g n - g (n + 1))‖ :=
          norm_add_le _ _
      _ ≤ d.C_U * (1 + X) ^ 2 + d.C_U * (1 + |α|) * (1 + X) ^ 3 := add_le_add hbdry hinner
      _ ≤ d.C_U * (1 + |α|) * (1 + X) ^ 3 + d.C_U * (1 + |α|) * (1 + X) ^ 3 := by
          have hpow : (1 + X) ^ 2 ≤ (1 + X) ^ 3 := by
            have h1X : 1 ≤ 1 + X := by linarith
            have hsq : 0 ≤ (1 + X) ^ 2 := by positivity
            calc (1 + X) ^ 2 = (1 + X) ^ 2 * 1 := (mul_one _).symm
              _ ≤ (1 + X) ^ 2 * (1 + X) := mul_le_mul_of_nonneg_left h1X hsq
              _ = (1 + X) ^ 3 := by ring
          have hα1 : (1 : ℝ) ≤ 1 + |α| := by linarith [abs_nonneg α]
          have hCU : 0 < d.C_U := d.hC_U_pos
          have h1 : d.C_U * (1 + X) ^ 2 ≤ d.C_U * (1 + |α|) * (1 + X) ^ 3 := by
            calc d.C_U * (1 + X) ^ 2
                ≤ d.C_U * (1 + X) ^ 3 := mul_le_mul_of_nonneg_left hpow hCU.le
              _ = d.C_U * 1 * (1 + X) ^ 3 := by ring
              _ ≤ d.C_U * (1 + |α|) * (1 + X) ^ 3 := by
                  have h3nn : 0 ≤ (1 + X) ^ 3 := by positivity
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα1 hCU.le) h3nn
          linarith
      _ = 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3 := by ring

/-- Integral identity `P_α(X) = ∫ y in (0..X), S_α(y)` and resulting degree-4 polynomial bound. -/
private lemma norm_fejerSum_le (d : ChenAnalyticInput) (α X : ℝ) (hX : 0 ≤ X) :
    ‖fejerSum d.P d.b α X‖ ≤ 2 * d.C_U * (1 + |α|) * (1 + X) ^ 4 := by
  let N := Nat.floor (Real.exp X)
  have hS_eq : ∀ y ∈ Set.Icc (0 : ℝ) X,
      expPartialSum d.P d.b α y =
        ∑ n ∈ Finset.Icc 2 N,
          Set.indicator (Set.Ici (Real.log (n : ℝ)))
            (fun _ => fejerCoeff d.P d.b n *
              Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))) y := by
    intro y hy
    unfold expPartialSum
    have hfl_le : Nat.floor (Real.exp y) ≤ N := Nat.floor_mono (Real.exp_le_exp.mpr hy.2)
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hfl_le)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := (Finset.mem_Icc.mp hn).1; exact_mod_cast (by omega : 0 < n)
      have hn_le : (n : ℝ) ≤ Real.exp y :=
        (Nat.le_floor_iff (Real.exp_nonneg y)).mp (Finset.mem_Icc.mp hn).2
      have hlog_le : Real.log (n : ℝ) ≤ y := by
        rw [← Real.log_exp y]; exact Real.log_le_log hn_pos hn_le
      simp [Set.indicator_of_mem (Set.mem_Ici.mpr hlog_le)]
    · intro n hn hnot
      have hgt : Nat.floor (Real.exp y) < n := by
        have h1 := (Finset.mem_Icc.mp hn).1
        by_contra hle
        exact hnot (Finset.mem_Icc.mpr ⟨h1, le_of_not_gt hle⟩)
      have hy_lt : y < Real.log (n : ℝ) := by
        rw [← Real.log_exp y]
        exact Real.log_lt_log (Real.exp_pos y) ((Nat.floor_lt (Real.exp_nonneg y)).mp hgt)
      simp [Set.indicator_of_notMem (by simp; linarith : y ∉ Set.Ici (Real.log (n : ℝ)))]
  have hint_term : ∀ n ∈ Finset.Icc 2 N,
      IntervalIntegrable
        (Set.indicator (Set.Ici (Real.log (n : ℝ)))
          (fun _ => fejerCoeff d.P d.b n *
            Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))))
        volume 0 X ∧
      (∫ y in (0 : ℝ)..X,
        Set.indicator (Set.Ici (Real.log (n : ℝ)))
          (fun _ => fejerCoeff d.P d.b n *
            Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))) y) =
        fejerCoeff d.P d.b n *
          Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          ((X - Real.log (n : ℝ) : ℝ) : ℂ) := by
    intro n hn
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ Real.exp X :=
      (Nat.le_floor_iff (Real.exp_nonneg X)).mp (Finset.mem_Icc.mp hn).2
    have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_le : Real.log (n : ℝ) ≤ X := by
      rw [← Real.log_exp X]; exact Real.log_le_log hn_pos hn_le
    let c : ℂ := fejerCoeff d.P d.b n *
      Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))
    have hint1 : IntervalIntegrable (Set.indicator (Set.Ici (Real.log (n : ℝ))) (fun _ => c))
        volume 0 X := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hX]
      exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ici
    refine ⟨hint1, ?_⟩
    rw [intervalIntegral.integral_of_le hX,
      MeasureTheory.setIntegral_indicator measurableSet_Ici,
      MeasureTheory.setIntegral_const]
    have hinter : Set.Ioc (0 : ℝ) X ∩ Set.Ici (Real.log (n : ℝ)) =
        Set.Icc (Real.log (n : ℝ)) X \ {0} := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_sdiff,
        Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h3, h2⟩, h1.ne'⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hpos : 0 < y := lt_of_le_of_ne (le_trans hlog_nonneg h1) (Ne.symm h3)
        exact ⟨⟨hpos, h2⟩, h1⟩
    have hmeas : volume.real (Set.Ioc (0 : ℝ) X ∩ Set.Ici (Real.log (n : ℝ))) =
        X - Real.log (n : ℝ) := by
      rw [hinter, Measure.real_def, measure_sdiff_null (measure_singleton 0), Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlog_le)]
    rw [hmeas, Complex.real_smul, mul_comm]
  have hP_eq : fejerSum d.P d.b α X = ∫ y in (0 : ℝ)..X, expPartialSum d.P d.b α y := by
    have hcongr : ∫ y in (0 : ℝ)..X, expPartialSum d.P d.b α y =
        ∫ y in (0 : ℝ)..X, ∑ n ∈ Finset.Icc 2 N,
          Set.indicator (Set.Ici (Real.log (n : ℝ)))
            (fun _ => fejerCoeff d.P d.b n *
              Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ))) y := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hX] at hy
      exact hS_eq y hy
    rw [hcongr, intervalIntegral.integral_finsetSum (fun n hn => (hint_term n hn).1)]
    exact (Finset.sum_congr rfl fun n hn => (hint_term n hn).2).symm
  rw [hP_eq]
  have hCU : 0 < d.C_U := d.hC_U_pos
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := X) (f := expPartialSum d.P d.b α)
    (C := 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3)
    (fun y hy => by
      rw [Set.uIoc_of_le hX] at hy
      have hy_le : 1 + y ≤ 1 + X := by linarith [hy.2]
      have hy_nn : 0 ≤ 1 + y := by linarith [hy.1]
      calc ‖expPartialSum d.P d.b α y‖
          ≤ 2 * d.C_U * (1 + |α|) * (1 + y) ^ 3 := norm_expPartialSum_le d α y hy.1.le
        _ ≤ 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3 := by gcongr)
  rw [sub_zero, abs_of_nonneg hX] at hnorm_le
  calc ‖∫ y in (0 : ℝ)..X, expPartialSum d.P d.b α y‖
      ≤ 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3 * X := hnorm_le
    _ ≤ 2 * d.C_U * (1 + |α|) * (1 + X) ^ 3 * (1 + X) := by gcongr; linarith
    _ = 2 * d.C_U * (1 + |α|) * (1 + X) ^ 4 := by ring

/-! ### Step 2 of Proposition 2.4: Laplace transform, Fubini, and identity theorem -/

private lemma integrableOn_rpow_mul_exp_neg (p δ : ℝ) (hp : 0 ≤ p) (hδ : 0 < δ) :
    IntegrableOn (fun X : ℝ => (1 + X) ^ p * Real.exp (-δ * X)) (Set.Ioi 0) volume := by
  have hcont : ContinuousOn (fun X : ℝ => (1 + X) ^ p * Real.exp (-δ * X)) (Set.Ici 0) := by
    refine ContinuousOn.mul ?_ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
    intro x hx; left; linarith [Set.mem_Ici.mp hx]
  have h1 : IntegrableOn (fun X : ℝ => (1 + X) ^ p * Real.exp (-δ * X)) (Set.Ioc 0 1) volume :=
    (hcont.mono (fun _ hx => hx.1)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun X : ℝ => (1 + X) ^ p * Real.exp (-δ * X)) (Set.Ioi 1) volume := by
    have hdom0 := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := p) (b := δ)
      (by linarith) zero_lt_one hδ
    have hdom : IntegrableOn (fun X : ℝ => X ^ p * Real.exp (-δ * X)) (Set.Ioi 0) volume := by
      refine hdom0.congr_fun (fun X hX => ?_) measurableSet_Ioi
      simp [Real.rpow_one]
    have hdom' : IntegrableOn (fun X : ℝ => (2 : ℝ) ^ p * (X ^ p * Real.exp (-δ * X))) (Set.Ioi 1) volume :=
      (hdom.mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1))).const_mul _
    refine hdom'.mono' ((hcont.mono (Set.Ioi_subset_Ici (by norm_num : (0 : ℝ) ≤ 1))).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hX1 : (1 : ℝ) < X := hX
    have hnonneg : 0 ≤ (1 + X) ^ p * Real.exp (-δ * X) := by positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hle : (1 + X) ^ p ≤ (2 * X) ^ p :=
      Real.rpow_le_rpow (by linarith) (by linarith) hp
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hle
    calc (1 + X) ^ p * Real.exp (-δ * X)
        ≤ (2 ^ p * X ^ p) * Real.exp (-δ * X) := by gcongr
      _ = 2 ^ p * (X ^ p * Real.exp (-δ * X)) := by ring
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ 1; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h1, _⟩ | h2); exact h1; linarith
  rw [hunion]
  exact h1.union h2

/-- Exact Laplace transform of the ramp `max 0 (X - l)`:
`∫_{X > 0} exp(-z X) max(0, X - l) dX = exp(-z l) / z^2` for `l ≥ 0` and `Re z > 0`. -/
private lemma laplace_ramp_integral (l : ℝ) (hl : 0 ≤ l) (z : ℂ) (hz : 0 < z.re) :
    ∫ X in Set.Ioi (0 : ℝ),
      Complex.exp (-z * (X : ℂ)) * ((max 0 (X - l) : ℝ) : ℂ) =
      Complex.exp (-z * (l : ℂ)) / z ^ 2 := by
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 l ∪ Set.Ioi l := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro hx; by_cases h : x ≤ l; exact Or.inl ⟨hx, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨h1, _⟩ | h2); exact h1; linarith
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) l) (Set.Ioi l) := Set.Ioc_disjoint_Ioi_same
  let f : ℝ → ℂ := fun X => Complex.exp (-z * (X : ℂ)) * ((max 0 (X - l) : ℝ) : ℂ)
  have hf_zero : ∀ X ∈ Set.Ioc (0 : ℝ) l, f X = 0 := by
    intro X hX; simp [f, max_eq_left (sub_nonpos.mpr hX.2)]
  have hf_int_right : IntegrableOn f (Set.Ioi l) volume := by
    have hdom := (integrableOn_rpow_mul_exp_neg 1 z.re (by norm_num) hz).mono_set
      (Set.Ioi_subset_Ioi hl)
    refine hdom.mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul ?_
      exact Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      have hXl : l < X := hX
      simp only [f, norm_mul, Complex.norm_exp, Complex.norm_real]
      have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
      rw [hre, max_eq_right (sub_nonneg.mpr hXl.le), Real.norm_of_nonneg (sub_nonneg.mpr hXl.le),
        Real.rpow_one]
      have hsub : X - l ≤ 1 + X := by linarith
      calc Real.exp (-z.re * X) * (X - l)
          ≤ Real.exp (-z.re * X) * (1 + X) := by gcongr
        _ = (1 + X) * Real.exp (-z.re * X) := mul_comm _ _
  have hf_int_left : IntegrableOn f (Set.Ioc 0 l) volume := by
    refine (integrableOn_zero (μ := volume) (s := Set.Ioc (0 : ℝ) l)).congr_fun ?_ measurableSet_Ioc
    intro X hX; exact (hf_zero X hX).symm
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hf_int_left hf_int_right]
  have hzero_int : ∫ X in Set.Ioc (0 : ℝ) l, f X = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hf_zero
  rw [hzero_int, zero_add]
  have hcongr : ∫ X in Set.Ioi l, f X =
      ∫ X in Set.Ioi l, Complex.exp (-z * (X : ℂ)) * (((X - l : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
    simp [f, max_eq_right (sub_nonneg.mpr (le_of_lt hX))]
  rw [hcongr]
  let F : ℝ → ℂ := fun X =>
    -((((X - l : ℝ) : ℂ) / z + 1 / z ^ 2) * Complex.exp (-z * (X : ℂ)))
  have hderiv : ∀ X ∈ Set.Ioi l,
      HasDerivAt F (Complex.exp (-z * (X : ℂ)) * (((X - l : ℝ) : ℂ))) X := by
    intro X _
    have h1 : HasDerivAt (fun t : ℝ => (((t - l : ℝ) : ℂ) / z + 1 / z ^ 2)) (1 / z) X := by
      have hsub : HasDerivAt (fun t : ℝ => ((t - l : ℝ) : ℂ)) 1 X := by
        simpa using ((hasDerivAt_id X).sub_const l).ofReal_comp
      simpa using (hsub.div_const z).add_const (1 / z ^ 2)
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-z * (t : ℂ)))
        (Complex.exp (-z * (X : ℂ)) * (-z)) X := by
      have hm : HasDerivAt (fun t : ℝ => -z * (t : ℂ)) (-z) X := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := X)).const_mul (-z)
      simpa [mul_comm] using hm.cexp
    have hprod := (h1.mul h2).neg
    convert hprod using 1
    field_simp [hz_ne]
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ X : ℝ in atTop,
        ‖F X‖ ≤ (‖(1 : ℂ) / z‖ * X + (‖(l : ℂ) / z‖ + ‖(1 : ℂ) / z ^ 2‖)) *
          Real.exp (-z.re * X) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
      simp only [F, norm_neg, norm_mul, Complex.norm_exp]
      have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
      rw [hre]
      gcongr
      have hsplit2 : ((X - l : ℝ) : ℂ) / z + 1 / z ^ 2 =
          (1 / z) * (X : ℂ) + (-(l : ℂ) / z + 1 / z ^ 2) := by push_cast; ring
      rw [hsplit2]
      have htri1 := norm_add_le ((1 / z) * (X : ℂ)) (-(l : ℂ) / z + 1 / z ^ 2)
      have htri2 := norm_add_le (-(l : ℂ) / z) (1 / z ^ 2)
      have hneg_norm : ‖-(l : ℂ) / z‖ = ‖(l : ℂ) / z‖ := by rw [neg_div, norm_neg]
      have hmul_norm : ‖(1 / z) * (X : ℂ)‖ = ‖(1 : ℂ) / z‖ * X := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hX]
      linarith
    have hlim1 : Tendsto (fun X : ℝ => X * Real.exp (-z.re * X)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hcomp := h.comp (tendsto_id.const_mul_atTop hz)
      have heq : (fun X : ℝ => X * Real.exp (-z.re * X)) =
          fun X : ℝ => z.re⁻¹ * ((z.re * X) ^ 1 * Real.exp (-(z.re * X))) := by
        ext X; field_simp [hz.ne']
      rw [heq]
      simpa using hcomp.const_mul (z.re⁻¹)
    have hlim2 : Tendsto (fun X : ℝ => Real.exp (-z.re * X)) atTop (𝓝 0) := by
      have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hz)
      simpa [Function.comp_def, neg_mul] using hcomp
    have hlim : Tendsto (fun X : ℝ =>
        (‖(1 : ℂ) / z‖ * X + (‖(l : ℂ) / z‖ + ‖(1 : ℂ) / z ^ 2‖)) *
          Real.exp (-z.re * X)) atTop (𝓝 0) := by
      have heq : (fun X : ℝ =>
          (‖(1 : ℂ) / z‖ * X + (‖(l : ℂ) / z‖ + ‖(1 : ℂ) / z ^ 2‖)) *
            Real.exp (-z.re * X)) =
          fun X : ℝ => ‖(1 : ℂ) / z‖ * (X * Real.exp (-z.re * X)) +
            (‖(l : ℂ) / z‖ + ‖(1 : ℂ) / z ^ 2‖) * Real.exp (-z.re * X) := by
        ext X; ring
      rw [heq]
      simpa using (hlim1.const_mul _).add (hlim2.const_mul _)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
  have hf_int_right' : IntegrableOn
      (fun X : ℝ => Complex.exp (-z * (X : ℂ)) * (((X - l : ℝ) : ℂ))) (Set.Ioi l) volume := by
    refine hf_int_right.congr_fun (fun X hX => ?_) measurableSet_Ioi
    simp [f, max_eq_right (sub_nonneg.mpr (le_of_lt hX))]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
    (a := l) (f := F) (f' := fun X => Complex.exp (-z * (X : ℂ)) * (((X - l : ℝ) : ℂ)))
    (m := 0)
    (Continuous.continuousWithinAt (by
      refine Continuous.neg (Continuous.mul ?_ ?_)
      · exact ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).div_const z).add continuous_const
      · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    hderiv hf_int_right' htend
  rw [hftc]
  simp only [F, sub_self, Complex.ofReal_zero, zero_div, zero_add, sub_neg_eq_add]
  ring

/-- Holomorphy of the Laplace transform `G_α(z) = z^2 ∫_0^∞ e^{-zX} P_α(X) dX` on `Re z > 0`. -/
private lemma differentiableOn_laplace (d : ChenAnalyticInput) (α : ℝ) :
    DifferentiableOn ℂ
      (fun z : ℂ => z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X)
      {z : ℂ | 0 < z.re} := by
  refine (differentiableOn_pow 2).mul ?_
  intro z₀ hz₀
  have hre₀ : 0 < z₀.re := hz₀
  let r : ℝ := z₀.re / 2
  have hr : 0 < r := half_pos hre₀
  let K : ℝ := 2 * d.C_U * (1 + |α|)
  have hK : 0 ≤ K := by have := d.hC_U_pos; positivity
  let bound : ℝ → ℝ := fun X => K * ((1 + X) ^ (5 : ℝ) * Real.exp (-r * X))
  have hbound_int : IntegrableOn bound (Set.Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_neg 5 r (by norm_num) hr).const_mul K
  have hmeas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun X : ℝ => Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X)
        (volume.restrict (Set.Ioi 0)) := by
    refine Eventually.of_forall fun z => ?_
    exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (continuous_fejerSum d.P d.b α)).aestronglyMeasurable
  have hint0 : IntegrableOn (fun X : ℝ => Complex.exp (-z₀ * (X : ℂ)) * fejerSum d.P d.b α X)
      (Set.Ioi 0) volume := by
    have hdom := (integrableOn_rpow_mul_exp_neg 4 z₀.re (by norm_num) hre₀).const_mul K
    refine hdom.mono' (hmeas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    have hX0 : 0 ≤ X := le_of_lt hX
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z₀ * (X : ℂ)).re = -z₀.re * X := by simp
    rw [hre]
    have hP := norm_fejerSum_le d α X hX0
    have hpow4 : (1 + X) ^ (4 : ℝ) = (1 + X) ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast (1 + X) 4
    calc Real.exp (-z₀.re * X) * ‖fejerSum d.P d.b α X‖
        ≤ Real.exp (-z₀.re * X) * (K * (1 + X) ^ 4) := by gcongr
      _ = K * ((1 + X) ^ (4 : ℝ) * Real.exp (-z₀.re * X)) := by rw [hpow4]; ring
  have hmeas' : AEStronglyMeasurable
      (fun X : ℝ => -(X : ℂ) * Complex.exp (-z₀ * (X : ℂ)) * fejerSum d.P d.b α X)
      (volume.restrict (Set.Ioi 0)) := by
    exact (((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
      (continuous_fejerSum d.P d.b α)).aestronglyMeasurable
  have hderiv_bound : ∀ᵐ (X : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      ‖-(X : ℂ) * Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X‖ ≤ bound X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
    intro z hz
    have hX0 : 0 ≤ X := le_of_lt hX
    have hz_re : r ≤ z.re := by
      have hdist : |z.re - z₀.re| < r := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ = dist z z₀ := (dist_eq_norm z z₀).symm
          _ < r := Metric.mem_ball.mp hz
      have h1 := (abs_lt.mp hdist).1
      simp only [r] at h1 ⊢
      linarith
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hX0,
      Complex.norm_exp]
    have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
    rw [hre]
    have hexp_le : Real.exp (-z.re * X) ≤ Real.exp (-r * X) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hP := norm_fejerSum_le d α X hX0
    have hpow5 : (1 + X) ^ (5 : ℝ) = (1 + X) ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast (1 + X) 5
    calc X * Real.exp (-z.re * X) * ‖fejerSum d.P d.b α X‖
        ≤ (1 + X) * Real.exp (-r * X) * (K * (1 + X) ^ 4) := by gcongr; linarith
      _ = K * ((1 + X) ^ (5 : ℝ) * Real.exp (-r * X)) := by rw [hpow5]; ring
  have hdiff_pt : ∀ᵐ (X : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ => Complex.exp (-w * (X : ℂ)) * fejerSum d.P d.b α X)
        (-(X : ℂ) * Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X) z := by
    refine Eventually.of_forall fun X => fun z _ => ?_
    have h1 : HasDerivAt (fun w : ℂ => -w * (X : ℂ)) (-(X : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg).mul_const (X : ℂ)
    have h2 : HasDerivAt (fun w : ℂ => Complex.exp (-w * (X : ℂ)))
        (-(X : ℂ) * Complex.exp (-z * (X : ℂ))) z := by
      simpa [mul_comm] using h1.cexp
    exact h2.mul_const _
  have hhasDeriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds z₀ hr) hmeas hint0 hmeas' hderiv_bound hbound_int hdiff_pt).2
  exact hhasDeriv.differentiableAt.differentiableWithinAt

/-- Summability of `(log n) * n^{-σ}` for `σ > 1`. -/
private lemma summable_log_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if 2 ≤ n then Real.log (n : ℝ) * (n : ℝ) ^ (-σ) else 0) := by
  let δ : ℝ := (σ - 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hσ' : 1 < σ - δ := by simp only [δ]; linarith
  have hp : Summable (fun n : ℕ => ((1 / δ) * (n : ℝ) ^ (-(σ - δ)))) :=
    (Real.summable_nat_rpow_inv.mpr hσ').mul_left (1 / δ) |>.congr fun n => by
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hp
  · split_ifs with hn
    · exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    · exact le_rfl
  · split_ifs with hn
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_le : Real.log (n : ℝ) ≤ (1 / δ) * (n : ℝ) ^ δ := by
        have h := Real.add_one_le_exp (δ * Real.log (n : ℝ))
        have h1 : δ * Real.log (n : ℝ) ≤ (n : ℝ) ^ δ := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) δ]
          linarith
        have h2 := (le_div_iff₀' hδ).mpr h1
        simpa [div_eq_mul_inv, one_div, mul_comm] using h2
      calc Real.log (n : ℝ) * (n : ℝ) ^ (-σ)
          ≤ ((1 / δ) * (n : ℝ) ^ δ) * (n : ℝ) ^ (-σ) := by gcongr
        _ = (1 / δ) * ((n : ℝ) ^ δ * (n : ℝ) ^ (-σ)) := by ring
        _ = (1 / δ) * (n : ℝ) ^ (-(σ - δ)) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    · positivity

/-- Fubini identity on `Re z > 1/2`: `G_α(z) = ∑_{n ≥ 2} w_n b_n n^{-(1/2 + z + i α)}`. -/
private lemma laplace_eq_tsum_of_half_lt (d : ChenAnalyticInput) (α : ℝ) (z : ℂ)
    (hz : (1 : ℝ) / 2 < z.re) :
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X =
      ∑' n : ℕ, if 2 ≤ n then
        (primePowerWeight d.P n : ℂ) * d.b n *
          (n : ℂ) ^ (-((1 : ℂ) / 2 + z + Complex.I * (α : ℂ)))
      else 0 := by
  have hz_pos : 0 < z.re := by linarith
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_pos; simp at hz_pos
  let fn : ℕ → ℝ → ℂ := fun n X =>
    if 2 ≤ n then
      fejerCoeff d.P d.b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
        (Complex.exp (-z * (X : ℂ)) * ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ))
    else 0
  have hpoint : ∀ X ∈ Set.Ioi (0 : ℝ),
      Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X = ∑' n : ℕ, fn n X := by
    intro X _
    let M := Nat.floor (Real.exp X)
    rw [fejerSum_eq_sum_max d.P d.b α X M le_rfl, Finset.mul_sum]
    rw [tsum_eq_sum (s := Finset.Icc 2 M)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      simp only [fn, hn2, ↓reduceIte]
      ring
    · intro n hn
      by_cases hn2 : 2 ≤ n
      · have hgt : M < n := by
          by_contra hle
          exact hn (Finset.mem_Icc.mpr ⟨hn2, le_of_not_gt hle⟩)
        have hX_lt : X < Real.log (n : ℝ) := by
          rw [← Real.log_exp X]
          exact Real.log_lt_log (Real.exp_pos X) ((Nat.floor_lt (Real.exp_nonneg X)).mp hgt)
        simp [fn, hn2, max_eq_left (by linarith : X - Real.log (n : ℝ) ≤ 0)]
      · simp [fn, hn2]
  have hfn_int : ∀ n : ℕ, IntegrableOn (fn n) (Set.Ioi 0) volume := by
    intro n
    by_cases hn2 : 2 ≤ n
    · simp only [fn, hn2, ↓reduceIte]
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hdom := (integrableOn_rpow_mul_exp_neg 1 z.re (by norm_num) hz_pos)
      refine (hdom.mono' ?_ ?_).const_mul _
      · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        rw [norm_mul, Complex.norm_exp, Complex.norm_real]
        have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
        rw [hre, Real.norm_of_nonneg (le_max_left _ _), Real.rpow_one]
        have hmax : max 0 (X - Real.log (n : ℝ)) ≤ 1 + X :=
          max_le (by linarith [Set.mem_Ioi.mp hX]) (by linarith)
        calc Real.exp (-z.re * X) * max 0 (X - Real.log (n : ℝ))
            ≤ Real.exp (-z.re * X) * (1 + X) := by gcongr
          _ = (1 + X) * Real.exp (-z.re * X) := mul_comm _ _
    · simp [fn, hn2]
  have hfn_norm_int : ∀ n : ℕ,
      ∫ X in Set.Ioi (0 : ℝ), ‖fn n X‖ ≤
        if 2 ≤ n then
          (d.dimBound / z.re ^ 2) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + z.re)))
        else 0 := by
    intro n
    by_cases hn2 : 2 ≤ n
    · simp only [fn, hn2, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hnorm_fn : ∀ X : ℝ,
          ‖fejerCoeff d.P d.b n * Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
              (Complex.exp (-z * (X : ℂ)) * ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ))‖ =
            ‖fejerCoeff d.P d.b n‖ * (Real.exp (-z.re * X) * max 0 (X - Real.log (n : ℝ))) := by
        intro X
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real]
        have harg : -Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ) =
            -Complex.I * ((α * Real.log (n : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [harg, norm_exp_neg_I_mul_real, mul_one, Complex.norm_exp]
        have hre : (-z * (X : ℂ)).re = -z.re * X := by simp
        rw [hre, Real.norm_of_nonneg (le_max_left _ _)]
      simp_rw [hnorm_fn]
      rw [integral_const_mul]
      have hramp := laplace_ramp_integral (Real.log (n : ℝ)) hlog_nn (z.re : ℂ) (by simpa using hz_pos)
      have hreal_int : ∫ X in Set.Ioi (0 : ℝ),
          Real.exp (-z.re * X) * max 0 (X - Real.log (n : ℝ)) =
          Real.exp (-z.re * Real.log (n : ℝ)) / z.re ^ 2 := by
        have hre_eq := congrArg Complex.re hramp
        have hpush : (∫ X in Set.Ioi (0 : ℝ),
            Complex.exp (-(z.re : ℂ) * (X : ℂ)) * ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ)).re =
            ∫ X in Set.Ioi (0 : ℝ), Real.exp (-z.re * X) * max 0 (X - Real.log (n : ℝ)) := by
          have hint_real : IntegrableOn
              (fun X : ℝ => Complex.exp (-(z.re : ℂ) * (X : ℂ)) *
                ((max 0 (X - Real.log (n : ℝ)) : ℝ) : ℂ)) (Set.Ioi 0) volume := by
            have hdom := integrableOn_rpow_mul_exp_neg 1 z.re (by norm_num) hz_pos
            refine hdom.mono' ?_ ?_
            · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
                (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const)))).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
              rw [norm_mul, Complex.norm_exp, Complex.norm_real]
              have hre : (-(z.re : ℂ) * (X : ℂ)).re = -z.re * X := by simp
              rw [hre, Real.norm_of_nonneg (le_max_left _ _), Real.rpow_one]
              have hmax : max 0 (X - Real.log (n : ℝ)) ≤ 1 + X :=
                max_le (by linarith [Set.mem_Ioi.mp hX]) (by linarith)
              calc Real.exp (-z.re * X) * max 0 (X - Real.log (n : ℝ))
                  ≤ Real.exp (-z.re * X) * (1 + X) := by gcongr
                _ = (1 + X) * Real.exp (-z.re * X) := mul_comm _ _
          rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_real]
          refine setIntegral_congr_fun measurableSet_Ioi fun X _ => ?_
          simp only [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
            ← Complex.ofReal_exp, Complex.ofReal_re]
        rw [← hpush, hre_eq]
        rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_pow,
          ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hreal_int]
      have hcoeff_le : ‖fejerCoeff d.P d.b n‖ ≤ d.dimBound * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := by
        simp only [fejerCoeff, norm_mul, Complex.norm_real]
        have hw_nn : 0 ≤ primePowerWeight d.P n / Real.sqrt (n : ℝ) :=
          div_nonneg (primePowerWeight_nonneg d.P n) (Real.sqrt_nonneg _)
        rw [Real.norm_of_nonneg hw_nn]
        have h1 : primePowerWeight d.P n / Real.sqrt (n : ℝ) ≤
            Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [div_eq_mul_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg (Nat.cast_nonneg n),
            show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring]
          gcongr
          exact primePowerWeight_le_log d.P n hn2
        calc (primePowerWeight d.P n / Real.sqrt (n : ℝ)) * ‖d.b n‖
            ≤ (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) * d.dimBound :=
              mul_le_mul h1 (d.hb_bound n) (norm_nonneg _) (by positivity)
          _ = d.dimBound * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2)) := mul_comm _ _
      have hexp_eq : Real.exp (-z.re * Real.log (n : ℝ)) = (n : ℝ) ^ (-z.re) := by
        rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      rw [hexp_eq]
      calc ‖fejerCoeff d.P d.b n‖ * ((n : ℝ) ^ (-z.re) / z.re ^ 2)
          ≤ (d.dimBound * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 2))) *
              ((n : ℝ) ^ (-z.re) / z.re ^ 2) := by gcongr
        _ = (d.dimBound / z.re ^ 2) *
              (Real.log (n : ℝ) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (-z.re))) := by ring
        _ = (d.dimBound / z.re ^ 2) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + z.re))) := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    · simp [fn, hn2]
  have hsummable_norm : Summable (fun n : ℕ => ∫ X in Set.Ioi (0 : ℝ), ‖fn n X‖) := by
    have hmaj : Summable (fun n : ℕ =>
        if 2 ≤ n then (d.dimBound / z.re ^ 2) * (Real.log (n : ℝ) * (n : ℝ) ^ (-(1 / 2 + z.re)))
        else 0) := by
      have hbase := (summable_log_mul_rpow_neg (σ := 1 / 2 + z.re) (by linarith)).mul_left
        (d.dimBound / z.re ^ 2)
      refine hbase.congr fun n => ?_
      split_ifs <;> ring
    exact Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) hfn_norm_int hmaj
  have hcongr_int : ∫ X in Set.Ioi (0 : ℝ), Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X =
      ∫ X in Set.Ioi (0 : ℝ), ∑' n : ℕ, fn n X :=
    setIntegral_congr_fun measurableSet_Ioi hpoint
  have htsum_eq : ∫ X in Set.Ioi (0 : ℝ), ∑' n : ℕ, fn n X =
      ∑' n : ℕ, ∫ X in Set.Ioi (0 : ℝ), fn n X :=
    (integral_tsum_of_summable_integral_norm hfn_int hsummable_norm).symm
  rw [hcongr_int, htsum_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases hn2 : 2 ≤ n
  · simp only [fn, hn2, ↓reduceIte]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    rw [integral_const_mul, laplace_ramp_integral (Real.log (n : ℝ)) hlog_nn z hz_pos]
    have hcpow : (n : ℂ) ^ (-((1 : ℂ) / 2 + z + Complex.I * (α : ℂ))) =
        (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) *
          Complex.exp (-z * (Real.log (n : ℝ) : ℂ)) := by
      rw [complex_nat_cpow_eq_exp n (by omega)]
      have harg : (Real.log (n : ℝ) : ℂ) * (-((1 : ℂ) / 2 + z + Complex.I * (α : ℂ))) =
          ((-(Real.log (n : ℝ) * (1 / 2)) : ℝ) : ℂ) +
            (-Complex.I * (α : ℂ) * (Real.log (n : ℝ) : ℂ)) +
            (-z * (Real.log (n : ℝ) : ℂ)) := by push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg,
        Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
    rw [hcpow]
    simp only [fejerCoeff]
    push_cast
    field_simp [hz_ne]
  · simp [fn, hn2]

/-- Term-by-term differentiation of Chen's `(12.3)` on `Re u > 1`. -/
private lemma neg_logDeriv_F_eq_tsum (d : ChenAnalyticInput) (u₀ : ℂ) (hu₀ : 1 < u₀.re) :
    -deriv d.F u₀ / d.F u₀ =
      ∑' n : ℕ, if 2 ≤ n then
        (primePowerWeight d.P n : ℂ) * d.b n * (n : ℂ) ^ (-u₀)
      else 0 := by
  let σ : ℝ := (1 + u₀.re) / 2
  have hσ1 : 1 < σ := by simp only [σ]; linarith
  have hσu : σ < u₀.re := by simp only [σ]; linarith
  let t : Set ℂ := {u : ℂ | σ < u.re}
  have ht_open : IsOpen t := isOpen_lt continuous_const Complex.continuous_re
  have ht_pre : IsPreconnected t := isPreconnected_re_gt σ
  have hu₀_mem : u₀ ∈ t := hσu
  let g : ℕ → ℂ → ℂ := fun n u =>
    if 2 ≤ n then
      ((primePowerWeight d.P n / Real.log (n : ℝ) : ℝ) : ℂ) * d.b n * (n : ℂ) ^ (-u)
    else 0
  let g' : ℕ → ℂ → ℂ := fun n u =>
    if 2 ≤ n then
      -((primePowerWeight d.P n : ℂ) * d.b n * (n : ℂ) ^ (-u))
    else 0
  let bound : ℕ → ℝ := fun n =>
    if 2 ≤ n then d.dimBound * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) else 0
  have hbound_sum : Summable bound := by
    have hbase := (summable_log_mul_rpow_neg hσ1).mul_left d.dimBound
    refine hbase.congr fun n => ?_
    simp only [bound]; split_ifs <;> ring
  have hderiv_n : ∀ (n : ℕ) (u : ℂ), u ∈ t → HasDerivAt (g n) (g' n u) u := by
    intro n u _
    by_cases hn2 : 2 ≤ n
    · simp only [g, g', hn2, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hcpow : HasDerivAt (fun w : ℂ => (n : ℂ) ^ (-w))
          (-(Real.log (n : ℝ) : ℂ) * (n : ℂ) ^ (-u)) u := by
        have hfun : (fun w : ℂ => (n : ℂ) ^ (-w)) =
            fun w : ℂ => Complex.exp ((Real.log (n : ℝ) : ℂ) * (-w)) := by
          ext w; exact complex_nat_cpow_eq_exp n (by omega) (-w)
        rw [hfun]
        have h1 : HasDerivAt (fun w : ℂ => (Real.log (n : ℝ) : ℂ) * (-w))
            (-(Real.log (n : ℝ) : ℂ)) u := by
          simpa using (hasDerivAt_neg u).const_mul (Real.log (n : ℝ) : ℂ)
        have h2 := h1.cexp
        rw [← complex_nat_cpow_eq_exp n (by omega) (-u)] at h2
        convert h2 using 1; ring
      have hmul := hcpow.const_mul
        (((primePowerWeight d.P n / Real.log (n : ℝ) : ℝ) : ℂ) * d.b n)
      convert hmul using 1
      have hlog_ne : (Real.log (n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlog_pos.ne'
      rw [Complex.ofReal_div]
      field_simp [hlog_ne]
    · simp only [g, g', hn2, ↓reduceIte]
      exact hasDerivAt_const u 0
  have hbound_n : ∀ (n : ℕ) (u : ℂ), u ∈ t → ‖g' n u‖ ≤ bound n := by
    intro n u hu
    by_cases hn2 : 2 ≤ n
    · simp only [g', bound, hn2, ↓reduceIte]
      have hu_re : σ < u.re := hu
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (primePowerWeight_nonneg d.P n),
        norm_nat_cpow_eq_rpow n (by omega) (-u), Complex.neg_re]
      have h1 : primePowerWeight d.P n ≤ Real.log (n : ℝ) := primePowerWeight_le_log d.P n hn2
      have h2 : ‖d.b n‖ ≤ d.dimBound := d.hb_bound n
      have h3 : (n : ℝ) ^ (-u.re) ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have hdim_nn : 0 ≤ d.dimBound := d.hdim_nonneg
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      calc primePowerWeight d.P n * ‖d.b n‖ * (n : ℝ) ^ (-u.re)
          ≤ Real.log (n : ℝ) * d.dimBound * (n : ℝ) ^ (-σ) := by gcongr
        _ = d.dimBound * (Real.log (n : ℝ) * (n : ℝ) ^ (-σ)) := by ring
    · simp [g', bound, hn2]
  have hsum_u0 : Summable (fun n : ℕ => g n u₀) := by
    have hmaj : Summable (fun n : ℕ => d.dimBound * (n : ℝ) ^ (-σ)) :=
      (Real.summable_nat_rpow_inv.mpr hσ1).mul_left d.dimBound |>.congr fun n => by
        rw [Real.rpow_neg (Nat.cast_nonneg n)]
    refine Summable.of_norm_bounded hmaj fun n => ?_
    by_cases hn2 : 2 ≤ n
    · simp only [g, hn2, ↓reduceIte]
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [norm_mul, norm_mul, Complex.norm_real]
      have hw_nn : 0 ≤ primePowerWeight d.P n / Real.log (n : ℝ) :=
        div_nonneg (primePowerWeight_nonneg d.P n) hlog_pos.le
      rw [Real.norm_of_nonneg hw_nn, norm_nat_cpow_eq_rpow n (by omega) (-u₀), Complex.neg_re]
      have h1 : primePowerWeight d.P n / Real.log (n : ℝ) ≤ 1 := primePowerWeight_div_log_le_one d.P n hn2
      have h2 : ‖d.b n‖ ≤ d.dimBound := d.hb_bound n
      have h3 : (n : ℝ) ^ (-u₀.re) ≤ (n : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
      have hdim_nn : 0 ≤ d.dimBound := d.hdim_nonneg
      calc (primePowerWeight d.P n / Real.log (n : ℝ)) * ‖d.b n‖ * (n : ℝ) ^ (-u₀.re)
          ≤ 1 * d.dimBound * (n : ℝ) ^ (-σ) := by gcongr
        _ = d.dimBound * (n : ℝ) ^ (-σ) := by ring
    · simp only [g, hn2, ↓reduceIte, norm_zero]
      exact mul_nonneg d.hdim_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hbound_sum ht_open ht_pre
    hderiv_n hbound_n hu₀_mem hsum_u0 hu₀_mem
  have hF_eq : d.F =ᶠ[𝓝 u₀] fun u => Complex.exp (∑' n : ℕ, g n u) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hu₀] with u hu
    exact d.hF_exp u hu
  have hF_deriv : HasDerivAt d.F
      (Complex.exp (∑' n : ℕ, g n u₀) * ∑' n : ℕ, g' n u₀) u₀ :=
    (htsum_deriv.cexp).congr_of_eventuallyEq hF_eq
  have hF_ne : d.F u₀ ≠ 0 := d.hF_ne u₀ (by linarith)
  rw [hF_deriv.deriv, ← d.hF_exp u₀ hu₀]
  have hneg_tsum : -(∑' n : ℕ, g' n u₀) =
      ∑' n : ℕ, if 2 ≤ n then (primePowerWeight d.P n : ℂ) * d.b n * (n : ℂ) ^ (-u₀) else 0 := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    simp only [g']; split_ifs <;> ring
  calc -(d.F u₀ * ∑' n : ℕ, g' n u₀) / d.F u₀
      = -(∑' n : ℕ, g' n u₀) := by field_simp [hF_ne]
    _ = ∑' n : ℕ, if 2 ≤ n then (primePowerWeight d.P n : ℂ) * d.b n * (n : ℂ) ^ (-u₀) else 0 :=
        hneg_tsum

/-- Proof of Proposition 2.4: uniform critical-line upper bound via the Abel--Laplace transform. -/
theorem proposition_2_4_abel_laplace_proof (d : ChenAnalyticInput) :
    ∀ (α : ℝ) (ε : ℝ), 0 < ε →
      (-deriv d.F ((1 : ℝ) / 2 + (ε : ℂ) + Complex.I * (α : ℂ)) /
        d.F ((1 : ℝ) / 2 + (ε : ℂ) + Complex.I * (α : ℂ))).re ≤
        d.extendedConst * Real.log (2 + |α|) := by
  intro α ε hε
  let G : ℂ → ℂ := fun z =>
    z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X
  let L : ℂ → ℂ := fun z =>
    -deriv d.F ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ)) /
      d.F ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ))
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := isPreconnected_re_gt 0
  have hG_an : AnalyticOnNhd ℂ G U :=
    (differentiableOn_laplace d α).analyticOnNhd hU_open
  have hL_an : AnalyticOnNhd ℂ L U := by
    have hF_an : AnalyticOnNhd ℂ d.F {u : ℂ | (1 : ℝ) / 2 < u.re} :=
      d.hF_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    let shift : ℂ → ℂ := fun w => (1 : ℝ) / 2 + w + Complex.I * (α : ℂ)
    have hshift_an : AnalyticAt ℂ shift z :=
      ((analyticAt_const.add analyticAt_id).add analyticAt_const)
    have hshift_mem : shift z ∈ {u : ℂ | (1 : ℝ) / 2 < u.re} := by
      show (1 : ℝ) / 2 < ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ)).re
      simp; exact hz
    have hFz : AnalyticAt ℂ (fun w => d.F (shift w)) z := (hF_an _ hshift_mem).comp hshift_an
    have hF'z : AnalyticAt ℂ (fun w => deriv d.F (shift w)) z :=
      ((hF_an _ hshift_mem).deriv).comp hshift_an
    exact (hF'z.neg).div hFz (d.hF_ne _ hshift_mem)
  have hEq_gt_half : ∀ z : ℂ, (1 : ℝ) / 2 < z.re → G z = L z := by
    intro z hz
    show z ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Complex.exp (-z * (X : ℂ)) * fejerSum d.P d.b α X =
      -deriv d.F ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ)) /
        d.F ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ))
    rw [laplace_eq_tsum_of_half_lt d α z hz]
    have hu : (1 : ℝ) < ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ)).re := by simp; linarith
    simpa [one_div] using (neg_logDeriv_F_eq_tsum d ((1 : ℝ) / 2 + z + Complex.I * (α : ℂ)) hu).symm
  have hEq_ev : G =ᶠ[𝓝 (1 : ℂ)] L := by
    have h1_mem : (1 : ℂ) ∈ {z : ℂ | (1 : ℝ) / 2 < z.re} := by
      show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h1_mem] with z hz
    exact hEq_gt_half z hz
  have hEq_all : Set.EqOn G L U :=
    hG_an.eqOn_of_preconnected_of_eventuallyEq hL_an hU_pre
      (show (1 : ℂ) ∈ U by show 0 < (1 : ℂ).re; norm_num) hEq_ev
  have hε_mem : (ε : ℂ) ∈ U := by show 0 < ((ε : ℂ)).re; simpa using hε
  have hLε : L (ε : ℂ) = G (ε : ℂ) := (hEq_all hε_mem).symm
  change (L (ε : ℂ)).re ≤ d.extendedConst * Real.log (2 + |α|)
  rw [hLε]
  have hint_P : IntegrableOn
      (fun X : ℝ => Complex.exp (-(ε : ℂ) * (X : ℂ)) * fejerSum d.P d.b α X)
      (Set.Ioi 0) volume := by
    let K : ℝ := 2 * d.C_U * (1 + |α|)
    have hdom := (integrableOn_rpow_mul_exp_neg 4 ε (by norm_num) hε).const_mul K
    refine hdom.mono' ?_ ?_
    · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (continuous_fejerSum d.P d.b α)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(ε : ℂ) * (X : ℂ)).re = -ε * X := by simp
      rw [hre]
      have hP := norm_fejerSum_le d α X (le_of_lt hX)
      have hpow4 : (1 + X) ^ (4 : ℝ) = (1 + X) ^ (4 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (1 + X) 4
      calc Real.exp (-ε * X) * ‖fejerSum d.P d.b α X‖
          ≤ Real.exp (-ε * X) * (K * (1 + X) ^ 4) := by gcongr
        _ = K * ((1 + X) ^ (4 : ℝ) * Real.exp (-ε * X)) := by rw [hpow4]; ring
  have hGre : (G (ε : ℂ)).re =
      ε ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * (fejerSum d.P d.b α X).re := by
    simp only [G, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_P]
    refine setIntegral_congr_fun measurableSet_Ioi fun X _ => ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  rw [hGre]
  have hfejer := (lemma_2_3_fejer_extension_proof d).2
  have hint_lhs : IntegrableOn
      (fun X : ℝ => Real.exp (-ε * X) * (fejerSum d.P d.b α X).re) (Set.Ioi 0) volume := by
    have h : IntegrableOn (Complex.reCLM ∘ fun X : ℝ =>
        Complex.exp (-(ε : ℂ) * (X : ℂ)) * fejerSum d.P d.b α X) (Set.Ioi 0) volume :=
      Complex.reCLM.integrable_comp hint_P
    refine IntegrableOn.congr_fun h (fun X _ => ?_) measurableSet_Ioi
    simp only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.re_ofReal_mul]
  have hint_rhs : IntegrableOn
      (fun X : ℝ => Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|)))
      (Set.Ioi 0) volume := by
    have h1 := (integrableOn_rpow_mul_exp_neg 1 ε (by norm_num) hε).const_mul
      (d.extendedConst * Real.log (2 + |α|))
    refine h1.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((continuous_const.mul continuous_id).mul continuous_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
      have hC := (lemma_2_3_fejer_extension_proof d).1
      have hlog := lt_of_lt_of_le log_two_pos (log_two_le_log_two_add_abs α)
      have hX_pos : 0 < X := hX
      have hnn : 0 ≤ Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|)) :=
        mul_nonneg (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hC.le hX_pos.le) hlog.le)
      rw [Real.norm_of_nonneg hnn, Real.rpow_one]
      have hXle : X ≤ 1 + X := by linarith
      calc Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|))
          ≤ Real.exp (-ε * X) * (d.extendedConst * (1 + X) * Real.log (2 + |α|)) := by gcongr
        _ = d.extendedConst * Real.log (2 + |α|) * ((1 + X) * Real.exp (-ε * X)) := by ring
  have hmono : ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * (fejerSum d.P d.b α X).re ≤
      ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun X hX => ?_
    exact mul_le_mul_of_nonneg_left (hfejer X (le_of_lt hX) α) (Real.exp_nonneg _)
  have hnorm_int : ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * X = 1 / ε ^ 2 := by
    have h0 := congrArg Complex.re (laplace_ramp_integral 0 le_rfl (ε : ℂ) (by simpa using hε))
    have hint0 : IntegrableOn
        (fun X : ℝ => Complex.exp (-(ε : ℂ) * (X : ℂ)) * ((max 0 (X - 0) : ℝ) : ℂ))
        (Set.Ioi 0) volume := by
      have hdom := integrableOn_rpow_mul_exp_neg 1 ε (by norm_num) hε
      refine hdom.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (Complex.continuous_ofReal.comp (continuous_const.max (continuous_id.sub continuous_const)))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with X hX
        rw [norm_mul, Complex.norm_exp, Complex.norm_real]
        have hre : (-(ε : ℂ) * (X : ℂ)).re = -ε * X := by simp
        rw [hre, sub_zero, max_eq_right (le_of_lt hX), Real.norm_of_nonneg (le_of_lt hX),
          Real.rpow_one]
        have hle : X ≤ 1 + X := by linarith
        calc Real.exp (-ε * X) * X ≤ Real.exp (-ε * X) * (1 + X) := by gcongr
          _ = (1 + X) * Real.exp (-ε * X) := mul_comm _ _
    have hpush : (∫ X in Set.Ioi (0 : ℝ),
        Complex.exp (-(ε : ℂ) * (X : ℂ)) * ((max 0 (X - 0) : ℝ) : ℂ)).re =
        ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * X := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint0]
      refine setIntegral_congr_fun measurableSet_Ioi fun X hX => ?_
      simp only [Complex.reCLM_apply, sub_zero, max_eq_right (le_of_lt hX),
        ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
    rw [← hpush, h0]
    simp [← Complex.ofReal_pow]
  have hrhs_eval : ∫ X in Set.Ioi (0 : ℝ),
      Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|)) =
      (d.extendedConst * Real.log (2 + |α|)) * (1 / ε ^ 2) := by
    have hfun : (fun X : ℝ => Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|))) =
        fun X : ℝ => (d.extendedConst * Real.log (2 + |α|)) * (Real.exp (-ε * X) * X) := by
      ext X; ring
    rw [hfun, integral_const_mul, hnorm_int]
  calc ε ^ 2 * ∫ X in Set.Ioi (0 : ℝ), Real.exp (-ε * X) * (fejerSum d.P d.b α X).re
      ≤ ε ^ 2 * ∫ X in Set.Ioi (0 : ℝ),
          Real.exp (-ε * X) * (d.extendedConst * X * Real.log (2 + |α|)) := by gcongr
    _ = ε ^ 2 * ((d.extendedConst * Real.log (2 + |α|)) * (1 / ε ^ 2)) := by rw [hrhs_eval]
    _ = d.extendedConst * Real.log (2 + |α|) := by field_simp [hε.ne']

end HasseWeilHolomorphy
