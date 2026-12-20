-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.EllipticProducts
public import Mathlib.Analysis.Complex.Harmonic.Poisson
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace HasseWeilHolomorphy

open Filter Metric Real Topology ValueDistribution

/-! ### Part 1: Nevanlinna characteristic and finite meromorphic order closure -/

private lemma differentiable_meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ z)).meromorphicAt

private lemma logCounting_top_eq_zero_of_differentiable {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q) :
    logCounting Q ⊤ = 0 := by
  have han : AnalyticOnNhd ℂ Q Set.univ :=
    hQ.differentiableOn.analyticOnNhd isOpen_univ
  have hdiv : 0 ≤ MeromorphicOn.divisor Q Set.univ :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg han
  ext r
  simp [logCounting_top, negPart_eq_zero.mpr hdiv]

private lemma characteristic_eq_proximity_of_differentiable {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    (r : ℝ) :
    characteristic Q ⊤ r = proximity Q ⊤ r := by
  simp [characteristic, logCounting_top_eq_zero_of_differentiable hQ]

private lemma const_isBigO_rpow {s : ℝ} (hs : 0 < s) (C : ℝ) :
    (fun _ : ℝ => C) =O[atTop] (fun r : ℝ => r ^ s) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|C|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h1 : (1 : ℝ) ≤ r ^ s := Real.one_le_rpow hr hs.le
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hrpos s)]
  calc |C| = |C| * 1 := (mul_one _).symm
    _ ≤ |C| * r ^ s := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)

private lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  have h2 : ε * Real.log x ≤ x ^ ε := by linarith
  exact (le_div_iff₀ hε).mpr (by linarith)

private lemma finiteOrderMeromorphic_congr_codiscrete {f g : ℂ → ℂ} {ρ : ℝ}
    (hf : FiniteOrderMeromorphic f ρ) (hg : Meromorphic g)
    (hfg : f =ᶠ[codiscrete ℂ] g) : FiniteOrderMeromorphic g ρ := by
  refine ⟨hg, fun δ hδ => ?_⟩
  have hcongr : characteristic g ⊤ =ᶠ[atTop] characteristic f ⊤ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact characteristic_congr_codiscrete hfg.symm hr.ne'
  exact (hf.2 δ hδ).congr' hcongr.symm EventuallyEq.rfl

private lemma finiteOrderMeromorphic_const {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    FiniteOrderMeromorphic (fun _ => c) ρ := by
  refine ⟨Meromorphic.const c, fun δ hδ => ?_⟩
  have hconst : characteristic (fun _ : ℂ => c) ⊤ = fun _ => Real.posLog ‖c‖ := by
    ext r
    simp [characteristic_const]
  rw [hconst]
  exact const_isBigO_rpow (by linarith : 0 < ρ + δ) (Real.posLog ‖c‖)

private lemma finiteOrderMeromorphic_mul {f₁ f₂ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf₁ : FiniteOrderMeromorphic f₁ ρ) (hf₂ : FiniteOrderMeromorphic f₂ ρ) :
    FiniteOrderMeromorphic (f₁ * f₂) ρ := by
  have hmero : Meromorphic (f₁ * f₂) := hf₁.1.mul hf₂.1
  by_cases h1 : ∀ z, meromorphicOrderAt f₁ z ≠ ⊤
  · by_cases h2 : ∀ z, meromorphicOrderAt f₂ z ≠ ⊤
    · refine ⟨hmero, fun δ hδ => ?_⟩
      have hsum : (characteristic f₁ ⊤ + characteristic f₂ ⊤) =O[atTop]
          (fun r : ℝ => r ^ (ρ + δ)) := (hf₁.2 δ hδ).add (hf₂.2 δ hδ)
      refine Asymptotics.IsBigO.trans ?_ hsum
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
      have hnn1 : 0 ≤ characteristic (f₁ * f₂) ⊤ r := characteristic_nonneg hr
      have hnn2 : 0 ≤ (characteristic f₁ ⊤ + characteristic f₂ ⊤) r :=
        add_nonneg (characteristic_nonneg hr) (characteristic_nonneg hr)
      have hle := characteristic_mul_top_le hr hf₁.1 h1 hf₂.1 h2
      rw [one_mul, Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2]
      exact hle
    · push Not at h2
      have hz : f₂ =ᶠ[codiscrete ℂ] 0 :=
        (hf₂.1.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp h2
      have hmulz : (fun _ : ℂ => (0 : ℂ)) =ᶠ[codiscrete ℂ] (f₁ * f₂) := by
        filter_upwards [hz] with z hzz
        simp [hzz]
      exact finiteOrderMeromorphic_congr_codiscrete (finiteOrderMeromorphic_const hρ) hmero hmulz
  · push Not at h1
    have hz : f₁ =ᶠ[codiscrete ℂ] 0 :=
      (hf₁.1.exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp h1
    have hmulz : (fun _ : ℂ => (0 : ℂ)) =ᶠ[codiscrete ℂ] (f₁ * f₂) := by
      filter_upwards [hz] with z hzz
      simp [hzz]
    exact finiteOrderMeromorphic_congr_codiscrete (finiteOrderMeromorphic_const hρ) hmero hmulz

private lemma finiteOrderMeromorphic_inv {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : FiniteOrderMeromorphic f ρ) : FiniteOrderMeromorphic f⁻¹ ρ := by
  refine ⟨hf.1.inv, fun δ hδ => ?_⟩
  have hsub := isBigO_characteristic_sub_characteristic_inv hf.1
  have h1 : (characteristic f⁻¹ ⊤ - characteristic f ⊤) =O[atTop] (1 : ℝ → ℝ) := by
    have hneg : -(characteristic f ⊤ - characteristic f⁻¹ ⊤) =
        characteristic f⁻¹ ⊤ - characteristic f ⊤ := by
      ext r; simp only [Pi.neg_apply, Pi.sub_apply]; ring
    rw [← hneg]
    exact hsub.neg_left
  have hconst : (1 : ℝ → ℝ) =O[atTop] (fun r : ℝ => r ^ (ρ + δ)) :=
    const_isBigO_rpow (by linarith : 0 < ρ + δ) 1
  have hdiff : (characteristic f⁻¹ ⊤ - characteristic f ⊤) =O[atTop]
      (fun r : ℝ => r ^ (ρ + δ)) := h1.trans hconst
  have heq : characteristic f⁻¹ ⊤ =
      (characteristic f⁻¹ ⊤ - characteristic f ⊤) + characteristic f ⊤ := by
    ext r; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [heq]
  exact hdiff.add (hf.2 δ hδ)

private lemma finiteOrderMeromorphic_pow {f : ℂ → ℂ} {ρ : ℝ}
    (hf : FiniteOrderMeromorphic f ρ) (n : ℕ) :
    FiniteOrderMeromorphic (fun u => (f u) ^ n) ρ := by
  have hmero : Meromorphic (fun u => (f u) ^ n) := fun z => (hf.1 z).pow n
  refine ⟨hmero, fun δ hδ => ?_⟩
  have hpow : characteristic (fun u => (f u) ^ n) ⊤ = fun r => (n : ℝ) * characteristic f ⊤ r := by
    have h := characteristic_pow_top (f := f) (n := n) hf.1
    ext r
    have hr := congrFun h r
    change characteristic (f ^ n) ⊤ r = (n : ℝ) * characteristic f ⊤ r
    simpa [nsmul_eq_mul] using hr
  rw [hpow]
  exact (hf.2 δ hδ).const_mul_left (n : ℝ)

private lemma finiteOrderMeromorphic_zpow {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : FiniteOrderMeromorphic f ρ) (k : ℤ) :
    FiniteOrderMeromorphic (fun u => (f u) ^ k) ρ := by
  cases k with
  | ofNat n =>
    simpa using finiteOrderMeromorphic_pow hf n
  | negSucc n =>
    have hinv : FiniteOrderMeromorphic f⁻¹ ρ := finiteOrderMeromorphic_inv hρ hf
    have hpow := finiteOrderMeromorphic_pow hinv (n + 1)
    have heq : (fun u => (f u) ^ (Int.negSucc n)) = (fun u => (f⁻¹ u) ^ (n + 1)) := by
      ext u
      simp [zpow_negSucc, inv_pow]
    rw [heq]
    exact hpow

private lemma finiteOrderMeromorphic_finset_zpow_prod {ι : Type*} (s : Finset ι)
    (factors : ι → ℂ → ℂ) (exps : ι → ℤ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ j ∈ s, FiniteOrderMeromorphic (factors j) ρ) :
    FiniteOrderMeromorphic (fun u => ∏ j ∈ s, (factors j u) ^ (exps j)) ρ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using finiteOrderMeromorphic_const (c := (1 : ℂ)) hρ
  | @insert a s ha ih =>
    have ha_ord : FiniteOrderMeromorphic (fun u => (factors a u) ^ (exps a)) ρ :=
      finiteOrderMeromorphic_zpow hρ (hf a (Finset.mem_insert_self a s)) (exps a)
    have hs_ord : FiniteOrderMeromorphic (fun u => ∏ j ∈ s, (factors j u) ^ (exps j)) ρ :=
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hprod := finiteOrderMeromorphic_mul hρ ha_ord hs_ord
    have heq : (fun u => ∏ j ∈ insert a s, (factors j u) ^ (exps j)) =
        (fun u => (factors a u) ^ (exps a)) * (fun u => ∏ j ∈ s, (factors j u) ^ (exps j)) := by
      ext u
      simp [Finset.prod_insert ha]
    rw [heq]
    exact hprod

private lemma finiteOrderMeromorphic_add_const (c : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    FiniteOrderMeromorphic (fun u : ℂ => u + c) ρ := by
  have hdiff : Differentiable ℂ (fun u : ℂ => u + c) := differentiable_id.add (differentiable_const c)
  refine ⟨differentiable_meromorphic hdiff, fun δ hδ => ?_⟩
  rw [Asymptotics.isBigO_iff]
  have hε : 0 < ρ + δ := by linarith
  refine ⟨(1 + ‖c‖) ^ (ρ + δ) / (ρ + δ), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hchar : characteristic (fun u : ℂ => u + c) ⊤ r = proximity (fun u : ℂ => u + c) ⊤ r :=
    characteristic_eq_proximity_of_differentiable hdiff r
  have hnn : 0 ≤ characteristic (fun u : ℂ => u + c) ⊤ r := characteristic_nonneg hr
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), hchar,
    proximity_top]
  have hbound : ∀ z ∈ sphere (0 : ℂ) |r|,
      Real.posLog ‖z + c‖ ≤ ((1 + ‖c‖) ^ (ρ + δ) / (ρ + δ)) * r ^ (ρ + δ) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos (by linarith)] at hz
    have hnorm : ‖z + c‖ ≤ (1 + ‖c‖) * r := by
      calc ‖z + c‖ ≤ ‖z‖ + ‖c‖ := norm_add_le z c
        _ = r + ‖c‖ := by rw [hz]
        _ ≤ r + ‖c‖ * r := by nlinarith [norm_nonneg c]
        _ = (1 + ‖c‖) * r := by ring
    have hpos : 0 < (1 + ‖c‖) * r := by positivity
    have h1le : 1 ≤ (1 + ‖c‖) * r := by nlinarith [norm_nonneg c]
    have hpl : Real.posLog ‖z + c‖ ≤ Real.log ((1 + ‖c‖) * r) := by
      unfold Real.posLog
      apply max_le
      · exact Real.log_nonneg h1le
      · by_cases hzc : ‖z + c‖ = 0
        · rw [hzc, Real.log_zero]; exact Real.log_nonneg h1le
        · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzc)) hnorm
    calc Real.posLog ‖z + c‖ ≤ Real.log ((1 + ‖c‖) * r) := hpl
      _ ≤ ((1 + ‖c‖) * r) ^ (ρ + δ) / (ρ + δ) := log_le_rpow_div hpos hε
      _ = ((1 + ‖c‖) ^ (ρ + δ) / (ρ + δ)) * r ^ (ρ + δ) := by
        rw [Real.mul_rpow (by positivity) (by linarith)]
        ring
  have hint : CircleIntegrable (fun z : ℂ => Real.posLog ‖z + c‖) 0 r :=
    (Real.continuous_posLog.comp ((continuous_id.add continuous_const).norm)).continuousOn.circleIntegrable
      (by linarith)
  exact Real.circleAverage_mono_on_of_le_circle hint hbound

/-! ### Part 2: Poisson--Jensen inequality for entire functions -/

private lemma blaschke_normSq_identity (R : ℝ) (a w : ℂ) :
    Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) -
      Complex.normSq ((R : ℂ) * (w - a)) =
    (R ^ 2 - Complex.normSq a) * (R ^ 2 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, sq]
  ring

private lemma log_norm_sub_le_poisson_of_mem_ball {R : ℝ} {a w : ℂ}
    (ha : a ∈ ball (0 : ℂ) R) (hw : w ∈ ball (0 : ℂ) R) (hwa : w ≠ a) :
    Real.log ‖w - a‖ ≤
      Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖z - a‖) 0 R := by
  have hR : 0 < R := pos_of_mem_ball hw
  have ha_lt : ‖a‖ < R := by simpa [mem_ball_zero_iff] using ha
  have hw_lt : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
  let h_a : ℂ → ℂ := fun z => ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) / (R : ℂ)
  have hh_ne : ∀ z ∈ closedBall (0 : ℂ) R, h_a z ≠ 0 := by
    intro z hz
    have hz_le : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
    refine div_ne_zero ?_ (Complex.ofReal_ne_zero.mpr hR.ne')
    intro h0
    have heq : (R : ℂ) ^ 2 = starRingEnd ℂ a * z := sub_eq_zero.mp h0
    have hnorm := congrArg norm heq
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le, norm_mul,
      RCLike.norm_conj] at hnorm
    have hlt : ‖a‖ * ‖z‖ < R ^ 2 := by
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * R := mul_le_mul_of_nonneg_left hz_le (norm_nonneg a)
        _ < R * R := mul_lt_mul_of_pos_right ha_lt hR
        _ = R ^ 2 := (sq R).symm
    linarith
  have hh_an : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ h_a z := by
    intro z _
    exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).div analyticAt_const
      (Complex.ofReal_ne_zero.mpr hR.ne')
  have hharm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖h_a z‖) (closedBall 0 R) :=
    fun z hz => (hh_an z hz).harmonicAt_log_norm (hh_ne z hz)
  have hpois := hharm.circleAverage_poissonKernel_smul hw
  have hsphere : Set.EqOn
      (poissonKernel 0 w • fun z : ℂ => Real.log ‖h_a z‖)
      (poissonKernel 0 w • fun z : ℂ => Real.log ‖z - a‖) (sphere 0 |R|) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
    change poissonKernel 0 w z * Real.log ‖h_a z‖ = poissonKernel 0 w z * Real.log ‖z - a‖
    congr 2
    have hsq : Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * z) =
        Complex.normSq ((R : ℂ) * (z - a)) := by
      have hid := blaschke_normSq_identity R a z
      have hzsq : Complex.normSq z = R ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz]
      rw [hzsq, sub_self, mul_zero] at hid
      linarith
    have hnorm_eq : ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * z‖ = R * ‖z - a‖ := by
      have h1 := congrArg Real.sqrt hsq
      rw [← Complex.norm_def, ← Complex.norm_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le] at h1
      exact h1
    simp only [h_a, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le, hnorm_eq]
    field_simp [hR.ne']
  have havg_eq :
      Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖h_a z‖) 0 R =
      Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖z - a‖) 0 R :=
    Real.circleAverage_congr_sphere hsphere
  have hle_w : ‖w - a‖ ≤ ‖h_a w‖ := by
    have hid := blaschke_normSq_identity R a w
    have hpa : 0 < R ^ 2 - Complex.normSq a := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg a]
    have hpw : 0 < R ^ 2 - Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    have hns : Complex.normSq ((R : ℂ) * (w - a)) ≤
        Complex.normSq ((R : ℂ) ^ 2 - starRingEnd ℂ a * w) := by
      nlinarith
    have hnorm : R * ‖w - a‖ ≤ ‖(R : ℂ) ^ 2 - starRingEnd ℂ a * w‖ := by
      have h1 := Real.sqrt_le_sqrt hns
      rw [← Complex.norm_def, ← Complex.norm_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le] at h1
      exact h1
    simp only [h_a, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
    exact (le_div_iff₀ hR).mpr (by linarith)
  calc Real.log ‖w - a‖
      ≤ Real.log ‖h_a w‖ := Real.log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hwa)) hle_w
    _ = Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖h_a z‖) 0 R :=
        hpois.symm
    _ = Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖z - a‖) 0 R :=
        havg_eq

private lemma log_norm_sub_le_poisson_of_mem_closedBall {R : ℝ} {a w : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) R) (hw : w ∈ ball (0 : ℂ) R) (hwa : w ≠ a) :
    Real.log ‖w - a‖ ≤
      Real.circleAverage (poissonKernel 0 w • fun z : ℂ => Real.log ‖z - a‖) 0 R := by
  have ha_le : ‖a‖ ≤ R := by simpa [mem_closedBall_zero_iff] using ha
  rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
  · exact log_norm_sub_le_poisson_of_mem_ball (by simpa [mem_ball_zero_iff] using ha_lt) hw hwa
  · have hsp : a ∈ sphere (0 : ℂ) R := by simpa [mem_sphere_zero_iff_norm] using ha_eq
    have heq := circleAverage_re_herglotzRieszKernel_mul_log₀ hsp hw
    have hcongr :
        Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z => Real.log ‖z - a‖)) 0 R =
        Real.circleAverage (poissonKernel 0 w • (fun z => Real.log ‖z - a‖)) 0 R := by
      apply Real.circleAverage_congr_sphere
      intro z _
      simp [poissonKernel_eq_re_herglotzRieszKernel]
    rw [← hcongr, heq]

private lemma poissonKernel_nonneg_of_mem_sphere {R : ℝ} {w z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) (hw : w ∈ ball (0 : ℂ) R) :
    0 ≤ poissonKernel 0 w z := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hw_lt : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  change 0 ≤ (herglotzRieszKernel 0 w z).re
  rw [herglotzRieszKernel_def]
  have hle := le_re_herglotzRieszKernel hz hw
  have hpos : 0 ≤ (R - ‖w - 0‖) / (R + ‖w - 0‖) := by
    simp only [sub_zero]
    exact div_nonneg (by linarith) (by linarith [norm_nonneg w])
  exact hpos.trans hle

private lemma poissonKernel_le_of_mem_sphere {R : ℝ} {w z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) R) (hw : w ∈ ball (0 : ℂ) R) :
    poissonKernel 0 w z ≤ (R + ‖w‖) / (R - ‖w‖) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  change (herglotzRieszKernel 0 w z).re ≤ (R + ‖w‖) / (R - ‖w‖)
  rw [herglotzRieszKernel_def]
  simpa using re_herglotzRieszKernel_le hz hw

/-- Poisson--Jensen upper bound for an entire function `Q` on a disk `ball 0 R`:
`log⁺ ‖Q(w)‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * T(R, Q)`. -/
private lemma posLog_norm_le_poisson_characteristic {Q : ℂ → ℂ} (hQ : Differentiable ℂ Q)
    {R : ℝ} {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) :
    Real.posLog ‖Q w‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * characteristic Q ⊤ R := by
  have hR : 0 < R := pos_of_mem_ball hw
  have hw_lt : ‖w‖ < R := by simpa [mem_ball_zero_iff] using hw
  have hchar_eq : characteristic Q ⊤ R = proximity Q ⊤ R :=
    characteristic_eq_proximity_of_differentiable hQ R
  rw [hchar_eq]
  have hprox_nn : 0 ≤ proximity Q ⊤ R := by
    rw [proximity_top]
    exact Real.circleAverage_nonneg_of_nonneg fun _ _ => Real.posLog_nonneg
  have hfrac_pos : 0 < (R + ‖w‖) / (R - ‖w‖) :=
    div_pos (by linarith [norm_nonneg w]) (by linarith)
  by_cases hQw : Q w = 0
  · rw [hQw, norm_zero, Real.posLog_zero]
    exact mul_nonneg hfrac_pos.le hprox_nn
  -- Nonvanishing at `w` implies `Q` is not identically zero on `ℂ`, so extract zeros on `closedBall 0 R`.
  have hQ_an : AnalyticOnNhd ℂ Q Set.univ :=
    hQ.differentiableOn.analyticOnNhd isOpen_univ
  have hQ_cb : AnalyticOnNhd ℂ Q (closedBall 0 R) := hQ_an.mono (Set.subset_univ _)
  have hQ_ord_ne : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt Q u ≠ ⊤ := by
    intro u hu
    have hzero : Q =ᶠ[codiscrete ℂ] 0 :=
      ((differentiable_meromorphic hQ).exists_meromorphicOrderAt_eq_top_iff_eventually_zero).mp
        ⟨u, hu⟩
    have hQw0 : Q w = 0 := by
      have hne : Q =ᶠ[𝓝[≠] w] 0 := hzero.filter_mono (nhdsNE_le_codiscrete w)
      exact tendsto_nhds_unique (hQ.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        ((continuousAt_const.tendsto.mono_left nhdsWithin_le_nhds).congr' hne.symm)
    exact hQw hQw0
  have hsupp_fin : (MeromorphicOn.divisor Q (closedBall 0 R)).support.Finite :=
    (MeromorphicOn.divisor Q (closedBall 0 R)).finiteSupport (isCompact_closedBall 0 R)
  rcases hQ_cb.meromorphicOn.extract_zeros_poles hQ_ord_ne hsupp_fin with ⟨g, hg_an, hg_ne, hfac⟩
  set D := MeromorphicOn.divisor Q (closedBall 0 R)
  have hD_nn : ∀ a, 0 ≤ D a := fun a => MeromorphicOn.AnalyticOnNhd.divisor_nonneg hQ_cb a
  set S : Finset ℂ := hsupp_fin.toFinset
  have hprod_eq : ∀ z : ℂ,
      (∏ᶠ a, (fun x : ℂ => x - a) ^ D a) z = ∏ a ∈ S, (z - a) ^ D a := by
    intro z
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · simp [Finset.prod_apply]
    · intro a ha
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      simp [Function.mem_mulSupport, h0] at ha
  -- Since `Q` and `(∏ a ∈ S, (· - a)^(D a)) * g` are both analytic on `closedBall 0 R`, they agree everywhere there.
  have hQ_eq_cb : ∀ z ∈ closedBall (0 : ℂ) R, Q z = (∏ a ∈ S, (z - a) ^ D a) * g z := by
    intro z hz
    have hprod_an : AnalyticAt ℂ (fun x => ∏ a ∈ S, (x - a) ^ D a) z := by
      refine Finset.analyticAt_fun_prod S fun a _ => ?_
      have hnn : 0 ≤ D a := hD_nn a
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnn
      simp_rw [hk, zpow_natCast]
      exact (analyticAt_id.sub analyticAt_const).pow k
    have h1 : Q =ᶠ[𝓝[closedBall 0 R \ {z}] z]
        (fun x => (∏ a ∈ S, (x - a) ^ D a) * g x) := by
      have hsub := hfac.filter_mono (nhdsWithin_le_codiscreteWithin hz)
      filter_upwards [hsub] with x hx
      simpa [Pi.smul_apply, smul_eq_mul, hprod_eq x] using hx
    have hne_bot : (𝓝[closedBall (0 : ℂ) R \ {z}] z).NeBot := by
      -- Pick `(1 - t) * z` for small `t > 0` (or small positive real if `z = 0`).
      rw [Filter.neBot_iff]
      intro hbot
      rw [Filter.empty_mem_iff_bot.symm, mem_nhdsWithin] at hbot
      rcases hbot with ⟨U, hUopen, hzU, hUdisj⟩
      rcases Metric.isOpen_iff.mp hUopen z hzU with ⟨δ, hδ, hball⟩
      by_cases hz0 : z = 0
      · subst hz0
        set y : ℂ := ((min (R / 2) (δ / 2) : ℝ) : ℂ)
        have hy_pos : 0 < min (R / 2) (δ / 2) := lt_min (by linarith) (by linarith)
        have hyU : y ∈ U := hball (by simp [y, abs_of_pos hy_pos, min_lt_iff]; right; linarith)
        have hycb : y ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff]
          simp only [y, Complex.norm_real, Real.norm_of_nonneg hy_pos.le]
          exact le_trans (min_le_left _ _) (by linarith)
        have hyne : y ≠ 0 := by simp [y, hy_pos.ne']
        exact Set.notMem_empty y (hUdisj ⟨hyU, hycb, hyne⟩)
      · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        set t : ℝ := min (1 / 2) (δ / (2 * ‖z‖))
        have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
        have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        set y : ℂ := ((1 - t : ℝ) : ℂ) * z
        have hy_dist : dist y z < δ := by
          rw [dist_eq_norm]
          have hsub : y - z = (-(t : ℂ)) * z := by simp [y]; ring
          rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          calc t * ‖z‖ ≤ (δ / (2 * ‖z‖)) * ‖z‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hzpos.le
            _ = δ / 2 := by field_simp [hzpos.ne']
            _ < δ := by linarith
        have hyU : y ∈ U := hball hy_dist
        have hycb : y ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          have hzle : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
          nlinarith
        have hyne : y ≠ z := by
          intro heq
          have hsub : (-(t : ℂ)) * z = 0 := by
            have : y - z = 0 := sub_eq_zero.mpr heq
            simpa [y, sub_mul] using this
          rcases mul_eq_zero.mp hsub with ht0 | hz0'
          · exact ht_pos.ne' (by simpa using ht0)
          · exact hz0 hz0'
        exact Set.notMem_empty y (hUdisj ⟨hyU, hycb, hyne⟩)
    exact tendsto_nhds_unique
      ((hQ_cb z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (((hprod_an.mul (hg_an z hz)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h1.symm)
  -- At `w`, `Q w ≠ 0` so `w ≠ a` for every `a ∈ S` with `D a > 0`.
  have hw_ne_S : ∀ a ∈ S, w ≠ a := by
    intro a ha hwa
    have hDpos : 0 < D a := by
      have hne0 : D a ≠ 0 := by
        rw [Set.Finite.mem_toFinset, Function.mem_support] at ha
        exact ha
      exact lt_of_le_of_ne (hD_nn a) hne0.symm
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hD_nn a)
    have hk_ne : k ≠ 0 := by omega
    have hzero_term : (w - a) ^ D a = 0 := by
      rw [hwa, sub_self, hk, zpow_natCast, zero_pow hk_ne]
    have hprod0 : (∏ b ∈ S, (w - b) ^ D b) = 0 :=
      Finset.prod_eq_zero ha hzero_term
    have hQw0 : Q w = 0 := by
      rw [hQ_eq_cb w (ball_subset_closedBall hw), hprod0, zero_mul]
    exact hQw hQw0
  -- Harmonicity of `log ‖g‖` on `closedBall 0 R`.
  have hg_harm : InnerProductSpace.HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall 0 R) :=
    fun z hz => (hg_an z hz).harmonicAt_log_norm (hg_ne ⟨z, hz⟩)
  have hg_pois : Real.log ‖g w‖ =
      Real.circleAverage (poissonKernel 0 w • fun z => Real.log ‖g z‖) 0 R :=
    (hg_harm.circleAverage_poissonKernel_smul hw).symm
  -- Circle integrability of `poissonKernel 0 w • log ‖· - a‖` and `poissonKernel 0 w • log ‖g‖`.
  have hpk_cont : ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |R|) := by
    have hns : w ∉ sphere (0 : ℂ) |R| := by
      rw [mem_sphere_zero_iff_norm, abs_of_pos hR]
      exact hw_lt.ne
    have h1 := continuousOn_herglotzRieszKernel_sphere hns
    have h2 : ContinuousOn (fun z => (herglotzRieszKernel 0 w z).re) (sphere (0 : ℂ) |R|) :=
      Complex.continuous_re.comp_continuousOn h1
    refine h2.congr fun z _ => ?_
    exact congrFun poissonKernel_eq_re_herglotzRieszKernel z
  have hsp_sub : sphere (0 : ℂ) |R| ⊆ closedBall (0 : ℂ) R := by
    rw [abs_of_pos hR]
    exact sphere_subset_closedBall
  have hg_ci : CircleIntegrable (poissonKernel 0 w • fun z => Real.log ‖g z‖) 0 R :=
    ((hg_an.mono hsp_sub).meromorphicOn.circleIntegrable_log_norm).continuousOn_smul
      hpk_cont
  have hfac_ci : ∀ a ∈ S,
      CircleIntegrable (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) 0 R := by
    intro a _
    have h1 : CircleIntegrable (fun z : ℂ => Real.log ‖z - a‖) 0 R :=
      ((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn).circleIntegrable_log_norm
    have h2 : CircleIntegrable (fun z : ℂ => (D a : ℝ) * Real.log ‖z - a‖) 0 R :=
      h1.smul (D a : ℝ)
    exact h2.continuousOn_smul hpk_cont
  -- Express `log ‖Q w‖` as `log ‖g w‖ + ∑ a ∈ S, D a * log ‖w - a‖` and bound by Poisson integral of `log ‖Q‖`.
  have hlog_Qw : Real.log ‖Q w‖ =
      Real.log ‖g w‖ + ∑ a ∈ S, (D a : ℝ) * Real.log ‖w - a‖ := by
    rw [hQ_eq_cb w (ball_subset_closedBall hw), norm_mul,
      Real.log_mul (by
        rw [norm_ne_zero_iff]
        refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
        exact zpow_ne_zero _ (sub_ne_zero.mpr (hw_ne_S a ha)))
        (norm_ne_zero_iff.mpr (hg_ne ⟨w, ball_subset_closedBall hw⟩))]
    rw [add_comm, norm_prod, Real.log_prod (fun a ha => by
      rw [norm_ne_zero_iff]
      exact zpow_ne_zero _ (sub_ne_zero.mpr (hw_ne_S a ha)))]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [norm_zpow, Real.log_zpow]
  have hlog_le_sum : Real.log ‖Q w‖ ≤
      Real.circleAverage (poissonKernel 0 w • fun z => Real.log ‖g z‖) 0 R +
      ∑ a ∈ S, Real.circleAverage
        (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) 0 R := by
    rw [hlog_Qw, hg_pois]
    gcongr with a ha
    have ha_cb : a ∈ closedBall (0 : ℂ) R := by
      rw [Set.Finite.mem_toFinset] at ha
      exact D.supportWithinDomain ha
    have hDa_nn : (0 : ℝ) ≤ (D a : ℝ) := by exact_mod_cast hD_nn a
    have hterm :
        Real.circleAverage (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) 0 R =
        (D a : ℝ) * Real.circleAverage
          (poissonKernel 0 w • fun z => Real.log ‖z - a‖) 0 R := by
      have heq : (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) =
          (D a : ℝ) • (poissonKernel 0 w • fun z => Real.log ‖z - a‖) := by
        ext z; simp [smul_eq_mul]; ring
      rw [heq, Real.circleAverage_smul, smul_eq_mul]
    rw [hterm]
    exact mul_le_mul_of_nonneg_left
      (log_norm_sub_le_poisson_of_mem_closedBall ha_cb hw (hw_ne_S a ha)) hDa_nn
  -- Combine the finite sum of circle averages into `circleAverage (poissonKernel 0 w • log ‖Q‖)`.
  have hsum_avg :
      Real.circleAverage (poissonKernel 0 w • fun z => Real.log ‖g z‖) 0 R +
      ∑ a ∈ S, Real.circleAverage
        (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) 0 R =
      Real.circleAverage (poissonKernel 0 w • fun z => Real.log ‖Q z‖) 0 R := by
    have hfn_eq : (∑ a ∈ S, poissonKernel 0 w • fun z : ℂ => (D a : ℝ) * Real.log ‖z - a‖) =
        fun z => ∑ a ∈ S, poissonKernel 0 w z * ((D a : ℝ) * Real.log ‖z - a‖) := by
      ext z
      simp [Finset.sum_apply, smul_eq_mul]
    have hfin_sum :
        ∑ a ∈ S, Real.circleAverage
          (poissonKernel 0 w • fun z => (D a : ℝ) * Real.log ‖z - a‖) 0 R =
        Real.circleAverage (fun z => ∑ a ∈ S,
          poissonKernel 0 w z * ((D a : ℝ) * Real.log ‖z - a‖)) 0 R := by
      rw [← hfn_eq]
      exact (Real.circleAverage_sum hfac_ci).symm
    have hsum_ci : CircleIntegrable
        (fun z => ∑ a ∈ S, poissonKernel 0 w z * ((D a : ℝ) * Real.log ‖z - a‖)) 0 R := by
      rw [← hfn_eq]
      exact CircleIntegrable.sum S hfac_ci
    rw [hfin_sum, ← Real.circleAverage_add hg_ci hsum_ci]
    have hQ_eq_ae :
        ∀ z ∈ sphere (0 : ℂ) |R|, z ∉ S →
          (poissonKernel 0 w • fun z => Real.log ‖g z‖) z +
            ∑ a ∈ S, poissonKernel 0 w z * ((D a : ℝ) * Real.log ‖z - a‖) =
          (poissonKernel 0 w • fun z => Real.log ‖Q z‖) z := by
      intro z hz hzS
      have hz_cb : z ∈ closedBall (0 : ℂ) R := by
        rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hz
        rw [mem_closedBall_zero_iff]
        exact hz.le
      have hzne : ∀ a ∈ S, z ≠ a := fun a ha hza => hzS (hza ▸ ha)
      have hlog_Qz : Real.log ‖Q z‖ =
          Real.log ‖g z‖ + ∑ a ∈ S, (D a : ℝ) * Real.log ‖z - a‖ := by
        rw [hQ_eq_cb z hz_cb, norm_mul,
          Real.log_mul (by
            rw [norm_ne_zero_iff]
            refine Finset.prod_ne_zero_iff.mpr fun a ha => ?_
            exact zpow_ne_zero _ (sub_ne_zero.mpr (hzne a ha)))
            (norm_ne_zero_iff.mpr (hg_ne ⟨z, hz_cb⟩)),
          add_comm, norm_prod, Real.log_prod (fun a ha => by
            rw [norm_ne_zero_iff]
            exact zpow_ne_zero _ (sub_ne_zero.mpr (hzne a ha)))]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [norm_zpow, Real.log_zpow]
      change poissonKernel 0 w z * Real.log ‖g z‖ +
          ∑ a ∈ S, poissonKernel 0 w z * ((D a : ℝ) * Real.log ‖z - a‖) =
        poissonKernel 0 w z * Real.log ‖Q z‖
      rw [hlog_Qz, mul_add, Finset.mul_sum]
    apply Real.circleAverage_congr_codiscreteWithin _ hR.ne'
    rw [eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE]
    intro x _
    have hfin : ∀ᶠ z in 𝓝[≠] x, z ∉ (S : Set ℂ) := by
      have hclosed : IsClosed ((S : Set ℂ) \ {x}) := (S.finite_toSet.subset Set.sdiff_subset).isClosed
      have hx_not : x ∉ (S : Set ℂ) \ {x} := fun h => h.2 rfl
      have hmem : ((S : Set ℂ) \ {x})ᶜ ∈ 𝓝 x := hclosed.isOpen_compl.mem_nhds hx_not
      filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with
        z hz hzx
      intro hzS
      exact hz ⟨hzS, hzx⟩
    filter_upwards [hfin] with z hzS hzsp
    exact hQ_eq_ae z hzsp hzS
  -- Finally bound `poissonKernel 0 w • log ‖Q‖ ≤ ((R + ‖w‖)/(R - ‖w‖)) • log⁺ ‖Q‖`.
  have hQ_ci : CircleIntegrable (poissonKernel 0 w • fun z => Real.log ‖Q z‖) 0 R :=
    ((hQ_cb.mono hsp_sub).meromorphicOn.circleIntegrable_log_norm).continuousOn_smul
      hpk_cont
  have hpl_ci : CircleIntegrable (fun z => ((R + ‖w‖) / (R - ‖w‖)) * Real.posLog ‖Q z‖) 0 R :=
    (continuous_const.mul (Real.continuous_posLog.comp hQ.continuous.norm)).continuousOn.circleIntegrable
      hR.le
  have hstep : Real.log ‖Q w‖ ≤ ((R + ‖w‖) / (R - ‖w‖)) * proximity Q ⊤ R := by
    calc Real.log ‖Q w‖
        ≤ Real.circleAverage (poissonKernel 0 w • fun z => Real.log ‖Q z‖) 0 R := by
          rw [← hsum_avg]; exact hlog_le_sum
      _ ≤ Real.circleAverage (fun z => ((R + ‖w‖) / (R - ‖w‖)) * Real.posLog ‖Q z‖) 0 R := by
          apply Real.circleAverage_mono hQ_ci hpl_ci
          intro z hz
          have hz' : z ∈ sphere (0 : ℂ) R := by rwa [abs_of_pos hR] at hz
          change poissonKernel 0 w z * Real.log ‖Q z‖ ≤
            ((R + ‖w‖) / (R - ‖w‖)) * Real.posLog ‖Q z‖
          calc poissonKernel 0 w z * Real.log ‖Q z‖
              ≤ poissonKernel 0 w z * Real.posLog ‖Q z‖ :=
                mul_le_mul_of_nonneg_left (le_max_right 0 _)
                  (poissonKernel_nonneg_of_mem_sphere hz' hw)
            _ ≤ ((R + ‖w‖) / (R - ‖w‖)) * Real.posLog ‖Q z‖ :=
                mul_le_mul_of_nonneg_right (poissonKernel_le_of_mem_sphere hz' hw)
                  Real.posLog_nonneg
      _ = ((R + ‖w‖) / (R - ‖w‖)) * proximity Q ⊤ R := by
          rw [proximity_top]
          change Real.circleAverage (((R + ‖w‖) / (R - ‖w‖)) • fun z => Real.posLog ‖Q z‖) 0 R =
            ((R + ‖w‖) / (R - ‖w‖)) • Real.circleAverage (fun z => Real.posLog ‖Q z‖) 0 R
          exact Real.circleAverage_smul
  unfold Real.posLog
  exact max_le (mul_nonneg hfrac_pos.le hprox_nn) hstep

private lemma finiteOrderEntire_of_finiteOrderMeromorphic {Q : ℂ → ℂ} {ρ : ℝ}
    (hQ : Differentiable ℂ Q) (hρ : 0 ≤ ρ) (hord : FiniteOrderMeromorphic Q ρ) :
    FiniteOrderEntire Q ρ := by
  refine ⟨hQ, fun δ hδ => ?_⟩
  rcases (Asymptotics.isBigO_iff.mp (hord.2 δ hδ)) with ⟨K, hK⟩
  rw [Filter.eventually_atTop] at hK
  rcases hK with ⟨R₀, hR₀⟩
  -- Bound `characteristic Q ⊤ r` on `[2, max R₀ 2]` by a constant, and by `K * r^(ρ+δ)` for `r ≥ R₀`.
  set R₁ : ℝ := max (max R₀ 2) 2
  have hR₁_ge2 : 2 ≤ R₁ := le_max_right _ _
  have hR₁_geR0 : R₀ ≤ R₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  -- Compactness of `closedBall 0 R₁` bounds `‖Q‖` on `‖u‖ ≤ R₁`.
  have hcb_bdd : ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ u : ℂ, ‖u‖ ≤ R₁ → ‖Q u‖ ≤ M₀ := by
    have hcomp : IsCompact (closedBall (0 : ℂ) R₁) := isCompact_closedBall 0 R₁
    rcases hcomp.exists_bound_of_continuousOn hQ.continuous.continuousOn with ⟨M, hM⟩
    refine ⟨max M 0, le_max_right _ _, fun u hu => ?_⟩
    exact le_trans (hM u (by simpa [mem_closedBall_zero_iff] using hu)) (le_max_left _ _)
  rcases hcb_bdd with ⟨M₀, hM₀_nn, hM₀⟩
  set C : ℝ := max 1 (max (Real.posLog M₀) (3 * |K| * 2 ^ (ρ + δ)))
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun u => ?_⟩
  have h1u : 1 ≤ 1 + ‖u‖ := by linarith [norm_nonneg u]
  have h1u_pow : 1 ≤ (1 + ‖u‖) ^ (ρ + δ) := Real.one_le_rpow h1u (by linarith)
  by_cases hu : ‖u‖ ≤ R₁
  · have hpl : Real.posLog ‖Q u‖ ≤ Real.posLog M₀ := by
      unfold Real.posLog
      apply max_le (le_max_left _ _)
      by_cases hQu0 : ‖Q u‖ = 0
      · rw [hQu0, Real.log_zero]; exact le_max_left _ _
      · exact le_trans (Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQu0)) (hM₀ u hu))
          (le_max_right _ _)
    have hle_exp : ‖Q u‖ ≤ Real.exp (Real.posLog ‖Q u‖) := by
      by_cases h1 : ‖Q u‖ ≤ 1
      · exact le_trans h1 (Real.one_le_exp Real.posLog_nonneg)
      · push Not at h1
        unfold Real.posLog
        rw [max_eq_right (Real.log_nonneg h1.le), Real.exp_log (by linarith)]
    calc ‖Q u‖ ≤ Real.exp (Real.posLog ‖Q u‖) := hle_exp
      _ ≤ Real.exp (Real.posLog M₀) := Real.exp_le_exp.mpr hpl
      _ ≤ Real.exp (C * (1 + ‖u‖) ^ (ρ + δ)) := by
        apply Real.exp_le_exp.mpr
        have hC1 : Real.posLog M₀ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
        nlinarith [Real.posLog_nonneg (x := M₀)]
  · push Not at hu
    set R : ℝ := 2 * (1 + ‖u‖)
    have hR_ge : R₁ ≤ R := by linarith
    have hR_geR0 : R₀ ≤ R := le_trans hR₁_geR0 hR_ge
    have hw_ball : u ∈ ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff]
      linarith [norm_nonneg u]
    have hpois := posLog_norm_le_poisson_characteristic hQ hw_ball
    have hfrac3 : (R + ‖u‖) / (R - ‖u‖) ≤ 3 := by
      rw [div_le_iff₀ (by linarith [norm_nonneg u])]
      linarith [norm_nonneg u]
    have hchar_nn : 0 ≤ characteristic Q ⊤ R := characteristic_nonneg (by linarith)
    have hchar_le : characteristic Q ⊤ R ≤ |K| * R ^ (ρ + δ) := by
      have hKR := hR₀ R hR_geR0
      rw [Real.norm_of_nonneg hchar_nn, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hKR
      exact le_trans hKR (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg (by linarith) _))
    have hR_pow : R ^ (ρ + δ) = 2 ^ (ρ + δ) * (1 + ‖u‖) ^ (ρ + δ) :=
      Real.mul_rpow (by norm_num) (by linarith [norm_nonneg u])
    have hpl_le : Real.posLog ‖Q u‖ ≤ C * (1 + ‖u‖) ^ (ρ + δ) := by
      calc Real.posLog ‖Q u‖
          ≤ ((R + ‖u‖) / (R - ‖u‖)) * characteristic Q ⊤ R := hpois
        _ ≤ 3 * characteristic Q ⊤ R := mul_le_mul_of_nonneg_right hfrac3 hchar_nn
        _ ≤ 3 * (|K| * R ^ (ρ + δ)) := mul_le_mul_of_nonneg_left hchar_le (by norm_num)
        _ = (3 * |K| * 2 ^ (ρ + δ)) * (1 + ‖u‖) ^ (ρ + δ) := by rw [hR_pow]; ring
        _ ≤ C * (1 + ‖u‖) ^ (ρ + δ) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hle_exp : ‖Q u‖ ≤ Real.exp (Real.posLog ‖Q u‖) := by
      by_cases h1 : ‖Q u‖ ≤ 1
      · exact le_trans h1 (Real.one_le_exp Real.posLog_nonneg)
      · push Not at h1
        unfold Real.posLog
        rw [max_eq_right (Real.log_nonneg h1.le), Real.exp_log (by linarith)]
    exact le_trans hle_exp (Real.exp_le_exp.mpr hpl_le)

/-! ### Part 3: Lemma 2.6 (Finite-order entire quotients and Phragmén--Lindelöf) -/

/-- Proof of Lemma 2.6 (Finite-order entire quotients and Phragmén--Lindelöf). -/
theorem lemma_2_6_bv_strips_proof (d : VerticalStripInput) :
    FiniteOrderEntire d.Q d.ρ ∧
    (∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
    (d.e = 0 → d.Q =ᶠ[Filter.codiscrete ℂ] d.Λ ∧ ∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
    (∀ a b r : ℝ, 0 < r →
      BoundedInVerticalStripOffPoles
        (fun u => d.Q u /
          ((u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e))
        d.t₀ a b r) := by
  -- Step 1: Finite order of `d.Q` via Nevanlinna First Main Theorem + Poisson--Jensen.
  have hprod_ord : FiniteOrderMeromorphic
      (fun u => ∏ j : Fin d.J, (d.factors j u) ^ (d.exps j)) d.ρ :=
    finiteOrderMeromorphic_finset_zpow_prod Finset.univ d.factors d.exps d.hρ_nonneg
      (fun j _ => d.h_factors_order j)
  have hΛ_ord : FiniteOrderMeromorphic d.Λ d.ρ :=
    finiteOrderMeromorphic_congr_codiscrete hprod_ord d.hΛ_mero d.hΛ_prod.symm
  have hp1_ord : FiniteOrderMeromorphic (fun u : ℂ => (u + Complex.I * (d.t₀ : ℂ)) ^ d.e) d.ρ :=
    finiteOrderMeromorphic_pow
      (finiteOrderMeromorphic_add_const (Complex.I * (d.t₀ : ℂ)) d.hρ_nonneg) d.e
  have hp2_ord : FiniteOrderMeromorphic
      (fun u : ℂ => (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e) d.ρ := by
    have heq : (fun u : ℂ => (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e) =
        (fun u : ℂ => (u + (Complex.I * (d.t₀ : ℂ) - 1)) ^ d.e) := by
      ext u; congr 1; ring
    rw [heq]
    exact finiteOrderMeromorphic_pow
      (finiteOrderMeromorphic_add_const (Complex.I * (d.t₀ : ℂ) - 1) d.hρ_nonneg) d.e
  have hQ_rhs_ord : FiniteOrderMeromorphic
      (fun u => (u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e * d.Λ u)
      d.ρ :=
    finiteOrderMeromorphic_mul d.hρ_nonneg (finiteOrderMeromorphic_mul d.hρ_nonneg hp1_ord hp2_ord)
      hΛ_ord
  have hQ_mero_ord : FiniteOrderMeromorphic d.Q d.ρ :=
    finiteOrderMeromorphic_congr_codiscrete hQ_rhs_ord (differentiable_meromorphic d.hQ_diff)
      d.hQ_eq.symm
  have hQ_entire : FiniteOrderEntire d.Q d.ρ :=
    finiteOrderEntire_of_finiteOrderMeromorphic d.hQ_diff d.hρ_nonneg hQ_mero_ord
  -- Step 2: Phragmén--Lindelöf on every finite vertical strip `a ≤ Re u ≤ b`.
  have hQ_strip : ∀ a b : ℝ, BoundedInVerticalStrip d.Q a b := by
    intro a b
    set σ₂' : ℝ := max (max d.σ₂ b) (max (1 - a) 2)
    have hσ_ge_σ2 : d.σ₂ ≤ σ₂' := le_trans (le_max_left _ _) (le_max_left _ _)
    have hσ_ge_b : b ≤ σ₂' := le_trans (le_max_right _ _) (le_max_left _ _)
    have hσ_ge_1a : 1 - a ≤ σ₂' := le_trans (le_max_left _ _) (le_max_right _ _)
    have hσ_ge_2 : 2 ≤ σ₂' := le_trans (le_max_right _ _) (le_max_right _ _)
    have hwidth : 0 < σ₂' - (1 - σ₂') := by linarith
    rcases d.h_vert_lines σ₂' hσ_ge_σ2 with ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩⟩
    set B : ℝ := max B₁ B₂
    refine ⟨B, fun u ha hb => ?_⟩
    -- Apply Mathlib's `PhragmenLindelof.vertical_strip` on `[1 - σ₂', σ₂']`.
    rcases hQ_entire.2 1 zero_lt_one with ⟨C₀, hC₀_pos, hC₀⟩
    set c : ℝ := Real.pi / (2 * (σ₂' - (1 - σ₂')))
    have hc_pos : 0 < c := by positivity
    have hc_lt : c < Real.pi / (σ₂' - (1 - σ₂')) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      dsimp only [c]
      rw [div_lt_div_iff₀ (by positivity) hwidth]
      nlinarith
    have hgrowth : d.Q =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
        𝓟 (Complex.re ⁻¹' Set.Ioo (1 - σ₂') σ₂')]
        fun z => Real.exp (1 * Real.exp (c * |z.im|)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      -- Choose `k ∈ ℕ` with `d.ρ + 1 ≤ k`, so `(1 + ‖z‖)^(ρ+1) ≤ (1 + σ₂' + |z.im|)^k`.
      obtain ⟨k, hk⟩ := exists_nat_ge (d.ρ + 1)
      have hk_ge1 : 1 ≤ k := by
        have : (1 : ℝ) ≤ d.ρ + 1 := by linarith [d.hρ_nonneg]
        have : (1 : ℝ) ≤ (k : ℝ) := le_trans this hk
        exact_mod_cast this
      -- For large `|z.im|`, `C₀ * (2 * |z.im|)^k ≤ exp (c * |z.im|)`.
      -- Using `exp(c * y) ≥ (c * y)^(k+1) / (k+1)!`.
      set Y₀ : ℝ := max (1 + σ₂')
        (max 1 (C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / c ^ (k + 1)))
      have hmem1 : {z : ℂ | Y₀ ≤ |z.im|} ∈ comap (_root_.abs ∘ Complex.im) atTop :=
        ⟨Set.Ici Y₀, eventually_ge_atTop Y₀, fun _ h => h⟩
      have hmem2 : Complex.re ⁻¹' Set.Ioo (1 - σ₂') σ₂' ∈
          𝓟 (Complex.re ⁻¹' Set.Ioo (1 - σ₂') σ₂') := mem_principal_self _
      filter_upwards [Filter.inter_mem_inf hmem1 hmem2] with z ⟨hzY, hzre1, hzre2⟩
      have hy_ge1 : 1 ≤ |z.im| := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hzY
      have hy_pos : 0 < |z.im| := lt_of_lt_of_le zero_lt_one hy_ge1
      have hre_le : |z.re| ≤ σ₂' := abs_le.mpr ⟨by linarith, by linarith⟩
      have hnorm_le : 1 + ‖z‖ ≤ 2 * |z.im| := by
        have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        have h2 : 1 + σ₂' ≤ |z.im| := le_trans (le_max_left _ _) hzY
        linarith
      have hpow_le : (1 + ‖z‖) ^ (d.ρ + 1) ≤ (2 * |z.im|) ^ k := by
        calc (1 + ‖z‖) ^ (d.ρ + 1)
            ≤ (2 * |z.im|) ^ (d.ρ + 1) :=
              Real.rpow_le_rpow (by linarith [norm_nonneg z]) hnorm_le (by linarith [d.hρ_nonneg])
          _ ≤ (2 * |z.im|) ^ (k : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hk
          _ = (2 * |z.im|) ^ k := Real.rpow_natCast _ k
      have hexp_ge : (c * |z.im|) ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ Real.exp (c * |z.im|) :=
        Real.pow_div_factorial_le_exp (c * |z.im|) (by positivity) (k + 1)
      have hC_le : C₀ * (2 * |z.im|) ^ k ≤ Real.exp (c * |z.im|) := by
        have hy_big : C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) / c ^ (k + 1) ≤ |z.im| :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hzY
        have hfact_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
        have hcpow_pos : (0 : ℝ) < c ^ (k + 1) := by positivity
        have h1 : C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ) ≤ |z.im| * c ^ (k + 1) :=
          (div_le_iff₀ hcpow_pos).mp hy_big
        have h2 : C₀ * (2 * |z.im|) ^ k * ((k + 1).factorial : ℝ) ≤ (c * |z.im|) ^ (k + 1) := by
          rw [mul_pow, mul_pow, pow_succ |z.im| k]
          have hl : C₀ * ((2 : ℝ) ^ k * |z.im| ^ k) * ((k + 1).factorial : ℝ) =
              (C₀ * (2 : ℝ) ^ k * ((k + 1).factorial : ℝ)) * |z.im| ^ k := by ring
          have hr : (|z.im| * c ^ (k + 1)) * |z.im| ^ k = c ^ (k + 1) * (|z.im| ^ k * |z.im|) := by
            ring
          rw [hl, ← hr]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : C₀ * (2 * |z.im|) ^ k ≤ (c * |z.im|) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          (le_div_iff₀ hfact_pos).mpr h2
        exact le_trans h3 hexp_ge
      rw [one_mul, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc ‖d.Q z‖ ≤ Real.exp (C₀ * (1 + ‖z‖) ^ (d.ρ + 1)) := hC₀ z
        _ ≤ Real.exp (C₀ * (2 * |z.im|) ^ k) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hpow_le hC₀_pos.le)
        _ ≤ Real.exp (Real.exp (c * |z.im|)) := Real.exp_le_exp.mpr hC_le
    refine PhragmenLindelof.vertical_strip
      d.hQ_diff.diffContOnCl ⟨c, hc_lt, 1, hgrowth⟩ ?_ ?_ (by linarith) (by linarith)
    · intro z hz
      have hzeq : z = ((1 - σ₂' : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hz]
      rw [hzeq]
      exact le_trans (hB₂ z.im) (le_max_right _ _)
    · intro z hz
      have hzeq : z = ((σ₂' : ℝ) : ℂ) + Complex.I * (z.im : ℂ) := by
        apply Complex.ext <;> simp [hz]
      rw [hzeq]
      exact le_trans (hB₁ z.im) (le_max_left _ _)
  refine ⟨hQ_entire, hQ_strip, ?_, ?_⟩
  · intro he0
    refine ⟨?_, hQ_strip⟩
    simpa [he0] using d.hQ_eq
  · intro a b r hr
    rcases hQ_strip a b with ⟨B, hB⟩
    refine ⟨max B 0 / (r ^ d.e * r ^ d.e), fun u hu1 hu2 hd1 hd2 => ?_⟩
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    have hdenom_le : r ^ d.e * r ^ d.e ≤
        ‖u + Complex.I * (d.t₀ : ℂ)‖ ^ d.e * ‖u - 1 + Complex.I * (d.t₀ : ℂ)‖ ^ d.e :=
      mul_le_mul (pow_le_pow_left₀ hr.le hd1 d.e) (pow_le_pow_left₀ hr.le hd2 d.e)
        (by positivity) (by positivity)
    have hr_pos : 0 < r ^ d.e * r ^ d.e := by positivity
    exact div_le_div₀ (le_max_right B 0) (le_trans (hB u hu1 hu2) (le_max_left B 0))
      hr_pos hdenom_le

/-! ### Part 4: Lemma 3.2 (Artin--Hecke continuation of finite order) -/

private lemma exp_neg_mul_rpow_integrableOn {c : ℝ} (hc : 0 < c) {d : ℕ} (hd : 1 ≤ d) :
    MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-(c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) * t⁻¹)
      (Set.Ioi (1 : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdom : MeasureTheory.IntegrableOn
      (fun t : ℝ => ((d.factorial : ℝ) / (c / 2) ^ d) * t ^ (-3 : ℝ))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · have hcont : ContinuousOn
        (fun t : ℝ => Real.exp (-(c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) * t⁻¹) (Set.Ioi (1 : ℝ)) := by
      refine ContinuousOn.mul ?_ (continuousOn_inv₀.mono fun t ht => (lt_trans zero_lt_one ht).ne')
      refine Real.continuous_exp.comp_continuousOn ?_
      refine continuousOn_const.mul ?_
      exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_trans zero_lt_one ht).ne'
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (by positivity)]
    have hy_pos : 0 < (c / 2) * t ^ ((2 : ℝ) / (d : ℝ)) := by positivity
    have hpow := Real.pow_div_factorial_le_exp ((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) hy_pos.le d
    have hfact_pos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
    have hexp_le : Real.exp (-(c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) ≤
        (d.factorial : ℝ) / ((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) ^ d := by
      have hneg : -(c / 2) * t ^ ((2 : ℝ) / (d : ℝ)) = -((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) := by
        ring
      rw [hneg, Real.exp_neg, le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ hfact_pos] at hpow
      have hinv : (Real.exp ((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))))⁻¹ *
          ((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) ^ d ≤ (d.factorial : ℝ) := by
        rw [inv_mul_le_iff₀ (Real.exp_pos _)]
        linarith
      exact hinv
    have htd : (t ^ ((2 : ℝ) / (d : ℝ))) ^ d = t ^ (2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      congr 1
      field_simp [hd_pos.ne']
    have htsq : ((c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) ^ d = (c / 2) ^ d * t ^ (2 : ℝ) := by
      rw [mul_pow, htd]
    have ht3 : (t ^ (2 : ℝ))⁻¹ * t⁻¹ = t ^ (-3 : ℝ) := by
      rw [← Real.rpow_neg ht_pos.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]
      norm_num
    calc Real.exp (-(c / 2) * t ^ ((2 : ℝ) / (d : ℝ))) * t⁻¹
        ≤ ((d.factorial : ℝ) / ((c / 2) ^ d * t ^ (2 : ℝ))) * t⁻¹ := by
          rw [← htsq]
          exact mul_le_mul_of_nonneg_right hexp_le (inv_nonneg.mpr ht_pos.le)
      _ = ((d.factorial : ℝ) / (c / 2) ^ d) * ((t ^ (2 : ℝ))⁻¹ * t⁻¹) := by ring
      _ = ((d.factorial : ℝ) / (c / 2) ^ d) * t ^ (-3 : ℝ) := by rw [ht3]

private lemma heckeTheta_finiteOrder (h : HeckeThetaIntegralData) :
    FiniteOrderMeromorphic h.Λ 1 := by
  have hd_pos : (0 : ℝ) < (h.d : ℝ) := Nat.cast_pos.mpr (by have := h.hd; omega)
  have hc_pos : 0 < h.c := h.hc
  have hC_nn : 0 ≤ h.C_theta := h.hC_theta
  have hint0 := exp_neg_mul_rpow_integrableOn h.hc h.hd
  set I₀ : ℝ := ∫ t in Set.Ioi (1 : ℝ),
    Real.exp (-(h.c / 2) * t ^ ((2 : ℝ) / (h.d : ℝ))) * t⁻¹
  have hI₀_nn : 0 ≤ I₀ :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => by
      have : 0 < t := lt_trans zero_lt_one ht
      positivity
  rcases h.hQ_theta_bound with ⟨A, B, hA, hB, hQ_bnd⟩
  -- Prove `FiniteOrderMeromorphic h.Q 1` directly from the theta-integral bound.
  have hQ_ord : FiniteOrderMeromorphic h.Q 1 := by
    refine ⟨differentiable_meromorphic h.hQ_diff, fun δ hδ => ?_⟩
    rw [Asymptotics.isBigO_iff]
    set K₁ : ℝ := A + 2 * B * h.C_theta * I₀
    have hK₁_nn : 0 ≤ K₁ := by positivity
    set C_total : ℝ :=
      Real.posLog (max K₁ 1) +
      (2 * (h.e : ℝ)) * (2 ^ (1 + δ) / (1 + δ)) +
      ((h.d : ℝ) / 2) * 2 * ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ)
    refine ⟨max C_total 1, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
    have hchar : characteristic h.Q ⊤ r = proximity h.Q ⊤ r :=
      characteristic_eq_proximity_of_differentiable h.hQ_diff r
    have hnn : 0 ≤ characteristic h.Q ⊤ r := characteristic_nonneg hr
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _),
      hchar, proximity_top]
    set M : ℝ := (h.d : ℝ) * (1 + r) / 2
    have hM_pos : 0 < M := by positivity
    have hpt : ∀ u ∈ sphere (0 : ℂ) |r|,
        Real.posLog ‖h.Q u‖ ≤ max C_total 1 * r ^ (1 + δ) := by
      intro u hu
      rw [mem_sphere_zero_iff_norm, abs_of_pos hr_pos] at hu
      set E_M : ℝ := Real.exp (M * Real.log (2 * M / h.c + 1))
      have hE_M_ge1 : 1 ≤ E_M := by
        apply Real.one_le_exp
        apply mul_nonneg hM_pos.le
        apply Real.log_nonneg
        have : 0 < 2 * M / h.c := by positivity
        linarith
      have hsub_bnd : ∀ t : ℝ, 1 < t →
          (t ^ u.re + t ^ (1 - u.re)) * (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹ ≤
          (2 * h.C_theta * E_M) * (Real.exp (-(h.c / 2) * t ^ ((2 : ℝ) / (h.d : ℝ))) * t⁻¹) := by
        intro t ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have hu_re1 : u.re ≤ 1 + r := by
          have := Complex.re_le_norm u
          linarith
        have hu_re2 : 1 - u.re ≤ 1 + r := by
          have := Complex.abs_re_le_norm u
          have := (abs_le.mp this).1
          linarith
        have htsum : t ^ u.re + t ^ (1 - u.re) ≤ 2 * t ^ (1 + r) := by
          have h1 := Real.rpow_le_rpow_of_exponent_le ht.le hu_re1
          have h2 := Real.rpow_le_rpow_of_exponent_le ht.le hu_re2
          linarith
        set x : ℝ := t ^ ((2 : ℝ) / (h.d : ℝ))
        have hx_pos : 0 < x := Real.rpow_pos_of_pos ht_pos _
        have htx : t ^ (1 + r) = x ^ M := by
          dsimp only [x, M]
          rw [← Real.rpow_mul ht_pos.le]
          congr 1
          field_simp [hd_pos.ne']
        have hmax : x ^ M * Real.exp (-(h.c / 2) * x) ≤ E_M := by
          have hlog_in : Real.log ((h.c / 2) * x / M) ≤ (h.c / 2) * x / M - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
          have hlog_split : Real.log ((h.c / 2) * x / M) =
              Real.log x - Real.log (2 * M / h.c) := by
            have h1 : (h.c / 2) * x / M = x / (2 * M / h.c) := by field_simp [hc_pos.ne', hM_pos.ne']
            rw [h1, Real.log_div hx_pos.ne' (by positivity)]
          rw [hlog_split] at hlog_in
          have hmul : M * Real.log x - (h.c / 2) * x ≤ M * Real.log (2 * M / h.c) := by
            have h1 := mul_le_mul_of_nonneg_left hlog_in hM_pos.le
            have h2 : M * ((h.c / 2) * x / M - 1) = (h.c / 2) * x - M := by
              field_simp [hM_pos.ne']
            linarith
          have hmono : M * Real.log (2 * M / h.c) ≤ M * Real.log (2 * M / h.c + 1) :=
            mul_le_mul_of_nonneg_left
              (Real.log_le_log (by positivity) (by linarith)) hM_pos.le
          have hprod : x ^ M * Real.exp (-(h.c / 2) * x) =
              Real.exp (M * Real.log x - (h.c / 2) * x) := by
            rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_add]
            congr 1; ring
          rw [hprod]
          exact Real.exp_le_exp.mpr (le_trans hmul hmono)
        have hexp_split : Real.exp (-h.c * x) =
            Real.exp (-(h.c / 2) * x) * Real.exp (-(h.c / 2) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        have hstep1 : t ^ (1 + r) * Real.exp (-h.c * x) ≤ E_M * Real.exp (-(h.c / 2) * x) := by
          rw [htx, hexp_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le
        have hstep2 : (t ^ u.re + t ^ (1 - u.re)) * Real.exp (-h.c * x) ≤
            (2 * E_M) * Real.exp (-(h.c / 2) * x) := by
          calc (t ^ u.re + t ^ (1 - u.re)) * Real.exp (-h.c * x)
              ≤ (2 * t ^ (1 + r)) * Real.exp (-h.c * x) :=
                mul_le_mul_of_nonneg_right htsum (Real.exp_pos _).le
            _ = 2 * (t ^ (1 + r) * Real.exp (-h.c * x)) := by ring
            _ ≤ 2 * (E_M * Real.exp (-(h.c / 2) * x)) :=
                mul_le_mul_of_nonneg_left hstep1 (by norm_num)
            _ = (2 * E_M) * Real.exp (-(h.c / 2) * x) := by ring
        calc (t ^ u.re + t ^ (1 - u.re)) * (h.C_theta * Real.exp (-h.c * x)) * t⁻¹
            = h.C_theta * ((t ^ u.re + t ^ (1 - u.re)) * Real.exp (-h.c * x)) * t⁻¹ := by ring
          _ ≤ h.C_theta * ((2 * E_M) * Real.exp (-(h.c / 2) * x)) * t⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep2 hC_nn)
                (inv_nonneg.mpr ht_pos.le)
          _ = (2 * h.C_theta * E_M) * (Real.exp (-(h.c / 2) * x) * t⁻¹) := by ring
      have hint_le : (∫ t in Set.Ioi (1 : ℝ),
          (t ^ u.re + t ^ (1 - u.re)) *
            (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹) ≤
          (2 * h.C_theta * E_M) * I₀ := by
        have hdom_int := hint0.const_mul (2 * h.C_theta * E_M)
        have hlhs_int : MeasureTheory.IntegrableOn
            (fun t : ℝ => (t ^ u.re + t ^ (1 - u.re)) *
              (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹)
            (Set.Ioi (1 : ℝ)) := by
          refine hdom_int.mono' ?_ ?_
          · have hcont : ContinuousOn (fun t : ℝ => (t ^ u.re + t ^ (1 - u.re)) *
                (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹)
                (Set.Ioi (1 : ℝ)) := by
              refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_)
                (continuousOn_inv₀.mono fun t ht => (lt_trans zero_lt_one ht).ne')
              · exact (ContinuousOn.rpow_const continuousOn_id
                    fun t ht => Or.inl (lt_trans zero_lt_one ht).ne').add
                  (ContinuousOn.rpow_const continuousOn_id
                    fun t ht => Or.inl (lt_trans zero_lt_one ht).ne')
              · refine continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_)
                exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
                  fun t ht => Or.inl (lt_trans zero_lt_one ht).ne')
            exact hcont.aestronglyMeasurable measurableSet_Ioi
          · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
            have ht_pos : 0 < t := lt_trans zero_lt_one ht
            have hnn_t : 0 ≤ (t ^ u.re + t ^ (1 - u.re)) *
                (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹ := by
              have h1 := Real.rpow_nonneg ht_pos.le u.re
              have h2 := Real.rpow_nonneg ht_pos.le (1 - u.re)
              have h3 := (Real.exp_pos (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))).le
              have h4 := inv_nonneg.mpr ht_pos.le
              positivity
            rw [Real.norm_of_nonneg hnn_t]
            exact hsub_bnd t ht
        calc (∫ t in Set.Ioi (1 : ℝ),
              (t ^ u.re + t ^ (1 - u.re)) *
                (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹)
            ≤ ∫ t in Set.Ioi (1 : ℝ),
              (2 * h.C_theta * E_M) * (Real.exp (-(h.c / 2) * t ^ ((2 : ℝ) / (h.d : ℝ))) * t⁻¹) :=
              MeasureTheory.setIntegral_mono_on hlhs_int hdom_int measurableSet_Ioi
                fun t ht => hsub_bnd t ht
          _ = (2 * h.C_theta * E_M) * I₀ := MeasureTheory.integral_const_mul _ _
      have hQu_le : ‖h.Q u‖ ≤ max K₁ 1 * (1 + r) ^ (2 * h.e) * E_M := by
        have h1 := hQ_bnd u
        rw [hu] at h1
        have hp_nn : 0 ≤ (1 + r) ^ (2 * h.e) := by positivity
        have hstepA : A * (1 + r) ^ (2 * h.e) ≤ A * (1 + r) ^ (2 * h.e) * E_M := by
          have : 0 ≤ A * (1 + r) ^ (2 * h.e) := mul_nonneg hA hp_nn
          nlinarith
        have hstepB : B * (1 + r) ^ (2 * h.e) *
            (∫ t in Set.Ioi (1 : ℝ), (t ^ u.re + t ^ (1 - u.re)) *
              (h.C_theta * Real.exp (-h.c * t ^ ((2 : ℝ) / (h.d : ℝ)))) * t⁻¹) ≤
            (2 * B * h.C_theta * I₀) * (1 + r) ^ (2 * h.e) * E_M := by
          have hmul := mul_le_mul_of_nonneg_left hint_le (mul_nonneg hB hp_nn)
          linarith
        have h2 : ‖h.Q u‖ ≤ K₁ * (1 + r) ^ (2 * h.e) * E_M := by
          dsimp only [K₁]
          linarith
        have h3 : K₁ * (1 + r) ^ (2 * h.e) * E_M ≤ max K₁ 1 * (1 + r) ^ (2 * h.e) * E_M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left K₁ 1) hp_nn) (by linarith)
        exact le_trans h2 h3
      have hrhs_ge1 : 1 ≤ max K₁ 1 * (1 + r) ^ (2 * h.e) * E_M := by
        have h1 : 1 ≤ max K₁ 1 := le_max_right _ _
        have h2 : 1 ≤ (1 + r) ^ (2 * h.e) := one_le_pow₀ (by linarith)
        exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) hE_M_ge1
      have hpl_le : Real.posLog ‖h.Q u‖ ≤
          Real.log (max K₁ 1) + (2 * (h.e : ℝ)) * Real.log (1 + r) +
            M * Real.log (2 * M / h.c + 1) := by
        have hpl1 : Real.posLog ‖h.Q u‖ ≤ Real.log (max K₁ 1 * (1 + r) ^ (2 * h.e) * E_M) := by
          unfold Real.posLog
          apply max_le (Real.log_nonneg hrhs_ge1)
          by_cases hQu0 : ‖h.Q u‖ = 0
          · rw [hQu0, Real.log_zero]; exact Real.log_nonneg hrhs_ge1
          · exact Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hQu0)) hQu_le
        have hK1p : (0 : ℝ) < max K₁ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have h1rp : (0 : ℝ) < (1 + r) ^ (2 * h.e) := by positivity
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
          Real.log_mul hK1p.ne' h1rp.ne', Real.log_pow, Real.log_exp] at hpl1
        simpa [Nat.cast_mul, Nat.cast_ofNat] using hpl1
      have hr_pow_ge1 : 1 ≤ r ^ (1 + δ) := Real.one_le_rpow hr (by linarith)
      have hterm1 : Real.log (max K₁ 1) ≤ Real.posLog (max K₁ 1) * r ^ (1 + δ) := by
        calc Real.log (max K₁ 1) ≤ Real.posLog (max K₁ 1) := le_max_right 0 _
          _ ≤ Real.posLog (max K₁ 1) * r ^ (1 + δ) := by
            nlinarith [Real.posLog_nonneg (x := max K₁ 1)]
      have hterm2 : (2 * (h.e : ℝ)) * Real.log (1 + r) ≤
          (2 * (h.e : ℝ)) * (2 ^ (1 + δ) / (1 + δ)) * r ^ (1 + δ) := by
        have h1 : Real.log (1 + r) ≤ (2 ^ (1 + δ) / (1 + δ)) * r ^ (1 + δ) := by
          calc Real.log (1 + r) ≤ Real.log (2 * r) :=
                Real.log_le_log (by linarith) (by linarith)
            _ ≤ (2 * r) ^ (1 + δ) / (1 + δ) := log_le_rpow_div (by linarith) (by linarith)
            _ = (2 ^ (1 + δ) / (1 + δ)) * r ^ (1 + δ) := by
                rw [Real.mul_rpow (by norm_num) hr_pos.le]; ring
        have he_nn : 0 ≤ 2 * (h.e : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 he_nn
        linarith
      have hterm3 : M * Real.log (2 * M / h.c + 1) ≤
          ((h.d : ℝ) / 2) * 2 * ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * r ^ (1 + δ) := by
        have hM_le : M ≤ ((h.d : ℝ) / 2) * (2 * r) := by
          dsimp only [M]; nlinarith
        have harg_le : 2 * M / h.c + 1 ≤ (2 * (h.d : ℝ) / h.c + 1) * r := by
          have : 2 * M / h.c = (h.d : ℝ) * (1 + r) / h.c := by dsimp only [M]; ring
          rw [this]
          have h1 : (h.d : ℝ) * (1 + r) / h.c ≤ (2 * (h.d : ℝ) / h.c) * r := by
            rw [div_le_iff₀ hc_pos]
            have : (2 * (h.d : ℝ) / h.c) * r * h.c = 2 * (h.d : ℝ) * r := by
              field_simp [hc_pos.ne']
            rw [this]
            nlinarith
          nlinarith
        have harg_pos : 0 < 2 * M / h.c + 1 := by
          have : 0 < 2 * M / h.c := by positivity
          linarith
        have hcoef_pos : 0 < 2 * (h.d : ℝ) / h.c + 1 := by
          have : 0 < 2 * (h.d : ℝ) / h.c := by positivity
          linarith
        have hlog_le : Real.log (2 * M / h.c + 1) ≤
            ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * r ^ δ := by
          calc Real.log (2 * M / h.c + 1)
              ≤ Real.log ((2 * (h.d : ℝ) / h.c + 1) * r) :=
                Real.log_le_log harg_pos harg_le
            _ ≤ ((2 * (h.d : ℝ) / h.c + 1) * r) ^ δ / δ :=
                log_le_rpow_div (mul_pos hcoef_pos hr_pos) hδ
            _ = ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * r ^ δ := by
                rw [Real.mul_rpow hcoef_pos.le hr_pos.le]
                ring
        have hr_split : r * r ^ δ = r ^ (1 + δ) := by
          calc r * r ^ δ = r ^ (1 : ℝ) * r ^ δ := by rw [Real.rpow_one]
            _ = r ^ (1 + δ) := (Real.rpow_add hr_pos 1 δ).symm
        have hlog_nn : 0 ≤ Real.log (2 * M / h.c + 1) := by
          apply Real.log_nonneg
          have hpos : 0 < 2 * M / h.c := by positivity
          linarith
        calc M * Real.log (2 * M / h.c + 1)
            ≤ (((h.d : ℝ) / 2) * (2 * r)) *
                (((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * r ^ δ) :=
              mul_le_mul hM_le hlog_le hlog_nn (by positivity)
          _ = ((h.d : ℝ) / 2) * 2 * ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * (r * r ^ δ) := by ring
          _ = ((h.d : ℝ) / 2) * 2 * ((2 * (h.d : ℝ) / h.c + 1) ^ δ / δ) * r ^ (1 + δ) := by
              rw [hr_split]
      have hsum3 : Real.posLog ‖h.Q u‖ ≤ C_total * r ^ (1 + δ) := by
        dsimp only [C_total]
        linarith
      exact le_trans hsum3
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr_pos.le _))
    have hint_pl : CircleIntegrable (fun u => Real.posLog ‖h.Q u‖) 0 r :=
      (Real.continuous_posLog.comp h.hQ_diff.continuous.norm).continuousOn.circleIntegrable hr_pos.le
    exact Real.circleAverage_mono_on_of_le_circle hint_pl hpt
  -- Recover `FiniteOrderMeromorphic h.Λ 1` by dividing `h.Q` by `(u + i t₀)^e (u - 1 + i t₀)^e`.
  have hp1_ord : FiniteOrderMeromorphic
      (fun u : ℂ => ((u + Complex.I * (h.t₀ : ℂ)) ^ h.e)⁻¹) 1 :=
    finiteOrderMeromorphic_inv zero_le_one
      (finiteOrderMeromorphic_pow
        (finiteOrderMeromorphic_add_const (Complex.I * (h.t₀ : ℂ)) zero_le_one) h.e)
  have hp2_ord : FiniteOrderMeromorphic
      (fun u : ℂ => ((u - 1 + Complex.I * (h.t₀ : ℂ)) ^ h.e)⁻¹) 1 := by
    have heq : (fun u : ℂ => (u - 1 + Complex.I * (h.t₀ : ℂ)) ^ h.e) =
        (fun u : ℂ => (u + (Complex.I * (h.t₀ : ℂ) - 1)) ^ h.e) := by
      ext u; congr 1; ring
    have hpow := finiteOrderMeromorphic_pow
      (finiteOrderMeromorphic_add_const (Complex.I * (h.t₀ : ℂ) - 1) zero_le_one) h.e
    rw [← heq] at hpow
    exact finiteOrderMeromorphic_inv zero_le_one hpow
  have hprod_ord := finiteOrderMeromorphic_mul zero_le_one hQ_ord
    (finiteOrderMeromorphic_mul zero_le_one hp1_ord hp2_ord)
  have hcod : (fun u : ℂ => h.Q u * (((u + Complex.I * (h.t₀ : ℂ)) ^ h.e)⁻¹ *
      ((u - 1 + Complex.I * (h.t₀ : ℂ)) ^ h.e)⁻¹)) =ᶠ[codiscrete ℂ] h.Λ := by
    have hne_cod : ∀ᶠ z in codiscrete ℂ,
        z + Complex.I * (h.t₀ : ℂ) ≠ 0 ∧ z - 1 + Complex.I * (h.t₀ : ℂ) ≠ 0 := by
      rw [Filter.codiscrete, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
      intro x _
      have h1 : ∀ᶠ z in 𝓝[≠] x, z ≠ -Complex.I * (h.t₀ : ℂ) := by
        by_cases hx : x = -Complex.I * (h.t₀ : ℂ)
        · subst hx; exact self_mem_nhdsWithin
        · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
      have h2 : ∀ᶠ z in 𝓝[≠] x, z ≠ 1 - Complex.I * (h.t₀ : ℂ) := by
        by_cases hx : x = 1 - Complex.I * (h.t₀ : ℂ)
        · subst hx; exact self_mem_nhdsWithin
        · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
      filter_upwards [h1, h2] with z hz1 hz2 _
      refine ⟨fun h0 => hz1 (by linear_combination h0), fun h0 => hz2 (by linear_combination h0)⟩
    filter_upwards [h.hQ_eq, hne_cod] with z hz ⟨h1, h2⟩
    have hp1 : (z + Complex.I * (h.t₀ : ℂ)) ^ h.e ≠ 0 := pow_ne_zero _ h1
    have hp2 : (z - 1 + Complex.I * (h.t₀ : ℂ)) ^ h.e ≠ 0 := pow_ne_zero _ h2
    rw [hz]
    field_simp [hp1, hp2]
  exact finiteOrderMeromorphic_congr_codiscrete hprod_ord h.hΛ_mero hcod

/-- Proof of Lemma 3.2 (Artin--Hecke continuation of finite order). -/
theorem lemma_3_2_artin_hecke_proof (d : ArtinHeckeData) :
    FiniteOrderMeromorphic d.Λ 1 ∧
    (∀ u : ℂ, d.Λ u = d.ε_fn u * d.Λ_tilde (1 - u)) := by
  refine ⟨?_, d.h_fe⟩
  have hprod := finiteOrderMeromorphic_finset_zpow_prod Finset.univ
    (fun j : Fin d.J => (d.factors j).Λ) d.exps zero_le_one
    (fun j _ => heckeTheta_finiteOrder (d.factors j))
  exact finiteOrderMeromorphic_congr_codiscrete hprod d.hΛ_mero d.hΛ_prod.symm

end HasseWeilHolomorphy
