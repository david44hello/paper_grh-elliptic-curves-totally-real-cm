-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.PoleExclusion
import HasseWeilHolomorphy.Proofs.AbelLaplace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

namespace HasseWeilHolomorphy

open Filter Topology

/-! ### Section 3.2: Local finite tempered Euler factors and archimedean Gamma factors -/

private lemma norm_nat_cpow_neg_lt_one (q : ℕ) (hq : 2 ≤ q) (w : ℂ) (hw : 0 < w.re) :
    ‖(q : ℂ) ^ (-w)‖ < 1 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := (Complex.ofReal_natCast q).symm
  rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
    ← Complex.ofReal_log hq_pos.le, Complex.norm_exp]
  have hre : ((Real.log (q : ℝ) : ℂ) * (-w)).re = -Real.log (q : ℝ) * w.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.neg_re]
    ring
  rw [hre]
  have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  exact Real.exp_lt_one_iff.mpr (by nlinarith)

private lemma analyticAt_one_sub_mul_cpow_neg (q : ℕ) (hq : 2 ≤ q) (lam : ℂ) (hlam : ‖lam‖ = 1)
    (c : ℂ) (hc : 0 ≤ c.re) (u : ℂ) (hu : 0 < u.re) :
    AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - lam * (q : ℂ) ^ (-(z + c))) u ∧
    (1 : ℂ) - lam * (q : ℂ) ^ (-(u + c)) ≠ 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hfun : (fun z : ℂ => (1 : ℂ) - lam * (q : ℂ) ^ (-(z + c))) =
      fun z : ℂ => (1 : ℂ) - lam * Complex.exp ((Real.log (q : ℝ) : ℂ) * (-(z + c))) := by
    ext z
    have hcast : (q : ℂ) = ((q : ℝ) : ℂ) := (Complex.ofReal_natCast q).symm
    rw [hcast, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le]
  constructor
  · rw [hfun]
    exact analyticAt_const.sub (analyticAt_const.mul
      ((analyticAt_const.mul (analyticAt_id.add analyticAt_const).neg).cexp))
  · intro h0
    have heq : lam * (q : ℂ) ^ (-(u + c)) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_mul, hlam, one_mul, norm_one] at hnorm
    have hlt := norm_nat_cpow_neg_lt_one q hq (u + c) (by simp; linarith)
    linarith

private lemma analyticAt_list_prod {α : Type*} (l : List α) (f : α → ℂ → ℂ) (u : ℂ)
    (hf : ∀ a ∈ l, AnalyticAt ℂ (f a) u ∧ f a u ≠ 0) :
    AnalyticAt ℂ (fun z => (l.map (fun a => f a z)).prod) u ∧
    (l.map (fun a => f a u)).prod ≠ 0 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact ⟨analyticAt_const, one_ne_zero⟩
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := hf a List.mem_cons_self
    have htl := ih (fun b hb => hf b (List.mem_cons_of_mem a hb))
    exact ⟨ha.1.mul htl.1, mul_ne_zero ha.2 htl.2⟩

private lemma analyticAt_gammaR_of_re_pos (w : ℂ) (hw : 0 < w.re) :
    AnalyticAt ℂ gammaR w ∧ gammaR w ≠ 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hpow_an : AnalyticAt ℂ (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) w := by
    have hfun : (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) =
        fun z : ℂ => Complex.exp (Complex.log (Real.pi : ℂ) * (-z / 2)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero hpi_ne]
    rw [hfun]
    exact (analyticAt_const.mul (analyticAt_id.neg.div analyticAt_const two_ne_zero)).cexp
  have hpow_ne : (Real.pi : ℂ) ^ (-w / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _
  have hG_an : AnalyticAt ℂ (fun z : ℂ => Complex.Gamma (z / 2)) w := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ => Complex.Gamma (z / 2)) {z : ℂ | 0 < z.re} := by
      intro z hz
      have hz_re : 0 < z.re := hz
      have hnot_neg : ∀ m : ℕ, z / 2 ≠ -(m : ℂ) := by
        intro m hm
        have hre_eq := congrArg Complex.re hm
        simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.natCast_re] at hre_eq
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have h1 := (Complex.differentiableAt_Gamma (z / 2) hnot_neg).comp z
        ((differentiableAt_id (x := z)).div_const (2 : ℂ))
      exact h1.differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw
  have hG_ne : Complex.Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    have : (w / 2).re = w.re / 2 := by simp
    rw [this]; exact half_pos hw)
  exact ⟨hpow_an.mul hG_an, mul_ne_zero hpow_ne hG_ne⟩

private lemma analyticAt_gammaC_of_re_pos (w : ℂ) (hw : 0 < w.re) :
    AnalyticAt ℂ gammaC w ∧ gammaC w ≠ 0 := by
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hpow_an : AnalyticAt ℂ (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) w := by
    have hfun : (fun z : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-z)) =
        fun z : ℂ => 2 * Complex.exp (Complex.log (2 * (Real.pi : ℂ)) * (-z)) := by
      ext z; rw [Complex.cpow_def_of_ne_zero h2pi_ne]
    rw [hfun]
    exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id.neg).cexp)
  have hpow_ne : 2 * (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi_ne]
    exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)
  have hG_an : AnalyticAt ℂ Complex.Gamma w := by
    have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
      intro z hz
      have hz_re : 0 < z.re := hz
      have hnot_neg : ∀ m : ℕ, z ≠ -(m : ℂ) := by
        intro m hm
        have hre_eq := congrArg Complex.re hm
        simp only [Complex.neg_re, Complex.natCast_re] at hre_eq
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact (Complex.differentiableAt_Gamma z hnot_neg).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw
  have hG_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hw
  exact ⟨hpow_an.mul hG_an, mul_ne_zero hpow_ne hG_ne⟩

/-- Proof of Section 3.2: all finite tempered Weil--Deligne local Euler factors and
archimedean Gamma factors are analytic and nonvanishing on `Re u > 0`. -/
theorem section_3_2_local_factors_unit_proof :
    (∀ (q k : ℕ) (eigs : List ℂ), 2 ≤ q → (∀ lam ∈ eigs, ‖lam‖ = 1) →
      ∀ u : ℂ, 0 < u.re →
        AnalyticAt ℂ (localTemperedEulerFactor q k eigs) u ∧
        localTemperedEulerFactor q k eigs u ≠ 0) ∧
    (∀ (ε t : ℝ), 0 ≤ ε → ∀ u : ℂ, 0 < u.re →
      AnalyticAt ℂ (fun z => gammaR (z + (ε : ℂ) + Complex.I * (t : ℂ))) u ∧
      gammaR (u + (ε : ℂ) + Complex.I * (t : ℂ)) ≠ 0) ∧
    (∀ (b : ℤ) (t : ℝ), ∀ u : ℂ, 0 < u.re →
      AnalyticAt ℂ (fun z => gammaC (z + ((|b| : ℝ) / 2 : ℂ) + Complex.I * (t : ℂ))) u ∧
      gammaC (u + ((|b| : ℝ) / 2 : ℂ) + Complex.I * (t : ℂ)) ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q k eigs hq heigs u hu
    have hc_re : (0 : ℝ) ≤ ((k : ℂ) / 2).re := by
      have : ((k : ℂ) / 2).re = (k : ℝ) / 2 := by simp
      rw [this]; positivity
    have hprod := analyticAt_list_prod eigs
      (fun lam z => (1 : ℂ) - lam * (q : ℂ) ^ (-(z + (k : ℂ) / 2))) u
      (fun lam hlam => analyticAt_one_sub_mul_cpow_neg q hq lam (heigs lam hlam)
        ((k : ℂ) / 2) hc_re u hu)
    exact ⟨hprod.1.inv hprod.2, inv_ne_zero hprod.2⟩
  · intro ε t hε u hu
    let shift : ℂ → ℂ := fun z => z + (ε : ℂ) + Complex.I * (t : ℂ)
    have hshift_an : AnalyticAt ℂ shift u :=
      (analyticAt_id.add analyticAt_const).add analyticAt_const
    have hre : 0 < (shift u).re := by simp [shift]; linarith
    have hg := analyticAt_gammaR_of_re_pos (shift u) hre
    exact ⟨hg.1.comp hshift_an, hg.2⟩
  · intro b t u hu
    let shift : ℂ → ℂ := fun z => z + ((|b| : ℝ) / 2 : ℂ) + Complex.I * (t : ℂ)
    have hshift_an : AnalyticAt ℂ shift u :=
      (analyticAt_id.add analyticAt_const).add analyticAt_const
    have hre : 0 < (shift u).re := by
      have hb : (0 : ℝ) ≤ (|b| : ℝ) / 2 := by positivity
      simp only [shift, Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, Complex.ofReal_im,
        mul_zero, sub_zero, add_zero]
      linarith
    have hg := analyticAt_gammaC_of_re_pos (shift u) hre
    exact ⟨hg.1.comp hshift_an, hg.2⟩

/-! ### Helper lemmas for Theorem 2.5 -/

private lemma analyticAt_omittedPlacesQuotient (places : List (ℕ × List ℂ))
    (hplaces : ∀ p ∈ places, 2 ≤ p.1 ∧ ∀ lam ∈ p.2, ‖lam‖ = 1) (e : ℕ)
    (u : ℂ) (hu : 0 < u.re) :
    AnalyticAt ℂ (omittedPlacesQuotient places e) u ∧
    omittedPlacesQuotient places e u ≠ 0 := by
  unfold omittedPlacesQuotient
  refine analyticAt_list_prod places (fun p z =>
    (p.2.map (fun lam => (1 : ℂ) - lam * (p.1 : ℂ) ^ (-z))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-z)) ^ e) u fun p hp => ?_
  have hnum := analyticAt_list_prod p.2
    (fun lam z => (1 : ℂ) - lam * (p.1 : ℂ) ^ (-z)) u fun lam hlam => by
      have h := analyticAt_one_sub_mul_cpow_neg p.1 (hplaces p hp).1 lam
        ((hplaces p hp).2 lam hlam) 0 (by simp) u hu
      simpa using h
  have hden1 := analyticAt_one_sub_mul_cpow_neg p.1 (hplaces p hp).1 1 (by simp) 0 (by simp) u hu
  have hden1' : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - (p.1 : ℂ) ^ (-z)) u ∧
      (1 : ℂ) - (p.1 : ℂ) ^ (-u) ≠ 0 := by
    simpa using hden1
  have hden : AnalyticAt ℂ (fun z : ℂ => ((1 : ℂ) - (p.1 : ℂ) ^ (-z)) ^ e) u ∧
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e ≠ 0 :=
    ⟨hden1'.1.pow e, pow_ne_zero e hden1'.2⟩
  exact ⟨hnum.1.div hden.1 hden.2, div_ne_zero hnum.2 hden.2⟩

private lemma analyticAt_omittedPlacesQuotientDual (places : List (ℕ × List ℂ))
    (hplaces : ∀ p ∈ places, 2 ≤ p.1 ∧ ∀ lam ∈ p.2, ‖lam‖ = 1) (e : ℕ)
    (u : ℂ) (hu : 0 < u.re) :
    AnalyticAt ℂ (omittedPlacesQuotientDual places e) u ∧
    omittedPlacesQuotientDual places e u ≠ 0 := by
  unfold omittedPlacesQuotientDual
  refine analyticAt_list_prod places (fun p z =>
    (p.2.map (fun lam => (1 : ℂ) - lam⁻¹ * (p.1 : ℂ) ^ (-z))).prod /
      ((1 : ℂ) - (p.1 : ℂ) ^ (-z)) ^ e) u fun p hp => ?_
  have hnum := analyticAt_list_prod p.2
    (fun lam z => (1 : ℂ) - lam⁻¹ * (p.1 : ℂ) ^ (-z)) u fun lam hlam => by
      have hinv : ‖lam⁻¹‖ = 1 := by rw [norm_inv, (hplaces p hp).2 lam hlam, inv_one]
      have h := analyticAt_one_sub_mul_cpow_neg p.1 (hplaces p hp).1 lam⁻¹ hinv 0 (by simp) u hu
      simpa using h
  have hden1 := analyticAt_one_sub_mul_cpow_neg p.1 (hplaces p hp).1 1 (by simp) 0 (by simp) u hu
  have hden1' : AnalyticAt ℂ (fun z : ℂ => (1 : ℂ) - (p.1 : ℂ) ^ (-z)) u ∧
      (1 : ℂ) - (p.1 : ℂ) ^ (-u) ≠ 0 := by
    simpa using hden1
  have hden : AnalyticAt ℂ (fun z : ℂ => ((1 : ℂ) - (p.1 : ℂ) ^ (-z)) ^ e) u ∧
      ((1 : ℂ) - (p.1 : ℂ) ^ (-u)) ^ e ≠ 0 :=
    ⟨hden1'.1.pow e, pow_ne_zero e hden1'.2⟩
  exact ⟨hnum.1.div hden.1 hden.2, div_ne_zero hnum.2 hden.2⟩

private lemma analyticAt_add_const (c u : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => z + c) u :=
  analyticAt_id.add analyticAt_const

private lemma analyticAt_sub_const (c u : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => z - c) u :=
  analyticAt_id.sub analyticAt_const

private lemma analyticAt_comp_add_const {f : ℂ → ℂ} {c u : ℂ} (hf : AnalyticAt ℂ f (u + c)) :
    AnalyticAt ℂ (fun z : ℂ => f (z + c)) u :=
  AnalyticAt.comp (f := fun z : ℂ => z + c) hf (analyticAt_add_const c u)

private lemma analyticAt_comp_sub_const {f : ℂ → ℂ} {c u : ℂ} (hf : AnalyticAt ℂ f (u - c)) :
    AnalyticAt ℂ (fun z : ℂ => f (z - c)) u :=
  AnalyticAt.comp (f := fun z : ℂ => z - c) hf (analyticAt_sub_const c u)

private lemma analyticAt_one_sub (u : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => 1 - z) u :=
  analyticAt_const.sub analyticAt_id

private lemma meromorphic_comp_add_const {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    Meromorphic (fun u => f (u + c)) := fun u =>
  MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z + c) (hf (u + c)) (analyticAt_add_const c u)

private lemma meromorphic_comp_sub_const {f : ℂ → ℂ} (hf : Meromorphic f) (c : ℂ) :
    Meromorphic (fun u => f (u - c)) := fun u =>
  MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z - c) (hf (u - c)) (analyticAt_sub_const c u)

private lemma meromorphic_comp_one_sub {f : ℂ → ℂ} (hf : Meromorphic f) :
    Meromorphic (fun u => f (1 - u)) := fun u =>
  MeromorphicAt.comp_analyticAt (g := fun z : ℂ => 1 - z) (hf (1 - u)) (analyticAt_one_sub u)

private lemma meromorphicOrderAt_comp_add_const {f : ℂ → ℂ} (_hf : Meromorphic f) (c u : ℂ) :
    meromorphicOrderAt (fun z => f (z + c)) u = meromorphicOrderAt f (u + c) := by
  have hderiv : deriv (fun z : ℂ => z + c) u ≠ 0 := by simp
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_add_const c u) hderiv

private lemma meromorphicOrderAt_comp_one_sub {f : ℂ → ℂ} (_hf : Meromorphic f) (u : ℂ) :
    meromorphicOrderAt (fun z => f (1 - z)) u = meromorphicOrderAt f (1 - u) := by
  have hderiv : deriv (fun z : ℂ => 1 - z) u ≠ 0 := by simp
  exact meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_one_sub u) hderiv

private lemma analyticAt_meromorphicOrderAt_eq_zero {f : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    meromorphicOrderAt f u = (0 : ℤ) :=
  hf.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne

/-- Connectedness principle for `meromorphicOrderAt = ⊤` on an open preconnected set `U`:
either `meromorphicOrderAt h z = ⊤` for all `z ∈ U`, or for no `z ∈ U`. -/
private lemma meromorphicOrderAt_eq_top_or_ne_top_on_preconnected
    {h : ℂ → ℂ} {U : Set ℂ} (hU_open : IsOpen U) (hU_pre : IsPreconnected U)
    (hh : MeromorphicOn h U) :
    (∀ z ∈ U, meromorphicOrderAt h z = ⊤) ∨ (∀ z ∈ U, meromorphicOrderAt h z ≠ ⊤) := by
  let S : Set ℂ := {z ∈ U | meromorphicOrderAt h z = ⊤}
  let T : Set ℂ := {z ∈ U | meromorphicOrderAt h z ≠ ⊤}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    have htop : ∀ᶠ w in 𝓝[≠] z, h w = 0 := meromorphicOrderAt_eq_top_iff.mp hz.2
    rw [eventually_nhdsWithin_iff] at htop
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ U ∧ (w ≠ z → h w = 0) :=
      Filter.Eventually.and (hU_open.mem_nhds hz.1) htop
    rw [Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun w hw => ⟨(hball hw).1, ?_⟩⟩
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen (Metric.ball z r \ {z}) := Metric.isOpen_ball.sdiff isClosed_singleton
    by_cases hwz : w = z
    · subst hwz; exact meromorphicOrderAt_eq_top_iff.mp hz.2
    · filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hw, hwz⟩)] with y hy
      exact (hball hy.1).2 hy.2
  have hT_open : IsOpen T := by
    rw [Metric.isOpen_iff]
    intro z hz
    have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hh z hz.1)).mp hz.2
    rw [eventually_nhdsWithin_iff] at hne
    have hmem : ∀ᶠ w in 𝓝 z, w ∈ U ∧ (w ≠ z → h w ≠ 0) :=
      Filter.Eventually.and (hU_open.mem_nhds hz.1) hne
    rw [Metric.eventually_nhds_iff] at hmem
    rcases hmem with ⟨r, hr, hball⟩
    refine ⟨r, hr, fun w hw => ⟨(hball hw).1, ?_⟩⟩
    by_cases hwz : w = z
    · subst hwz; exact hz.2
    · rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hh w (hball hw).1)]
      have hopen : IsOpen (Metric.ball z r \ {z}) := Metric.isOpen_ball.sdiff isClosed_singleton
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds ⟨hw, hwz⟩)] with y hy
      exact (hball hy.1).2 hy.2
  by_cases hS : (U ∩ S).Nonempty
  · by_cases hT : (U ∩ T).Nonempty
    · exfalso
      have hsub : U ⊆ S ∪ T := fun z hz => by
        by_cases h0 : meromorphicOrderAt h z = ⊤
        · exact Or.inl ⟨hz, h0⟩
        · exact Or.inr ⟨hz, h0⟩
      obtain ⟨z, _, hzS, hzT⟩ := hU_pre S T hS_open hT_open hsub hS hT
      exact hzT.2 hzS.2
    · left
      intro z hz
      by_contra hne
      exact hT ⟨z, hz, ⟨hz, hne⟩⟩
  · right
    intro z hz htop
    exact hS ⟨z, hz, ⟨hz, htop⟩⟩

/-- Meromorphic identity theorem on the open half-plane `{u : ℂ | 1/2 < u.re}`:
if `f` is meromorphic and `g` is analytic on `{u | 1/2 < u.re}`, and `f u = g u`
for all `u` with `1 < u.re`, then `f =ᶠ[𝓝[≠] u] g` at every `u` with `1/2 < u.re`. -/
private lemma meromorphic_eq_analytic_on_right_half
    {f g : ℂ → ℂ} (hf : Meromorphic f)
    (hg : AnalyticOnNhd ℂ g {u : ℂ | (1 : ℝ) / 2 < u.re})
    (hgt1 : ∀ u : ℂ, 1 < u.re → f u = g u) :
    ∀ u : ℂ, (1 : ℝ) / 2 < u.re → f =ᶠ[𝓝[≠] u] g := by
  let U : Set ℂ := {u : ℂ | (1 : ℝ) / 2 < u.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    show (1 : ℝ) / 2 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    have hx' : (1 : ℝ) / 2 < x.re := hx
    have hy' : (1 : ℝ) / 2 < y.re := hy
    have hσ : a * ((1 : ℝ) / 2) + b * ((1 : ℝ) / 2) = (1 : ℝ) / 2 := by
      linear_combination ((1 : ℝ) / 2) * hab
    have h1 : a * ((1 : ℝ) / 2) ≤ a * x.re := mul_le_mul_of_nonneg_left hx'.le ha
    have h2 : b * ((1 : ℝ) / 2) ≤ b * y.re := mul_le_mul_of_nonneg_left hy'.le hb
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; simpa using hy'
    · have h1' : a * ((1 : ℝ) / 2) < a * x.re :=
        mul_lt_mul_of_pos_left hx' (lt_of_le_of_ne ha (Ne.symm ha0))
      linarith
  have hdiff_mero : MeromorphicOn (fun z => f z - g z) U :=
    fun z hz => (hf z).sub (hg z hz).meromorphicAt
  have h2 : (2 : ℂ) ∈ U := by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num
  have hord2 : meromorphicOrderAt (fun z => f z - g z) 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with z hz
    simp [hgt1 z hz]
  have hord_all : ∀ u ∈ U, meromorphicOrderAt (fun z => f z - g z) u = ⊤ := by
    rcases meromorphicOrderAt_eq_top_or_ne_top_on_preconnected hU_open hU_pre hdiff_mero with h | h
    · exact h
    · exact absurd hord2 (h 2 h2)
  intro u hu
  have htop := meromorphicOrderAt_eq_top_iff.mp (hord_all u hu)
  filter_upwards [htop] with z hz
  exact sub_eq_zero.mp hz

/-- Proof of Theorem 2.5(a): `H(u) = Λ(u) / Λ_D(u + it_0)^e` extends to an entire function
whose zeros all lie on the critical line `Re u = 1/2`. -/
theorem theorem_2_5a_quotient_entire_grh_proof (d : PoleExclusionData) :
    ∃ H : ℂ → ℂ,
      Differentiable ℂ H ∧
      H =ᶠ[Filter.codiscrete ℂ]
        (fun u => d.Λ u / (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) ∧
      ∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → H u ≠ 0 := by
  let H_raw : ℂ → ℂ := fun u => d.Λ u / (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e
  let H_tilde : ℂ → ℂ := fun u => d.Λ_tilde u / (d.D_zeta.Λ_D (u - Complex.I * (d.t₀ : ℂ))) ^ d.e
  have hH_mero : Meromorphic H_raw := fun u =>
    (d.hΛ_mero u).div ((meromorphic_comp_add_const d.D_zeta.h_mero (Complex.I * (d.t₀ : ℂ)) u).pow d.e)
  have hHt_mero : Meromorphic H_tilde := fun u =>
    (d.hΛ_tilde_mero u).div ((meromorphic_comp_sub_const d.D_zeta.h_mero (Complex.I * (d.t₀ : ℂ)) u).pow d.e)
  -- Local analytic unit factor E(u) on Re u ≥ 1/2
  let E : ℂ → ℂ := fun u =>
    d.Φ_S u * omittedPlacesQuotient d.omittedPlaces d.e (u + Complex.I * (d.t₀ : ℂ)) *
      ((d.Φ_DS (u + Complex.I * (d.t₀ : ℂ))) ^ d.e)⁻¹
  have hE_an_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ E u ∧ E u ≠ 0 := by
    intro u hu
    have hre_pos : 0 < (u + Complex.I * (d.t₀ : ℂ)).re := by simp; linarith
    have hQ := analyticAt_omittedPlacesQuotient d.omittedPlaces d.h_omitted_valid d.e _ hre_pos
    have hQ_comp : AnalyticAt ℂ (fun z => omittedPlacesQuotient d.omittedPlaces d.e (z + Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_add_const hQ.1
    have hDS_an : AnalyticAt ℂ (fun z => d.Φ_DS (z + Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_add_const (d.hΦ_DS_analytic _ hre_pos)
    have hDS_ne := d.hΦ_DS_ne _ hre_pos
    refine ⟨((d.hΦ_S_analytic u hu).mul hQ_comp).mul ((hDS_an.pow d.e).inv (pow_ne_zero d.e hDS_ne)),
      mul_ne_zero (mul_ne_zero (d.hΦ_S_ne u hu) hQ.2) (inv_ne_zero (pow_ne_zero d.e hDS_ne))⟩
  let E_tilde : ℂ → ℂ := fun u =>
    d.Φ_S_tilde u * omittedPlacesQuotientDual d.omittedPlaces d.e (u - Complex.I * (d.t₀ : ℂ)) *
      ((d.Φ_DS (u - Complex.I * (d.t₀ : ℂ))) ^ d.e)⁻¹
  have hEt_an_ne : ∀ u : ℂ, (1 : ℝ) / 2 ≤ u.re → AnalyticAt ℂ E_tilde u ∧ E_tilde u ≠ 0 := by
    intro u hu
    have hre_pos : 0 < (u - Complex.I * (d.t₀ : ℂ)).re := by simp; linarith
    have hQ := analyticAt_omittedPlacesQuotientDual d.omittedPlaces d.h_omitted_valid d.e _ hre_pos
    have hQ_comp : AnalyticAt ℂ (fun z => omittedPlacesQuotientDual d.omittedPlaces d.e (z - Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_sub_const hQ.1
    have hDS_an : AnalyticAt ℂ (fun z => d.Φ_DS (z - Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_sub_const (d.hΦ_DS_analytic _ hre_pos)
    have hDS_ne := d.hΦ_DS_ne _ hre_pos
    refine ⟨((d.hΦ_S_tilde_analytic u hu).mul hQ_comp).mul
        ((hDS_an.pow d.e).inv (pow_ne_zero d.e hDS_ne)),
      mul_ne_zero (mul_ne_zero (d.hΦ_S_tilde_ne u hu) hQ.2) (inv_ne_zero (pow_ne_zero d.e hDS_ne))⟩
  -- Analyticity of E * F and E_tilde * F_tilde on Re u > 1/2
  let EF : ℂ → ℂ := fun u => E u * d.chenM.F (u + Complex.I * (d.t₀ : ℂ))
  let EF_tilde : ℂ → ℂ := fun u => E_tilde u * d.chenDual.F (u - Complex.I * (d.t₀ : ℂ))
  have hF_an : AnalyticOnNhd ℂ d.chenM.F {u : ℂ | (1 : ℝ) / 2 < u.re} :=
    d.chenM.hF_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hFt_an : AnalyticOnNhd ℂ d.chenDual.F {u : ℂ | (1 : ℝ) / 2 < u.re} :=
    d.chenDual.hF_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hEF_an_ne : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → AnalyticAt ℂ EF u ∧ EF u ≠ 0 := by
    intro u hu
    have hE := hE_an_ne u hu.le
    have hu' : (1 : ℝ) / 2 < (u + Complex.I * (d.t₀ : ℂ)).re := by
      have : (u + Complex.I * (d.t₀ : ℂ)).re = u.re := by simp
      rw [this]; exact hu
    have hF_comp : AnalyticAt ℂ (fun z => d.chenM.F (z + Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_add_const (hF_an _ hu')
    exact ⟨hE.1.mul hF_comp, mul_ne_zero hE.2 (d.chenM.hF_ne _ hu')⟩
  have hEFt_an_ne : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → AnalyticAt ℂ EF_tilde u ∧ EF_tilde u ≠ 0 := by
    intro u hu
    have hE := hEt_an_ne u hu.le
    have hu' : (1 : ℝ) / 2 < (u - Complex.I * (d.t₀ : ℂ)).re := by
      have : (u - Complex.I * (d.t₀ : ℂ)).re = u.re := by simp
      rw [this]; exact hu
    have hFt_comp : AnalyticAt ℂ (fun z => d.chenDual.F (z - Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_sub_const (hFt_an _ hu')
    exact ⟨hE.1.mul hFt_comp, mul_ne_zero hE.2 (d.chenDual.hF_ne _ hu')⟩
  -- Agreement H_raw = EF and H_tilde = EF_tilde on Re u > 1
  have hH_eq_gt1 : ∀ u : ℂ, 1 < u.re → H_raw u = EF u := by
    intro u hu
    have hu' : 1 < (u + Complex.I * (d.t₀ : ℂ)).re := by simp; exact hu
    simp only [H_raw, EF, E, d.hΛ_factor u hu, d.hΛD_factor _ hu']
    have hrel := d.hF_rel u hu
    rw [mul_pow]
    have h1 : d.Φ_DS (u + Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 :=
      pow_ne_zero d.e (d.hΦ_DS_ne _ (by linarith))
    have h2 : d.ζ_S (u + Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 :=
      pow_ne_zero d.e (d.hζ_ne _ hu')
    calc d.Φ_S u * d.L_S u / (d.Φ_DS (u + Complex.I * (d.t₀ : ℂ)) ^ d.e * d.ζ_S (u + Complex.I * (d.t₀ : ℂ)) ^ d.e)
        = d.Φ_S u * (d.L_S u / d.ζ_S (u + Complex.I * (d.t₀ : ℂ)) ^ d.e) *
            (d.Φ_DS (u + Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ := by field_simp [h1, h2]
      _ = d.Φ_S u * (omittedPlacesQuotient d.omittedPlaces d.e (u + Complex.I * (d.t₀ : ℂ)) *
            d.chenM.F (u + Complex.I * (d.t₀ : ℂ))) *
            (d.Φ_DS (u + Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ := by rw [hrel]
      _ = d.Φ_S u * omittedPlacesQuotient d.omittedPlaces d.e (u + Complex.I * (d.t₀ : ℂ)) *
            (d.Φ_DS (u + Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ *
            d.chenM.F (u + Complex.I * (d.t₀ : ℂ)) := by ring
  have hHt_eq_gt1 : ∀ u : ℂ, 1 < u.re → H_tilde u = EF_tilde u := by
    intro u hu
    have hu' : 1 < (u - Complex.I * (d.t₀ : ℂ)).re := by simp; exact hu
    simp only [H_tilde, EF_tilde, E_tilde, d.hΛ_tilde_factor u hu, d.hΛD_factor _ hu']
    have hrel := d.hF_tilde_rel u hu
    rw [mul_pow]
    have h1 : d.Φ_DS (u - Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 :=
      pow_ne_zero d.e (d.hΦ_DS_ne _ (by linarith))
    have h2 : d.ζ_S (u - Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 :=
      pow_ne_zero d.e (d.hζ_ne _ hu')
    calc d.Φ_S_tilde u * d.L_S_tilde u / (d.Φ_DS (u - Complex.I * (d.t₀ : ℂ)) ^ d.e * d.ζ_S (u - Complex.I * (d.t₀ : ℂ)) ^ d.e)
        = d.Φ_S_tilde u * (d.L_S_tilde u / d.ζ_S (u - Complex.I * (d.t₀ : ℂ)) ^ d.e) *
            (d.Φ_DS (u - Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ := by field_simp [h1, h2]
      _ = d.Φ_S_tilde u * (omittedPlacesQuotientDual d.omittedPlaces d.e (u - Complex.I * (d.t₀ : ℂ)) *
            d.chenDual.F (u - Complex.I * (d.t₀ : ℂ))) *
            (d.Φ_DS (u - Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ := by rw [hrel]
      _ = d.Φ_S_tilde u * omittedPlacesQuotientDual d.omittedPlaces d.e (u - Complex.I * (d.t₀ : ℂ)) *
            (d.Φ_DS (u - Complex.I * (d.t₀ : ℂ)) ^ d.e)⁻¹ *
            d.chenDual.F (u - Complex.I * (d.t₀ : ℂ)) := by ring
  -- Meromorphic identity on Re u > 1/2
  have hH_eq_right : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → H_raw =ᶠ[𝓝[≠] u] EF :=
    meromorphic_eq_analytic_on_right_half hH_mero (fun u hu => (hEF_an_ne u hu).1) hH_eq_gt1
  have hHt_eq_right : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → H_tilde =ᶠ[𝓝[≠] u] EF_tilde :=
    meromorphic_eq_analytic_on_right_half hHt_mero (fun u hu => (hEFt_an_ne u hu).1) hHt_eq_gt1
  -- Functional equation H_raw u = ε_fn u * H_tilde (1 - u)
  have hH_fe : ∀ u : ℂ, H_raw u = d.ε_fn u * H_tilde (1 - u) := by
    intro u
    simp only [H_raw, H_tilde]
    have hsub : 1 - u - Complex.I * (d.t₀ : ℂ) = 1 - (u + Complex.I * (d.t₀ : ℂ)) := by ring
    rw [hsub, d.D_zeta.h_fe, d.h_fe u]
    ring
  -- Step 1: meromorphicOrderAt H_raw u = 0 for all u with u.re ≠ 1/2
  have hord_right : ∀ u : ℂ, (1 : ℝ) / 2 < u.re → meromorphicOrderAt H_raw u = (0 : ℤ) := by
    intro u hu
    rw [meromorphicOrderAt_congr (hH_eq_right u hu)]
    exact analyticAt_meromorphicOrderAt_eq_zero (hEF_an_ne u hu).1 (hEF_an_ne u hu).2
  have hord_left : ∀ u : ℂ, u.re < (1 : ℝ) / 2 → meromorphicOrderAt H_raw u = (0 : ℤ) := by
    intro u hu
    have h1u : (1 : ℝ) / 2 < (1 - u).re := by simp; linarith
    have hfun : H_raw = fun z => d.ε_fn z * H_tilde (1 - z) := funext hH_fe
    rw [hfun]
    have hmul := meromorphicOrderAt_mul (f := d.ε_fn) (g := fun z => H_tilde (1 - z))
      (d.hε_diff.analyticAt u).meromorphicAt (meromorphic_comp_one_sub hHt_mero u)
    change meromorphicOrderAt (d.ε_fn * fun z => H_tilde (1 - z)) u = (0 : ℤ)
    rw [hmul]
    have hε_ord : meromorphicOrderAt d.ε_fn u = (0 : ℤ) :=
      analyticAt_meromorphicOrderAt_eq_zero (d.hε_diff.analyticAt u) (d.hε_ne u)
    have hHt_ord : meromorphicOrderAt (fun z => H_tilde (1 - z)) u = (0 : ℤ) := by
      rw [meromorphicOrderAt_comp_one_sub hHt_mero u,
        meromorphicOrderAt_congr (hHt_eq_right (1 - u) h1u)]
      exact analyticAt_meromorphicOrderAt_eq_zero (hEFt_an_ne (1 - u) h1u).1 (hEFt_an_ne (1 - u) h1u).2
    rw [hε_ord, hHt_ord]; simp
  -- Step 2: Critical-line pole exclusion: meromorphicOrderAt H_raw u₀ ≥ 0 for u₀.re = 1/2
  have hord_line : ∀ u₀ : ℂ, u₀.re = (1 : ℝ) / 2 → (0 : WithTop ℤ) ≤ meromorphicOrderAt H_raw u₀ := by
    intro u₀ hu₀
    have hne_top : meromorphicOrderAt H_raw u₀ ≠ ⊤ := by
      intro htop
      have htop' : ∀ᶠ z in 𝓝[≠] u₀, H_raw z = 0 := meromorphicOrderAt_eq_top_iff.mp htop
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at htop'
      rcases htop' with ⟨δ, hδ, hzero⟩
      let u₁ : ℂ := u₀ + ((δ / 2 : ℝ) : ℂ)
      have hu₁_dist : dist u₁ u₀ < δ := by
        simp only [u₁, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hδ)]
        linarith
      have hu₁_ne : u₁ ≠ u₀ := by
        intro h; have := congrArg Complex.re h; simp [u₁] at this; linarith
      have hu₁_re : (1 : ℝ) / 2 < u₁.re := by simp [u₁, hu₀]; linarith
      have hord1 : meromorphicOrderAt H_raw u₁ = ⊤ := by
        rw [meromorphicOrderAt_eq_top_iff]
        have hopen : IsOpen (Metric.ball u₀ δ \ {u₀}) :=
          Metric.isOpen_ball.sdiff isClosed_singleton
        have hmem : u₁ ∈ Metric.ball u₀ δ \ {u₀} := ⟨hu₁_dist, hu₁_ne⟩
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with z hz
        exact hzero hz.1 hz.2
      rw [hord_right u₁ hu₁_re] at hord1
      exact WithTop.coe_ne_top hord1
    obtain ⟨m, hm_sym⟩ := WithTop.ne_top_iff_exists.mp hne_top
    have hm : meromorphicOrderAt H_raw u₀ = m := hm_sym.symm
    rw [hm]
    suffices hle : (0 : ℤ) ≤ m by exact WithTop.coe_le_coe.mpr hle
    obtain ⟨g, hg_an, hg_ne, hH_laurent⟩ := (meromorphicOrderAt_eq_int_iff (hH_mero u₀)).mp hm
    have hE_an := (hE_an_ne u₀ hu₀.ge).1
    have hE_ne := (hE_an_ne u₀ hu₀.ge).2
    have hlogg_cont : ContinuousAt (fun u => -deriv g u / g u) u₀ :=
      (hg_an.deriv.continuousAt.neg).div hg_an.continuousAt hg_ne
    have hlogE_cont : ContinuousAt (fun u => -deriv E u / E u) u₀ :=
      (hE_an.deriv.continuousAt.neg).div hE_an.continuousAt hE_ne
    have hbound_ev : ∀ᶠ u in 𝓝 u₀,
        ‖-deriv g u / g u‖ ≤ ‖-deriv g u₀ / g u₀‖ + 1 ∧
        ‖-deriv E u / E u‖ ≤ ‖-deriv E u₀ / E u₀‖ + 1 ∧
        g u ≠ 0 ∧ E u ≠ 0 ∧ AnalyticAt ℂ g u := by
      have h1 : ∀ᶠ u in 𝓝 u₀, ‖-deriv g u / g u‖ < ‖-deriv g u₀ / g u₀‖ + 1 :=
        (hlogg_cont.norm.eventually (gt_mem_nhds (lt_add_one _)))
      have h2 : ∀ᶠ u in 𝓝 u₀, ‖-deriv E u / E u‖ < ‖-deriv E u₀ / E u₀‖ + 1 :=
        (hlogE_cont.norm.eventually (gt_mem_nhds (lt_add_one _)))
      have h3 : ∀ᶠ u in 𝓝 u₀, g u ≠ 0 := hg_an.continuousAt.eventually_ne hg_ne
      have h4 : ∀ᶠ u in 𝓝 u₀, E u ≠ 0 := hE_an.continuousAt.eventually_ne hE_ne
      have h5 : ∀ᶠ u in 𝓝 u₀, AnalyticAt ℂ g u := hg_an.eventually_analyticAt
      filter_upwards [h1, h2, h3, h4, h5] with u hu1 hu2 hu3 hu4 hu5
      exact ⟨hu1.le, hu2.le, hu3, hu4, hu5⟩
    have hH_laurent' : ∀ᶠ u in 𝓝[≠] u₀, H_raw u = (u - u₀) ^ m * g u := by
      filter_upwards [hH_laurent] with u hu
      simpa [smul_eq_mul] using hu
    rw [eventually_nhdsWithin_iff] at hH_laurent'
    have hcomb := hbound_ev.and hH_laurent'
    rw [Metric.eventually_nhds_iff] at hcomb
    rcases hcomb with ⟨δ, hδ, hδ_prop⟩
    let B : ℝ := (‖-deriv g u₀ / g u₀‖ + 1) + (‖-deriv E u₀ / E u₀‖ + 1) +
      d.chenM.extendedConst * Real.log (2 + |u₀.im + d.t₀|)
    have hineq : ∀ ε : ℝ, 0 < ε → ε < δ → -(m : ℝ) ≤ ε * B := by
      intro ε hε hεδ
      let uε : ℂ := u₀ + (ε : ℂ)
      have huε_re : (1 : ℝ) / 2 < uε.re := by simp [uε, hu₀]; exact hε
      have huε_dist : dist uε u₀ < δ := by
        simp [uε, dist_eq_norm, Complex.norm_real, Real.norm_of_nonneg hε.le]; exact hεδ
      have huε_ne : uε ≠ u₀ := by
        intro h; have := congrArg Complex.re h; simp [uε] at this; linarith
      have hprop := hδ_prop huε_dist
      have hball_nhds : ∀ᶠ z in 𝓝 uε, z ∈ Metric.ball u₀ δ \ {u₀} :=
        (Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨huε_dist, huε_ne⟩
      have hL_eq : H_raw =ᶠ[𝓝 uε] fun z => (z - u₀) ^ m * g z := by
        filter_upwards [hball_nhds] with z hz
        exact (hδ_prop hz.1).2 hz.2
      have hR_eq : H_raw =ᶠ[𝓝[≠] uε] EF := hH_eq_right uε huε_re
      have hsub_ne : uε - u₀ ≠ 0 := sub_ne_zero.mpr huε_ne
      have hg_an_uε : AnalyticAt ℂ g uε := hprop.1.2.2.2.2
      have hlhs_an : AnalyticAt ℂ (fun z => (z - u₀) ^ m * g z) uε :=
        ((analyticAt_sub_const u₀ uε).zpow hsub_ne).mul hg_an_uε
      have hrhs_an : AnalyticAt ℂ EF uε := (hEF_an_ne uε huε_re).1
      have hLR_nhdsNE : (fun z => (z - u₀) ^ m * g z) =ᶠ[𝓝[≠] uε] EF :=
        (hL_eq.filter_mono nhdsWithin_le_nhds).symm.trans hR_eq
      have hLR_nhds : (fun z => (z - u₀) ^ m * g z) =ᶠ[𝓝 uε] EF :=
        (hlhs_an.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hrhs_an.continuousAt).mp hLR_nhdsNE
      have hval_eq : (uε - u₀) ^ m * g uε = EF uε := hLR_nhds.eq_of_nhds
      have hderiv_eq : deriv (fun z => (z - u₀) ^ m * g z) uε = deriv EF uε := hLR_nhds.deriv_eq
      have hpow_deriv : HasDerivAt (fun z : ℂ => (z - u₀) ^ m) ((m : ℂ) * (uε - u₀) ^ (m - 1)) uε := by
        have h1 : HasDerivAt (fun z : ℂ => z ^ m) ((m : ℂ) * (uε - u₀) ^ (m - 1)) (uε - u₀) :=
          hasDerivAt_zpow m (uε - u₀) (Or.inl hsub_ne)
        have h2 := h1.comp uε ((hasDerivAt_id uε).sub_const u₀)
        simpa [Function.comp_def] using h2
      have hlhs_deriv : HasDerivAt (fun z => (z - u₀) ^ m * g z)
          ((m : ℂ) * (uε - u₀) ^ (m - 1) * g uε + (uε - u₀) ^ m * deriv g uε) uε :=
        hpow_deriv.mul hg_an_uε.differentiableAt.hasDerivAt
      have hg_uε_ne : g uε ≠ 0 := hprop.1.2.2.1
      have hlogL : -deriv (fun z => (z - u₀) ^ m * g z) uε / ((uε - u₀) ^ m * g uε) =
          -(m : ℂ) / (ε : ℂ) + (-deriv g uε / g uε) := by
        rw [hlhs_deriv.deriv]
        have huε_sub : uε - u₀ = (ε : ℂ) := by simp [uε]
        have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        have hzpow_step : (uε - u₀) ^ m = (uε - u₀) ^ (m - 1) * (uε - u₀) := by
          rw [← zpow_add_one₀ hsub_ne, sub_add_cancel]
        rw [hzpow_step]
        have hpow1_ne : (uε - u₀) ^ (m - 1) ≠ 0 := zpow_ne_zero (m - 1) hsub_ne
        rw [huε_sub] at hsub_ne hpow1_ne ⊢
        field_simp [hpow1_ne, hε_ne, hg_uε_ne]
        ring
      have hE_an_uε : AnalyticAt ℂ E uε := (hE_an_ne uε huε_re.le).1
      have hE_ne_uε : E uε ≠ 0 := hprop.1.2.2.2.1
      have huε_shift : (1 : ℝ) / 2 < (uε + Complex.I * (d.t₀ : ℂ)).re := by simp [uε, hu₀]; exact hε
      have hF_diff_uε : HasDerivAt (fun z => d.chenM.F (z + Complex.I * (d.t₀ : ℂ)))
          (deriv d.chenM.F (uε + Complex.I * (d.t₀ : ℂ))) uε := by
        have h1 : HasDerivAt d.chenM.F (deriv d.chenM.F (uε + Complex.I * (d.t₀ : ℂ)))
            (uε + Complex.I * (d.t₀ : ℂ)) :=
          ((hF_an _ huε_shift).differentiableAt).hasDerivAt
        have h2 := h1.comp uε ((hasDerivAt_id uε).add_const (Complex.I * (d.t₀ : ℂ)))
        simpa [Function.comp_def] using h2
      have hEF_deriv : HasDerivAt EF
          (deriv E uε * d.chenM.F (uε + Complex.I * (d.t₀ : ℂ)) +
            E uε * deriv d.chenM.F (uε + Complex.I * (d.t₀ : ℂ))) uε :=
        hE_an_uε.differentiableAt.hasDerivAt.mul hF_diff_uε
      have hF_ne_uε : d.chenM.F (uε + Complex.I * (d.t₀ : ℂ)) ≠ 0 := d.chenM.hF_ne _ huε_shift
      have hlogR : -deriv EF uε / EF uε =
          (-deriv E uε / E uε) +
            (-deriv d.chenM.F (uε + Complex.I * (d.t₀ : ℂ)) /
              d.chenM.F (uε + Complex.I * (d.t₀ : ℂ))) := by
        rw [hEF_deriv.deriv]
        simp only [EF]
        field_simp [hE_ne_uε, hF_ne_uε]
        ring
      have hlog_eq : -(m : ℂ) / (ε : ℂ) + (-deriv g uε / g uε) =
          (-deriv E uε / E uε) +
            (-deriv d.chenM.F (uε + Complex.I * (d.t₀ : ℂ)) /
              d.chenM.F (uε + Complex.I * (d.t₀ : ℂ))) := by
        rw [← hlogL, ← hlogR, hval_eq, hderiv_eq]
      have hre_eq := congrArg Complex.re hlog_eq
      simp only [Complex.add_re] at hre_eq
      have hdiv_re : (-(m : ℂ) / (ε : ℂ)).re = -(m : ℝ) / ε := by
        rw [← Complex.ofReal_intCast, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hdiv_re] at hre_eq
      have huε_pt : uε + Complex.I * (d.t₀ : ℂ) =
          (1 : ℝ) / 2 + (ε : ℂ) + Complex.I * ((u₀.im + d.t₀ : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [uε, hu₀]
        · simp [uε]
      have hprop24 := proposition_2_4_abel_laplace_proof d.chenM (u₀.im + d.t₀) ε hε
      rw [← huε_pt] at hprop24
      have hbg : -(-deriv g uε / g uε).re ≤ ‖-deriv g u₀ / g u₀‖ + 1 := by
        calc -(-deriv g uε / g uε).re ≤ |(-deriv g uε / g uε).re| := neg_le_abs _
          _ ≤ ‖-deriv g uε / g uε‖ := Complex.abs_re_le_norm _
          _ ≤ ‖-deriv g u₀ / g u₀‖ + 1 := hprop.1.1
      have hbE : (-deriv E uε / E uε).re ≤ ‖-deriv E u₀ / E u₀‖ + 1 := by
        calc (-deriv E uε / E uε).re ≤ ‖-deriv E uε / E uε‖ := Complex.re_le_norm _
          _ ≤ ‖-deriv E u₀ / E u₀‖ + 1 := hprop.1.2.1
      have hdiv_le : -(m : ℝ) / ε ≤ B := by simp only [B]; linarith
      exact ((div_le_iff₀ hε).mp hdiv_le).trans (by rw [mul_comm])
    by_contra hm_neg
    have hm_pos : (0 : ℝ) < -(m : ℝ) := by
      have : m < 0 := lt_of_not_ge hm_neg
      have : (m : ℝ) < 0 := Int.cast_lt_zero.mpr this
      linarith
    let ε₀ : ℝ := min (δ / 2) ((-(m : ℝ)) / (2 * (|B| + 1)))
    have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ) (div_pos hm_pos (by positivity))
    have hε₀_lt : ε₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have h1 := hineq ε₀ hε₀_pos hε₀_lt
    have h2 : ε₀ * B ≤ ε₀ * (|B| + 1) := by
      have : B ≤ |B| + 1 := by linarith [le_abs_self B]
      exact mul_le_mul_of_nonneg_left this hε₀_pos.le
    have h3 : ε₀ * (|B| + 1) ≤ (-(m : ℝ)) / 2 := by
      have hle : ε₀ ≤ (-(m : ℝ)) / (2 * (|B| + 1)) := min_le_right _ _
      calc ε₀ * (|B| + 1) ≤ ((-(m : ℝ)) / (2 * (|B| + 1))) * (|B| + 1) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (-(m : ℝ)) / 2 := by field_simp [show |B| + 1 ≠ 0 by positivity]
    linarith
  -- Step 3: Assemble the normal form H = toMeromorphicNFOn H_raw Set.univ
  let H : ℂ → ℂ := toMeromorphicNFOn H_raw Set.univ
  have hH_nf : MeromorphicNFOn H Set.univ := meromorphicNFOn_toMeromorphicNFOn H_raw Set.univ
  have hH_codisc : H =ᶠ[Filter.codiscrete ℂ] H_raw := by
    have h := (toMeromorphicNFOn_eqOn_codiscrete (U := Set.univ) (fun u _ => hH_mero u)).symm
    simpa [H, codiscrete] using h
  have hH_ord_all : ∀ u : ℂ, meromorphicOrderAt H u = meromorphicOrderAt H_raw u := by
    intro u
    exact meromorphicOrderAt_congr
      (MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE (fun z _ => hH_mero z) (Set.mem_univ u))
  have hH_an_all : ∀ u : ℂ, AnalyticAt ℂ H u := by
    intro u
    rw [← (hH_nf (Set.mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt, hH_ord_all u]
    rcases lt_trichotomy u.re ((1 : ℝ) / 2) with hlt | heq | hgt
    · rw [hord_left u hlt]; exact le_rfl
    · exact hord_line u heq
    · rw [hord_right u hgt]; exact le_rfl
  refine ⟨H, fun u => (hH_an_all u).differentiableAt, hH_codisc, fun u hu => ?_⟩
  have hord0 : meromorphicOrderAt H u = 0 := by
    rw [hH_ord_all u]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · exact hord_left u hlt
    · exact hord_right u hgt
  exact (hH_nf (Set.mem_univ u)).meromorphicOrderAt_eq_zero_iff.mp hord0

/-- Proof of Theorem 2.5(b): exact endpoint pole orders and GRH for `Λ(u)`. -/
theorem theorem_2_5b_completed_poles_grh_proof (d : PoleExclusionData) :
    ∃ Λ_reg : ℂ → ℂ,
      Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ ∧
      (∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        AnalyticAt ℂ Λ_reg u) ∧
      meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
      (d.e = 0 → Differentiable ℂ Λ_reg) ∧
      (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 →
        u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
        Λ_reg u ≠ 0) := by
  obtain ⟨H, hH_diff, hH_codisc, hH_grh⟩ := theorem_2_5a_quotient_entire_grh_proof d
  let Λ_reg : ℂ → ℂ := fun u => (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e * H u
  have hΛD_shift_mero : Meromorphic (fun u => d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) :=
    meromorphic_comp_add_const d.D_zeta.h_mero _
  have hΛ_reg_mero : Meromorphic Λ_reg := fun u =>
    ((hΛD_shift_mero u).pow d.e).mul (hH_diff.analyticAt u).meromorphicAt
  have hΛD_ne_codisc : ∀ᶠ u in Filter.codiscrete ℂ,
      d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ)) ≠ 0 := by
    have hne : ∀ u : ℂ, meromorphicOrderAt (fun z => d.D_zeta.Λ_D (z + Complex.I * (d.t₀ : ℂ))) u ≠ ⊤ := by
      rcases meromorphicOrderAt_eq_top_or_ne_top_on_preconnected isOpen_univ isPreconnected_univ
          (fun u _ => hΛD_shift_mero u) with htop | hne_all
      · exfalso
        have h0 := htop (-Complex.I * (d.t₀ : ℂ)) (Set.mem_univ _)
        rw [meromorphicOrderAt_comp_add_const d.D_zeta.h_mero] at h0
        have hz : -Complex.I * (d.t₀ : ℂ) + Complex.I * (d.t₀ : ℂ) = 0 := by ring
        rw [hz, d.D_zeta.h_pole_zero] at h0
        exact WithTop.coe_ne_top h0
      · exact fun u => hne_all u (Set.mem_univ u)
    have h := MeromorphicOn.eventually_codiscreteWithin_apply_ne_zero
      (f := fun z => d.D_zeta.Λ_D (z + Complex.I * (d.t₀ : ℂ))) (U := Set.univ)
      (fun u _ => hΛD_shift_mero u) (fun u _ => hne u)
    simpa [codiscrete] using h
  have hΛ_reg_codisc : Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ := by
    filter_upwards [hH_codisc, hΛD_ne_codisc] with u hu1 hu2
    simp only [Λ_reg, hu1]
    exact mul_div_cancel₀ _ (pow_ne_zero d.e hu2)
  have hΛ_reg_an : ∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
      AnalyticAt ℂ Λ_reg u := by
    intro u hu0 hu1
    have hne0 : u + Complex.I * (d.t₀ : ℂ) ≠ 0 := by intro h; apply hu0; linear_combination h
    have hne1 : u + Complex.I * (d.t₀ : ℂ) ≠ 1 := by intro h; apply hu1; linear_combination h
    have h1 : AnalyticAt ℂ (fun z => d.D_zeta.Λ_D (z + Complex.I * (d.t₀ : ℂ))) u :=
      analyticAt_comp_add_const (d.D_zeta.h_analytic_off _ hne0 hne1)
    exact (h1.pow d.e).mul (hH_diff.analyticAt u)
  have hord_eq_at : ∀ u₀ : ℂ, meromorphicOrderAt d.Λ u₀ =
      (d.e : WithTop ℤ) * meromorphicOrderAt d.D_zeta.Λ_D (u₀ + Complex.I * (d.t₀ : ℂ)) + meromorphicOrderAt H u₀ := by
    intro u₀
    have hacc : AccPt u₀ (𝓟 (Set.univ : Set ℂ)) := by
      rw [accPt_iff_nhds]
      intro s hs
      rw [Metric.mem_nhds_iff] at hs
      rcases hs with ⟨ε, hε, hball⟩
      refine ⟨u₀ + ((ε / 2 : ℝ) : ℂ), ⟨hball ?_, Set.mem_univ _⟩, ?_⟩
      · simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        linarith
      · intro h; have := congrArg Complex.re h; simp at this; linarith
    have hcod_univ : d.Λ =ᶠ[codiscreteWithin (Set.univ : Set ℂ)] Λ_reg := by
      simpa [codiscrete] using hΛ_reg_codisc.symm
    have heq_nhds : d.Λ =ᶠ[𝓝[≠] u₀] Λ_reg :=
      (d.hΛ_mero u₀).eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin (hΛ_reg_mero u₀)
        (Set.mem_univ u₀) hacc hcod_univ
    rw [meromorphicOrderAt_congr heq_nhds]
    have hmul := meromorphicOrderAt_mul
      (f := fun u => (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) (g := H)
      ((hΛD_shift_mero u₀).pow d.e) (hH_diff.analyticAt u₀).meromorphicAt
    have hpow := meromorphicOrderAt_pow (f := fun u => d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ)))
      (hΛD_shift_mero u₀) (n := d.e)
    change meromorphicOrderAt ((fun u => (d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) * H) u₀ = _
    rw [hmul]
    change meromorphicOrderAt ((fun u => d.D_zeta.Λ_D (u + Complex.I * (d.t₀ : ℂ))) ^ d.e) u₀ + _ = _
    rw [hpow, meromorphicOrderAt_comp_add_const d.D_zeta.h_mero]
  have hord_pole0 : meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) := by
    rw [hord_eq_at]
    have hzero : -Complex.I * (d.t₀ : ℂ) + Complex.I * (d.t₀ : ℂ) = 0 := by ring
    rw [hzero, d.D_zeta.h_pole_zero]
    have hH_ne : H (-Complex.I * (d.t₀ : ℂ)) ≠ 0 := hH_grh _ (by simp)
    rw [analyticAt_meromorphicOrderAt_eq_zero (hH_diff.analyticAt _) hH_ne]
    norm_cast
    simp
  have hord_pole1 : meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) := by
    rw [hord_eq_at]
    have hone : (1 - Complex.I * (d.t₀ : ℂ)) + Complex.I * (d.t₀ : ℂ) = 1 := by ring
    rw [hone, d.D_zeta.h_pole_one]
    have hH_ne : H (1 - Complex.I * (d.t₀ : ℂ)) ≠ 0 := hH_grh _ (by simp)
    rw [analyticAt_meromorphicOrderAt_eq_zero (hH_diff.analyticAt _) hH_ne]
    norm_cast
    simp
  refine ⟨Λ_reg, hΛ_reg_codisc, hΛ_reg_an, hord_pole0, hord_pole1, ?_, ?_⟩
  · intro he0
    have hfun : Λ_reg = H := by ext u; simp [Λ_reg, he0]
    rw [hfun]; exact hH_diff
  · intro u hu hu0 hu1
    have hne0 : u + Complex.I * (d.t₀ : ℂ) ≠ 0 := by intro h; apply hu0; linear_combination h
    have hne1 : u + Complex.I * (d.t₀ : ℂ) ≠ 1 := by intro h; apply hu1; linear_combination h
    have hre : (u + Complex.I * (d.t₀ : ℂ)).re ≠ (1 : ℝ) / 2 := by
      have : (u + Complex.I * (d.t₀ : ℂ)).re = u.re := by simp
      rw [this]; exact hu
    exact mul_ne_zero (pow_ne_zero d.e (d.D_zeta.h_erh _ hre hne0 hne1)) (hH_grh u hu)

end HasseWeilHolomorphy
