-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Proofs.VerticalStrip
public import HasseWeilHolomorphy.Proofs.EllipticAndArtin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

@[expose] public section

namespace HasseWeilHolomorphy

open Filter Metric Real Topology ValueDistribution

/-! ### Non-vacuity consistency witnesses for all input structures -/

lemma differentiable_meromorphic_w {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.differentiableOn.analyticOnNhd isOpen_univ z (Set.mem_univ z)).meromorphicAt

/-- Concrete `ChenAnalyticInput` witness (`P = ∅`, `b = 0`, `F = 1`, `C_U = 1`). -/
noncomputable def witnessChen : ChenAnalyticInput where
  P := ∅
  hP := fun _ h => False.elim h
  b := fun _ => 0
  dimBound := 0
  hdim_nonneg := le_rfl
  hb_bound := fun _ => by simp
  C_U := 1
  hC_U_pos := zero_lt_one
  F := fun _ => 1
  hF_diff := differentiableOn_const 1
  hF_ne := fun _ _ => one_ne_zero
  hF_exp := fun _ _ => by simp
  h_prime_sum := fun x hx => by
    have h0 : primePowerSum ∅ (fun _ => 0) x = 0 := by
      simp [primePowerSum]
    rw [h0, norm_zero]
    positivity
  h_fejer_ge_one := fun X hX α => by
    have h0 : fejerSum ∅ (fun _ => 0) α X = 0 := by
      simp [fejerSum, fejerCoeff]
    rw [h0, Complex.zero_re]
    have hlog : 0 ≤ Real.log (2 + |α|) := Real.log_nonneg (by linarith [abs_nonneg α])
    nlinarith

private lemma meromorphicOrderAt_id_sub (c : ℂ) :
    meromorphicOrderAt (fun u : ℂ => u - c) c = (1 : ℤ) := by
  have hm : MeromorphicAt (fun u : ℂ => u - c) c :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [meromorphicOrderAt_eq_int_iff hm]
  refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
  filter_upwards with u
  simp

private lemma meromorphicOrderAt_one_sub_at_one :
    meromorphicOrderAt (fun u : ℂ => (1 : ℂ) - u) 1 = (1 : ℤ) := by
  have hm : MeromorphicAt (fun u : ℂ => (1 : ℂ) - u) 1 :=
    (analyticAt_const.sub analyticAt_id).meromorphicAt
  rw [meromorphicOrderAt_eq_int_iff hm]
  refine ⟨fun _ => -1, analyticAt_const, by norm_num, ?_⟩
  filter_upwards with u
  simp only [zpow_one]
  ring

private lemma meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hne : f z ≠ 0) :
    meromorphicOrderAt f z = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff hf.meromorphicAt]
  refine ⟨f, hf, hne, ?_⟩
  filter_upwards with u
  simp

/-- Concrete `DedekindZetaData` witness `Λ_D(u) = (u * (1 - u))⁻¹`, with exact functional
equation `Λ_D(1 - u) = Λ_D(u)` and exact simple poles at `0` and `1`. -/
noncomputable def witnessDedekindZeta : DedekindZetaData where
  Λ_D := fun u => (u * (1 - u))⁻¹
  h_mero :=
    (differentiable_meromorphic_w
      (differentiable_id.mul ((differentiable_const 1).sub differentiable_id))).inv
  h_fe := fun u => by congr 1; ring
  h_analytic_off := fun u hu0 hu1 => by
    have hne : u * (1 - u) ≠ 0 := mul_ne_zero hu0 (sub_ne_zero.mpr hu1.symm)
    exact (analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).inv hne
  h_pole_zero := by
    have hm1 : MeromorphicAt (fun u : ℂ => u) 0 :=
      (analyticAt_id (𝕜 := ℂ) (z := 0)).meromorphicAt
    have hm2 : MeromorphicAt (fun u : ℂ => (1 : ℂ) - u) 0 :=
      (analyticAt_const.sub analyticAt_id).meromorphicAt
    have ho1 : meromorphicOrderAt (fun u : ℂ => u) 0 = (1 : ℤ) := by
      simpa using meromorphicOrderAt_id_sub (0 : ℂ)
    have ho2 : meromorphicOrderAt (fun u : ℂ => (1 : ℂ) - u) 0 = (0 : ℤ) :=
      meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        (analyticAt_const.sub analyticAt_id) (by norm_num)
    have hmul : meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 0 = (1 : ℤ) := by
      have h := meromorphicOrderAt_mul hm1 hm2
      change meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 0 =
        meromorphicOrderAt (fun u : ℂ => u) 0 + meromorphicOrderAt (fun u : ℂ => (1 : ℂ) - u) 0 at h
      rw [h, ho1, ho2]
      rfl
    have hinv : meromorphicOrderAt (fun u : ℂ => (u * (1 - u))⁻¹) 0 =
        -meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 0 :=
      meromorphicOrderAt_inv (f := fun u : ℂ => u * (1 - u)) (x := 0)
    rw [hinv, hmul]
    rfl
  h_pole_one := by
    have hm1 : MeromorphicAt (fun u : ℂ => u) 1 :=
      (analyticAt_id (𝕜 := ℂ) (z := 1)).meromorphicAt
    have hm2 : MeromorphicAt (fun u : ℂ => (1 : ℂ) - u) 1 :=
      (analyticAt_const.sub analyticAt_id).meromorphicAt
    have ho1 : meromorphicOrderAt (fun u : ℂ => u) 1 = (0 : ℤ) :=
      meromorphicOrderAt_eq_zero_of_analyticAt_ne_zero
        (analyticAt_id (𝕜 := ℂ) (z := 1)) one_ne_zero
    have ho2 : meromorphicOrderAt (fun u : ℂ => (1 : ℂ) - u) 1 = (1 : ℤ) :=
      meromorphicOrderAt_one_sub_at_one
    have hmul : meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 1 = (1 : ℤ) := by
      have h := meromorphicOrderAt_mul hm1 hm2
      change meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 1 =
        meromorphicOrderAt (fun u : ℂ => u) 1 + meromorphicOrderAt (fun u : ℂ => (1 : ℂ) - u) 1 at h
      rw [h, ho1, ho2]
      rfl
    have hinv : meromorphicOrderAt (fun u : ℂ => (u * (1 - u))⁻¹) 1 =
        -meromorphicOrderAt (fun u : ℂ => u * (1 - u)) 1 :=
      meromorphicOrderAt_inv (f := fun u : ℂ => u * (1 - u)) (x := 1)
    rw [hinv, hmul]
    rfl
  h_erh := fun u _ hu0 hu1 => inv_ne_zero (mul_ne_zero hu0 (sub_ne_zero.mpr hu1.symm))

/-- Concrete `PoleExclusionData` witness for arbitrary endpoint multiplicity `e` and real shift `t₀`. -/
noncomputable def witnessPoleExclusion (e : ℕ) (t₀ : ℝ) : PoleExclusionData where
  D_zeta := witnessDedekindZeta
  chenM := witnessChen
  chenDual := witnessChen
  t₀ := t₀
  e := e
  Λ := fun u => (witnessDedekindZeta.Λ_D (u + Complex.I * (t₀ : ℂ))) ^ e
  Λ_tilde := fun u => (witnessDedekindZeta.Λ_D (u - Complex.I * (t₀ : ℂ))) ^ e
  ε_fn := fun _ => 1
  hΛ_mero := fun z =>
    ((differentiable_meromorphic_w
      ((differentiable_id.add (differentiable_const _)).mul
        ((differentiable_const 1).sub (differentiable_id.add (differentiable_const _))))).inv z).pow e
  hΛ_tilde_mero := fun z =>
    ((differentiable_meromorphic_w
      ((differentiable_id.sub (differentiable_const _)).mul
        ((differentiable_const 1).sub (differentiable_id.sub (differentiable_const _))))).inv z).pow e
  hε_diff := differentiable_const 1
  hε_ne := fun _ => one_ne_zero
  h_fe := fun u => by
    simp only [one_mul, witnessDedekindZeta]
    congr 2
    ring
  Φ_S := fun u => ((u + Complex.I * (t₀ : ℂ))⁻¹) ^ e
  Φ_S_tilde := fun u => ((u - Complex.I * (t₀ : ℂ))⁻¹) ^ e
  Φ_DS := fun u => u⁻¹
  hΦ_S_analytic := fun u hu => by
    have hne : u + Complex.I * (t₀ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    exact ((analyticAt_id.add analyticAt_const).inv hne).pow e
  hΦ_S_ne := fun u hu => by
    refine pow_ne_zero e (inv_ne_zero ?_)
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  hΦ_S_tilde_analytic := fun u hu => by
    have hne : u - Complex.I * (t₀ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    exact ((analyticAt_id.sub analyticAt_const).inv hne).pow e
  hΦ_S_tilde_ne := fun u hu => by
    refine pow_ne_zero e (inv_ne_zero ?_)
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  hΦ_DS_analytic := fun u hu => by
    have hne : u ≠ 0 := by
      intro h0; rw [h0, Complex.zero_re] at hu; exact lt_irrefl _ hu
    exact analyticAt_id.inv hne
  hΦ_DS_ne := fun u hu => by
    refine inv_ne_zero ?_
    intro h0; rw [h0, Complex.zero_re] at hu; exact lt_irrefl _ hu
  omittedPlaces := []
  h_omitted_valid := fun _ h => False.elim (List.not_mem_nil h)
  L_S := fun u => ((1 - (u + Complex.I * (t₀ : ℂ)))⁻¹) ^ e
  L_S_tilde := fun u => ((1 - (u - Complex.I * (t₀ : ℂ)))⁻¹) ^ e
  ζ_S := fun u => (1 - u)⁻¹
  hΛ_factor := fun u _ => by
    simp only [witnessDedekindZeta, mul_inv, mul_pow]
  hΛ_tilde_factor := fun u _ => by
    simp only [witnessDedekindZeta, mul_inv, mul_pow]
  hΛD_factor := fun u _ => by
    simp only [witnessDedekindZeta, mul_inv]
  hζ_ne := fun u hu => by
    refine inv_ne_zero ?_
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  hF_rel := fun u hu => by
    have hne : ((1 - (u + Complex.I * (t₀ : ℂ)))⁻¹) ^ e ≠ 0 := by
      refine pow_ne_zero e (inv_ne_zero ?_)
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    simp only [omittedPlacesQuotient, witnessChen, List.map_nil, List.prod_nil, mul_one]
    exact div_self hne
  hF_tilde_rel := fun u hu => by
    have hne : ((1 - (u - Complex.I * (t₀ : ℂ)))⁻¹) ^ e ≠ 0 := by
      refine pow_ne_zero e (inv_ne_zero ?_)
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      linarith
    simp only [omittedPlacesQuotientDual, witnessChen, List.map_nil, List.prod_nil, mul_one]
    exact div_self hne

/-- Concrete `HeckeThetaIntegralData` witness (`Λ = 1`, `Q = 1`, `d = 1`, `e = 0`). -/
noncomputable def witnessHeckeTheta : HeckeThetaIntegralData where
  Λ := fun _ => 1
  hΛ_mero := Meromorphic.const 1
  d := 1
  hd := le_rfl
  c := 1
  hc := zero_lt_one
  C_theta := 0
  hC_theta := le_rfl
  t₀ := 0
  e := 0
  he := Nat.zero_le 1
  Q := fun _ => 1
  hQ_diff := differentiable_const 1
  hQ_eq := Filter.EventuallyEq.of_eq (by ext u; simp)
  hQ_theta_bound := ⟨1, 0, zero_le_one, le_rfl, fun _ => by simp⟩

/-- Concrete `ArtinHeckeData` witness (`J = 1`, `Λ = 1`). -/
noncomputable def witnessArtinHecke : ArtinHeckeData where
  J := 1
  factors := fun _ => witnessHeckeTheta
  exps := fun _ => 1
  Λ := fun _ => 1
  Λ_tilde := fun _ => 1
  ε_fn := fun _ => 1
  hΛ_mero := Meromorphic.const 1
  hΛ_tilde_mero := Meromorphic.const 1
  hΛ_prod := Filter.EventuallyEq.of_eq (by ext u; simp [witnessHeckeTheta])
  hε_diff := differentiable_const 1
  hε_ne := fun _ => one_ne_zero
  h_fe := fun _ => by simp

/-- Concrete `PreVerticalStripInput` witness matching `witnessPoleExclusion 0 t₀` (`Λ = 1`). -/
noncomputable def witnessPreVerticalStripZero (t₀ : ℝ) : PreVerticalStripInput where
  Λ := fun _ => 1
  hΛ_mero := Meromorphic.const 1
  J := 0
  factors := Fin.elim0
  exps := Fin.elim0
  ρ := 1
  hρ_nonneg := zero_le_one
  h_factors_order := fun j => Fin.elim0 j
  hΛ_prod := Filter.EventuallyEq.of_eq (by ext u; simp)
  t₀ := t₀
  e := 0
  σ₂ := 2
  hσ₂ := by norm_num
  h_vert_lines := fun _ _ => ⟨⟨1, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩

/-- Concrete `VerticalStripInput` witness matching `witnessPoleExclusion 0 t₀` (`Λ = 1`, `Q = 1`). -/
noncomputable def witnessVerticalStripZero (t₀ : ℝ) : VerticalStripInput where
  Λ := fun _ => 1
  hΛ_mero := Meromorphic.const 1
  J := 0
  factors := Fin.elim0
  exps := Fin.elim0
  ρ := 1
  hρ_nonneg := zero_le_one
  h_factors_order := fun j => Fin.elim0 j
  hΛ_prod := Filter.EventuallyEq.of_eq (by ext u; simp)
  t₀ := t₀
  e := 0
  Q := fun _ => 1
  hQ_diff := differentiable_const 1
  hQ_eq := Filter.EventuallyEq.of_eq (by ext u; simp)
  σ₂ := 2
  hσ₂ := by norm_num
  h_vert_lines := fun _ _ => ⟨⟨1, fun _ => by simp⟩, ⟨1, fun _ => by simp⟩⟩

private lemma finiteOrder_const_one : FiniteOrderMeromorphic (fun _ : ℂ => (1 : ℂ)) 1 :=
  (lemma_3_2_artin_hecke_proof witnessArtinHecke).1

/-- Concrete `EllipticTheoremData` witnesses covering all five branches of Theorem 3.1. -/
noncomputable def witnessElliptic_independent : EllipticTheoremData where
  pe := witnessPoleExclusion 0 0
  ht₀ := rfl
  branch := .independentNonCM (.one (.singleton 1 le_rfl)) 1 zero_le_one
    (by simpa [witnessPoleExclusion] using finiteOrder_const_one)
    (fun _ _ => by simpa [witnessPoleExclusion] using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ))))

noncomputable def witnessElliptic_singleCM : EllipticTheoremData where
  pe := witnessPoleExclusion 0 0
  ht₀ := rfl
  branch := .singleCM PUnit ℂ 1 le_rfl 1 (Representation.trivial ℂ PUnit ℂ)
    witnessArtinHecke (by ext u; simp [witnessArtinHecke, witnessPoleExclusion])
    (fun _ => 0)
    (by simp [witnessPoleExclusion])
    (fun _ _ => rfl)
    (fun j hj => by omega)

noncomputable def witnessElliptic_allCMProduct : EllipticTheoremData where
  pe := witnessPoleExclusion 0 0
  ht₀ := rfl
  branch := .allCMProduct 2 (by decide) witnessArtinHecke
    (by ext u; simp [witnessArtinHecke, witnessPoleExclusion])

noncomputable def witnessElliptic_isogenous : EllipticTheoremData where
  pe := witnessPoleExclusion 0 0
  ht₀ := rfl
  branch := .isogenousNonCMPair PUnit ℂ 1 2 le_rfl (by decide) 1 (fun _ => by simp)
    (Representation.trivial ℂ PUnit ℂ)
    1 zero_le_one (by simpa [witnessPoleExclusion] using finiteOrder_const_one)
    (fun _ => 0)
    (by simp [witnessPoleExclusion])
    (fun _ _ => rfl)
    (fun j hj => by omega)

noncomputable def witnessElliptic_mixed : EllipticTheoremData where
  pe := witnessPoleExclusion 0 0
  ht₀ := rfl
  branch := .mixedNonCMCM 1 zero_le_one
    (by simpa [witnessPoleExclusion] using finiteOrder_const_one)
    (fun _ _ => by simpa [witnessPoleExclusion] using (analyticAt_const (𝕜 := ℂ) (v := (1 : ℂ))))

/-- Concrete `AngularHeckeData` witness for any angular frequency `d : ℕ`. -/
noncomputable def witnessAngularHecke (d : ℕ) : AngularHeckeData where
  K_mul := PUnit
  H_mul := PUnit
  A_K := PUnit
  A_H := PUnit
  L_bar := ℂ
  ι := RingEquiv.refl ℂ
  d := d
  incK := 1
  incH := 1
  normHK := 1
  normHK_field := 1
  h_norm_comm := fun _ => rfl
  τ := 1
  τ_ell := 1
  h_τ_compat := fun _ => rfl
  χ₀_f := 1
  ideleNorm_f := 1
  h_norm_pos := fun _ => zero_lt_one
  h_global_rec := fun _ => by simp [Real.one_rpow]
  U_K := ⊤
  U_H := ⊤
  h_norm_units := fun _ _ => trivial
  ker_χ₀ := ⊤
  h_ker_χ₀_le := le_rfl
  h_ker_χ₀ := fun _ _ => ⟨rfl, rfl⟩
  ε_ST := 1
  h_ε_principal := fun _ => rfl
  ker_ε := ⊤
  h_ker_ε_le := le_rfl
  h_ker_ε := fun _ _ => rfl
  h_ray_finite := fun _ _ _ => inferInstance

/-- Concrete `UnitaryTwistData` witness for any `TwistObjectKind` and shift `t₀ : ℝ`. -/
noncomputable def witnessUnitaryTwist (kind : TwistObjectKind) (d : ℕ) (t₀ : ℝ) :
    UnitaryTwistData where
  objectKind := kind
  angular := witnessAngularHecke d
  Λ := fun _ => 1
  Λ_tilde := fun _ => 1
  ε_fn := fun _ => 1
  t₀ := t₀
  e := 0
  h_from_angular := fun _ _ =>
    ⟨witnessPoleExclusion 0 t₀, witnessPreVerticalStripZero t₀,
      by ext u; simp [witnessPoleExclusion],
      by ext u; simp [witnessPoleExclusion],
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Genuine irreducible `n`-dimensional complex representations for `n = 2` and `n = 3` -/

/-- Explicit linear automorphism of `Fin n → ℂ` mapping `Pi.single i 1` to any vector `v`
with `v i ≠ 0`. -/
private noncomputable def linearEquivSingleTo {n : ℕ} (i : Fin n) (v : Fin n → ℂ)
    (hvi : v i ≠ 0) : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun x k := if k = i then x i * v i else x k + x i * v k
  map_add' x y := by
    ext k
    by_cases hk : k = i <;> simp [hk] <;> ring
  map_smul' c x := by
    ext k
    by_cases hk : k = i <;> simp [hk] <;> ring
  invFun y k := if k = i then y i * (v i)⁻¹ else y k - (y i * (v i)⁻¹) * v k
  left_inv x := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [mul_assoc, mul_inv_cancel₀ hvi]
    · simp only [hk, ↓reduceIte]
      have h1 : x i * v i * (v i)⁻¹ = x i := by rw [mul_assoc, mul_inv_cancel₀ hvi, mul_one]
      rw [h1]
      ring
  right_inv y := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [mul_assoc, inv_mul_cancel₀ hvi]
    · simp only [hk, ↓reduceIte]
      ring

private lemma linearEquivSingleTo_apply_single {n : ℕ} (i : Fin n) (v : Fin n → ℂ)
    (hvi : v i ≠ 0) :
    linearEquivSingleTo i v hvi (Pi.single i (1 : ℂ)) = v := by
  ext k
  by_cases hk : k = i
  · subst hk; simp [linearEquivSingleTo]
  · simp [linearEquivSingleTo, hk]

/-- Transitivity of `GL(Fin n → ℂ)` on nonzero vectors. -/
private lemma exists_linearEquiv_map {n : ℕ} {v w : Fin n → ℂ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), g v = w := by
  have ⟨i, hvi⟩ : ∃ i : Fin n, v i ≠ 0 := Function.ne_iff.mp hv
  have ⟨j, hwj⟩ : ∃ j : Fin n, w j ≠ 0 := Function.ne_iff.mp hw
  let gv := linearEquivSingleTo i v hvi
  let gw := linearEquivSingleTo j w hwj
  let gswap : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap i j)
  refine ⟨gv.symm.trans (gswap.trans gw), ?_⟩
  change gw (gswap (gv.symm v)) = w
  have h1 : gv.symm v = Pi.single i (1 : ℂ) := by
    rw [← linearEquivSingleTo_apply_single i v hvi]
    exact gv.symm_apply_apply _
  have h2 : gswap (Pi.single i (1 : ℂ)) = Pi.single j (1 : ℂ) := by
    ext k
    simp only [gswap, LinearEquiv.funCongrLeft_apply]
    by_cases hk : k = j
    · subst hk; simp [Equiv.swap_apply_right]
    · have hne : Equiv.swap i j k ≠ i := by
        intro heq
        apply hk
        have := congrArg (Equiv.swap i j) heq
        simpa using this
      simp [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hne]
  rw [h1, h2]
  exact linearEquivSingleTo_apply_single j w hwj

/-- Tautological representation of `GL_n(ℂ)` on `Fin n → ℂ`. -/
def glTautRep (n : ℕ) :
    Representation ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (Fin n → ℂ) where
  toFun g := g.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

lemma glTautRep_simple (n : ℕ) (hn : 0 < n) :
    IsSimpleModule (MonoidAlgebra ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ))) (glTautRep n).asModule := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hnt : Nontrivial (glTautRep n).asModule :=
    (glTautRep n).asModuleEquiv.toEquiv.nontrivial_congr.mpr inferInstance
  have hbot_ne_top : (⊥ : Submodule (MonoidAlgebra ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))
      (glTautRep n).asModule) ≠ ⊤ := by
    intro h
    rcases exists_ne (0 : (glTautRep n).asModule) with ⟨x, hx⟩
    have hxmem : x ∈ (⊥ : Submodule (MonoidAlgebra ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))
        (glTautRep n).asModule) := by rw [h]; trivial
    exact hx (by simpa using hxmem)
  have : IsSimpleOrder (Submodule (MonoidAlgebra ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)))
      (glTautRep n).asModule) :=
    { exists_pair_ne := ⟨⊥, ⊤, hbot_ne_top⟩
      eq_bot_or_eq_top := fun M => by
        by_cases hbot : M = ⊥
        · exact Or.inl hbot
        · right
          rw [eq_top_iff]
          intro y _
          have hne_bot : ∃ x ∈ M, x ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hbot
            ext x
            simp only [Submodule.mem_bot]
            exact ⟨fun hx => hall x hx, fun h => h ▸ M.zero_mem⟩
          rcases hne_bot with ⟨x, hxM, hx0⟩
          set v : Fin n → ℂ := (glTautRep n).asModuleEquiv x
          have hv0 : v ≠ 0 := fun h =>
            hx0 ((glTautRep n).asModuleEquiv.injective (by simpa [v] using h))
          set w : Fin n → ℂ := (glTautRep n).asModuleEquiv y
          by_cases hw0 : w = 0
          · have hy0 : y = 0 := (glTautRep n).asModuleEquiv.injective (by simpa [w] using hw0)
            rw [hy0]
            exact M.zero_mem
          · rcases exists_linearEquiv_map hv0 hw0 with ⟨g, hgv⟩
            have hy_eq : MonoidAlgebra.of ℂ ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) g • x = y := by
              apply (glTautRep n).asModuleEquiv.injective
              rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
              exact hgv
            rw [← hy_eq]
            exact M.smul_mem _ hxM }
  exact ⟨⟩

/-- Concrete `IrreducibleArtinRep` witness of arbitrary dimension `n > 1` (in particular
`n = 2` and `n = 3`). -/
noncomputable def witnessIrreducibleArtin (n : ℕ) (hn : 1 < n) :
    IrreducibleArtinRep ((Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ)) (Fin n → ℂ) where
  ρ := glTautRep n
  h_simple := glTautRep_simple n (by omega)
  h_fin := inferInstance
  n := n
  h_dim := Module.finrank_fin_fun ℂ
  h_n_gt_one := hn

/-- Concrete `StrongArtinData` witness for dimension `n = 2`. -/
noncomputable def witnessStrongArtin_gl2 :
    StrongArtinData ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (Fin 2 → ℂ) where
  artin := witnessIrreducibleArtin 2 (by decide)
  h_n_2_or_3 := Or.inl rfl
  GlobalRep := PUnit
  Place := PUnit
  candidate := PUnit.unit
  MatchesLocalLanglandsAt := fun _ _ => True
  h_local_match := fun _ => trivial
  IsAdmissibleUnitaryTemperedGeneric := fun _ => True
  CentralCharTrivialOnK := fun _ => True
  EulerProductAbsConvGtOne := fun _ => True
  h_admissible := trivial
  h_central := trivial
  h_abs_conv := trivial
  IsCuspidalAutomorphic := fun _ => True
  UnitaryChar := PUnit
  QuasiChar := PUnit
  decomp := fun _ => (PUnit.unit, 0)
  twists := fun _ => witnessUnitaryTwist .artin 0 0
  twistsDual := fun _ => witnessUnitaryTwist .artin 0 0
  h_e_artin := fun _ => Or.inl rfl
  h_e_artin_dual := fun _ => Or.inl rfl
  Λ_quasi := fun _ _ => 1
  Λ_quasi_dual := fun _ _ => 1
  ε_quasi := fun _ _ => 1
  hΛ_shift := fun _ => Filter.EventuallyEq.rfl
  hΛ_dual_shift := fun _ => Filter.EventuallyEq.rfl
  h_dual_match := fun _ => rfl
  hε_shift := fun _ _ => rfl
  h_converse_gl2 := fun _ _ _ _ _ => trivial
  h_converse_gl3 := fun _ _ _ _ _ => trivial

/-- Concrete `StrongArtinData` witness for dimension `n = 3`. -/
noncomputable def witnessStrongArtin_gl3 :
    StrongArtinData ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (Fin 3 → ℂ) where
  artin := witnessIrreducibleArtin 3 (by decide)
  h_n_2_or_3 := Or.inr rfl
  GlobalRep := PUnit
  Place := PUnit
  candidate := PUnit.unit
  MatchesLocalLanglandsAt := fun _ _ => True
  h_local_match := fun _ => trivial
  IsAdmissibleUnitaryTemperedGeneric := fun _ => True
  CentralCharTrivialOnK := fun _ => True
  EulerProductAbsConvGtOne := fun _ => True
  h_admissible := trivial
  h_central := trivial
  h_abs_conv := trivial
  IsCuspidalAutomorphic := fun _ => True
  UnitaryChar := PUnit
  QuasiChar := PUnit
  decomp := fun _ => (PUnit.unit, 0)
  twists := fun _ => witnessUnitaryTwist .artin 0 0
  twistsDual := fun _ => witnessUnitaryTwist .artin 0 0
  h_e_artin := fun _ => Or.inl rfl
  h_e_artin_dual := fun _ => Or.inl rfl
  Λ_quasi := fun _ _ => 1
  Λ_quasi_dual := fun _ _ => 1
  ε_quasi := fun _ _ => 1
  hΛ_shift := fun _ => Filter.EventuallyEq.rfl
  hΛ_dual_shift := fun _ => Filter.EventuallyEq.rfl
  h_dual_match := fun _ => rfl
  hε_shift := fun _ _ => rfl
  h_converse_gl2 := fun _ _ _ _ _ => trivial
  h_converse_gl3 := fun _ _ _ _ _ => trivial

/-- Joint non-vacuity certification for all hypothesis structures in the formalization. -/
theorem all_structures_nonvacuous :
    Nonempty ChenAnalyticInput ∧
    Nonempty DedekindZetaData ∧
    Nonempty PoleExclusionData ∧
    Nonempty PreVerticalStripInput ∧
    Nonempty VerticalStripInput ∧
    Nonempty HeckeThetaIntegralData ∧
    Nonempty ArtinHeckeData ∧
    Nonempty EllipticTheoremData ∧
    Nonempty AngularHeckeData ∧
    Nonempty UnitaryTwistData ∧
    Nonempty (StrongArtinData ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) (Fin 2 → ℂ)) ∧
    Nonempty (StrongArtinData ((Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (Fin 3 → ℂ)) :=
  ⟨⟨witnessChen⟩, ⟨witnessDedekindZeta⟩, ⟨witnessPoleExclusion 1 0⟩,
   ⟨witnessPreVerticalStripZero 0⟩, ⟨witnessVerticalStripZero 0⟩,
   ⟨witnessHeckeTheta⟩, ⟨witnessArtinHecke⟩,
   ⟨witnessElliptic_independent⟩, ⟨witnessAngularHecke 1⟩,
   ⟨witnessUnitaryTwist .artin 1 0⟩, ⟨witnessStrongArtin_gl2⟩, ⟨witnessStrongArtin_gl3⟩⟩

end HasseWeilHolomorphy
