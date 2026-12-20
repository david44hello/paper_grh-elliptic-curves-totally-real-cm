-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0. See LICENSE.
module

public import HasseWeilHolomorphy.Defs.ImaginaryQuadraticArtin
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace HasseWeilHolomorphy

open Filter Topology

/-! ### Auxiliary lemmas on `Filter.codiscrete ℂ` and continuous functions -/

private lemma continuousAt_eq_of_eventuallyEq_codiscrete {f g : ℂ → ℂ} {u : ℂ}
    (hf : ContinuousAt f u) (hg : ContinuousAt g u)
    (h : f =ᶠ[Filter.codiscrete ℂ] g) : f u = g u := by
  have hne : f =ᶠ[𝓝[≠] u] g := h.filter_mono (nhdsNE_le_codiscrete u)
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hne.symm)

private lemma eventuallyEq_codiscrete_comp_homeomorph {f g : ℂ → ℂ} (e : ℂ ≃ₜ ℂ)
    (h : f =ᶠ[Filter.codiscrete ℂ] g) :
    (fun u => f (e u)) =ᶠ[Filter.codiscrete ℂ] (fun u => g (e u)) := by
  rw [Filter.EventuallyEq, Filter.codiscrete,
    eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
  intro x _
  have h1 : ∀ᶠ y in 𝓝[≠] (e x), f y = g y := h.filter_mono (nhdsNE_le_codiscrete (e x))
  have ht : Tendsto e (𝓝[≠] x) (𝓝[≠] (e x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (e.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun heq => hy (e.injective heq)
  filter_upwards [ht.eventually h1] with y hy _
  exact hy

private lemma analyticAt_pole_order_zero_of_eq_neg_nat {f : ℂ → ℂ} {u : ℂ} {e : ℕ}
    (han : AnalyticAt ℂ f u) (hord : meromorphicOrderAt f u = -(e : ℤ)) : e = 0 := by
  have hnn : (0 : WithTop ℤ) ≤ meromorphicOrderAt f u := han.meromorphicOrderAt_nonneg
  rw [hord] at hnn
  have hle : (0 : ℤ) ≤ -(e : ℤ) := WithTop.coe_le_coe.mp hnn
  omega

/-! ### Section 3.3: CM symmetric-power multiplicity classification -/

private lemma characterEigenspace_trivial_eq_top {G : Type*} [Group G] :
    characterEigenspace (Representation.trivial ℂ G ℂ) (1 : G →* ℂˣ) = ⊤ := by
  ext v
  simp [characterEigenspace]

private lemma characterEigenspace_trivial_eq_bot_of_exists_ne_one {G : Type*} [Group G]
    (χ : G →* ℂˣ) (hχ : ∃ g : G, (χ g : ℂ) ≠ 1) :
    characterEigenspace (Representation.trivial ℂ G ℂ) χ = ⊥ := by
  rcases hχ with ⟨g, hg⟩
  ext v
  simp only [characterEigenspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq, Submodule.mem_bot]
  constructor
  · intro hv
    have hvg := hv g
    simp only [Representation.trivial, MonoidHom.one_apply, Module.End.one_apply, smul_eq_mul] at hvg
    have hsub : ((χ g : ℂ) - 1) * v = 0 := by linear_combination -hvg
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hg)
  · rintro rfl g'
    simp

/-- Proof of Section 3.3 (CM symmetric-power multiplicity classification). -/
theorem section_3_3_cm_multiplicity_proof :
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
        if 4 ∣ m then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha h
    rw [← mul_pow]
    congr 1
    rw [mul_neg, mul_inv_cancel₀ ha]
  · intro G _ V _ _ m η ρ hm
    unfold cmSingleMultiplicity
    simp [Nat.not_even_iff_odd.mpr hm]
  · intro G _ m
    unfold cmSingleMultiplicity
    by_cases hm : Even m
    · have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
      simp only [hm, h2, ↓reduceIte]
      have h1 : (1 : G →* ℂˣ) ^ (m / 2) = 1 := by ext g; simp
      rw [h1, characterEigenspace_trivial_eq_top, finrank_top, Module.finrank_self]
    · have h2 : ¬ 2 ∣ m := fun h => hm (even_iff_two_dvd.mpr h)
      simp [hm, h2]
  · intro G _ m η hη2 ⟨g₀, hg₀⟩
    unfold cmSingleMultiplicity
    by_cases hm : Even m
    · rcases hm with ⟨h, rfl⟩
      have hdiv : (h + h) / 2 = h := by omega
      have hev : Even (h + h) := ⟨h, rfl⟩
      by_cases hh : Even h
      · have h4 : 4 ∣ h + h := by
          rcases hh with ⟨k, rfl⟩
          exact ⟨k, by omega⟩
        have hηh : η ^ h = 1 := by
          ext g
          rcases hh with ⟨k, rfl⟩
          simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_one]
          have : (η g) ^ (k + k) = ((η g) ^ 2) ^ k := by rw [← pow_mul, two_mul]
          rw [this, hη2 g, one_pow]
          rfl
        simp only [hev, h4, ↓reduceIte]
        rw [hdiv, hηh, characterEigenspace_trivial_eq_top, finrank_top, Module.finrank_self]
      · have h4 : ¬ 4 ∣ h + h := by
          intro h4
          apply hh
          rcases h4 with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        have hodd : Odd h := Nat.not_even_iff_odd.mp hh
        have hne1 : ∃ g : G, ((η ^ h) g : ℂ) ≠ 1 := by
          refine ⟨g₀, ?_⟩
          simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, hg₀, hodd.neg_one_pow]
          norm_num
        simp [hev, h4, hdiv, characterEigenspace_trivial_eq_bot_of_exists_ne_one (η ^ h) hne1]
    · have h4 : ¬ 4 ∣ m := fun h4 => hm (even_iff_two_dvd.mpr (dvd_trans (by decide) h4))
      simp [hm, h4]

/-! ### Section 3.3: Geometrically isogenous non-CM pair Clebsch--Gordan classification -/

private lemma clebsch_gordan_sum_aux (k m n : ℕ) (hkm : k ≤ m) (hkn : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), (m + n - 2 * j + 1) = (k + 1) * (m + n - k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega) (by omega)]
    have h1 : 2 * (k + 1) ≤ m + n := by omega
    have h2 : k ≤ m + n := by omega
    have h3 : k + 1 ≤ m + n := by omega
    zify [h1, h2, h3]
    ring

/-- Proof of Section 3.3 (Geometrically isogenous non-CM pair Clebsch--Gordan classification). -/
theorem section_3_3_isogenous_clebsch_gordan_proof (m n : ℕ) :
    (∑ j ∈ Finset.range (min m n + 1), (m + n - 2 * j + 1) = (m + 1) * (n + 1)) ∧
    ((∃ j : ℕ, j ≤ min m n ∧ m + n = 2 * j) ↔ m = n) := by
  constructor
  · rw [clebsch_gordan_sum_aux (min m n) m n (min_le_left m n) (min_le_right m n)]
    rcases le_total m n with hmn | hnm
    · rw [min_eq_left hmn]
      have : m + n - m + 1 = n + 1 := by omega
      rw [this]
    · rw [min_eq_right hnm]
      have : m + n - n + 1 = m + 1 := by omega
      rw [this, mul_comm]
  · constructor
    · rintro ⟨j, hj, hsum⟩
      omega
    · rintro rfl
      exact ⟨m, by omega, by omega⟩

/-! ### Theorem 3.1: Hasse--Weil holomorphy and GRH for elliptic curves and products -/

/-- Hypothesis-parametrized proof of Theorem 3.1 from Theorem 2.5(b) and Lemma 3.2. -/
theorem theorem_3_1_elliptic_of
    (h25b : ∀ d : PoleExclusionData,
      ∃ Λ_reg : ℂ → ℂ,
        Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ ∧
        (∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
          AnalyticAt ℂ Λ_reg u) ∧
        meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
        meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
        (d.e = 0 → Differentiable ℂ Λ_reg) ∧
        (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 →
          u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
          Λ_reg u ≠ 0))
    (h32 : ∀ d : ArtinHeckeData,
      FiniteOrderMeromorphic d.Λ 1 ∧
      (∀ u : ℂ, d.Λ u = d.ε_fn u * d.Λ_tilde (1 - u)))
    (d : EllipticTheoremData) :
    (∀ u : ℂ, d.pe.Λ u = d.pe.ε_fn u * d.pe.Λ_tilde (1 - u)) ∧
    (∃ ρ : ℝ, 0 ≤ ρ ∧ FiniteOrderMeromorphic d.pe.Λ ρ) ∧
    (∃ Λ_reg : ℂ → ℂ,
      Λ_reg =ᶠ[Filter.codiscrete ℂ] d.pe.Λ ∧
      (∀ u : ℂ, u ≠ 0 → u ≠ 1 → AnalyticAt ℂ Λ_reg u) ∧
      meromorphicOrderAt d.pe.Λ 0 = -(d.pe.e : ℤ) ∧
      meromorphicOrderAt d.pe.Λ 1 = -(d.pe.e : ℤ) ∧
      (d.pe.e = 0 → Differentiable ℂ Λ_reg) ∧
      (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 → u ≠ 0 → u ≠ 1 → Λ_reg u ≠ 0)) ∧
    d.branch.branchConclusion := by
  have h25 := h25b d.pe
  rw [d.ht₀] at h25
  simp only [Complex.ofReal_zero, mul_zero, sub_zero] at h25
  rcases h25 with ⟨Λ_reg, hcod, han, hord0, hord1, he0, hgrh⟩
  refine ⟨d.pe.h_fe, ?_, ⟨Λ_reg, hcod, han, hord0, hord1, he0, hgrh⟩, ?_⟩
  · cases hbr : d.branch with
    | independentNonCM part ρ_order hρ h_order _ =>
      exact ⟨ρ_order, hρ, h_order⟩
    | singleCM G V m hm η ρ ah hΛ_eq _ _ _ _ =>
      exact ⟨1, zero_le_one, hΛ_eq ▸ (h32 ah).1⟩
    | allCMProduct k hk ah hΛ_eq =>
      exact ⟨1, zero_le_one, hΛ_eq ▸ (h32 ah).1⟩
    | isogenousNonCMPair G V m n hm hn δ _ ρ ρ_order hρ h_order _ _ _ _ =>
      exact ⟨ρ_order, hρ, h_order⟩
    | mixedNonCMCM ρ_order hρ h_order _ =>
      exact ⟨ρ_order, hρ, h_order⟩
  · cases hbr : d.branch with
    | independentNonCM part ρ_order hρ h_order h_holo =>
      exact analyticAt_pole_order_zero_of_eq_neg_nat
        (h_holo 1 (by simp)) hord1
    | singleCM G V m hm η ρ ah hΛ_eq contrib h_e_sum h_noncentral h_central =>
      have he_cm : d.pe.e = cmSingleMultiplicity m η ρ := by
        rw [h_e_sum]
        unfold cmSingleMultiplicity
        by_cases hmev : Even m
        · simp only [hmev, ↓reduceIte]
          have hhalf : 2 * (m / 2) = m := by
            rcases hmev with ⟨k, rfl⟩
            omega
          let j₀ : Fin (m + 1) := ⟨m / 2, by omega⟩
          rw [Finset.sum_eq_single j₀]
          · exact h_central j₀ hhalf
          · intro j _ hjne
            apply h_noncentral j
            intro h2j
            apply hjne
            apply Fin.ext
            dsimp [j₀]
            omega
          · intro hnot
            exact absurd (Finset.mem_univ j₀) hnot
        · simp only [hmev, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j _
          apply h_noncentral j
          intro h2j
          exact hmev ⟨(j : ℕ), by omega⟩
      refine ⟨he_cm, ?_, hΛ_eq ▸ (h32 ah).1⟩
      intro hm_odd
      rw [he_cm]
      exact section_3_3_cm_multiplicity_proof.2.1 G V m η ρ hm_odd
    | allCMProduct k hk ah hΛ_eq =>
      dsimp [EllipticBranch.branchConclusion]
      exact hΛ_eq ▸ (h32 ah).1
    | isogenousNonCMPair G V m n hm hn δ _ ρ ρ_order hρ h_order
        cgContrib h_e_sum h_pos_zero h_deg_zero =>
      refine ⟨?_, ?_⟩
      · intro hne
        rw [h_e_sum]
        apply Finset.sum_eq_zero
        intro j _
        apply h_pos_zero j
        intro h2j
        have hlt : (j : ℕ) ≤ min m n := Nat.lt_succ_iff.mp j.isLt
        have heq_mn : m = n :=
          (section_3_3_isogenous_clebsch_gordan_proof m n).2.mp ⟨(j : ℕ), hlt, h2j.symm⟩
        exact hne heq_mn
      · intro hmn
        rw [h_e_sum]
        let j₀ : Fin (min m n + 1) := ⟨m, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · exact h_deg_zero j₀ (by dsimp [j₀]; omega)
        · intro j _ hjne
          apply h_pos_zero j
          intro h2j
          apply hjne
          apply Fin.ext
          dsimp [j₀]
          omega
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
    | mixedNonCMCM ρ_order hρ h_order h_holo =>
      exact analyticAt_pole_order_zero_of_eq_neg_nat
        (h_holo 1 (by simp)) hord1

/-! ### Lemma 4.1: CM elliptic realization of an angular unitary Hecke character -/

/-- Proof of Lemma 4.1 (CM elliptic realization of an angular unitary Hecke character
over an imaginary quadratic field `K`). -/
theorem lemma_4_1_angular_cm_realization_proof (d : AngularHeckeData) :
    ∃ W : d.A_K →* d.L_barˣ, AngularRealization d W := by
  let normPow : d.A_K →* ℂˣ :=
    { toFun := fun a =>
        Units.mk0 ((((d.ideleNorm_f a : ℝ) ^ (-(d.d : ℝ) / 2) : ℝ) : ℂ)) (by
          exact_mod_cast (Real.rpow_pos_of_pos (d.h_norm_pos a) _).ne')
      map_one' := by
        apply Units.ext
        simp [Real.one_rpow]
      map_mul' := fun a b => by
        apply Units.ext
        simp only [Units.val_mul, Units.val_mk0, map_mul]
        rw [← Complex.ofReal_mul, Real.mul_rpow (d.h_norm_pos a).le (d.h_norm_pos b).le] }
  let ξ_f : d.A_K →* ℂˣ := d.χ₀_f * normPow
  let W : d.A_K →* d.L_barˣ :=
    ((Units.map d.ι.symm.toMonoidHom).comp ξ_f) * (d.τ_ell⁻¹) ^ d.d
  have hsymm : ∀ z : ℂ, d.ι (d.ι.symm.toMonoidHom z) = z := fun z => d.ι.apply_symm_apply z
  refine ⟨W, ?_, ?_, ?_⟩
  · -- Part 1: W is trivial on K^×
    intro b
    apply Units.ext
    apply d.ι.injective
    have hξ : (ξ_f (d.incK b) : ℂ) = (d.τ b : ℂ) ^ d.d := by
      simpa [ξ_f, normPow] using d.h_global_rec b
    simp only [W, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
      MonoidHom.inv_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.coe_map, map_mul, map_pow, map_inv₀, hsymm, map_one, Units.val_one]
    rw [hξ, d.h_τ_compat b, ← mul_pow, mul_inv_cancel₀ (d.τ b).ne_zero, one_pow]
  · -- Part 2: unramified Frobenius formula at v ∤ ℓ
    intro ϖ q hq hτ hnorm
    have hpow : (q⁻¹ : ℝ) ^ (-(d.d : ℝ) / 2) = (Real.sqrt q) ^ d.d := by
      rw [Real.inv_rpow hq.le, neg_div, Real.rpow_neg hq.le, inv_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      ring_nf
    simp only [W, ξ_f, normPow, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
      MonoidHom.inv_apply, hτ, inv_one, one_pow, mul_one, Units.coe_map, hsymm,
      Units.val_mul, Units.val_mk0, MonoidHom.coe_mk, OneHom.coe_mk, hnorm, hpow]
    ring
  · -- Part 3: finite-index subgroup Ω ≤ A_H containing H^× where W ∘ N_{H/K} = cmLineChar^d
    let V : Subgroup d.A_H := d.ker_ε ⊓ Subgroup.comap d.normHK d.ker_χ₀
    let Ω : Subgroup d.A_H := d.incH.range ⊔ V
    refine ⟨Ω, le_sup_left, d.h_ray_finite V (inf_le_left.trans d.h_ker_ε_le) le_rfl, ?_⟩
    let ψ : d.A_H →* d.L_barˣ := (W.comp d.normHK) * ((d.cmLineChar) ^ d.d)⁻¹
    have hΩ_le : Ω ≤ ψ.ker := by
      refine sup_le ?_ ?_
      · -- Principal ideles H^× lie in ker ψ
        rintro _ ⟨b, rfl⟩
        rw [MonoidHom.mem_ker]
        have hW1 : W (d.normHK (d.incH b)) = 1 := by
          rw [d.h_norm_comm b]
          apply Units.ext
          apply d.ι.injective
          have hξ : (ξ_f (d.incK (d.normHK_field b)) : ℂ) = (d.τ (d.normHK_field b) : ℂ) ^ d.d := by
            simpa [ξ_f, normPow] using d.h_global_rec (d.normHK_field b)
          simp only [W, MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.pow_apply,
            MonoidHom.inv_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
            Units.coe_map, map_mul, map_pow, map_inv₀, hsymm, map_one, Units.val_one]
          rw [hξ, d.h_τ_compat (d.normHK_field b), ← mul_pow,
            mul_inv_cancel₀ (d.τ (d.normHK_field b)).ne_zero, one_pow]
        have hcm1 : d.cmLineChar (d.incH b) = 1 := by
          apply Units.ext
          apply d.ι.injective
          simp only [AngularHeckeData.cmLineChar, MonoidHom.mul_apply, MonoidHom.comp_apply,
            MonoidHom.inv_apply, Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map,
            map_mul, map_inv₀, hsymm, map_one, Units.val_one, d.h_ε_principal b, d.h_norm_comm b,
            d.h_τ_compat (d.normHK_field b), mul_inv_cancel₀ (d.τ (d.normHK_field b)).ne_zero]
        simp [ψ, hW1, hcm1]
      · -- Open kernel V = ker_ε ⊓ normHK⁻¹(ker_χ₀) lies in ker ψ
        rintro u ⟨huε, huχ⟩
        rw [MonoidHom.mem_ker]
        have hε1 : d.ε_ST u = 1 := d.h_ker_ε u huε
        rcases d.h_ker_χ₀ (d.normHK u) huχ with ⟨hχ1, hnorm1⟩
        have hξ1 : ξ_f (d.normHK u) = 1 := by
          apply Units.ext
          simp [ξ_f, normPow, hχ1, hnorm1, Real.one_rpow]
        have hW_u : W (d.normHK u) = (d.τ_ell (d.normHK u))⁻¹ ^ d.d := by
          simp [W, hξ1]
        have hcm_u : d.cmLineChar u = (d.τ_ell (d.normHK u))⁻¹ := by
          simp [AngularHeckeData.cmLineChar, hε1]
        simp [ψ, hW_u, hcm_u]
    intro a ha
    have hψa : ψ a = 1 := hΩ_le ha
    simpa [ψ, mul_inv_eq_one] using hψa

/-! ### Theorem 4.2: All unitary Hecke twists over an imaginary quadratic field `K` -/

private lemma meromorphicOrderAt_linear_pow (c : ℂ) (e : ℕ) :
    meromorphicOrderAt (fun z : ℂ => (z - c) ^ e) c = (e : ℤ) := by
  have hm : MeromorphicAt (fun z : ℂ => z - c) c :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have h1 : meromorphicOrderAt (fun z : ℂ => z - c) c = (1 : ℤ) := by
    rw [meromorphicOrderAt_eq_int_iff hm]
    refine ⟨fun _ => 1, analyticAt_const, one_ne_zero, ?_⟩
    filter_upwards with u
    simp
  have hp := meromorphicOrderAt_pow (f := fun z : ℂ => z - c) (x := c) (n := e) hm
  change meromorphicOrderAt (fun z : ℂ => (z - c) ^ e) c =
    (e : WithTop ℤ) * meromorphicOrderAt (fun z : ℂ => z - c) c at hp
  rw [hp, h1]
  change ((e : ℤ) : WithTop ℤ) * ((1 : ℤ) : WithTop ℤ) = ((e : ℤ) : WithTop ℤ)
  rw [← WithTop.coe_mul, mul_one]

private lemma meromorphicOrderAt_analytic_ne_zero {f : ℂ → ℂ} {u : ℂ}
    (hf : AnalyticAt ℂ f u) (hne : f u ≠ 0) :
    meromorphicOrderAt f u = (0 : ℤ) := by
  rw [meromorphicOrderAt_eq_int_iff hf.meromorphicAt]
  refine ⟨f, hf, hne, ?_⟩
  filter_upwards with z
  simp

private lemma boundedOnVerticalLine_of_continuous_codiscrete {Q rawQ : ℂ → ℂ} {σ : ℝ}
    (hQ : Continuous Q) (hcod : Q =ᶠ[Filter.codiscrete ℂ] rawQ)
    (hbnd : BoundedOnVerticalLine rawQ σ) : BoundedOnVerticalLine Q σ := by
  rcases hbnd with ⟨B, hB⟩
  refine ⟨B, fun y => ?_⟩
  set x : ℂ := (σ : ℂ) + Complex.I * (y : ℂ)
  have hne : Q =ᶠ[𝓝[≠] x] rawQ := hcod.filter_mono (nhdsNE_le_codiscrete x)
  have hcont_line : Continuous (fun t : ℝ => (σ : ℂ) + Complex.I * (t : ℂ)) :=
    continuous_const.add (continuous_const.mul Complex.continuous_ofReal)
  have htend : Tendsto (fun t : ℝ => (σ : ℂ) + Complex.I * (t : ℂ)) (𝓝[≠] y) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hcont_line.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    intro heq
    apply ht
    have him := congrArg Complex.im heq
    simpa [x] using him
  have hle_ev : ∀ᶠ (t : ℝ) in 𝓝[≠] y, ‖Q ((σ : ℂ) + Complex.I * (t : ℂ))‖ ≤ B := by
    filter_upwards [htend.eventually hne] with t ht
    rw [ht]
    exact hB t
  have hnorm_tend : Tendsto (fun t : ℝ => ‖Q ((σ : ℂ) + Complex.I * (t : ℂ))‖) (𝓝[≠] y)
      (𝓝 ‖Q x‖) :=
    ((hQ.comp hcont_line).norm.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hnorm_tend hle_ev

/-- Hypothesis-parametrized proof of Theorem 4.2 from Lemma 4.1, Theorem 2.5(b),
and Lemma 2.6. Genuinely constructs the entire pole-cleared function `Q` from
Theorem 2.5(b) across the removable singularities `-it_0` and `1 - it_0`, lifts
the outer vertical-line bounds by continuity, and invokes Lemma 2.6. -/
theorem theorem_4_2_unitary_twists_of
    (h25b : ∀ d : PoleExclusionData,
      ∃ Λ_reg : ℂ → ℂ,
        Λ_reg =ᶠ[Filter.codiscrete ℂ] d.Λ ∧
        (∀ u : ℂ, u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
          AnalyticAt ℂ Λ_reg u) ∧
        meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
        meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) = -(d.e : ℤ) ∧
        (d.e = 0 → Differentiable ℂ Λ_reg) ∧
        (∀ u : ℂ, u.re ≠ (1 : ℝ) / 2 →
          u ≠ -Complex.I * (d.t₀ : ℂ) → u ≠ 1 - Complex.I * (d.t₀ : ℂ) →
          Λ_reg u ≠ 0))
    (h26 : ∀ d : VerticalStripInput,
      FiniteOrderEntire d.Q d.ρ ∧
      (∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
      (d.e = 0 → d.Q =ᶠ[Filter.codiscrete ℂ] d.Λ ∧ ∀ a b : ℝ, BoundedInVerticalStrip d.Q a b) ∧
      (∀ a b r : ℝ, 0 < r →
        BoundedInVerticalStripOffPoles
          (fun u => d.Q u /
            ((u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e))
          d.t₀ a b r))
    (d : UnitaryTwistData) :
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
      (∀ a b r : ℝ, 0 < r → BoundedInVerticalStripOffPoles Λ_reg d.t₀ a b r)) := by
  rcases lemma_4_1_angular_cm_realization_proof d.angular with ⟨W, hW⟩
  rcases d.h_from_angular W hW with
    ⟨pe, pre, hpeΛ, hpeΛt, hpeε, hpet, hpee, hpreΛ, hpret, hpree⟩
  rcases h25b pe with ⟨Λ_reg, hcod, han, hord0, hord1, he0, hgrh⟩
  simp only [hpeΛ, hpet, hpee] at hcod han hord0 hord1 he0 hgrh
  -- Construct the entire pole-cleared function `Q` directly from `Theorem 2.5(b)` via `toMeromorphicNFOn`.
  let p₁ : ℂ → ℂ := fun u => (u + Complex.I * (d.t₀ : ℂ)) ^ d.e
  let p₂ : ℂ → ℂ := fun u => (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e
  let rawQ : ℂ → ℂ := fun u => p₁ u * p₂ u * d.Λ u
  have hp₁_an : ∀ u : ℂ, AnalyticAt ℂ p₁ u :=
    fun u => (analyticAt_id.add analyticAt_const).pow d.e
  have hp₂_an : ∀ u : ℂ, AnalyticAt ℂ p₂ u :=
    fun u => ((analyticAt_id.sub analyticAt_const).add analyticAt_const).pow d.e
  have hΛ_mero : Meromorphic d.Λ := hpreΛ ▸ pre.hΛ_mero
  have hrawQ_mero : Meromorphic rawQ := fun u =>
    (((hp₁_an u).meromorphicAt.mul (hp₂_an u).meromorphicAt).mul (hΛ_mero u))
  let Q : ℂ → ℂ := toMeromorphicNFOn rawQ Set.univ
  have hQ_nf : MeromorphicNFOn Q Set.univ := meromorphicNFOn_toMeromorphicNFOn rawQ Set.univ
  have hQ_cod_raw : Q =ᶠ[Filter.codiscrete ℂ] rawQ := by
    rw [Filter.EventuallyEq, Filter.codiscrete,
      eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
    intro x _
    have h := MeromorphicOn.toMeromorphicNFOn_eq_self_on_nhdsNE hrawQ_mero.meromorphicOn
      (Set.mem_univ x)
    filter_upwards [h] with y hy _
    exact hy
  have hQ_diff : Differentiable ℂ Q := by
    intro u
    have hord_nn : (0 : WithTop ℤ) ≤ meromorphicOrderAt Q u := by
      have hord_eq : meromorphicOrderAt Q u = meromorphicOrderAt rawQ u :=
        meromorphicOrderAt_congr (hQ_cod_raw.filter_mono (nhdsNE_le_codiscrete u))
      rw [hord_eq]
      by_cases hu1 : u = -Complex.I * (d.t₀ : ℂ)
      · subst hu1
        have hp₁_eq : p₁ = fun z => (z - (-Complex.I * (d.t₀ : ℂ))) ^ d.e := by
          ext z; dsimp [p₁]; congr 1; ring
        have ho1 : meromorphicOrderAt p₁ (-Complex.I * (d.t₀ : ℂ)) = (d.e : ℤ) := by
          rw [hp₁_eq]; exact meromorphicOrderAt_linear_pow (-Complex.I * (d.t₀ : ℂ)) d.e
        have ho2 : meromorphicOrderAt p₂ (-Complex.I * (d.t₀ : ℂ)) = (0 : ℤ) := by
          refine meromorphicOrderAt_analytic_ne_zero (hp₂_an _) ?_
          dsimp [p₂]
          have hval : -Complex.I * (d.t₀ : ℂ) - 1 + Complex.I * (d.t₀ : ℂ) = -1 := by ring
          rw [hval]
          exact pow_ne_zero _ (by norm_num)
        have hm12 : MeromorphicAt (fun z => p₁ z * p₂ z) (-Complex.I * (d.t₀ : ℂ)) :=
          (hp₁_an _).meromorphicAt.mul (hp₂_an _).meromorphicAt
        have hmul1 : meromorphicOrderAt rawQ (-Complex.I * (d.t₀ : ℂ)) =
            meromorphicOrderAt (fun z => p₁ z * p₂ z) (-Complex.I * (d.t₀ : ℂ)) +
              meromorphicOrderAt d.Λ (-Complex.I * (d.t₀ : ℂ)) :=
          meromorphicOrderAt_mul hm12 (hΛ_mero _)
        have hmul2 : meromorphicOrderAt (fun z => p₁ z * p₂ z) (-Complex.I * (d.t₀ : ℂ)) =
            meromorphicOrderAt p₁ (-Complex.I * (d.t₀ : ℂ)) +
              meromorphicOrderAt p₂ (-Complex.I * (d.t₀ : ℂ)) :=
          meromorphicOrderAt_mul (hp₁_an _).meromorphicAt (hp₂_an _).meromorphicAt
        rw [hmul1, hmul2, ho1, ho2, hord0]
        change (0 : WithTop ℤ) ≤ (((d.e : ℤ) + (0 : ℤ) + -(d.e : ℤ) : ℤ) : WithTop ℤ)
        exact WithTop.coe_le_coe.mpr (by omega)
      · by_cases hu2 : u = 1 - Complex.I * (d.t₀ : ℂ)
        · subst hu2
          have ho1 : meromorphicOrderAt p₁ (1 - Complex.I * (d.t₀ : ℂ)) = (0 : ℤ) := by
            refine meromorphicOrderAt_analytic_ne_zero (hp₁_an _) ?_
            dsimp [p₁]
            have hval : 1 - Complex.I * (d.t₀ : ℂ) + Complex.I * (d.t₀ : ℂ) = 1 := by ring
            rw [hval, one_pow]
            exact one_ne_zero
          have hp₂_eq : p₂ = fun z => (z - (1 - Complex.I * (d.t₀ : ℂ))) ^ d.e := by
            ext z; dsimp [p₂]; congr 1; ring
          have ho2 : meromorphicOrderAt p₂ (1 - Complex.I * (d.t₀ : ℂ)) = (d.e : ℤ) := by
            rw [hp₂_eq]; exact meromorphicOrderAt_linear_pow (1 - Complex.I * (d.t₀ : ℂ)) d.e
          have hm12 : MeromorphicAt (fun z => p₁ z * p₂ z) (1 - Complex.I * (d.t₀ : ℂ)) :=
            (hp₁_an _).meromorphicAt.mul (hp₂_an _).meromorphicAt
          have hmul1 : meromorphicOrderAt rawQ (1 - Complex.I * (d.t₀ : ℂ)) =
              meromorphicOrderAt (fun z => p₁ z * p₂ z) (1 - Complex.I * (d.t₀ : ℂ)) +
                meromorphicOrderAt d.Λ (1 - Complex.I * (d.t₀ : ℂ)) :=
            meromorphicOrderAt_mul hm12 (hΛ_mero _)
          have hmul2 : meromorphicOrderAt (fun z => p₁ z * p₂ z) (1 - Complex.I * (d.t₀ : ℂ)) =
              meromorphicOrderAt p₁ (1 - Complex.I * (d.t₀ : ℂ)) +
                meromorphicOrderAt p₂ (1 - Complex.I * (d.t₀ : ℂ)) :=
            meromorphicOrderAt_mul (hp₁_an _).meromorphicAt (hp₂_an _).meromorphicAt
          rw [hmul1, hmul2, ho1, ho2, hord1]
          change (0 : WithTop ℤ) ≤ (((0 : ℤ) + (d.e : ℤ) + -(d.e : ℤ) : ℤ) : WithTop ℤ)
          exact WithTop.coe_le_coe.mpr (by omega)
        · -- Off `{-i t₀, 1 - i t₀}`, `rawQ` agrees on `𝓝[≠] u` with the analytic function `p₁ * p₂ * Λ_reg`.
          have hcongr : rawQ =ᶠ[𝓝[≠] u] fun z => p₁ z * p₂ z * Λ_reg z := by
            filter_upwards [hcod.filter_mono (nhdsNE_le_codiscrete u)] with z hz
            dsimp [rawQ]
            rw [hz]
          rw [meromorphicOrderAt_congr hcongr]
          exact (((hp₁_an u).mul (hp₂_an u)).mul (han u hu1 hu2)).meromorphicOrderAt_nonneg
    exact ((hQ_nf (Set.mem_univ u)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      hord_nn).differentiableAt
  -- Package `VerticalStripInput` from `pre` + our proved entire `Q`, and invoke Lemma 2.6.
  have hQ_vert : ∀ σ : ℝ, pre.σ₂ ≤ σ →
      BoundedOnVerticalLine Q σ ∧ BoundedOnVerticalLine Q (1 - σ) := by
    intro σ hσ
    rcases pre.h_vert_lines σ hσ with ⟨hR, hL⟩
    have hraw_eq : rawQ =
        fun u => (u + Complex.I * (pre.t₀ : ℂ)) ^ pre.e *
          (u - 1 + Complex.I * (pre.t₀ : ℂ)) ^ pre.e * pre.Λ u := by
      ext u; simp [rawQ, p₁, p₂, hpreΛ, hpret, hpree]
    rw [← hraw_eq] at hR hL
    exact ⟨boundedOnVerticalLine_of_continuous_codiscrete hQ_diff.continuous hQ_cod_raw hR,
      boundedOnVerticalLine_of_continuous_codiscrete hQ_diff.continuous hQ_cod_raw hL⟩
  let vs : VerticalStripInput :=
    { Λ := pre.Λ
      hΛ_mero := pre.hΛ_mero
      J := pre.J
      factors := pre.factors
      exps := pre.exps
      ρ := pre.ρ
      hρ_nonneg := pre.hρ_nonneg
      h_factors_order := pre.h_factors_order
      hΛ_prod := pre.hΛ_prod
      t₀ := pre.t₀
      e := pre.e
      Q := Q
      hQ_diff := hQ_diff
      hQ_eq := by
        have hraw_eq : rawQ =
            fun u => (u + Complex.I * (pre.t₀ : ℂ)) ^ pre.e *
              (u - 1 + Complex.I * (pre.t₀ : ℂ)) ^ pre.e * pre.Λ u := by
          ext u; simp [rawQ, p₁, p₂, hpreΛ, hpret, hpree]
        rw [← hraw_eq]
        exact hQ_cod_raw
      σ₂ := pre.σ₂
      hσ₂ := pre.hσ₂
      h_vert_lines := hQ_vert }
  rcases h26 vs with ⟨_, hQ_strip, hQ_e0, hQ_off⟩
  have hvsΛ : vs.Λ = d.Λ := hpreΛ
  have hvst : vs.t₀ = d.t₀ := hpret
  have hvse : vs.e = d.e := hpree
  simp only [hvsΛ, hvst, hvse] at hQ_e0 hQ_off
  refine ⟨fun u => by simpa [hpeΛ, hpeΛt, hpeε] using pe.h_fe u,
    ⟨Λ_reg, hcod, han, hord0, hord1, ?_, hgrh, ?_⟩⟩
  · intro hde0
    refine ⟨he0 hde0, fun a b => ?_⟩
    rcases hQ_e0 hde0 with ⟨hQ_cod, hQ_bnd⟩
    rcases hQ_bnd a b with ⟨B, hB⟩
    refine ⟨B, fun u hu1 hu2 => ?_⟩
    have heq : Λ_reg u = vs.Q u :=
      continuousAt_eq_of_eventuallyEq_codiscrete
        (he0 hde0).continuous.continuousAt vs.hQ_diff.continuous.continuousAt
        (hcod.trans hQ_cod.symm)
    rw [heq]
    exact hB u hu1 hu2
  · intro a b r hr
    rcases hQ_off a b r hr with ⟨B, hB⟩
    refine ⟨B, fun u hu1 hu2 hdist1 hdist2 => ?_⟩
    have hp1 : u + Complex.I * (d.t₀ : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hdist1
      linarith
    have hp2 : u - 1 + Complex.I * (d.t₀ : ℂ) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hdist2
      linarith
    have hu_ne1 : u ≠ -Complex.I * (d.t₀ : ℂ) := by
      intro h
      apply hp1
      rw [h]
      ring
    have hu_ne2 : u ≠ 1 - Complex.I * (d.t₀ : ℂ) := by
      intro h
      apply hp2
      rw [h]
      ring
    have hdenom_ne :
        (u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hp1) (pow_ne_zero _ hp2)
    have hdiv_cod :
        (fun z => vs.Q z /
          ((z + Complex.I * (d.t₀ : ℂ)) ^ d.e * (z - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e)) =ᶠ[
          Filter.codiscrete ℂ] d.Λ := by
      have hQeq := vs.hQ_eq
      rw [hvsΛ, hvst, hvse] at hQeq
      have hne_cod : ∀ᶠ z in Filter.codiscrete ℂ,
          (z + Complex.I * (d.t₀ : ℂ)) ^ d.e * (z - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e ≠ 0 := by
        rw [Filter.codiscrete, eventually_codiscreteWithin_iff_forall_eventually_nhdsNE]
        intro x _
        have h1 : ∀ᶠ z in 𝓝[≠] x, z ≠ -Complex.I * (d.t₀ : ℂ) := by
          by_cases hx : x = -Complex.I * (d.t₀ : ℂ)
          · subst hx; exact self_mem_nhdsWithin
          · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
        have h2 : ∀ᶠ z in 𝓝[≠] x, z ≠ 1 - Complex.I * (d.t₀ : ℂ) := by
          by_cases hx : x = 1 - Complex.I * (d.t₀ : ℂ)
          · subst hx; exact self_mem_nhdsWithin
          · exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (isOpen_ne.mem_nhds hx)
        filter_upwards [h1, h2] with z hz1 hz2 _
        refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)
        · intro h0; apply hz1; linear_combination h0
        · intro h0; apply hz2; linear_combination h0
      filter_upwards [hQeq, hne_cod] with z hz hzne
      rw [hz, mul_div_cancel_left₀ _ hzne]
    have hcont_rhs : ContinuousAt
        (fun z => vs.Q z /
          ((z + Complex.I * (d.t₀ : ℂ)) ^ d.e * (z - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e)) u :=
      vs.hQ_diff.continuous.continuousAt.div
        ((((continuous_id.add continuous_const).pow d.e).mul
          (((continuous_id.sub continuous_const).add continuous_const).pow d.e)).continuousAt)
        hdenom_ne
    have heq : Λ_reg u = vs.Q u /
        ((u + Complex.I * (d.t₀ : ℂ)) ^ d.e * (u - 1 + Complex.I * (d.t₀ : ℂ)) ^ d.e) :=
      continuousAt_eq_of_eventuallyEq_codiscrete
        (han u hu_ne1 hu_ne2).continuousAt hcont_rhs (hcod.trans hdiv_cod.symm)
    rw [heq]
    exact hB u hu1 hu2 hdist1 hdist2

/-! ### Section 4.3: Irreducible Artin invariant vanishing and Strong Artin Conjecture -/

/-- Lift a `G`-invariant `ℂ`-submodule of `V` to a `ℂ[G]`-submodule of `ρ.asModule`. -/
private def liftInvariantSubmodule {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (W : Submodule ℂ V) (hinv : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W) :
    Submodule (MonoidAlgebra ℂ G) ρ.asModule where
  carrier := {x | ρ.asModuleEquiv x ∈ W}
  add_mem' {x y} hx hy := by
    change ρ.asModuleEquiv (x + y) ∈ W
    rw [map_add]
    exact W.add_mem hx hy
  zero_mem' := by
    change ρ.asModuleEquiv 0 ∈ W
    rw [map_zero]
    exact W.zero_mem
  smul_mem' r {x} hx := by
    change ρ.asModuleEquiv (r • x) ∈ W
    rw [Representation.asModuleEquiv_map_smul]
    induction r using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, LinearMap.zero_apply]
      exact W.zero_mem
    | add f₁ f₂ hf₁ hf₂ =>
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem hf₁ hf₂
    | single g c =>
      have hsingle : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℂ G g := by
        simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
      rw [hsingle, map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_of]
      exact W.smul_mem c (hinv g _ hx)

/-- Proof of Section 4.3 (Irreducible Artin invariant vanishing). -/
theorem section_4_3_irreducible_artin_invariants_zero_proof {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (r : IrreducibleArtinRep G V) (ψ : G →* ℂˣ) :
    Module.finrank ℂ (characterEigenspace r.ρ ψ) = 0 := by
  have : Module.Finite ℂ V := r.h_fin
  have : IsSimpleModule (MonoidAlgebra ℂ G) r.ρ.asModule := r.h_simple
  set E := characterEigenspace r.ρ ψ
  have hE_inv : ∀ g : G, ∀ v ∈ E, r.ρ g v ∈ E := by
    intro g v hv g'
    rw [hv g, map_smul, hv g', smul_comm]
  let E_mod := liftInvariantSubmodule r.ρ E hE_inv
  rcases eq_bot_or_eq_top E_mod with hbot | htop
  · have hE_bot : E = ⊥ := by
      ext v
      simp only [Submodule.mem_bot]
      constructor
      · intro hv
        have hx : r.ρ.asModuleEquiv.symm v ∈ E_mod := by
          change r.ρ.asModuleEquiv (r.ρ.asModuleEquiv.symm v) ∈ E
          simpa using hv
        rw [hbot, Submodule.mem_bot] at hx
        simpa using congrArg r.ρ.asModuleEquiv hx
      · rintro rfl
        exact E.zero_mem
    rw [hE_bot, finrank_bot]
  · -- If E = ⊤, then every ℂ-subspace of V is G-invariant; pick a 1D subspace for contradiction.
    exfalso
    have hall : ∀ v : V, ∀ g : G, r.ρ g v = (ψ g : ℂ) • v := by
      intro v g
      have hx : r.ρ.asModuleEquiv.symm v ∈ E_mod := by
        rw [htop]
        trivial
      have hv : v ∈ E := by
        simpa [E_mod, liftInvariantSubmodule] using hx
      exact hv g
    have hdim_pos : 0 < Module.finrank ℂ V := by
      rw [r.h_dim]
      have := r.h_n_gt_one
      omega
    have hV_nontriv : Nontrivial V := Module.nontrivial_of_finrank_pos hdim_pos
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    let L : Submodule ℂ V := Submodule.span ℂ ({v₀} : Set V)
    have hL_inv : ∀ g : G, ∀ v ∈ L, r.ρ g v ∈ L := by
      intro g v hv
      rw [hall v g]
      exact L.smul_mem _ hv
    let L_mod := liftInvariantSubmodule r.ρ L hL_inv
    rcases eq_bot_or_eq_top L_mod with hLbot | hLtop
    · have hx : r.ρ.asModuleEquiv.symm v₀ ∈ L_mod := by
        change r.ρ.asModuleEquiv (r.ρ.asModuleEquiv.symm v₀) ∈ L
        rw [LinearEquiv.apply_symm_apply]
        exact Submodule.subset_span (Set.mem_singleton v₀)
      rw [hLbot, Submodule.mem_bot] at hx
      exact hv₀ (by simpa using congrArg r.ρ.asModuleEquiv hx)
    · have hL_eq_top : L = ⊤ := by
        ext v
        simp only [Submodule.mem_top, iff_true]
        have hx : r.ρ.asModuleEquiv.symm v ∈ L_mod := by
          rw [hLtop]
          trivial
        simpa [L_mod, liftInvariantSubmodule] using hx
      have h1 : Module.finrank ℂ L = 1 := finrank_span_singleton hv₀
      have h2 : Module.finrank ℂ L = r.n := by
        rw [hL_eq_top, finrank_top, r.h_dim]
      have := r.h_n_gt_one
      omega

/-- Hypothesis-parametrized proof of Theorem 4.3 (Strong Artin conjecture in dimensions
`n = 2` and `n = 3` over every imaginary quadratic field `K`) from Theorem 4.2. -/
theorem theorem_4_3_strong_artin_of {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (h42 : ∀ d : UnitaryTwistData,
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
        (∀ a b r : ℝ, 0 < r → BoundedInVerticalStripOffPoles Λ_reg d.t₀ a b r)))
    (d : StrongArtinData G V) :
    ∃ π : d.GlobalRep,
      d.IsCuspidalAutomorphic π ∧ ∀ v : d.Place, d.MatchesLocalLanglandsAt π v := by
  refine ⟨d.candidate, ?_, d.h_local_match⟩
  have hnice : ∀ χ : d.QuasiChar,
      ∃ (L₁ L₂ : ℂ → ℂ),
        Differentiable ℂ L₁ ∧ Differentiable ℂ L₂ ∧
        L₁ =ᶠ[Filter.codiscrete ℂ] d.Λ_quasi χ ∧
        L₂ =ᶠ[Filter.codiscrete ℂ] d.Λ_quasi_dual χ ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₁ a b) ∧
        (∀ a b : ℝ, BoundedInVerticalStrip L₂ a b) ∧
        (∀ u : ℂ, L₁ u = d.ε_quasi χ u * L₂ (1 - u)) := by
    intro χ
    set χu : d.UnitaryChar := (d.decomp χ).1
    set σ₀ : ℝ := (d.decomp χ).2
    have he1 : (d.twists χu).e = 0 := by
      rcases d.h_e_artin χu with h0 | ⟨ψ, hψ⟩
      · exact h0
      · rw [hψ]; exact section_4_3_irreducible_artin_invariants_zero_proof d.artin ψ
    have he2 : (d.twistsDual χu).e = 0 := by
      rcases d.h_e_artin_dual χu with h0 | ⟨ψ, hψ⟩
      · exact h0
      · rw [hψ]; exact section_4_3_irreducible_artin_invariants_zero_proof d.artin ψ
    rcases h42 (d.twists χu) with ⟨hfe1, Λ₁, hcod1, _, _, _, he01, _, _⟩
    rcases h42 (d.twistsDual χu) with ⟨_, Λ₂, hcod2, _, _, _, he02, _, _⟩
    rcases he01 he1 with ⟨hdiff1, hbnd1⟩
    rcases he02 he2 with ⟨hdiff2, hbnd2⟩
    let L₁ : ℂ → ℂ := fun u => Λ₁ (u + (σ₀ : ℂ))
    let L₂ : ℂ → ℂ := fun u => Λ₂ (u - (σ₀ : ℂ))
    have hL₁_diff : Differentiable ℂ L₁ := hdiff1.comp (differentiable_id.add (differentiable_const _))
    have hL₂_diff : Differentiable ℂ L₂ := hdiff2.comp (differentiable_id.sub (differentiable_const _))
    have hL₁_cod : L₁ =ᶠ[Filter.codiscrete ℂ] d.Λ_quasi χ :=
      (eventuallyEq_codiscrete_comp_homeomorph (Homeomorph.addRight (σ₀ : ℂ)) hcod1).trans
        (d.hΛ_shift χ).symm
    have hL₂_cod : L₂ =ᶠ[Filter.codiscrete ℂ] d.Λ_quasi_dual χ :=
      (eventuallyEq_codiscrete_comp_homeomorph (Homeomorph.subRight (σ₀ : ℂ)) hcod2).trans
        (d.hΛ_dual_shift χ).symm
    have hL₁_strip : ∀ a b : ℝ, BoundedInVerticalStrip L₁ a b := by
      intro a b
      rcases hbnd1 (a + σ₀) (b + σ₀) with ⟨B, hB⟩
      refine ⟨B, fun u ha hb => hB (u + (σ₀ : ℂ)) ?_ ?_⟩
      · simpa using add_le_add_right ha σ₀
      · simpa using add_le_add_right hb σ₀
    have hL₂_strip : ∀ a b : ℝ, BoundedInVerticalStrip L₂ a b := by
      intro a b
      rcases hbnd2 (a - σ₀) (b - σ₀) with ⟨B, hB⟩
      refine ⟨B, fun u ha hb => hB (u - (σ₀ : ℂ)) ?_ ?_⟩
      · simpa using sub_le_sub_right ha σ₀
      · simpa using sub_le_sub_right hb σ₀
    have hε_cont : Continuous (d.ε_quasi χ) := by
      have hpe : ∃ W, AngularRealization (d.twists χu).angular W :=
        lemma_4_1_angular_cm_realization_proof (d.twists χu).angular
      rcases hpe with ⟨W, hW⟩
      rcases (d.twists χu).h_from_angular W hW with ⟨pe, _, _, _, hpeε, _, _, _, _, _⟩
      have hε_diff : Differentiable ℂ (d.twists χu).ε_fn := hpeε ▸ pe.hε_diff
      have heq_fn : d.ε_quasi χ = fun u => (d.twists χu).ε_fn (u + (σ₀ : ℂ)) :=
        funext (d.hε_shift χ)
      rw [heq_fn]
      exact (hε_diff.comp (differentiable_id.add (differentiable_const _))).continuous
    have hL_fe : ∀ u : ℂ, L₁ u = d.ε_quasi χ u * L₂ (1 - u) := by
      have hcod_fe : L₁ =ᶠ[Filter.codiscrete ℂ] (fun u => d.ε_quasi χ u * L₂ (1 - u)) := by
        have h1 : L₁ =ᶠ[Filter.codiscrete ℂ] fun u => (d.twists χu).Λ (u + (σ₀ : ℂ)) :=
          eventuallyEq_codiscrete_comp_homeomorph (Homeomorph.addRight (σ₀ : ℂ)) hcod1
        have h2 : (fun u => L₂ (1 - u)) =ᶠ[Filter.codiscrete ℂ]
            fun u => (d.twistsDual χu).Λ ((1 - u) - (σ₀ : ℂ)) := by
          let hrefl : ℂ ≃ₜ ℂ := (Homeomorph.neg ℂ).trans (Homeomorph.addLeft (1 : ℂ))
          let hsub : ℂ ≃ₜ ℂ := hrefl.trans (Homeomorph.subRight (σ₀ : ℂ))
          have hc := eventuallyEq_codiscrete_comp_homeomorph hsub hcod2
          filter_upwards [hc] with u hu
          have harg : hsub u = (1 - u) - (σ₀ : ℂ) := by
            simp [hsub, hrefl]
            ring
          simpa [L₂, harg] using hu
        filter_upwards [h1, h2] with u hu1 hu2
        rw [hu1, hu2, hfe1 (u + (σ₀ : ℂ)), d.hε_shift χ u, d.h_dual_match χu]
        have harg : (1 : ℂ) - (u + (σ₀ : ℂ)) = (1 - u) - (σ₀ : ℂ) := by ring
        rw [harg]
      intro u
      exact continuousAt_eq_of_eventuallyEq_codiscrete
        hL₁_diff.continuous.continuousAt
        (hε_cont.continuousAt.mul
          ((hL₂_diff.continuous.comp (continuous_const.sub continuous_id)).continuousAt))
        hcod_fe
    exact ⟨L₁, L₂, hL₁_diff, hL₂_diff, hL₁_cod, hL₂_cod, hL₁_strip, hL₂_strip, hL_fe⟩
  rcases d.h_n_2_or_3 with h2 | h3
  · exact d.h_converse_gl2 h2 d.h_admissible d.h_central d.h_abs_conv hnice
  · exact d.h_converse_gl3 h3 d.h_admissible d.h_central d.h_abs_conv hnice

end HasseWeilHolomorphy
