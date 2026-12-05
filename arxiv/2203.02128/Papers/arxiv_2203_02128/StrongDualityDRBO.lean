module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.StrongDuality
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Optimization.Minimax.SionMinimax

/-!
# Strong Duality for Lemma 6 and Theorem 1

Strong Fenchel–Legendre duality theorems for regularized $\varphi$-divergence maximization
(Lemma 6, density and probability-measure forms) and distributionally robust Bayesian optimization
(Theorem 1, inner expectation, DRBO objective, joint supremum, empirical-context, unrestricted-
conjugate, and signed-density forms), finite-space counterexamples for unrestricted conjugates over
probability measures, and a continuous-context Lebesgue witness from Section 3 and Appendix B of
*Distributionally Robust Bayesian Optimization with $\varphi$-divergences* (`arXiv:2203.02128v1`),
proved under standard Lean axioms.

## Main declarations

* **Lemma 6 strong duality**: `lemma6_strong_duality_nonneg_density`,
  `lemma6_strong_duality_nonneg`, `lemma6_strong_duality_unrestricted_of_bddAbove`,
  `lemma6_strong_duality_signed`.
* **Theorem 1 strong duality**: `worstCasePhiExpect_strong_duality`,
  `theorem1_strong_duality_prob`, `theorem1_strong_duality_joint`,
  `theorem1_strong_duality_empirical`, `theorem1_strong_duality_unrestricted_of_bddAbove`,
  `theorem1_strong_duality_signed`.
* **Counterexamples and continuous witness**: `counterexample_lemma6_unrestricted_conj_bool`,
  `counterexample_theorem1_unrestricted_conj_bool`, `theorem1_strong_duality_continuous_witness`.

## Source correspondence

* Section 3 (`content/theory.tex:18-24`): `worstCasePhiExpect_strong_duality`,
  `theorem1_strong_duality_prob`, `theorem1_strong_duality_joint`,
  `theorem1_strong_duality_empirical`.
* Appendix B (`content/appendix_August.tex:70-102`): `lemma6_strong_duality_nonneg_density`,
  `lemma6_strong_duality_nonneg`, `lemma6_strong_duality_signed`,
  `theorem1_strong_duality_signed`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

/-! ### 1. Internal measurability, Radon–Nikodym, and signed minimax helpers -/

section Helpers

private lemma integral_const_prob {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsProbabilityMeasure μ] (a : ℝ) : ∫ _ : C, a ∂μ = a := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma measurable_piecewise_nonneg_of_Ici_cvx {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) :
    Measurable (fun t : ℝ ↦ if 0 ≤ t then φ t else 0) := by
  have hcp : ContinuousOn φ (Set.Ioi 0) := by
    simpa using (hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)).continuousOn_interior
  refine ContinuousOn.measurable_piecewise (fun t ht ↦ ?_) continuousOn_const measurableSet_Ici
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · rw [ContinuousWithinAt, show 𝓝[Set.Ici 0] (0 : ℝ) = pure 0 ⊔ 𝓝[>] 0 by
      rw [← Set.insert_Ioi, nhdsWithin_insert], tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hcont0⟩
  · exact (hcp.continuousAt (Ioi_mem_nhds hpos)).continuousWithinAt

private lemma integrable_of_bdd {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ}
    (hle : ∀ c, m ≤ h c) (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma integrable_mul_bdd {C : Type*} [MeasurableSpace C] {p : Measure C}
    {r g : C → ℝ} (hr : Integrable r p) (hgm : Measurable g) {m M : ℝ}
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) : Integrable (fun c ↦ r c * g c) p :=
  (hr.bdd_mul hgm.aestronglyMeasurable (ae_of_all _ fun c ↦ by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le m, hm c]),
      le_trans (hM c) (le_trans (le_abs_self M) (le_max_right _ _))⟩)).congr
    (ae_of_all _ fun c ↦ mul_comm _ _)

private lemma integral_mul_neg_eq {C : Type*} [MeasurableSpace C] (p : Measure C)
    (r g : C → ℝ) : ∫ c, r c * (-g c) ∂p = -∫ c, r c * g c ∂p :=
  (integral_congr_ae (ae_of_all _ fun _ ↦ by ring)).trans (integral_neg fun c ↦ r c * g c)

private lemma sSup_neg_image_eq {α : Type*} (S : Set α) (f g : α → ℝ)
    (hfg : ∀ x ∈ S, f x = -g x) : sSup (f '' S) = -sInf (g '' S) := by
  rw [show f '' S = -(g '' S) by
    ext y; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith [hfg x hx]⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, by linarith [hfg x hx]⟩⟩, Real.sSup_neg]

private lemma bool_uniform_integral (f : Bool → ℝ) :
    ∫ b, f b ∂(empiricalContextMeasure ![true, false]) = (f true + f false) / 2 := by
  rw [integral_empiricalContextMeasure ![true, false] (measurable_of_finite f), Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num; ring

private lemma signedPhiDiv_nonneg_of_Ici {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    {r : C → ℝ} (hr_nn : ∀ c, 0 ≤ r c) (hr_int : Integrable r p)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hr_sum : ∫ c, r c ∂p = 1) :
    0 ≤ signedPhiDiv φ p r := by
  have h0 : ∫ c, fDivSubgrad φ * (r c - 1) ∂p = 0 := by
    rw [integral_const_mul, integral_sub hr_int (integrable_const 1), hr_sum,
      integral_const_prob]; ring
  rw [signedPhiDiv_def, ← h0]
  exact integral_mono ((hr_int.sub (integrable_const 1)).const_mul _) hφ_int
    fun c ↦ fDivSubgrad_spec_nonneg hcvx h1 (hr_nn c)

private lemma q_fin_to_r_unit {C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p q : Measure C} [IsProbabilityMeasure p]
    (hq_prob : IsProbabilityMeasure q) (hq_fin : phiDiv φ q p < ⊤) :
    let r : C → ℝ := fun c ↦ (q.rnDeriv p c).toReal
    q ≪ p ∧ (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧
      ∫ c, r c ∂p = 1 ∧ (phiDiv φ q p).toReal = signedPhiDiv φ p r := by
  intro r
  have hq_ac : q ≪ p := by
    by_contra hnac; rw [phiDiv_of_not_ac φ hnac] at hq_fin; exact absurd hq_fin (lt_irrefl ⊤)
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  let a := fDivSubgrad φ; let g_s : ℝ → ℝ := fun t ↦ φ t - a * (t - 1)
  have ha : ∀ t > 0, a * (t - 1) ≤ φ t := fun t ht ↦ fDivSubgrad_spec hcvx_ioi h1 ht
  have hcont_g : Tendsto g_s (𝓝[>] 0) (𝓝 (φ 0 - a * (0 - 1))) :=
    hcont0.sub (ContinuousAt.continuousWithinAt (by fun_prop))
  have hr_nn : ∀ c, 0 ≤ r c := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r p := Measure.integrable_toReal_rnDeriv
  have hg_cvx : ConvexOn ℝ (Set.Ioi 0) g_s := ⟨convex_Ioi 0, fun x hx y hy u v hu hv huv ↦ by
    have hle := hcvx_ioi.2 hx hy hu hv huv; simp only [smul_eq_mul] at hle ⊢
    dsimp only [g_s]; rw [show a * (u * x + v * y - 1) = a * (u * x + v * y - (u + v)) by rw [huv]]
    linarith⟩
  have hlint_lt : ∫⁻ c, ENNReal.ofReal (g_s (r c)) ∂p < ⊤ := by
    have hf_eq : phiDiv φ q p = fDiv g_s q p := by
      rw [phiDiv_def, fDiv_eq_lintegral_of_subgrad hcvx_ioi h1 ha hq_ac,
        fDiv_eq_lintegral_of_subgrad hg_cvx (by simp [g_s, h1]) (a := 0)
          (fun t ht ↦ by simpa [g_s] using sub_nonneg.mpr (ha t ht)) hq_ac]
      exact lintegral_congr fun _ ↦ by simp only [fDivShifted_def, g_s, zero_mul, sub_zero]
    rw [← fDiv_eq_lintegral_of_nonneg hg_cvx (by simp [g_s, h1])
      (fun t ht ↦ sub_nonneg.mpr (ha t ht)) hcont_g hq_ac, ← hf_eq]
    exact hq_fin
  have hg_meas : Measurable (fun c ↦ g_s (r c)) := by
    have h1_m : Measurable (fun t : ℝ ↦ if 0 ≤ t then g_s t else 0) := by
      rw [show (fun t : ℝ ↦ if 0 ≤ t then g_s t else 0) = (fun t : ℝ ↦ if 0 ≤ t then φ t else 0) -
          (fun t : ℝ ↦ if 0 ≤ t then a * (t - 1) else 0) by
        ext t; simp only [Pi.sub_apply]; split_ifs <;> simp [g_s]]
      exact (measurable_piecewise_nonneg_of_Ici_cvx hcvx hcont0).sub
        (Measurable.ite measurableSet_Ici
          (continuous_const.mul (continuous_id.sub continuous_const)).measurable measurable_const)
    rw [show (fun c ↦ g_s (r c)) = fun c ↦ if 0 ≤ r c then g_s (r c) else 0 from
      funext fun c ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hr_nn c) h).symm]
    exact h1_m.comp (Measure.measurable_rnDeriv q p).ennreal_toReal
  have hg_int : Integrable (fun c ↦ g_s (r c)) p := ⟨hg_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral, show (fun c ↦ ‖g_s (r c)‖ₑ) = fun c ↦ ENNReal.ofReal (g_s (r c)) from
      funext fun c ↦ Real.eNorm_of_nonneg
        (sub_nonneg.mpr (fDivSubgrad_spec_nonneg hcvx h1 (hr_nn c)))]
    exact hlint_lt⟩
  have hφ_int : Integrable (fun c ↦ φ (r c)) p :=
    (hg_int.add ((hr_int.sub (integrable_const 1)).const_mul a)).congr
      (ae_of_all _ fun c ↦ by simp only [g_s, Pi.add_apply, Pi.sub_apply]; ring)
  have hr_sum : ∫ c, r c ∂p = 1 := by
    dsimp only [r]; rw [Measure.integral_toReal_rnDeriv hq_ac, probReal_univ]
  have hdiv_eq : (phiDiv φ q p).toReal = signedPhiDiv φ p r := by
    rw [phiDiv_eq_ofReal_phiDivReal_of_convex hcvx_ioi h1 hcont0 hq_ac hφ_int,
      ENNReal.toReal_ofReal (by
        rw [phiDivReal_def, ← signedPhiDiv_def]
        exact signedPhiDiv_nonneg_of_Ici hcvx h1 hr_nn hr_int hφ_int hr_sum),
      phiDivReal_def, signedPhiDiv_def]
  exact ⟨hq_ac, hr_nn, hr_int, hφ_int, hr_sum, hdiv_eq⟩

private lemma r_unit_to_q_fin {C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {r : C → ℝ} (hr_nn : ∀ c, 0 ≤ r c) (hr_int : Integrable r p)
    (hφ_int : Integrable (fun c ↦ φ (r c)) p) (hr_sum : ∫ c, r c ∂p = 1) :
    let r' : C → ℝ := fun c ↦ max (hr_int.aemeasurable.mk r c) 0
    let q : Measure C := p.withDensity (fun c ↦ ENNReal.ofReal (r' c))
    IsProbabilityMeasure q ∧ phiDiv φ q p < ⊤ ∧
      (∀ {h : C → ℝ}, Integrable (fun c ↦ r c * h c) p → ∫ c, h c ∂q = ∫ c, r c * h c ∂p) ∧
      (phiDiv φ q p).toReal = signedPhiDiv φ p r := by
  intro r' q
  have hr'_ae : r =ᵐ[p] r' := hr_int.aemeasurable.ae_eq_mk.mono fun c hc ↦
    by dsimp only [r']; rw [← hc, max_eq_left (hr_nn c)]
  let d : C → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (r' c)
  have hd_meas : Measurable d :=
    ENNReal.measurable_ofReal.comp (hr_int.aemeasurable.measurable_mk.max measurable_const)
  have hq_prob : IsProbabilityMeasure q := ⟨by
    change (p.withDensity d) Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hr_int.congr hr'_ae)
        (ae_of_all _ fun _ ↦ le_max_right _ _),
      ← integral_congr_ae hr'_ae, hr_sum, ENNReal.ofReal_one]⟩
  have hφ_rn_ae : (fun c ↦ φ (q.rnDeriv p c).toReal) =ᵐ[p] fun c ↦ φ (r c) := by
    filter_upwards [Measure.rnDeriv_withDensity p hd_meas, hr'_ae] with c hc1 hc2
    rw [hc1, hc2, ENNReal.toReal_ofReal (le_max_right _ _)]
  have hdiv_ofReal : phiDiv φ q p = ENNReal.ofReal (signedPhiDiv φ p r) := by
    rw [phiDiv_eq_ofReal_phiDivReal_of_convex (hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0))
      h1 hcont0 (withDensity_absolutelyContinuous p d) (hφ_int.congr hφ_rn_ae.symm),
      phiDivReal_def, integral_congr_ae hφ_rn_ae, ← signedPhiDiv_def]
  refine ⟨hq_prob, hdiv_ofReal ▸ ENNReal.ofReal_lt_top, fun {h} _ ↦ ?_, by
    rw [hdiv_ofReal, ENNReal.toReal_ofReal
      (signedPhiDiv_nonneg_of_Ici hcvx h1 hr_nn hr_int hφ_int hr_sum)]⟩
  rw [integral_withDensity_eq_integral_toReal_smul hd_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (hr'_ae.mono fun c hc ↦
    by dsimp only [d]; rw [smul_eq_mul, ENNReal.toReal_ofReal (le_max_right _ _), hc])

private lemma lemma6_q_fin_image_eq {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0) (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0)))
    (p : Measure C) [IsProbabilityMeasure p] (lam : ℝ) {h : C → ℝ} {m M : ℝ}
    (hhm : Measurable h) (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M) :
    ((fun q ↦ ∫ c, h c ∂q - lam * (phiDiv φ q p).toReal) ''
      {q | IsProbabilityMeasure q ∧ phiDiv φ q p < ⊤}) =
    ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) ''
      {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧
        ∫ c, r c ∂p = 1}) := by
  ext v; simp only [Set.mem_image]; constructor
  · rintro ⟨q, ⟨hq_prob, hq_fin⟩, rfl⟩
    obtain ⟨hq_ac, hr_nn, hr_int, hφ_int, hr_sum, hdiv_eq⟩ :=
      q_fin_to_r_unit hcvx h1 hcont0 hq_prob hq_fin
    exact ⟨_, ⟨hr_nn, hr_int, hφ_int, hr_sum⟩,
      by rw [← hdiv_eq, ← integral_toReal_rnDeriv_mul hq_ac]⟩
  · rintro ⟨r, ⟨hr_nn, hr_int, hφ_int, hr_sum⟩, rfl⟩
    obtain ⟨hq_prob, hq_fin, hint_eq, hdiv_eq⟩ :=
      r_unit_to_q_fin hcvx h1 hcont0 hr_nn hr_int hφ_int hr_sum
    exact ⟨_, ⟨hq_prob, hq_fin⟩, by rw [hint_eq (integrable_mul_bdd hr_int hhm hm hM), hdiv_eq]⟩

end Helpers

/-! ### 2. Lemma 6 strong duality (nonnegative, probability, unrestricted, signed) -/

section Lemma6StrongDuality

/-- **Lemma 6 (Density form)**: strong Fenchel duality for regularized $\varphi$-divergence
maximization over nonnegative unit-mass densities. -/
theorem lemma6_strong_duality_nonneg_density {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M) :
    let R_unit : Set (C → ℝ) :=
      {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
    sSup ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) '' R_unit) =
      sInf ((fun b ↦ lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b) ''
        lemma6DualFeasible φ p h lam) :=
  let ⟨_, _, hsup, hinf⟩ := exists_optimal_lemma6_dual_nonneg (p := p) hcvx h1 hcont0 hlam hhm hm hM
  hsup.trans hinf.symm

/-- **Lemma 6 (Probability-measure form)**: strong Fenchel duality over probability measures `q`
with finite $\varphi$-divergence `phiDiv φ q p < ⊤`. -/
theorem lemma6_strong_duality_nonneg {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M) :
    let Q_fin : Set (Measure C) := {q | IsProbabilityMeasure q ∧ phiDiv φ q p < ⊤}
    sSup ((fun q ↦ ∫ c, h c ∂q - lam * (phiDiv φ q p).toReal) '' Q_fin) =
      sInf ((fun b ↦ lam * ∫ c, fenchelConjNonnegReal φ ((b + h c) / lam) ∂p - b) ''
        lemma6DualFeasible φ p h lam) := by
  intro Q_fin; rw [lemma6_q_fin_image_eq hcvx h1 hcont0 p lam hhm hm hM]
  exact lemma6_strong_duality_nonneg_density hcvx h1 hcont0 hlam hhm hm hM

/-- **Lemma 6 (Unrestricted conjugate form)**: when `fenchelConjReal φ` agrees with
`fenchelConjNonnegReal φ` (at least on dual-feasible points), the infimum over
`signedLemma6DualFeasible` with `fenchelConjReal` agrees with the probability-measure primal. -/
theorem lemma6_strong_duality_unrestricted_of_bddAbove {C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M)
    (hconj : ∀ y, fenchelConjReal φ y = fenchelConjNonnegReal φ y)
    (hbdd_dom : ∀ b ∈ lemma6DualFeasible φ p h lam,
      ∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * ((b + h c) / lam) - φ x)) :
    let Q_fin : Set (Measure C) := {q | IsProbabilityMeasure q ∧ phiDiv φ q p < ⊤}
    sSup ((fun q ↦ ∫ c, h c ∂q - lam * (phiDiv φ q p).toReal) '' Q_fin) =
      sInf ((fun b ↦ lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b) ''
        signedLemma6DualFeasible φ p h lam) := by
  rw [show signedLemma6DualFeasible φ p h lam = lemma6DualFeasible φ p h lam by
    ext b; simp only [mem_signedLemma6DualFeasible_iff, mem_lemma6DualFeasible_iff, hconj]
    exact ⟨fun ⟨hb, hi⟩ ↦ ⟨hb.mono fun _ hc ↦ hc.mono (Set.image_subset_range _ _), hi⟩,
      fun hb ↦ ⟨hbdd_dom b ((mem_lemma6DualFeasible_iff _ _ _ _ _).mpr hb), hb.2⟩⟩]
  simp_rw [hconj]; exact lemma6_strong_duality_nonneg hcvx h1 hcont0 hlam hhm hm hM

end Lemma6StrongDuality

/-! ### 3. Theorem 1 strong duality (expectation, DRBO objective, joint, empirical, unrestricted) -/

section Theorem1StrongDuality

/-- **Theorem 1 (Inner expectation form)**: exact strong Fenchel duality for `worstCasePhiExpect`
over `phiDroBall φ p ε` when `ConvexOn ℝ (Set.Ici 0) φ`, `φ 1 = 0`, `φ(0⁺) = φ(0)`, and `0 < ε`. -/
theorem worstCasePhiExpect_strong_duality {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε m M : ℝ} (hε : 0 < ε) {g : C → ℝ} (hgm : Measurable g)
    (hm : ∀ c, m ≤ g c) (hM : ∀ c, g c ≤ M) :
    worstCasePhiExpect φ p ε g =
      sSup ((fun lb : ℝ × ℝ ↦ drboDualTerm φ p ε g lb.1 lb.2) '' drboDualFeasible φ p g) := by
  have hcvx_ioi : ConvexOn ℝ (Set.Ioi 0) φ := hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect hcvx_ioi h1 hcont0 hε.le hgm hm hM,
    nonnegWorstCasePhiExpect_def]
  have hweak : ∀ lb ∈ drboDualFeasible φ p g, drboDualTerm φ p ε g lb.1 lb.2 ≤
      sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall φ p ε) := fun ⟨lam, b⟩ hlb ↦
    le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall h1 p hε.le, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸
      theorem1_weak_duality_nonneg_ae hr (integrable_mul_bdd ((mem_signedPhiDroBall_iff _ _ _ _).mp
        ((mem_nonnegPhiDroBall_iff _ _ _ _).mp hr).2).1 hgm hm hM) hlb
  have hbdd_sup : BddAbove ((fun lb : ℝ × ℝ ↦ drboDualTerm φ p ε g lb.1 lb.2) ''
      drboDualFeasible φ p g) := ⟨_, by rintro _ ⟨lb, hlb, rfl⟩; exact hweak lb hlb⟩
  refine le_antisymm ?_
    (csSup_le ((drboDualFeasible_nonempty hcvx h1 p hgm hm hM).image _)
      (by rintro _ ⟨lb, hlb, rfl⟩; exact hweak lb hlb))
  obtain ⟨lamStar, hlam_nn, hpt, _⟩ :=
    theorem1_step1_lagrangian_minimax_nonneg (p := p) hcvx h1 hcont0 hε hgm hm hM
  rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect hcvx_ioi h1 hcont0 hε.le hgm hm hM,
    nonnegWorstCasePhiExpect_def] at hpt
  let U := sInf ((fun r ↦ ∫ c, r c * g c ∂p) '' nonnegPhiDroBall φ p ε)
  let S := sSup ((fun lb : ℝ × ℝ ↦ drboDualTerm φ p ε g lb.1 lb.2) '' drboDualFeasible φ p g)
  let R_unit : Set (C → ℝ) :=
    {r | (∀ c, 0 ≤ r c) ∧ Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
  have hr_one : (fun _ : C ↦ (1 : ℝ)) ∈ R_unit :=
    ⟨fun _ ↦ zero_le_one, integrable_const 1, by simp [h1], by simp [probReal_univ]⟩
  have hfor_pos : ∀ (lam : ℝ) (hlam : 0 < lam), ∃ bStar : ℝ,
      (lam, bStar) ∈ drboDualFeasible φ p g ∧ drboDualTerm φ p ε g lam bStar =
        -(lam * ε) + sInf ((fun r ↦ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) '' R_unit) := by
    intro lam hlam
    obtain ⟨bStar, hb_feas, hsup_eq, _⟩ := exists_optimal_lemma6_dual_nonneg (p := p) hcvx h1
      hcont0 hlam hgm.neg (m := -M) (M := -m) (fun c ↦ neg_le_neg (hM c))
      (fun c ↦ neg_le_neg (hm c))
    have hneg_sup : sSup ((fun r ↦ ∫ c, r c * (-g) c ∂p - lam * signedPhiDiv φ p r) '' R_unit) =
        -sInf ((fun r ↦ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) '' R_unit) :=
      sSup_neg_image_eq R_unit _ _ fun r _ ↦ by simp only [Pi.neg_apply, integral_mul_neg_eq]; ring
    have hterm_eq : drboDualTerm φ p ε g lam bStar =
        -(lam * ε) - (lam * ∫ c, fenchelConjNonnegReal φ ((bStar + (-g) c) / lam) ∂p - bStar) := by
      rw [drboDualTerm_def]; simp_rw [Pi.neg_apply, sub_eq_add_neg]; ring
    exact ⟨bStar, (mem_drboDualFeasible_iff_lemma6DualFeasible φ p g lam bStar).mpr ⟨hlam, hb_feas⟩,
      by rw [hterm_eq, ← hsup_eq, hneg_sup]; ring⟩
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · by_contra! hlt; change S < U at hlt; let δ : ℝ := U - S; let lam : ℝ := δ / (2 * ε)
    have hlam : 0 < lam := div_pos (sub_pos.mpr hlt) (by positivity)
    obtain ⟨bStar, hlb, hval⟩ := hfor_pos lam hlam
    have hdual_le : drboDualTerm φ p ε g lam bStar ≤ S := le_csSup hbdd_sup ⟨_, hlb, rfl⟩
    have hle_inf : U ≤ sInf ((fun r ↦ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) '' R_unit) :=
      le_csInf ⟨_, ⟨_, hr_one, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸ by
        have h0 : U ≤ ∫ c, r c * g c ∂p := by simpa using hpt r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
        linarith [mul_nonneg hlam.le
          (signedPhiDiv_nonneg_of_Ici hcvx h1 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2)]
    have hlam_eps : lam * ε = δ / 2 := by dsimp only [lam]; field_simp [hε.ne']
    linarith
  · obtain ⟨bStar, hlb, hval⟩ := hfor_pos lamStar hlam_pos
    have hle_inf : U + lamStar * ε ≤
        sInf ((fun r ↦ ∫ c, r c * g c ∂p + lamStar * signedPhiDiv φ p r) '' R_unit) :=
      le_csInf ⟨_, ⟨_, hr_one, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸ by
        have hpt0 := hpt r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2; dsimp only; linarith
    exact (show U ≤ drboDualTerm φ p ε g lamStar bStar by linarith).trans
      (le_csSup hbdd_sup ⟨_, hlb, rfl⟩)

/-- **Theorem 1 (DRBO objective form)**: for general `[IsProbabilityMeasure p]`, `0 < ε`, and
pointwise-bounded measurable `f : X → C → ℝ`, `drboObjective φ p ε f` equals the supremum over
`x : X` of the Fenchel dual problems. -/
theorem theorem1_strong_duality_prob {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ} (hfm : ∀ x, Measurable (f x))
    {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c) (hM : ∀ x c, f x c ≤ M x) :
    drboObjective φ p ε f =
      ⨆ x : X, sSup ((fun lb : ℝ × ℝ ↦ drboDualTerm φ p ε (f x) lb.1 lb.2) ''
        drboDualFeasible φ p (f x)) :=
  (drboObjective_def φ p ε f).trans
    (iSup_congr fun x ↦ worstCasePhiExpect_strong_duality hcvx h1 hcont0 hε (hfm x) (hm x) (hM x))

/-- **Theorem 1 (Joint supremum form)**: for nonempty `X`, uniform upper bound `∀ x c, f x c ≤ M₀`,
and pointwise lower bounds `∀ x c, m x ≤ f x c`, `drboObjective φ p ε f` equals the single joint
supremum over `(x, lam, b)` with `(lam, b) ∈ drboDualFeasible φ p (f x)`. -/
theorem theorem1_strong_duality_joint {X C : Type*} [Nonempty X] [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε M₀ : ℝ} (hε : 0 < ε) {f : X → C → ℝ} (hfm : ∀ x, Measurable (f x))
    {m : X → ℝ} (hm : ∀ x c, m x ≤ f x c) (hM : ∀ x c, f x c ≤ M₀) :
    drboObjective φ p ε f =
      sSup ((fun xlb : X × ℝ × ℝ ↦ drboDualTerm φ p ε (f xlb.1) xlb.2.1 xlb.2.2) ''
        {xlb : X × ℝ × ℝ | xlb.2 ∈ drboDualFeasible φ p (f xlb.1)}) := by
  let S : Set (X × ℝ × ℝ) := {xlb | xlb.2 ∈ drboDualFeasible φ p (f xlb.1)}
  have hle_M₀ : ∀ x : X, worstCasePhiExpect φ p ε (f x) ≤ M₀ := fun x ↦ by
    have hbdd_q : BddBelow ((fun q ↦ ∫ c, f x c ∂q) '' phiDroBall φ p ε) := ⟨m x, by
      rintro _ ⟨q, hq, rfl⟩; have : IsProbabilityMeasure q := ((mem_phiDroBall_iff _ _ _ _).mp hq).1
      calc m x = ∫ _ : C, m x ∂q := (integral_const_prob q (m x)).symm
        _ ≤ ∫ c, f x c ∂q := integral_mono (integrable_const _)
            (integrable_of_bdd q (hfm x) (hm x) (hM x)) (hm x)⟩
    exact (worstCasePhiExpect_le_integral (self_mem_phiDroBall h1 p ε) hbdd_q).trans
      ((integral_mono (integrable_of_bdd p (hfm x) (hm x) (hM x))
        (integrable_const _) (hM x)).trans_eq (integral_const_prob p M₀))
  have hle_dual : ∀ (x : X) (lb : ℝ × ℝ), lb ∈ drboDualFeasible φ p (f x) →
      drboDualTerm φ p ε (f x) lb.1 lb.2 ≤ worstCasePhiExpect φ p ε (f x) := fun x lb hlb ↦ by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (hcvx.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)) h1 hcont0 hε.le (hfm x)
      (hm x) (hM x), nonnegWorstCasePhiExpect_def]
    exact le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall h1 p hε.le, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸
      theorem1_weak_duality_nonneg_ae hr (integrable_mul_bdd ((mem_signedPhiDroBall_iff _ _ _ _).mp
        ((mem_nonnegPhiDroBall_iff _ _ _ _).mp hr).2).1 (hfm x) (hm x) (hM x)) hlb
  have hinner : ∀ x : X, worstCasePhiExpect φ p ε (f x) = sSup
      ((fun lb : ℝ × ℝ ↦ drboDualTerm φ p ε (f x) lb.1 lb.2) '' drboDualFeasible φ p (f x)) :=
    fun x ↦ worstCasePhiExpect_strong_duality hcvx h1 hcont0 hε (hfm x) (hm x) (hM x)
  have hS_ne : S.Nonempty :=
    let ⟨x₀⟩ := ‹Nonempty X›
    let ⟨lb₀, hlb₀⟩ := drboDualFeasible_nonempty hcvx h1 p (hfm x₀) (hm x₀) (hM x₀)
    ⟨(x₀, lb₀), hlb₀⟩
  have hS_bdd : BddAbove ((fun xlb : X × ℝ × ℝ ↦
      drboDualTerm φ p ε (f xlb.1) xlb.2.1 xlb.2.2) '' S) :=
    ⟨M₀, by rintro _ ⟨⟨x, lb⟩, hlb, rfl⟩; exact (hle_dual x lb hlb).trans (hle_M₀ x)⟩
  rw [theorem1_strong_duality_prob hcvx h1 hcont0 hε hfm hm (fun x c ↦ hM x c)]
  refine le_antisymm (ciSup_le fun x ↦ ?_) (csSup_le (hS_ne.image _) ?_)
  · obtain ⟨lb₀, hlb₀⟩ := drboDualFeasible_nonempty hcvx h1 p (hfm x) (hm x) (hM x)
    exact csSup_le ⟨_, ⟨lb₀, hlb₀, rfl⟩⟩
      (fun _ ⟨lb, hlb, hx⟩ ↦ hx ▸ le_csSup hS_bdd ⟨(x, lb), hlb, rfl⟩)
  · rintro _ ⟨⟨x, lb⟩, hlb, rfl⟩
    have hbdd1 : BddAbove ((fun lb' : ℝ × ℝ ↦ drboDualTerm φ p ε (f x) lb'.1 lb'.2) ''
        drboDualFeasible φ p (f x)) :=
      ⟨worstCasePhiExpect φ p ε (f x), by rintro _ ⟨lb', hlb', rfl⟩; exact hle_dual x lb' hlb'⟩
    have hbdd2 : BddAbove (Set.range fun y : X ↦
        sSup ((fun lb' : ℝ × ℝ ↦ drboDualTerm φ p ε (f y) lb'.1 lb'.2) ''
          drboDualFeasible φ p (f y))) :=
      ⟨M₀, by rintro _ ⟨y, rfl⟩; dsimp only; rw [← hinner y]; exact hle_M₀ y⟩
    exact (le_csSup hbdd1 ⟨lb, hlb, rfl⟩).trans (le_ciSup hbdd2 x)

/-- **Theorem 1 (Empirical-context specialization)**: strong duality for
`p_t = empiricalContextMeasure c` with `t ≠ 0` (`[NeZero t]`). -/
theorem theorem1_strong_duality_empirical {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {t : ℕ} [NeZero t] (c : Fin t → C)
    {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ} (hfm : ∀ x, Measurable (f x))
    {m M : X → ℝ} (hm : ∀ x y, m x ≤ f x y) (hM : ∀ x y, f x y ≤ M x) :
    drboObjective φ (empiricalContextMeasure c) ε f =
      ⨆ x : X, sSup ((fun lb : ℝ × ℝ ↦
          drboDualTerm φ (empiricalContextMeasure c) ε (f x) lb.1 lb.2) ''
        drboDualFeasible φ (empiricalContextMeasure c) (f x)) :=
  theorem1_strong_duality_prob hcvx h1 hcont0 hε hfm hm hM

/-- **Theorem 1 (Unrestricted conjugate form)**: when `fenchelConjReal φ` agrees with
`fenchelConjNonnegReal φ` and dual-feasible pairs stay inside the unrestricted effective domain,
`drboObjective φ p ε f` equals the supremum over `signedDrboDualFeasible`. -/
theorem theorem1_strong_duality_unrestricted_of_bddAbove {X C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ (Set.Ici 0) φ) (h1 : φ 1 = 0)
    (hcont0 : Tendsto φ (𝓝[>] 0) (𝓝 (φ 0))) {p : Measure C} [IsProbabilityMeasure p]
    {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ} (hfm : ∀ x, Measurable (f x))
    {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c) (hM : ∀ x c, f x c ≤ M x)
    (hconj : ∀ y, fenchelConjReal φ y = fenchelConjNonnegReal φ y)
    (hbdd_dom : ∀ x, ∀ lb ∈ drboDualFeasible φ p (f x),
      ∀ᵐ c ∂p, BddAbove (Set.range fun u : ℝ ↦ u * ((lb.2 - f x c) / lb.1) - φ u)) :
    drboObjective φ p ε f =
      ⨆ x : X, sSup ((fun lb : ℝ × ℝ ↦
          lb.2 - lb.1 * ε - lb.1 * ∫ c, fenchelConjReal φ ((lb.2 - f x c) / lb.1) ∂p) ''
        signedDrboDualFeasible φ p (f x)) := by
  rw [theorem1_strong_duality_prob hcvx h1 hcont0 hε hfm hm hM]; refine iSup_congr fun x ↦ ?_
  rw [show signedDrboDualFeasible φ p (f x) = drboDualFeasible φ p (f x) by
    ext ⟨lam, b⟩; simp only [mem_signedDrboDualFeasible_iff, mem_drboDualFeasible_iff, hconj]
    exact ⟨fun ⟨hl, hb, hi⟩ ↦ ⟨hl, hb.mono fun _ hc ↦ hc.mono (Set.image_subset_range _ _), hi⟩,
      fun hlb ↦ ⟨hlb.1, hbdd_dom x (lam, b) ((mem_drboDualFeasible_iff _ _ _ _).mpr hlb),
        hlb.2.2⟩⟩]
  simp_rw [hconj, ← drboDualTerm_def]

end Theorem1StrongDuality

/-! ### 4. Signed-density strong duality for Lemma 6 and Theorem 1 -/

section SignedStrongDuality

private lemma convex_univ_subgrad_at_one {φ : ℝ → ℝ} (hcvx : ConvexOn ℝ Set.univ φ)
    (h1 : φ 1 = 0) : ∃ a : ℝ, ∀ t : ℝ, a * (t - 1) ≤ φ t := by
  refine ⟨derivWithin φ (Set.Ioi 1) 1, fun t ↦ ?_⟩
  have hx₀ : (1 : ℝ) ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hs := hcvx.slope_le_leftDeriv_of_mem_interior (mem_univ t) hx₀ hlt
    have hlr := hcvx.leftDeriv_le_rightDeriv_of_mem_interior hx₀
    rw [slope_def_field, h1, zero_sub] at hs; have hpos : 0 < 1 - t := sub_pos.mpr hlt
    linarith [(div_le_iff₀ hpos).mp hs, mul_le_mul_of_nonneg_right hlr hpos.le]
  · simp [h1]
  · have hs := hcvx.rightDeriv_le_slope_of_mem_interior hx₀ (mem_univ t) hgt
    rw [slope_def_field, h1, sub_zero] at hs
    linarith [(le_div_iff₀ (sub_pos.mpr hgt)).mp hs]

private lemma slater_branch_bound {Q : Type*} (S : Set Q) (F H : Q → ℝ)
    (Vval B : ℝ) (hV : ∀ q ∈ S, H q = 0 → F q ≤ Vval)
    (h_conc : ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ q ∈ S, a * F q₁ + b * F q₂ ≤ F q ∧ H q = a * H q₁ + b * H q₂)
    {qs q : Q} (hqs : qs ∈ S) (hq : q ∈ S) {u v sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (huF : u ≤ F q) (hvH : v = H q) (hH_pos : 0 < sgn * H qs) (hv_neg : sgn * v < 0)
    (hB : (Vval - F qs) / (sgn * H qs) ≤ B) : -Vval ≤ -(u + (sgn * B) * v) := by
  have hden : 0 < sgn * H qs - sgn * v := by linarith
  let θ : ℝ := (-sgn * v) / (sgn * H qs - sgn * v)
  have h1θ : 1 - θ = (sgn * H qs) / (sgn * H qs - sgn * v) := by
    dsimp only [θ]; rw [one_sub_div hden.ne']; ring
  obtain ⟨q', hq', hFq', hHq'⟩ := h_conc qs hqs q hq θ (1 - θ)
    (div_nonneg (by linarith) hden.le) (by rw [h1θ]; exact div_nonneg hH_pos.le hden.le) (by ring)
  have hHq'0 : H q' = 0 := by
    rw [hHq', ← hvH, h1θ]; dsimp only [θ]
    rcases hsgn with rfl | rfl <;>
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_zero_iff]; left; ring
  have hV' : θ * F qs + (1 - θ) * u ≤ Vval := by
    have := hV q' hq' hHq'0
    nlinarith [div_nonneg hH_pos.le hden.le, h1θ ▸ (div_nonneg hH_pos.le hden.le)]
  have hmul := mul_le_mul_of_nonneg_left hV' hden.le
  have hsc : (sgn * H qs - sgn * v) * (θ * F qs + (1 - θ) * u) =
      (-sgn * v) * F qs + (sgn * H qs) * u := by
    rw [h1θ]; dsimp only [θ]
    rcases hsgn with rfl | rfl
    · have hd : H qs - v ≠ 0 := by linarith
      field_simp [hd]
    · have hd : -H qs + v ≠ 0 := by linarith
      field_simp [hd]
  have hdiv : (u - Vval) / (-sgn * v) ≤ (Vval - F qs) / (sgn * H qs) := by
    rw [div_le_div_iff₀ (by linarith) hH_pos]; linarith
  linarith [(div_le_iff₀ (by linarith)).mp (hdiv.trans hB),
    show sgn * B * v = -(B * (-sgn * v)) by ring]

private lemma signed_equality_slater_duality {Q : Type*} (S : Set Q) (F H : Q → ℝ)
    (q_lo q_hi : Q) (hq_lo : q_lo ∈ S) (hq_hi : q_hi ∈ S) (hH_lo : H q_lo < 0) (hH_hi : 0 < H q_hi)
    (hbdd_sup : BddAbove (F '' {q ∈ S | H q = 0}))
    (h_conc : ∀ q₁ ∈ S, ∀ q₂ ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ q ∈ S, a * F q₁ + b * F q₂ ≤ F q ∧ H q = a * H q₁ + b * H q₂) :
    let V := sSup (F '' {q ∈ S | H q = 0})
    ∃ bStar : ℝ, ∀ q ∈ S, F q + bStar * H q ≤ V := by
  intro V
  have h_le_V : ∀ q ∈ S, H q = 0 → F q ≤ V := fun q hq hHq ↦ le_csSup hbdd_sup ⟨q, ⟨hq, hHq⟩, rfl⟩
  let B : ℝ := max (max ((V - F q_lo) / (-H q_lo) + 1) ((V - F q_hi) / H q_hi + 1)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E : Set (ℝ × ℝ) := {uv | ∃ q ∈ S, uv.1 ≤ F q ∧ uv.2 = H q}
  have hE_conv : Convex ℝ E := by
    rintro ⟨u₁, v₁⟩ ⟨q₁, hq₁, hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨q₂, hq₂, hu₂, hv₂⟩ a b ha hb hab
    obtain ⟨q, hq, hFq, hHq⟩ := h_conc q₁ hq₁ q₂ hq₂ a b ha hb hab
    exact ⟨q, hq, by simp only [smul_eq_mul, Prod.fst_add, Prod.smul_fst]; nlinarith, by
      simp only [smul_eq_mul, Prod.snd_add, Prod.smul_snd]; dsimp only at hv₁ hv₂
      rw [hHq, hv₁, hv₂]⟩
  let L : (ℝ × ℝ) → ℝ → ℝ := fun uv b ↦ -(uv.1 + b * uv.2)
  have h_sup_ge : (-(V : ℝ) : EReal) ≤ ⨅ uv ∈ E, ⨆ b ∈ Set.Icc (-B) B, (L uv b : EReal) := by
    refine le_iInf₂ fun ⟨u, v⟩ ⟨q, hq, huF, hvH⟩ ↦ ?_
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · refine le_iSup₂_of_le B ⟨by linarith, le_rfl⟩ (EReal.coe_le_coe_iff.mpr ?_)
      have h0 : (V - F q_hi) / H q_hi + 1 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
      have := slater_branch_bound S F H V B h_le_V h_conc hq_hi hq (Or.inl rfl)
        huF hvH (by linarith) (by linarith) (by simp only [one_mul]; linarith)
      dsimp only [L]; linarith
    · exact le_iSup₂_of_le (0 : ℝ) ⟨by linarith, hB_pos.le⟩ (EReal.coe_le_coe_iff.mpr
        (by dsimp only [L]; linarith [huF.trans (h_le_V q hq hvH.symm)]))
    · refine le_iSup₂_of_le (-B) ⟨le_rfl, by linarith⟩ (EReal.coe_le_coe_iff.mpr ?_)
      have h0 : (V - F q_lo) / (-H q_lo) + 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
      have := slater_branch_bound S F H V B h_le_V h_conc hq_lo hq (Or.inr rfl)
        huF hvH (by linarith) (by linarith) (by simp only [neg_mul, one_mul]; linarith)
      dsimp only [L]; linarith
  obtain ⟨bStar, _, hb_eq⟩ := Optimization.exists_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    (X := E) (Y := Set.Icc (-B) B) (L := L) ⟨0, by linarith, hB_pos.le⟩ (convex_Icc (-B) B)
    isCompact_Icc
    (fun b _ ↦ ((continuous_fst.add (continuous_const.mul continuous_snd)).neg).continuousOn)
    (fun b _ ↦ ⟨hE_conv, fun ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ a b' _ _ _ ↦ by
      dsimp only [L]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]; linarith⟩)
    (fun uv _ ↦ ((continuous_const.add (continuous_id.mul continuous_const)).neg).continuousOn)
    (fun uv _ ↦ ⟨convex_Icc (-B) B, fun l₁ _ l₂ _ a b' _ _ hab ↦ by
      dsimp only [L]; simp only [smul_eq_mul]
      linarith [show uv.1 = (a + b') * uv.1 by rw [hab, one_mul]]⟩)
  exact ⟨bStar, fun q hq ↦ by
    have hr := EReal.coe_le_coe_iff.mp
      ((h_sup_ge.trans hb_eq.symm.le).trans (iInf₂_le (F q, H q) ⟨q, hq, le_rfl, rfl⟩))
    dsimp only [L] at hr; linarith⟩

private lemma exists_finset_max_signed {C : Type*} [MeasurableSpace C]
    (φ : ℝ → ℝ) {y : C → ℝ} (hy : Measurable y) {s : Finset ℝ} (hne : s.Nonempty) :
    ∃ r : C → ℝ, Measurable r ∧ Measurable (fun c ↦ φ (r c)) ∧ (∀ c, r c ∈ s) ∧
      ∀ c, ∀ x ∈ s, x * y c - φ x ≤ r c * y c - φ (r c) := by
  classical
  induction s using Finset.cons_induction with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | cons a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · exact ⟨fun _ ↦ a, measurable_const, measurable_const, fun _ ↦ by simp, fun c x hx ↦ by
        simp only [Finset.cons_empty, Finset.mem_singleton] at hx; subst hx; exact le_rfl⟩
    · obtain ⟨r₀, hr₀_m, hφ₀_m, hr₀_mem, hr₀_max⟩ := ih hs_ne
      let cond : Set C := {c | r₀ c * y c - φ (r₀ c) ≤ a * y c - φ a}
      have hcond_m : MeasurableSet cond := measurableSet_le ((hr₀_m.mul hy).sub hφ₀_m)
        ((measurable_const.mul hy).sub measurable_const)
      refine ⟨fun c ↦ if c ∈ cond then a else r₀ c,
        Measurable.ite hcond_m measurable_const hr₀_m, ?_, fun c ↦ ?_, fun c x hx ↦ ?_⟩
      · rw [show (fun c ↦ φ (if c ∈ cond then a else r₀ c)) =
            fun c ↦ if c ∈ cond then φ a else φ (r₀ c) from funext fun c ↦ by split_ifs <;> rfl]
        exact Measurable.ite hcond_m measurable_const hφ₀_m
      · dsimp only; split_ifs
        exacts [Finset.mem_cons_self a s, Finset.mem_cons.mpr (Or.inr (hr₀_mem c))]
      · simp only [Finset.mem_cons] at hx; dsimp only [cond]; split_ifs with hc
        · rcases hx with rfl | hxs; exacts [le_rfl, (hr₀_max c x hxs).trans hc]
        · rcases hx with rfl | hxs; exacts [(not_le.mp hc).le, hr₀_max c x hxs]

private lemma integrable_of_finset {C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {s : Finset ℝ} (hne : s.Nonempty) {r : C → ℝ} (hm : Measurable r)
    (hmem : ∀ c, r c ∈ s) : Integrable r p :=
  Integrable.of_mem_Icc (-(s.sup' hne fun z ↦ |z|)) (s.sup' hne fun z ↦ |z|) hm.aemeasurable
    (ae_of_all _ fun c ↦ abs_le.mp (Finset.le_sup' (fun z ↦ |z|) (hmem c)))

private noncomputable def signedDyadicGrid (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-((n + 1 : ℤ) * 2 ^ n)) ((n + 1 : ℤ) * 2 ^ n)).image
    (fun k : ℤ ↦ (k : ℝ) / (2 : ℝ) ^ n)

private lemma signedDyadicGrid_spec :
    (∀ n, (1 : ℝ) ∈ signedDyadicGrid n) ∧ (∀ n, signedDyadicGrid n ⊆ signedDyadicGrid (n + 1)) ∧
    (∀ x δ : ℝ, 0 < δ → ∃ n, ∃ z ∈ signedDyadicGrid n, |z - x| < δ) := by
  refine ⟨fun n ↦ Finset.mem_image.mpr ⟨(2 ^ n : ℕ), Finset.mem_Icc.mpr
    ⟨le_trans (neg_nonpos.mpr (by positivity)) (Int.natCast_nonneg _),
      by exact_mod_cast Nat.le_mul_of_pos_left (2 ^ n) (Nat.succ_pos n)⟩,
    by push_cast; exact div_self (pow_ne_zero n (two_ne_zero : (2 : ℝ) ≠ 0))⟩, fun n x hx ↦ ?_,
    fun x δ hδ ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx; rw [Finset.mem_Icc] at hk
    have hsc : 2 * ((n + 1 : ℤ) * 2 ^ n) ≤ ((n + 1 : ℕ) + 1 : ℤ) * 2 ^ (n + 1) := by
      rw [show 2 * ((n + 1 : ℤ) * 2 ^ n) = (n + 1 : ℤ) * 2 ^ (n + 1) by rw [pow_succ]; ring]
      push_cast; nlinarith [show (0 : ℤ) ≤ 2 ^ (n + 1) by positivity]
    exact Finset.mem_image.mpr ⟨2 * k, Finset.mem_Icc.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩,
      by push_cast; rw [pow_succ]; field_simp⟩
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x|; obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ)
    let n : ℕ := max N₀ N₁
    have hn_x : |x| < n := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    have hn_d : 1 / δ < (n : ℝ) := hN₁.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have h2n_gt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hinv_lt : (1 : ℝ) / (2 : ℝ) ^ n < δ := by
      rw [div_lt_iff₀ h2_pos]; nlinarith [(div_lt_iff₀ hδ).mp hn_d, (div_pos one_pos hδ).trans hn_d]
    let k : ℤ := Int.floor (x * (2 : ℝ) ^ n)
    have hk_le : (k : ℝ) ≤ x * (2 : ℝ) ^ n := Int.floor_le _
    have hk_lt : x * (2 : ℝ) ^ n < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hax := abs_lt.mp hn_x
    refine ⟨n, (k : ℝ) / (2 : ℝ) ^ n, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
      ⟨Int.le_of_lt_add_one (Int.cast_lt (R := ℝ).mp (by push_cast; nlinarith)),
        Int.cast_le (R := ℝ).mp (by push_cast; nlinarith)⟩, rfl⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
    · have : x - 1 / (2 : ℝ) ^ n < (k : ℝ) / (2 : ℝ) ^ n := by
        rw [show x - 1 / (2 : ℝ) ^ n = (x * (2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n by field_simp,
          div_lt_div_iff_of_pos_right h2_pos]; linarith
      linarith
    · exact sub_lt_iff_lt_add.mpr (((div_le_iff₀ h2_pos).mpr hk_le).trans_lt (by linarith))

private lemma signed_decomposable_sup_integral_interchange {C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} (h1 : φ 1 = 0) (hcont : Continuous φ)
    {p : Measure C} [IsProbabilityMeasure p] {y : C → ℝ} (hy_meas : Measurable y)
    {y_min y_max C_bound : ℝ} (hy_lo : ∀ c, y_min ≤ y c) (hy_hi : ∀ c, y c ≤ y_max)
    (h_ub : ∀ r : C → ℝ, Integrable r p → Integrable (fun c ↦ φ (r c)) p →
      ∫ c, (r c * y c - φ (r c)) ∂p ≤ C_bound) :
    (∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * y c - φ x)) ∧
      Integrable (fun c ↦ fenchelConjReal φ (y c)) p ∧
      ∫ c, fenchelConjReal φ (y c) ∂p ≤ C_bound := by
  obtain ⟨hS_one, hS_mono, hdense⟩ := signedDyadicGrid_spec
  have hSne : ∀ n, (signedDyadicGrid n).Nonempty := fun n ↦ ⟨1, hS_one n⟩
  choose r hr_m hφ_m hr_mem hr_max using fun n ↦ exists_finset_max_signed φ hy_meas (hSne n)
  let g : ℕ → C → ℝ := fun n c ↦ r n c * y c - φ (r n c)
  have hg_lo : ∀ n c, y_min ≤ g n c := fun n c ↦
    (hy_lo c).trans (by simpa [h1] using hr_max n c 1 (hS_one n))
  have hr_int : ∀ n, Integrable (r n) p := fun n ↦ integrable_of_finset (hSne n) (hr_m n) (hr_mem n)
  have hφ_int : ∀ n, Integrable (fun c ↦ φ (r n c)) p := fun n ↦ by
    classical
    exact integrable_of_finset ((hSne n).image φ) (hφ_m n)
      (fun c ↦ Finset.mem_image_of_mem φ (hr_mem n c))
  have hg_int : ∀ n, Integrable (g n) p := fun n ↦
    (integrable_mul_bdd (hr_int n) hy_meas hy_lo hy_hi).sub (hφ_int n)
  let h : ℕ → C → ℝ≥0∞ := fun n c ↦ ENNReal.ofReal (g n c - y_min)
  have hh_m : ∀ n, Measurable (h n) :=
    fun n ↦ ENNReal.measurable_ofReal.comp ((((hr_m n).mul hy_meas).sub (hφ_m n)).sub_const _)
  have hh_mono : Monotone h := fun n m hnm c ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right
    (monotone_nat_of_le_succ (fun k ↦ hr_max (k + 1) c (r k c) (hS_mono k (hr_mem k c))) hnm) _)
  have h_lint_ub : ∫⁻ c, ⨆ n, h n c ∂p ≤ ENNReal.ofReal (C_bound - y_min) := by
    rw [lintegral_iSup hh_m hh_mono]; refine iSup_le fun n ↦ ?_
    have hsub : Integrable (fun c ↦ g n c - y_min) p := (hg_int n).sub (integrable_const y_min)
    dsimp only [h]; rw [← ofReal_integral_eq_lintegral_ofReal hsub
        (ae_of_all _ fun c ↦ sub_nonneg.mpr (hg_lo n c)),
      integral_sub (hg_int n) (integrable_const y_min), integral_const_prob]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (h_ub (r n) (hr_int n) (hφ_int n)) _)
  have h_ae_lt : ∀ᵐ c ∂p, (⨆ n, h n c) < ⊤ :=
    ae_lt_top (Measurable.iSup hh_m) (h_lint_ub.trans_lt ENNReal.ofReal_lt_top).ne
  have hpt_le_sup : ∀ c, (⨆ n, h n c) < ⊤ → ∀ x : ℝ, x * y c - φ x ≤ (⨆ n, h n c).toReal + y_min :=
    fun c hc x ↦ by
    by_contra hgt; push Not at hgt
    let δ₀ : ℝ := (x * y c - φ x - ((⨆ n, h n c).toReal + y_min)) / 2
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (((continuous_id.mul continuous_const).sub hcont).continuousAt (x := x)) δ₀
      (by dsimp only [δ₀]; linarith)
    obtain ⟨n, z, hzS, hz_dist⟩ := hdense x δ hδ_pos
    have hz_eval : |z * y c - φ z - (x * y c - φ x)| < δ₀ := by
      simpa [Real.dist_eq, sub_add_eq_sub_sub, sub_sub_eq_add_sub] using
        hδ_ball (by simpa [Real.dist_eq] using hz_dist)
    have hgn : z * y c - φ z ≤ g n c := hr_max n c z hzS
    have hreal : g n c - y_min ≤ (⨆ m, h m c).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hc.ne).mp (le_iSup (fun m ↦ h m c) n)
    rw [abs_lt] at hz_eval; dsimp only [δ₀] at hz_eval; linarith
  have h_bdd_ae : ∀ᵐ c ∂p, BddAbove (Set.range fun x : ℝ ↦ x * y c - φ x) :=
    h_ae_lt.mono fun c hc ↦ ⟨_, by rintro _ ⟨x, rfl⟩; exact hpt_le_sup c hc x⟩
  have h_lim_eq : ∀ᵐ c ∂p, fenchelConjReal φ (y c) = (⨆ n, h n c).toReal + y_min := by
    filter_upwards [h_bdd_ae, h_ae_lt] with c hbdd hc_top
    rw [fenchelConjReal_def]
    refine le_antisymm (csSup_le ⟨1 * y c - φ 1, 1, rfl⟩
      (by rintro _ ⟨x, rfl⟩; exact hpt_le_sup c hc_top x)) ?_
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (iSup_le fun n ↦
      ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_csSup hbdd ⟨r n c, rfl⟩) _) :
      ⨆ n, h n c ≤ ENNReal.ofReal (sSup (Set.range fun x : ℝ ↦ x * y c - φ x) - y_min))
    have h1_le := le_csSup hbdd ⟨1, rfl⟩; dsimp only at h1_le; rw [one_mul, h1, sub_zero] at h1_le
    rw [ENNReal.toReal_ofReal (by linarith [hy_lo c])] at htoReal; linarith
  have h_sub_int : Integrable (fun c ↦ fenchelConjReal φ (y c) - y_min) p :=
    ⟨(((measurable_fenchelConjReal φ).comp hy_meas).sub_const _).aestronglyMeasurable, by
      rw [HasFiniteIntegral, lintegral_congr_ae (by
        filter_upwards [h_lim_eq, h_ae_lt] with c hceq hc_top
        rw [Real.eNorm_of_nonneg (by rw [hceq]; simp [ENNReal.toReal_nonneg]), hceq,
          add_sub_cancel_right, ENNReal.ofReal_toReal hc_top.ne])]
      exact h_lint_ub.trans_lt ENNReal.ofReal_lt_top⟩
  have hconj_int : Integrable (fun c ↦ fenchelConjReal φ (y c)) p :=
    (h_sub_int.add (integrable_const y_min)).congr (ae_of_all _ fun c ↦ by simp)
  have h_int_le : ∫ c, fenchelConjReal φ (y c) ∂p ≤ C_bound := by
    have hofReal : ENNReal.ofReal (∫ c, fenchelConjReal φ (y c) - y_min ∂p) = ∫⁻ c, ⨆ n, h n c ∂p :=
      (ofReal_integral_eq_lintegral_ofReal h_sub_int (h_lim_eq.mono fun c hceq ↦ by
        dsimp only; rw [hceq]; simp [ENNReal.toReal_nonneg])).trans
        (lintegral_congr_ae (h_lim_eq.and h_ae_lt |>.mono fun c ⟨hceq, hc⟩ ↦ by
          dsimp only; rw [hceq, add_sub_cancel_right, ENNReal.ofReal_toReal hc.ne]))
    have h1_le : ∫ c, (fenchelConjReal φ (y c) - y_min) ∂p ≤ C_bound - y_min := by
      by_cases hcb : 0 ≤ C_bound - y_min
      · exact (ENNReal.ofReal_le_ofReal_iff hcb).mp (hofReal ▸ h_lint_ub)
      · exfalso; have hr1 := h_ub (fun _ ↦ 1) (integrable_const 1) (integrable_const _)
        have hy_lb : y_min ≤ ∫ c, y c ∂p :=
          (integral_const_prob p y_min).symm.trans_le
            (integral_mono (integrable_const y_min) (integrable_of_bdd p hy_meas hy_lo hy_hi) hy_lo)
        simp only [one_mul, h1, sub_zero] at hr1; linarith
    rw [integral_sub hconj_int (integrable_const y_min), integral_const_prob] at h1_le; linarith
  exact ⟨h_bdd_ae, hconj_int, h_int_le⟩

private lemma exists_optimal_lemma6_dual_signed {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ Set.univ φ) (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M)
    (hbdd_signed : BddAbove ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) ''
      {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1})) :
    let R_signed : Set (C → ℝ) :=
      {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
    ∃ bStar ∈ signedLemma6DualFeasible φ p h lam,
      sSup ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) '' R_signed) =
        lam * ∫ c, fenchelConjReal φ ((bStar + h c) / lam) ∂p - bStar ∧
      sInf ((fun b ↦ lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b) ''
        signedLemma6DualFeasible φ p h lam) =
        lam * ∫ c, fenchelConjReal φ ((bStar + h c) / lam) ∂p - bStar := by
  intro R_signed
  let R_all : Set (C → ℝ) := {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p}
  let F : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r
  let H : (C → ℝ) → ℝ := fun r ↦ ∫ c, r c ∂p - 1
  have hr_unit_eq : {r ∈ R_all | H r = 0} = R_signed := by
    ext r; simp only [mem_ofPred_eq, R_all, R_signed, H, sub_eq_zero, and_assoc]
  have hH_lo : H (fun _ ↦ (1 / 2 : ℝ)) < 0 := by dsimp only [H]; rw [integral_const_prob]; norm_num
  have hH_hi : 0 < H (fun _ ↦ (2 : ℝ)) := by dsimp only [H]; rw [integral_const_prob]; norm_num
  obtain ⟨s₀, hs₀⟩ := convex_univ_subgrad_at_one hcvx h1
  have hcont : Continuous φ := continuousOn_univ.mp (by simpa using hcvx.continuousOn_interior)
  have h_conc : ∀ r₁ ∈ R_all, ∀ r₂ ∈ R_all, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∃ r ∈ R_all, a * F r₁ + b * F r₂ ≤ F r ∧ H r = a * H r₁ + b * H r₂ := by
    intro r₁ hr₁ r₂ hr₂ a b ha hb hab; let r : C → ℝ := fun c ↦ a * r₁ c + b * r₂ c
    have hr_int : Integrable r p := (hr₁.1.const_mul a).add (hr₂.1.const_mul b)
    have hφ_int : Integrable (fun c ↦ φ (r c)) p := by
      refine (((hr_int.sub (integrable_const 1)).const_mul s₀).abs.add
        ((hr₁.2.const_mul a).add (hr₂.2.const_mul b)).abs).mono' ((hcont.measurable.comp
          hr_int.aemeasurable.measurable_mk).aestronglyMeasurable.congr
          (hr_int.aemeasurable.ae_eq_mk.symm.fun_comp φ)) (ae_of_all _ fun c ↦ ?_)
      have hlo := hs₀ (r c); have hhi := hcvx.2 (mem_univ (r₁ c)) (mem_univ (r₂ c)) ha hb hab
      simp only [smul_eq_mul] at hhi; dsimp only [Pi.add_apply, Pi.abs_apply, Pi.sub_apply]
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [neg_abs_le (s₀ * (r c - 1)), abs_nonneg (a * φ (r₁ c) + b * φ (r₂ c))],
        by linarith [le_abs_self (a * φ (r₁ c) + b * φ (r₂ c)), abs_nonneg (s₀ * (r c - 1))]⟩
    have hF : a * F r₁ + b * F r₂ ≤ F r := by
      have hlin : ∫ c, r c * h c ∂p = a * ∫ c, r₁ c * h c ∂p + b * ∫ c, r₂ c * h c ∂p := by
        rw [integral_congr_ae (ae_of_all _ fun c ↦ show r c * h c =
            a * (r₁ c * h c) + b * (r₂ c * h c) by dsimp only [r]; ring),
          integral_add ((integrable_mul_bdd hr₁.1 hhm hm hM).const_mul a)
            ((integrable_mul_bdd hr₂.1 hhm hm hM).const_mul b),
          integral_const_mul, integral_const_mul]
      have hdiv : signedPhiDiv φ p r ≤ a * signedPhiDiv φ p r₁ + b * signedPhiDiv φ p r₂ := by
        rw [signedPhiDiv_def, signedPhiDiv_def, signedPhiDiv_def]
        refine (integral_mono hφ_int ((hr₁.2.const_mul a).add (hr₂.2.const_mul b))
          fun c ↦ hcvx.2 (mem_univ (r₁ c)) (mem_univ (r₂ c)) ha hb hab).trans_eq ?_
        change ∫ c, (fun x ↦ a * φ (r₁ x)) c + (fun x ↦ b * φ (r₂ x)) c ∂p = _
        rw [integral_add (hr₁.2.const_mul a) (hr₂.2.const_mul b),
          integral_const_mul, integral_const_mul]
      dsimp only [F]; nlinarith
    have hH : H r = a * H r₁ + b * H r₂ := by
      dsimp only [H, r]; rw [integral_add (hr₁.1.const_mul a) (hr₂.1.const_mul b),
        integral_const_mul, integral_const_mul]
      calc a * ∫ c, r₁ c ∂p + b * ∫ c, r₂ c ∂p - 1
          = a * ∫ c, r₁ c ∂p + b * ∫ c, r₂ c ∂p - (a + b) := by rw [hab]
        _ = a * (∫ c, r₁ c ∂p - 1) + b * (∫ c, r₂ c ∂p - 1) := by ring
    exact ⟨r, ⟨hr_int, hφ_int⟩, hF, hH⟩
  obtain ⟨bStar, hpt_le⟩ := signed_equality_slater_duality R_all F H _ _
    ⟨integrable_const _, integrable_const _⟩ ⟨integrable_const _, integrable_const _⟩
    hH_lo hH_hi (by rw [hr_unit_eq]; exact hbdd_signed) h_conc
  let V : ℝ := sSup (F '' {r ∈ R_all | H r = 0}); let y : C → ℝ := fun c ↦ (bStar + h c) / lam
  have hy_meas : Measurable y := (measurable_const.add hhm).div_const lam
  have hy_lo : ∀ c, (bStar + m) / lam ≤ y c :=
    fun c ↦ div_le_div_of_nonneg_right (by linarith [hm c]) hlam.le
  have hy_hi : ∀ c, y c ≤ (bStar + M) / lam :=
    fun c ↦ div_le_div_of_nonneg_right (by linarith [hM c]) hlam.le
  have h_ub : ∀ r : C → ℝ, Integrable r p → Integrable (fun c ↦ φ (r c)) p →
      ∫ c, (r c * y c - φ (r c)) ∂p ≤ (V + bStar) / lam := fun r hr_int hφ_int ↦ by
    have hF_le := hpt_le r ⟨hr_int, hφ_int⟩
    have heq_int : lam * ∫ c, (r c * y c - φ (r c)) ∂p = F r + bStar * H r + bStar := by
      rw [integral_sub (integrable_mul_bdd hr_int hy_meas hy_lo hy_hi) hφ_int,
        integral_congr_ae (ae_of_all _ fun c ↦ show r c * y c =
          (bStar / lam) * r c + (1 / lam) * (r c * h c) by dsimp only [y]; ring),
        integral_add (hr_int.const_mul _) ((integrable_mul_bdd hr_int hhm hm hM).const_mul _),
        integral_const_mul, integral_const_mul]
      dsimp only [F, H]; rw [signedPhiDiv_def]; field_simp [hlam.ne']; ring
    rw [le_div_iff₀' hlam]; linarith
  obtain ⟨hbdd_ae, hconj_int, hint_le⟩ :=
    signed_decomposable_sup_integral_interchange h1 hcont hy_meas hy_lo hy_hi h_ub
  have hbStar_feas : bStar ∈ signedLemma6DualFeasible φ p h lam :=
    (mem_signedLemma6DualFeasible_iff _ _ _ _ _).mpr ⟨hbdd_ae, hconj_int⟩
  have hV_le_b : ∀ b ∈ signedLemma6DualFeasible φ p h lam,
      V ≤ lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b := fun b hb ↦ by
    dsimp only [V]; rw [hr_unit_eq]
    refine csSup_le ⟨F (fun _ ↦ 1), ⟨fun _ ↦ 1, ⟨integrable_const 1, by simp [h1],
      by simp [probReal_univ]⟩, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸
        lemma6_weak_duality_signed_ae hlam hr.1 hr.2.2 hr.2.1 (integrable_mul_bdd hr.1 hhm hm hM) hb
  have hval_eq : V = lam * ∫ c, fenchelConjReal φ ((bStar + h c) / lam) ∂p - bStar := by
    refine le_antisymm (hV_le_b bStar hbStar_feas) ?_
    have hmul := mul_le_mul_of_nonneg_left hint_le hlam.le
    rw [mul_div_cancel₀ _ hlam.ne'] at hmul; linarith
  refine ⟨bStar, hbStar_feas, by dsimp only [V] at hval_eq; rwa [hr_unit_eq] at hval_eq,
    le_antisymm (csInf_le ⟨V, by rintro _ ⟨b, hb, rfl⟩; exact hV_le_b b hb⟩
        ⟨bStar, hbStar_feas, rfl⟩)
      (le_csInf ⟨_, ⟨bStar, hbStar_feas, rfl⟩⟩ fun _ ⟨b, hb, hx⟩ ↦ hx ▸ hval_eq ▸ hV_le_b b hb)⟩

/-- **Lemma 6 (Signed-density form)**: strong Fenchel duality over signed unit-mass densities
for `ConvexOn ℝ Set.univ φ` with `φ 1 = 0`, `0 < lam`, and bounded measurable `h` (with `BddAbove`
on the primal objective). -/
theorem lemma6_strong_duality_signed {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ Set.univ φ) (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    {lam m M : ℝ} (hlam : 0 < lam) {h : C → ℝ} (hhm : Measurable h)
    (hm : ∀ c, m ≤ h c) (hM : ∀ c, h c ≤ M)
    (hbdd_signed : BddAbove ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) ''
      {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1})) :
    let R_signed : Set (C → ℝ) :=
      {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
    sSup ((fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv φ p r) '' R_signed) =
      sInf ((fun b ↦ lam * ∫ c, fenchelConjReal φ ((b + h c) / lam) ∂p - b) ''
        signedLemma6DualFeasible φ p h lam) :=
  let ⟨_, _, hsup, hinf⟩ := exists_optimal_lemma6_dual_signed hcvx h1 hlam hhm hm hM hbdd_signed
  hsup.trans hinf.symm

/-- **Theorem 1 (Signed-density DRBO form)**: strong Fenchel duality for `signedDrboObjective`
over `signedPhiDroBall` when `ConvexOn ℝ Set.univ φ`, `φ 1 = 0`, `0 < ε`, and each
`signedPhiDroBall` expectation is bounded below. -/
theorem theorem1_strong_duality_signed {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (hcvx : ConvexOn ℝ Set.univ φ) (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p]
    {ε : ℝ} (hε : 0 < ε) {f : X → C → ℝ} (hfm : ∀ x, Measurable (f x))
    {m M : X → ℝ} (hm : ∀ x c, m x ≤ f x c) (hM : ∀ x c, f x c ≤ M x)
    (hbdd_signed : ∀ x, BddBelow ((fun r ↦ ∫ c, r c * f x c ∂p) '' signedPhiDroBall φ p ε)) :
    signedDrboObjective φ p ε f =
      ⨆ x : X, sSup ((fun lb : ℝ × ℝ ↦
          lb.2 - lb.1 * ε - lb.1 * ∫ c, fenchelConjReal φ ((lb.2 - f x c) / lb.1) ∂p) ''
        signedDrboDualFeasible φ p (f x)) := by
  rw [signedDrboObjective_def]; refine iSup_congr fun x ↦ ?_
  let g := f x; have hgm : Measurable g := hfm x
  let R_signed : Set (C → ℝ) :=
    {r | Integrable r p ∧ Integrable (fun c ↦ φ (r c)) p ∧ ∫ c, r c ∂p = 1}
  have hr_one : (fun _ : C ↦ (1 : ℝ)) ∈ R_signed :=
    ⟨integrable_const 1, by simp [h1], by simp [probReal_univ]⟩
  have hweak : ∀ lb ∈ signedDrboDualFeasible φ p g,
      lb.2 - lb.1 * ε - lb.1 * ∫ c, fenchelConjReal φ ((lb.2 - g c) / lb.1) ∂p ≤
        signedWorstCasePhiExpect φ p ε g := fun ⟨lam, b⟩ hlb ↦ by
    rw [signedWorstCasePhiExpect_def]
    refine le_csInf ⟨_, ⟨_, one_mem_signedPhiDroBall h1 p hε.le, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸
      theorem1_weak_duality_signed_ae hr
        (integrable_mul_bdd ((mem_signedPhiDroBall_iff _ _ _ _).mp hr).1 hgm (hm x) (hM x)) hlb
  obtain ⟨lamStar, hlam_nn, hpt, _⟩ := theorem1_step1_lagrangian_minimax_signed hcvx h1 hε hgm
    ⟨max |m x| |M x|, fun c ↦ abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (m x), hm x c]),
        le_trans (hM x c) (le_trans (le_abs_self (M x)) (le_max_right _ _))⟩⟩ (hbdd_signed x)
  let U := signedWorstCasePhiExpect φ p ε g
  have hfor_pos : ∀ (lam : ℝ) (hlam : 0 < lam) (K : ℝ),
      (∀ r ∈ R_signed, K ≤ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) →
      ∃ bStar : ℝ, (lam, bStar) ∈ signedDrboDualFeasible φ p g ∧
        K - lam * ε ≤ bStar - lam * ε - lam * ∫ c, fenchelConjReal φ ((bStar - g c) / lam) ∂p := by
    intro lam hlam K hK
    have hbdd_l6 : BddAbove ((fun r ↦ ∫ c, r c * (-g) c ∂p - lam * signedPhiDiv φ p r) ''
        R_signed) := ⟨-K, by
      rintro _ ⟨r, hr, rfl⟩; simp only [Pi.neg_apply, integral_mul_neg_eq]; linarith [hK r hr]⟩
    obtain ⟨bStar, hb_feas, hsup_eq, _⟩ := exists_optimal_lemma6_dual_signed hcvx h1 hlam
      hgm.neg (m := -M x) (M := -m x) (fun c ↦ neg_le_neg (hM x c)) (fun c ↦ neg_le_neg (hm x c))
      hbdd_l6
    rw [mem_signedLemma6DualFeasible_iff] at hb_feas
    have hneg_sup : sSup ((fun r ↦ ∫ c, r c * (-g) c ∂p - lam * signedPhiDiv φ p r) '' R_signed) =
        -sInf ((fun r ↦ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) '' R_signed) :=
      sSup_neg_image_eq R_signed _ _ fun r _ ↦ by
        simp only [Pi.neg_apply, integral_mul_neg_eq]; ring
    have hterm_eq : bStar - lam * ε - lam * ∫ c, fenchelConjReal φ ((bStar - g c) / lam) ∂p =
        -(lam * ε) - (lam * ∫ c, fenchelConjReal φ ((bStar + (-g) c) / lam) ∂p - bStar) := by
      simp_rw [Pi.neg_apply, sub_eq_add_neg]; ring
    have hle_inf : K ≤ sInf ((fun r ↦ ∫ c, r c * g c ∂p + lam * signedPhiDiv φ p r) '' R_signed) :=
      le_csInf ⟨_, ⟨_, hr_one, rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸ hK r hr
    exact ⟨bStar, (mem_signedDrboDualFeasible_iff _ _ _ _).mpr ⟨hlam,
        by simpa [sub_eq_add_neg] using hb_feas.1, by simpa [sub_eq_add_neg] using hb_feas.2⟩,
      by rw [hterm_eq, ← hsup_eq, hneg_sup]; linarith⟩
  have hne_feas : (signedDrboDualFeasible φ p g).Nonempty := by
    rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
    · exact (hfor_pos 1 zero_lt_one U fun r hr ↦ by
        linarith [hpt r hr.1 hr.2.1 hr.2.2, signedPhiDiv_nonneg hcvx h1 hr.1 hr.2.1 hr.2.2]).elim
        fun bStar hb ↦ ⟨(1, bStar), hb.1⟩
    · exact (hfor_pos lamStar hlam_pos (U + lamStar * ε) fun r hr ↦ by
        linarith [hpt r hr.1 hr.2.1 hr.2.2]).elim fun bStar hb ↦ ⟨(lamStar, bStar), hb.1⟩
  have hbdd_sup : BddAbove ((fun lb : ℝ × ℝ ↦
      lb.2 - lb.1 * ε - lb.1 * ∫ c, fenchelConjReal φ ((lb.2 - g c) / lb.1) ∂p) ''
      signedDrboDualFeasible φ p g) := ⟨U, by rintro _ ⟨lb, hlb, rfl⟩; exact hweak lb hlb⟩
  refine le_antisymm ?_
    (csSup_le (hne_feas.image _) (by rintro _ ⟨lb, hlb, rfl⟩; exact hweak lb hlb))
  let S := sSup ((fun lb : ℝ × ℝ ↦
      lb.2 - lb.1 * ε - lb.1 * ∫ c, fenchelConjReal φ ((lb.2 - g c) / lb.1) ∂p) ''
      signedDrboDualFeasible φ p g)
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · by_contra! hlt; change S < U at hlt; let δ : ℝ := U - S; let lam : ℝ := δ / (2 * ε)
    have hlam : 0 < lam := div_pos (sub_pos.mpr hlt) (by positivity)
    obtain ⟨bStar, hlb, hbd⟩ := hfor_pos lam hlam U fun r hr ↦ by
      linarith [hpt r hr.1 hr.2.1 hr.2.2,
        mul_nonneg hlam.le (signedPhiDiv_nonneg hcvx h1 hr.1 hr.2.1 hr.2.2)]
    have hdual_le := le_csSup hbdd_sup ⟨_, hlb, rfl⟩
    have hlam_eps : lam * ε = δ / 2 := by dsimp only [lam]; field_simp [hε.ne']
    linarith
  · obtain ⟨bStar, hlb, hbd⟩ := hfor_pos lamStar hlam_pos (U + lamStar * ε) fun r hr ↦ by
      linarith [hpt r hr.1 hr.2.1 hr.2.2]
    exact (by linarith : U ≤ bStar - lamStar * ε -
        lamStar * ∫ c, fenchelConjReal φ ((bStar - g c) / lamStar) ∂p).trans
      (le_csSup hbdd_sup ⟨_, hlb, rfl⟩)

end SignedStrongDuality

/-! ### 5. Finite-space counterexamples and continuous-context non-vacuity witness -/

section CounterexamplesAndWitnesses

private lemma bool_chiSq_conj_bddAbove (y : Bool → ℝ) :
    (∀ᵐ c ∂(empiricalContextMeasure ![true, false]),
      BddAbove (Set.range fun x : ℝ ↦ x * y c - phiChiSq x)) ∧
    Integrable (fun c ↦ fenchelConjReal phiChiSq (y c)) (empiricalContextMeasure ![true, false]) :=
  ⟨ae_of_all _ fun c ↦ ⟨y c ^ 2 / 4 + y c, by
    rintro _ ⟨x, rfl⟩
    have hId : x * y c - phiChiSq x = (y c ^ 2 / 4 + y c) - (x - (1 + y c / 2)) ^ 2 := by
      rw [phiChiSq_apply]; ring
    dsimp only; rw [hId]; linarith [sq_nonneg (x - (1 + y c / 2))]⟩, Integrable.of_finite⟩

/-- Counterexample on `C = Bool` showing that Lemma 6 over probability measures fails when
`fenchelConjNonnegReal` is replaced by the unrestricted conjugate `fenchelConjReal` (`φ = phiChiSq`,
`lam = 1 / 8`, `h true = -1`, `h false = 0`): the probability-measure primal equals `-1 / 8` whereas
the unrestricted dual equals `0`. -/
theorem counterexample_lemma6_unrestricted_conj_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false]
    let h : Bool → ℝ := fun b ↦ if b then -1 else 0
    let Q_fin : Set (Measure Bool) := {q | IsProbabilityMeasure q ∧ phiDiv phiChiSq q p < ⊤}
    sSup ((fun q ↦ ∫ c, h c ∂q - (1 / 8 : ℝ) * (phiDiv phiChiSq q p).toReal) '' Q_fin) = -1 / 8 ∧
      sInf ((fun b ↦ (1 / 8 : ℝ) *
          ∫ c, fenchelConjReal phiChiSq ((b + h c) / (1 / 8 : ℝ)) ∂p - b) ''
        signedLemma6DualFeasible phiChiSq p h (1 / 8)) = 0 ∧
      sSup ((fun q ↦ ∫ c, h c ∂q - (1 / 8 : ℝ) * (phiDiv phiChiSq q p).toReal) '' Q_fin) ≠
        sInf ((fun b ↦ (1 / 8 : ℝ) *
            ∫ c, fenchelConjReal phiChiSq ((b + h c) / (1 / 8 : ℝ)) ∂p - b) ''
          signedLemma6DualFeasible phiChiSq p h (1 / 8)) := by
  intro p h Q_fin; let lam : ℝ := 1 / 8
  let R_unit : Set (Bool → ℝ) :=
    {r | (∀ b, 0 ≤ r b) ∧ Integrable r p ∧ Integrable (fun b ↦ phiChiSq (r b)) p ∧
      ∫ b, r b ∂p = 1}
  have himg := lemma6_q_fin_image_eq (convexOn_phiChiSq.subset (subset_univ _) (convex_Ici 0))
    phiChiSq_one (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) p lam
    (measurable_of_finite h) (m := -1) (M := 0) (fun b ↦ by cases b <;> norm_num [h])
    (fun b ↦ by cases b <;> norm_num [h])
  have hr_eval : ∀ r : Bool → ℝ, ∫ b, r b ∂p = 1 →
      ∫ b, r b * h b ∂p - lam * signedPhiDiv phiChiSq p r =
        -1 / 8 - (1 / 8 : ℝ) * (r true) ^ 2 - (1 / 4 : ℝ) * (r true) := fun r hr_sum ↦ by
    rw [bool_uniform_integral] at hr_sum; have hrf : r false = 2 - r true := by linarith
    have hrh : ∫ b, r b * h b ∂p = -(1 / 2 : ℝ) * r true := by
      rw [bool_uniform_integral]; simp [h]; ring
    rw [hrh, signedPhiDiv_def, bool_uniform_integral]
    simp [phiChiSq_apply, hrf]; dsimp only [lam]; ring
  have hprimal : sSup ((fun q ↦ ∫ c, h c ∂q - lam * (phiDiv phiChiSq q p).toReal) '' Q_fin) =
      -1 / 8 := by
    rw [himg]; let r₀ : Bool → ℝ := fun b ↦ if b then 0 else 2
    have hr₀_mem : r₀ ∈ R_unit := ⟨fun b ↦ by cases b <;> norm_num [r₀],
      Integrable.of_finite, Integrable.of_finite, by rw [bool_uniform_integral]; norm_num [r₀]⟩
    have hle : ∀ v ∈ (fun r ↦ ∫ c, r c * h c ∂p - lam * signedPhiDiv phiChiSq p r) '' R_unit,
        v ≤ -1 / 8 := by
      rintro _ ⟨r, hr, rfl⟩; dsimp only; rw [hr_eval r hr.2.2.2]
      nlinarith [sq_nonneg (r true), hr.1 true]
    refine le_antisymm (csSup_le ⟨_, ⟨r₀, hr₀_mem, rfl⟩⟩ hle) ?_
    have hpt := le_csSup ⟨-1 / 8, hle⟩ ⟨r₀, hr₀_mem, rfl⟩
    dsimp only at hpt; rw [hr_eval r₀ hr₀_mem.2.2.2] at hpt; simp only [r₀, ↓reduceIte] at hpt
    linarith
  have hdual_eval : ∀ b : ℝ, b ∈ signedLemma6DualFeasible phiChiSq p h lam ∧
      lam * ∫ c, fenchelConjReal phiChiSq ((b + h c) / lam) ∂p - b = 2 * b ^ 2 - 2 * b + 1 / 2 :=
    fun b ↦ ⟨(mem_signedLemma6DualFeasible_iff _ _ _ _ _).mpr (bool_chiSq_conj_bddAbove _), by
      rw [bool_uniform_integral]; simp_rw [fenchelConjReal_phiChiSq]
      dsimp only [h, lam]; norm_num; ring⟩
  have hdual : sInf ((fun b ↦ lam * ∫ c, fenchelConjReal phiChiSq ((b + h c) / lam) ∂p - b) ''
      signedLemma6DualFeasible phiChiSq p h lam) = 0 := by
    have hge : ∀ v ∈ (fun b ↦ lam * ∫ c, fenchelConjReal phiChiSq ((b + h c) / lam) ∂p - b) ''
        signedLemma6DualFeasible phiChiSq p h lam, 0 ≤ v := by
      rintro _ ⟨b, _, rfl⟩; dsimp only
      rw [(hdual_eval b).2, show 2 * b ^ 2 - 2 * b + 1 / 2 = 2 * (b - 1 / 2) ^ 2 by ring]
      positivity
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, (hdual_eval 0).1, rfl⟩⟩ hge)
    have hpt := csInf_le ⟨0, hge⟩ ⟨1 / 2, (hdual_eval (1 / 2)).1, rfl⟩
    dsimp only at hpt; rw [(hdual_eval (1 / 2)).2] at hpt; linarith
  exact ⟨hprimal, hdual, by rw [hprimal, hdual]; norm_num⟩

/-- Counterexample on `C = Bool` showing that Theorem 1 over probability measures `phiDroBall`
fails when `fenchelConjNonnegReal` is replaced by `fenchelConjReal` (`φ = phiChiSq`,
`g true = 1`, `g false = 0`, `ε = 4`): `worstCasePhiExpect phiChiSq p 4 g = 0` whereas the
unrestricted dual supremum equals `-1 / 2`. -/
theorem counterexample_theorem1_unrestricted_conj_bool :
    let p : Measure Bool := empiricalContextMeasure ![true, false]
    let g : Bool → ℝ := fun b ↦ if b then 1 else 0
    worstCasePhiExpect phiChiSq p 4 g = 0 ∧
      sSup ((fun lb : ℝ × ℝ ↦
          lb.2 - lb.1 * 4 - lb.1 * ∫ c, fenchelConjReal phiChiSq ((lb.2 - g c) / lb.1) ∂p) ''
        signedDrboDualFeasible phiChiSq p g) = -1 / 2 ∧
      worstCasePhiExpect phiChiSq p 4 g ≠
        sSup ((fun lb : ℝ × ℝ ↦
            lb.2 - lb.1 * 4 - lb.1 * ∫ c, fenchelConjReal phiChiSq ((lb.2 - g c) / lb.1) ∂p) ''
          signedDrboDualFeasible phiChiSq p g) := by
  intro p g; have hm : ∀ b : Bool, (0 : ℝ) ≤ g b := fun b ↦ by cases b <;> simp [g]
  have hw : worstCasePhiExpect phiChiSq p 4 g = 0 := by
    rw [worstCasePhiExpect_eq_nonnegWorstCasePhiExpect
      (convexOn_phiChiSq.subset (subset_univ _) (convex_Ioi 0)) phiChiSq_one
      (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by norm_num)
      (measurable_of_finite g) (m := 0) (M := 1) hm (fun b ↦ by cases b <;> simp [g]),
      nonnegWorstCasePhiExpect_def]
    have hbdd : BddBelow ((fun r ↦ ∫ b, r b * g b ∂p) '' nonnegPhiDroBall phiChiSq p 4) := ⟨0,
      fun _ ⟨r, hr, hx⟩ ↦ hx ▸ integral_nonneg fun b ↦
        mul_nonneg ((mem_nonnegPhiDroBall_iff _ _ _ _).mp hr |>.1 b) (hm b)⟩
    refine le_antisymm ?_ (le_csInf ⟨_, ⟨_, one_mem_nonnegPhiDroBall phiChiSq_one p (by norm_num),
      rfl⟩⟩ fun _ ⟨r, hr, hx⟩ ↦ hx ▸ integral_nonneg fun b ↦
        mul_nonneg ((mem_nonnegPhiDroBall_iff _ _ _ _).mp hr |>.1 b) (hm b))
    let r₀ : Bool → ℝ := fun b ↦ if b then 0 else 2
    have hr₀_mem : r₀ ∈ nonnegPhiDroBall phiChiSq p 4 := by
      rw [mem_nonnegPhiDroBall_iff, mem_signedPhiDroBall_iff]
      exact ⟨fun b ↦ by cases b <;> norm_num [r₀], Integrable.of_finite, Integrable.of_finite,
        by rw [bool_uniform_integral]; norm_num [r₀],
        by rw [signedPhiDiv_def, bool_uniform_integral]; norm_num [r₀, phiChiSq_apply]⟩
    simpa [show ∫ b, r₀ b * g b ∂p = 0 by rw [bool_uniform_integral]; simp [r₀, g]] using
      csInf_le hbdd ⟨r₀, hr₀_mem, rfl⟩
  have hdual_eval : ∀ (lam b : ℝ), 0 < lam → (lam, b) ∈ signedDrboDualFeasible phiChiSq p g ∧
      b - lam * 4 - lam * ∫ c, fenchelConjReal phiChiSq ((b - g c) / lam) ∂p =
        1 / 2 - 4 * lam - 1 / (16 * lam) - (b - 1 / 2) ^ 2 / (4 * lam) := fun lam b hlam ↦
    ⟨(mem_signedDrboDualFeasible_iff _ _ _ _).mpr ⟨hlam, bool_chiSq_conj_bddAbove _⟩, by
      rw [bool_uniform_integral]; simp_rw [fenchelConjReal_phiChiSq]
      dsimp only [g]; simp only [↓reduceIte, Bool.false_eq_true, sub_zero]
      field_simp [hlam.ne']; ring⟩
  have hdual : sSup ((fun lb : ℝ × ℝ ↦
      lb.2 - lb.1 * 4 - lb.1 * ∫ c, fenchelConjReal phiChiSq ((lb.2 - g c) / lb.1) ∂p) ''
      signedDrboDualFeasible phiChiSq p g) = -1 / 2 := by
    have hle : ∀ v ∈ (fun lb : ℝ × ℝ ↦
        lb.2 - lb.1 * 4 - lb.1 * ∫ c, fenchelConjReal phiChiSq ((lb.2 - g c) / lb.1) ∂p) ''
        signedDrboDualFeasible phiChiSq p g, v ≤ -1 / 2 := by
      rintro _ ⟨⟨lam, b⟩, hlb, rfl⟩
      have hlam : 0 < lam := (mem_signedDrboDualFeasible_iff _ _ _ _).mp hlb |>.1
      dsimp only; rw [(hdual_eval lam b hlam).2]
      have hmul : (8 * lam - 1) ^ 2 / (16 * lam) = 4 * lam + 1 / (16 * lam) - 1 := by
        field_simp [hlam.ne']; ring
      linarith [div_nonneg (sq_nonneg (b - 1 / 2)) (by positivity : (0 : ℝ) ≤ 4 * lam),
        div_nonneg (sq_nonneg (8 * lam - 1)) (by positivity : (0 : ℝ) ≤ 16 * lam)]
    refine le_antisymm (csSup_le ⟨_, ⟨(1 / 8, 1 / 2), (hdual_eval (1 / 8) (1 / 2)
      (by norm_num)).1, rfl⟩⟩ hle) ?_
    have hpt := le_csSup ⟨-1 / 2, hle⟩ ⟨(1 / 8, 1 / 2), (hdual_eval (1 / 8) (1 / 2)
      (by norm_num)).1, rfl⟩
    dsimp only at hpt; rw [(hdual_eval (1 / 8) (1 / 2) (by norm_num)).2] at hpt; linarith
  exact ⟨hw, hdual, by rw [hw, hdual]; norm_num⟩

/-- Genuine continuous-context witness for Theorem 1 (`worstCasePhiExpect_strong_duality`) on
`C = ℝ` with uniform Lebesgue probability measure `p = volume.restrict (Set.Icc (0 : ℝ) 1)`,
`φ = phiChiSq`, `ε = 1 / 4`, and `g c = max 0 (min c 1)`. -/
theorem theorem1_strong_duality_continuous_witness :
    let p : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let g : ℝ → ℝ := fun c ↦ max 0 (min c 1)
    IsProbabilityMeasure p ∧
      worstCasePhiExpect phiChiSq p (1 / 4) g =
        sSup ((fun lb : ℝ × ℝ ↦ drboDualTerm phiChiSq p (1 / 4) g lb.1 lb.2) ''
          drboDualFeasible phiChiSq p g) := by
  intro p g
  have hp_prob : IsProbabilityMeasure p := ⟨by
    dsimp only [p]; rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_one]⟩
  exact ⟨hp_prob, worstCasePhiExpect_strong_duality
    (convexOn_phiChiSq.subset (subset_univ _) (convex_Ici 0)) phiChiSq_one
    (continuous_phiChiSq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (by norm_num)
    (measurable_const.max (measurable_id.min measurable_const))
    (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le zero_le_one (min_le_right _ _))⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2203_02128

end
