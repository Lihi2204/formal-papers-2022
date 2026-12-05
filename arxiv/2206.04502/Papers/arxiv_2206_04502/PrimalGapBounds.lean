module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04502.Defs
public import Papers.arxiv_2206_04502.Stability
public import Papers.arxiv_2206_04502.ProjectedAscent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Strong

/-!
# Primal Gap and Primal-Dual Generalization Bounds

Formalizes Section 3.2, Appendix C.1–C.2, and Appendix D.1 of Ozdaglar, Pattathil, Zhang, and
Zhang (`arXiv:2206.04502v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`); Appendix D.2–D.3 Proximal Point Algorithm results live in `ProximalPoint.lean`:
* `approximate1`, `virtual1`, `easy_generalization1`, `lemma_main1`: NC-C primal-risk bound.
* `approximate2`, `virtual2`, `tildeoriginal`, `not_virtual2_stable_sq`, `lemma_min_gap`,
  `thm_main3`: primal-min error, Lemma 13 stability/disproof, and primal-gap bound.
* `thm_pd_cc`: convex–concave primal-dual generalization bound.

Source correspondence: `Metric.tex:105-190`, `Appendix.tex:153-292,563-632`.
Errata handled: `Appendix.tex:150,235` (`P 0` init), `157,242` (`1 / 2`), `250-257`,
`268-270` (`(L_θ^*)^2` vs `L_θ^*` in `ε_sta(\tilde{A})`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_04502

section Helpers

private lemma exists_norm_lt_of_infDist_lt {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.Nonempty) {C δ : ℝ} (hinf : infDist 0 S ≤ C) (hδ : 0 < δ) : ∃ x ∈ S, ‖x‖ < C + δ := by
  have hlt := infDist_eq_iInf.symm.trans_lt (lt_of_le_of_lt hinf (lt_add_of_pos_right C hδ))
  have : Nonempty S := hS.to_subtype; obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨x.1, x.2, by simpa using hx⟩

private lemma le_of_forall_pos_mul_add_div {A B C X : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : ∀ η > 0, X ≤ η * A + B / η + C) : X ≤ Real.sqrt (4 * A * B) + C := by
  rcases hA.eq_or_lt with rfl | hApos
  · simp only [mul_zero, zero_mul, Real.sqrt_zero, zero_add]
    refine le_of_forall_pos_lt_add fun δ hδ ↦
      (hX ((B + 1) / δ) (div_pos (by linarith) hδ)).trans_lt (by
        have : B / ((B + 1) / δ) < δ := by
          rw [div_div_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
        linarith)
  rcases hB.eq_or_lt with rfl | hBpos
  · simp only [mul_zero, Real.sqrt_zero, zero_add]
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have h := hX (δ / (2 * A)) (div_pos hδ (by positivity))
    rw [zero_div, add_zero, show δ / (2 * A) * A = δ / 2 by field_simp [hApos.ne']] at h; linarith
  have h := hX (Real.sqrt (B / A)) (Real.sqrt_pos.mpr (div_pos hBpos hApos))
  have hsq : (Real.sqrt (B / A) * A + B / Real.sqrt (B / A)) ^ 2 = 4 * A * B := by
    have hne := (Real.sqrt_pos.mpr (div_pos hBpos hApos)).ne'
    rw [add_sq, mul_pow, div_pow, Real.sq_sqrt (div_nonneg hB hA)]
    field_simp [hne, hApos.ne', hBpos.ne']; ring
  rw [← hsq, Real.sqrt_sq (by positivity)]; exact h

private lemma aestronglyMeasurable_eval_of_continuousOn {α E₁ E₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [PseudoMetricSpace E₁] [NormedAddCommGroup E₂] {K₁ : Set E₁} (h : E₁ → α → E₂)
    {u : α → E₁} (hu : AEStronglyMeasurable u μ) (hu_mem : ∀ a, u a ∈ K₁)
    (hmeas : ∀ e ∈ K₁, AEStronglyMeasurable (fun a ↦ h e a) μ)
    (hcont : ∀ a, ContinuousOn (fun e ↦ h e a) K₁) :
    AEStronglyMeasurable (fun a ↦ h (u a) a) μ := by
  classical
  by_cases hne : IsEmpty α
  · rw [Measure.eq_zero_of_isEmpty μ]; exact aestronglyMeasurable_zero_measure _
  obtain ⟨a₀⟩ := not_isEmpty_iff.mp hne; have hK₁ : K₁.Nonempty := ⟨u a₀, hu_mem a₀⟩
  have hhex (k : ℕ) (y : E₁) : ∃ e ∈ K₁, dist y e < infDist y K₁ + 1 / ((k : ℝ) + 1) := by
    have hlt := lt_add_of_pos_right (infDist y K₁) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
    rw [infDist_eq_iInf] at hlt; have : Nonempty K₁ := hK₁.to_subtype
    obtain ⟨e, he⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨e.1, e.2, by simpa only [← infDist_eq_iInf] using he⟩
  let u' := hu.mk u; have hu' := hu.stronglyMeasurable_mk
  let s (k : ℕ) : SimpleFunc α E₁ := (hu'.approx k).map fun y ↦ (hhex k y).choose
  refine aestronglyMeasurable_of_tendsto_ae (f := fun k a ↦ h (s k a) a) atTop (fun k ↦ ?_) ?_
  · have heq : (fun a ↦ h (s k a) a) =
        fun a ↦ ∑ e ∈ (s k).range, (s k ⁻¹' {e}).indicator (fun b ↦ h e b) a := by
      ext a; rw [Finset.sum_eq_single (s k a) (fun x _ hx ↦ Set.indicator_of_notMem
        (fun (hax : s k a = x) ↦ hx hax.symm) _)
        (fun h' ↦ absurd (SimpleFunc.mem_range_self _ _) h'), Set.indicator_of_mem rfl]
    rw [heq]; refine Finset.aestronglyMeasurable_fun_sum _ fun e he ↦ ?_
    obtain ⟨a, rfl⟩ := SimpleFunc.mem_range.mp he
    exact (hmeas _ (hhex k (hu'.approx k a)).choose_spec.1).indicator ((s k).measurableSet_fiber _)
  · filter_upwards [hu.ae_eq_mk] with a ha
    have hbd (k : ℕ) :
        dist (s k a) (u a) ≤ 2 * dist (hu'.approx k a) (u a) + 1 / ((k : ℝ) + 1) := by
      have h1 : dist (hu'.approx k a) (s k a) < dist (hu'.approx k a) (u a) + 1 / ((k : ℝ) + 1) :=
        (hhex k (hu'.approx k a)).choose_spec.2.trans_le
          (add_le_add (infDist_le_dist_of_mem (hu_mem a)) le_rfl)
      linarith [dist_triangle (s k a) (hu'.approx k a) (u a), dist_comm (s k a) (hu'.approx k a)]
    have hrhs : Tendsto (fun k : ℕ ↦ 2 * dist (hu'.approx k a) (u a) + 1 / ((k : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using ((tendsto_iff_dist_tendsto_zero.mp
        (ha ▸ hu'.tendsto_approx a)).const_mul 2).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((hcont a (u a) (hu_mem a)).tendsto).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hbd hrhs),
        Eventually.of_forall fun k ↦ (hhex k _).choose_spec.1⟩)

private lemma continuousOn_of_norm_sub_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {K : Set E₁} {φ : E₁ → E₂} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ K, ∀ y ∈ K, ‖φ x - φ y‖ ≤ L * ‖x - y‖) : ContinuousOn φ K :=
  ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L)).mpr fun x hx y hy ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using h x hx y hy).continuousOn

private lemma integrable_eval_prod_and_coord {E₁ Z ΩA : Type*} [NormedAddCommGroup E₁]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {K₁ : Set E₁} {n : ℕ} {u : (Fin n → Z) × ΩA → E₁}
    {φ : E₁ → Z → ℝ} {M : ℝ} (hM : 0 ≤ M) (e₀ : E₁) (he₀ : e₀ ∈ K₁)
    (huMeas : AEStronglyMeasurable u ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (huMem : ∀ p, u p ∈ K₁)
    (huBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖u p‖)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hφInt : ∀ e ∈ K₁, Integrable (φ e) Pz)
    (hLip : ∀ e₁ ∈ K₁, ∀ e₂ ∈ K₁, ∀ z, |φ e₁ z - φ e₂ z| ≤ M * ‖e₁ - e₂‖) :
    Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦ φ (u q.1) q.2)
      (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz) ∧
    (∀ i : Fin n, Integrable (fun p : (Fin n → Z) × ΩA ↦ φ (u p) (p.1 i))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hBInt : Integrable (fun p ↦ M * ‖u p - e₀‖) (PS.prod PA) :=
    ((huBound.const_mul M).add (integrable_const (M * ‖e₀‖))).mono'
      (((huMeas.sub aestronglyMeasurable_const).norm).const_mul M) (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hM (norm_nonneg _))]; simp only [Pi.add_apply]
        nlinarith [norm_sub_le (u p) e₀])
  have hφ₀ := (hφInt e₀ he₀).norm
  have hφCont : ∀ z, ContinuousOn (φ · z) K₁ := fun z ↦ continuousOn_of_norm_sub_le hM
    fun e₁ h₁ e₂ h₂ ↦ by simpa only [Real.norm_eq_abs] using hLip e₁ h₁ e₂ h₂ z
  have hBound : ∀ z p, ‖φ (u p) z‖ ≤ ‖φ e₀ z‖ + M * ‖u p - e₀‖ := fun z p ↦ by
    have := hLip (u p) (huMem p) e₀ he₀ z; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (φ (u p) z) (φ e₀ z)]
  refine ⟨((measurePreserving_snd.integrable_comp_of_integrable hφ₀).add
      (measurePreserving_fst.integrable_comp_of_integrable hBInt)).mono'
      (aestronglyMeasurable_eval_of_continuousOn (fun (e : E₁) (q : _ × Z) ↦ φ e q.2)
        (huMeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) (fun q ↦ huMem q.1)
        (fun e he ↦ (hφInt e he).aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)
        fun q ↦ hφCont q.2) (Eventually.of_forall fun q ↦ hBound q.2 q.1), fun i ↦ ?_⟩
  have hmp := (measurePreserving_eval (fun _ : Fin n ↦ Pz) i).comp
    (measurePreserving_fst (μ := PS) (ν := PA))
  exact ((hmp.integrable_comp_of_integrable hφ₀).add hBInt).mono'
    (aestronglyMeasurable_eval_of_continuousOn (fun (e : E₁) (p : (Fin n → Z) × ΩA) ↦ φ e (p.1 i))
      huMeas huMem (fun e he ↦ (hφInt e he).aestronglyMeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving) fun p ↦ hφCont (p.1 i))
    (Eventually.of_forall fun p ↦ hBound (p.1 i) p)

private lemma aestronglyMeasurable_empAvg {Z E : Type*} [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} (φ : Z → E)
    (hφ : AEStronglyMeasurable φ Pz) :
    AEStronglyMeasurable (fun S : Fin n → Z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, φ (S i))
      (Measure.pi fun _ : Fin n ↦ Pz) :=
  (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hφ.comp_quasiMeasurePreserving
    (measurePreserving_eval (fun _ : Fin n ↦ Pz) i).quasiMeasurePreserving).const_smul _

private lemma measurePreserving_prodMk_dirac {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] : MeasurePreserving (fun a : α ↦ (a, ())) μ (μ.prod (Measure.dirac ())) :=
  ⟨measurable_id'.prodMk measurable_const, by
    ext s hs; rw [Measure.map_apply (measurable_id'.prodMk measurable_const) hs,
      Measure.prod_apply_symm hs, lintegral_dirac]⟩

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_innerSL_real_le (v : E) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ by
    simpa only [innerSL_apply_apply, Real.norm_eq_abs, mul_comm ‖v‖ ‖x‖] using
      abs_real_inner_le_norm v x

private lemma norm_sub_le_of_hasFDerivWithin {s : Set E} (hs : Convex ℝ s) {φ : E → ℝ} {g : E → E}
    {C : ℝ} (hd : ∀ x ∈ s, HasFDerivAt φ (innerSL ℝ (g x)) x) (hb : ∀ x ∈ s, ‖g x‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) : |φ x - φ y| ≤ C * ‖x - y‖ := by
  simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx ↦ (hd x hx).hasFDerivWithinAt)
    (fun x hx ↦ (norm_innerSL_real_le _).trans (hb x hx)) hs hy hx

private lemma convexOn_add_inner_le_of_hasFDerivAt {C : Set E} {φ : E → ℝ} {g : E → E}
    (hφ : ConvexOn ℝ C φ) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : HasFDerivAt φ (innerSL ℝ (g x)) x) : φ x + ⟪g x, y - x⟫ ≤ φ y := by
  simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
    (strongConvexOn_zero.mpr hφ).add_add_le_of_hasFDerivWithinAt hx hy hd.hasFDerivWithinAt

private lemma concaveOn_le_add_inner_of_hasFDerivAt {C : Set E} {φ : E → ℝ} {g : E → E}
    (hφ : ConcaveOn ℝ C φ) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    (hd : HasFDerivAt φ (innerSL ℝ (g x)) x) : φ y ≤ φ x + ⟪g x, y - x⟫ := by
  have hle := convexOn_add_inner_le_of_hasFDerivAt (φ := -φ) (g := -g) hφ.neg hx hy
    (by simpa only [Pi.neg_apply, map_neg] using hd.neg)
  simp only [Pi.neg_apply, inner_neg_left] at hle; linarith

private lemma isClosed_of_isConvexProj {C : Set E} {P : E → E} (hP : TauCeti.IsConvexProj C P) :
    IsClosed C :=
  (show C = (fun x ↦ P x - x) ⁻¹' {0} from Set.ext fun x ↦ ⟨fun hx ↦ by simp [hP.eq_of_mem hx],
    fun h ↦ (sub_eq_zero.mp (mem_singleton_iff.mp h)) ▸ hP.mem x⟩) ▸
    isClosed_singleton.preimage (hP.continuous.sub continuous_id)

end

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E} {T : ℕ} {u : ℕ → E}

private lemma convexOn_map_avg_le {φ : E → ℝ} (hφ : ConvexOn ℝ C φ) (hT : 1 ≤ T)
    (hu : ∀ t ∈ Finset.range T, u t ∈ C) :
    φ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, u t) ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (u t) := by
  have hsum : ∑ _ ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos (α := ℝ).mpr hT).ne']
  simpa only [Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using
    hφ.map_sum_le (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T)) hsum hu

private lemma concaveOn_le_map_avg {φ : E → ℝ} (hφ : ConcaveOn ℝ C φ) (hT : 1 ≤ T)
    (hu : ∀ t ∈ Finset.range T, u t ∈ C) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (u t) ≤ φ ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, u t) := by
  have hle := convexOn_map_avg_le hφ.neg hT hu
  simp only [Pi.neg_apply, Finset.sum_neg_distrib, mul_neg] at hle; linarith

private lemma convex_avg_mem (hC : Convex ℝ C) (hT : 1 ≤ T)
    (hu : ∀ t ∈ Finset.range T, u t ∈ C) : (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, u t ∈ C := by
  have hsum : ∑ _ ∈ Finset.range T, (T : ℝ)⁻¹ = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_pos (α := ℝ).mpr hT).ne']
  simpa only [Finset.smul_sum] using hC.sum_mem (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg T))
    hsum hu

end

private lemma apply_sub_projAscentIter_le_capacity_div {Hθ : Type*} [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] {Θ : Set Hθ} {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P)
    {φ : Hθ → ℝ} {g : Hθ → Hθ} {M γ C ℓθθ : ℝ} {s : ℕ} (hConc : ConcaveOn ℝ univ φ)
    (hSmooth : TauCeti.HasLipschitzGrad ℓθθ φ g) (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1) (hs : 1 ≤ s)
    (hMaxNe : {θ ∈ Θ | IsMaxOn φ Θ θ}.Nonempty) (hinf : infDist 0 {θ ∈ Θ | IsMaxOn φ Θ θ} ≤ C)
    (hEq : ∀ θ ∈ {θ ∈ Θ | IsMaxOn φ Θ θ}, M = φ θ) :
    M - φ (projAscentIter P g γ (P 0) s) ≤ C ^ 2 / (2 * γ * (s : ℝ)) := by
  have hCnn : 0 ≤ C := infDist_nonneg.trans hinf
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_; let δ := min 1 (γ * (s : ℝ) * η / (2 * C + 1))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) (by linarith))
  have hδ2 : δ * (2 * C + 1) ≤ γ * (s : ℝ) * η := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  obtain ⟨θStar, hθStarMem, hθStarNorm⟩ := exists_norm_lt_of_infDist_lt hMaxNe hinf hδpos
  have hrate := apply_sub_projAscentIter_proj_zero_le_of_norm_le hP hConc hSmooth hγ hγL
    hθStarMem.1 hθStarNorm.le hs
  rw [← hEq θStar hθStarMem] at hrate
  have hδ1 : 2 * C + δ ≤ 2 * C + 1 := by linarith [min_le_left 1 (γ * (s : ℝ) * η / (2 * C + 1))]
  have hδ : (C + δ) ^ 2 - C ^ 2 < 2 * γ * (s : ℝ) * η := by
    nlinarith [mul_le_mul_of_nonneg_left hδ1 hδpos.le]
  exact hrate.trans_lt (by
    rw [div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]; linarith)

private lemma projAscentIter_mem_closedBall_capacity {Hθ : Type*} [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] {Θ : Set Hθ} {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P)
    {φ : Hθ → ℝ} {g : Hθ → Hθ} {γ C ℓθθ : ℝ} (hConc : ConcaveOn ℝ univ φ)
    (hSmooth : TauCeti.HasLipschitzGrad ℓθθ φ g) (hγ : 0 ≤ γ) (hγL : γ * ℓθθ ≤ 2)
    (hMaxNe : {θ ∈ Θ | IsMaxOn φ Θ θ}.Nonempty) (hinf : infDist 0 {θ ∈ Θ | IsMaxOn φ Θ θ} ≤ C)
    (s : ℕ) : projAscentIter P g γ (P 0) s ∈ closedBall (0 : Hθ) (2 * C + 1) ∩ Θ := by
  have hCnn : 0 ≤ C := infDist_nonneg.trans hinf
  obtain ⟨θStar, hθStarMem, _⟩ :=
    exists_norm_lt_of_infDist_lt hMaxNe hinf (by positivity : (0 : ℝ) < 1 / 2)
  exact ⟨mem_closedBall.mpr (by
    rw [dist_zero_right]
    linarith [norm_projAscentIter_le hP hConc hSmooth hγ hγL hθStarMem.1 hθStarMem.2 s]),
    projAscentIter_mem hP _ γ (hP.mem 0) s⟩

end Helpers

section RiskBridges

variable {Hw Hθ Z : Type*}

/-- Empirical partial gradient wrt `w`, `(∇_w r_S)(w, θ) = (1 / n) ∑ i, gw(w, θ; z_i)`. -/
def empGradW [AddCommMonoid Hw] [Module ℝ Hw] (gw : Hw → Hθ → Z → Hw)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) : Hw := (n : ℝ)⁻¹ • ∑ i : Fin n, gw w θ (S i)

theorem empGradW_def [AddCommMonoid Hw] [Module ℝ Hw] (gw : Hw → Hθ → Z → Hw)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empGradW gw S w θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gw w θ (S i) := by unfold empGradW; rfl

@[simp, grind =] theorem empGradW_apply [AddCommMonoid Hw] [Module ℝ Hw] (gw : Hw → Hθ → Z → Hw)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empGradW gw S w θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gw w θ (S i) := by unfold empGradW; rfl

/-- Empirical partial gradient wrt `θ`, `(∇_θ r_S)(w, θ) = (1 / n) ∑ i, gθ(w, θ; z_i)`. -/
def empGradθ [AddCommMonoid Hθ] [Module ℝ Hθ] (gθ : Hw → Hθ → Z → Hθ)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) : Hθ := (n : ℝ)⁻¹ • ∑ i : Fin n, gθ w θ (S i)

theorem empGradθ_def [AddCommMonoid Hθ] [Module ℝ Hθ] (gθ : Hw → Hθ → Z → Hθ)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empGradθ gθ S w θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gθ w θ (S i) := by unfold empGradθ; rfl

@[simp, grind =] theorem empGradθ_apply [AddCommMonoid Hθ] [Module ℝ Hθ] (gθ : Hw → Hθ → Z → Hθ)
    {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ) :
    empGradθ gθ S w θ = (n : ℝ)⁻¹ • ∑ i : Fin n, gθ w θ (S i) := by unfold empGradθ; rfl

private lemma hasFDerivAt_empRisk_fst [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw} {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ)
    (hd : ∀ i : Fin n, HasFDerivAt (fun w' ↦ f w' θ (S i)) (innerSL ℝ (gw w θ (S i))) w) :
    HasFDerivAt (fun w' ↦ empRisk f S w' θ) (innerSL ℝ (empGradW gw S w θ)) w := by
  have h2 : innerSL ℝ (empGradW gw S w θ) = (n : ℝ)⁻¹ • ∑ i, innerSL ℝ (gw w θ (S i)) := by
    ext v; simp [empGradW_apply, smul_apply, sum_apply]
  simpa only [empRisk_def, h2] using
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i).const_mul (n : ℝ)⁻¹

private lemma hasFDerivAt_empRisk_snd [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]
    {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {n : ℕ} (S : Fin n → Z) (w : Hw) (θ : Hθ)
    (hd : ∀ i : Fin n, HasFDerivAt (fun θ' ↦ f w θ' (S i)) (innerSL ℝ (gθ w θ (S i))) θ) :
    HasFDerivAt (empRisk f S w) (innerSL ℝ (empGradθ gθ S w θ)) θ := by
  have h2 : innerSL ℝ (empGradθ gθ S w θ) = (n : ℝ)⁻¹ • ∑ i, innerSL ℝ (gθ w θ (S i)) := by
    ext v; simp [empGradθ_apply, smul_apply, sum_apply]
  simpa only [show empRisk f S w = fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f w θ' (S i) from rfl, h2]
    using (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i).const_mul (n : ℝ)⁻¹

theorem concaveOn_popRisk [AddCommGroup Hθ] [Module ℝ Hθ] [MeasurableSpace Z]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {C : Set Hθ} {w : Hw}
    (hConc : ∀ z : Z, ConcaveOn ℝ C (fun θ ↦ f w θ z))
    (hInt : ∀ θ ∈ C, Integrable (fun z ↦ f w θ z) Pz) : ConcaveOn ℝ C (popRisk f Pz w) := by
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Pz
  refine ⟨(hConc z₀).1, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul, popRisk_def]
  have hm := integral_mono (((hInt θ₁ hθ₁).const_mul a).add ((hInt θ₂ hθ₂).const_mul b))
    (hInt _ ((hConc z₀).1 hθ₁ hθ₂ ha hb hab))
    fun z ↦ by simpa only [Pi.add_apply, smul_eq_mul] using (hConc z).2 hθ₁ hθ₂ ha hb hab
  rwa [Pi.add_def, integral_add ((hInt θ₁ hθ₁).const_mul a) ((hInt θ₂ hθ₂).const_mul b),
    integral_const_mul, integral_const_mul] at hm

theorem convexOn_popRisk [AddCommGroup Hw] [Module ℝ Hw] [MeasurableSpace Z]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {θ : Hθ}
    (hConv : ∀ z : Z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hInt : ∀ w ∈ W, Integrable (fun z ↦ f w θ z) Pz) :
    ConvexOn ℝ W (fun w ↦ popRisk f Pz w θ) := by
  have hC := concaveOn_popRisk (f := negSwapObj f) (w := θ) (fun z ↦ (hConv z).neg)
    fun w hw ↦ by convert (hInt w hw).neg; simp
  rw [show (fun w ↦ popRisk f Pz w θ) = -popRisk (negSwapObj f) Pz θ by
    ext w; rw [Pi.neg_apply, popRisk_negSwapObj, neg_neg]]
  exact hC.neg

theorem concaveOn_empRisk [AddCommGroup Hθ] [Module ℝ Hθ] {f : Hw → Hθ → Z → ℝ}
    {C : Set Hθ} {n : ℕ} (S : Fin n → Z) (w : Hw) (hC : Convex ℝ C)
    (hConc : ∀ i : Fin n, ConcaveOn ℝ C (fun θ ↦ f w θ (S i))) :
    ConcaveOn ℝ C (empRisk f S w) := by
  refine ⟨hC, fun θ₁ hθ₁ θ₂ hθ₂ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul, empRisk_def]
  have hm := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ by
    simpa only [smul_eq_mul] using (hConc i).2 hθ₁ hθ₂ ha hb hab)
    (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) n))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hm; linarith

theorem convexOn_empRisk [AddCommGroup Hw] [Module ℝ Hw] {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {n : ℕ} (S : Fin n → Z) (θ : Hθ) (hW : Convex ℝ W)
    (hConv : ∀ i : Fin n, ConvexOn ℝ W (fun w ↦ f w θ (S i))) :
    ConvexOn ℝ W (fun w ↦ empRisk f S w θ) := by
  have hC := concaveOn_empRisk (f := negSwapObj f) S θ hW fun i ↦ by convert (hConv i).neg; simp
  rw [show (fun w ↦ empRisk f S w θ) = -empRisk (negSwapObj f) S θ by
    ext w; rw [Pi.neg_apply, empRisk_negSwapObj, neg_neg]]
  exact hC.neg

theorem hasLipschitzGrad_empRisk_snd [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]
    {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {ℓθθ : ℝ} {n : ℕ} (S : Fin n → Z) (w : Hw)
    (hℓ : 0 ≤ ℓθθ) (hSmooth : ∀ i : Fin n,
      TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f w θ (S i)) (fun θ ↦ gθ w θ (S i))) :
    TauCeti.HasLipschitzGrad ℓθθ (empRisk f S w) (empGradθ gθ S w) := by
  refine ⟨hℓ, fun θ ↦ hasFDerivAt_empRisk_snd S w θ fun i ↦ (hSmooth i).hasFDerivAt θ,
    fun θ₁ θ₂ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empGradθ_apply, mul_nonneg hℓ (norm_nonneg _)]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empGradθ_apply, empGradθ_apply, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    (hSmooth i).lipschitz θ₁ θ₂)) (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by simp [Finset.sum_const, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne'])

theorem dualPopMin_eq_of_mem_popWMinSet [MeasurableSpace Z] {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z}
    {W : Set Hw} {θ : Hθ} {w : Hw} (hw : w ∈ popWMinSet f Pz W θ) :
    dualPopMin f Pz W θ = popRisk f Pz w θ := by
  rw [← neg_neg (dualPopMin f Pz W θ), ← primalPopRisk_negSwapObj, ← popMaxSet_negSwapObj] at *
  rw [primalPopRisk_eq_of_mem_popMaxSet hw, popRisk_negSwapObj, neg_neg]

theorem dualEmpMin_eq_of_mem_empWMinSet {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {n : ℕ} {S : Fin n → Z}
    {θ : Hθ} {w : Hw} (hw : w ∈ empWMinSet f W S θ) : dualEmpMin f W S θ = empRisk f S w θ := by
  rw [← neg_neg (dualEmpMin f W S θ), ← primalEmpRisk_negSwapObj, ← empMaxSet_negSwapObj] at *
  rw [primalEmpRisk_eq_of_mem_empMaxSet hw, empRisk_negSwapObj, neg_neg]

theorem primalPopRisk_lipschitzOn_of_capacity [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {Cp L : ℝ} (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ z - f w₂ θ z| ≤ L * ‖w₁ - w₂‖) :
    ∀ w₁ ∈ W, ∀ w₂ ∈ W, |primalPopRisk f Pz Θ w₁ - primalPopRisk f Pz Θ w₂| ≤ L * ‖w₁ - w₂‖ := by
  have hdir (a b : Hw) (ha : a ∈ W) (hb : b ∈ W) :
      primalPopRisk f Pz Θ a - primalPopRisk f Pz Θ b ≤ L * ‖a - b‖ := by
    have hinf : infDist 0 (popMaxSet f Pz Θ a) ≤ Cp := (le_csSup hbddCp ⟨a, ha, rfl⟩).trans hCp
    have hCpnn : 0 ≤ Cp := infDist_nonneg.trans hinf
    obtain ⟨θa, hθaMem, hθaNorm⟩ :=
      exists_norm_lt_of_infDist_lt (hPopNe a ha) hinf (by positivity : (0 : ℝ) < 1 / 2)
    have hθaBall : θa ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ :=
      ⟨mem_closedBall.mpr (by rw [dist_zero_right]; linarith), hθaMem.1⟩
    obtain ⟨θb, hθbMem⟩ := hPopNe b hb
    have hle_b : popRisk f Pz b θa ≤ popRisk f Pz b θb := hθbMem.2 hθaMem.1
    have hdiff : popRisk f Pz a θa - popRisk f Pz b θa ≤ L * ‖a - b‖ := by
      rw [popRisk_def, popRisk_def, ← integral_sub (hfInt a ha θa hθaBall) (hfInt b hb θa hθaBall)]
      exact (integral_mono ((hfInt a ha θa hθaBall).sub (hfInt b hb θa hθaBall))
        (integrable_const _) fun z ↦ (abs_le.mp (hLipW a ha b hb θa hθaBall z)).2).trans
        (by simp [integral_const, probReal_univ])
    linarith [primalPopRisk_eq_of_mem_popMaxSet hθaMem, primalPopRisk_eq_of_mem_popMaxSet hθbMem]
  exact fun w₁ hw₁ w₂ hw₂ ↦ abs_sub_le_iff.mpr
    ⟨hdir w₁ w₂ hw₁ hw₂, by simpa only [norm_sub_rev] using hdir w₂ w₁ hw₂ hw₁⟩

end RiskBridges


section NonconvexConcavePrimalRisk

private lemma integrable_primalPopRisk_prod {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Cp L : ℝ} (hL : 0 ≤ L)
    (hW : ∀ S ω, (alg S ω).1 ∈ W) (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz) :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA) := by
  let w₀ := (alg (fun _ ↦ (nonempty_of_isProbabilityMeasure Pz).some)
    (nonempty_of_isProbabilityMeasure PA).some).1
  have hLipP := primalPopRisk_lipschitzOn_of_capacity hPopNe hbddCp hCp hfInt
    fun w₁ hw₁ w₂ hw₂ θ hθ z ↦ by
      simpa only [sub_self, norm_zero, add_zero] using hLip w₁ hw₁ w₂ hw₂ θ hθ θ hθ z
  have hmeas := aestronglyMeasurable_eval_of_continuousOn
    (fun (w : Hw) (_ : (Fin n → Z) × ΩA) ↦ primalPopRisk f Pz Θ w) hAlgMeasProd
    (fun p ↦ hW p.1 p.2) (fun _ _ ↦ aestronglyMeasurable_const)
    fun _ ↦ continuousOn_of_norm_sub_le hL hLipP
  refine (((integrable_const |primalPopRisk f Pz Θ w₀|).add (hAlgBound.const_mul L)).add
    (integrable_const (L * ‖w₀‖))).mono' hmeas (Eventually.of_forall fun p ↦ ?_)
  have := hLipP (alg p.1 p.2).1 (hW p.1 p.2) w₀ (hW _ _); have := norm_sub_le (alg p.1 p.2).1 w₀
  have := abs_sub_abs_le_abs_sub (primalPopRisk f Pz Θ (alg p.1 p.2).1) (primalPopRisk f Pz Θ w₀)
  simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith

private lemma negSwap_lip_and_int {Hw Hθ Z : Type*} [NormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] [MeasurableSpace Z] {Pz : Measure Z} {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {Cpw L : ℝ}
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) :
    (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ w₁ ∈ closedBall (0 : Hw) (2 * Cpw + 1) ∩ W,
      ∀ w₂ ∈ closedBall (0 : Hw) (2 * Cpw + 1) ∩ W, ∀ z,
      |negSwapObj f θ₁ w₁ z - negSwapObj f θ₂ w₂ z| ≤ L * (‖θ₁ - θ₂‖ + ‖w₁ - w₂‖)) ∧
    (∀ θ ∈ Θ, ∀ w ∈ closedBall (0 : Hw) (2 * Cpw + 1) ∩ W,
      Integrable (negSwapObj f θ w) Pz) :=
  ⟨fun θ₁ h₁ θ₂ h₂ w₁ hw₁ w₂ hw₂ z ↦ by
    simp only [negSwapObj_apply, neg_sub_neg, abs_sub_comm]
    exact (hLip w₁ hw₁.2 w₂ hw₂.2 θ₁ h₁ θ₂ h₂ z).trans_eq (by ring),
   fun θ hθ w hw ↦ by
    convert (hfInt w hw.2 θ hθ).neg; ext z; simp only [Pi.neg_apply, negSwapObj_apply]⟩

private lemma integrable_primalPopRisk_negSwap {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Cp Cpw L : ℝ}
    (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W) (hΘ : ∀ S ω, (alg S ω).2 ∈ Θ)
    (hPopMaxNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) (hPopMinNe : ∀ θ ∈ Θ, (popWMinSet f Pz W θ).Nonempty)
    (hbddCpw : BddAbove ((fun θ ↦ infDist 0 (popWMinSet f Pz W θ)) '' Θ))
    (hCpw : popWCapacity f Pz W Θ ≤ Cpw)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz)
    (hMW : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hMθ : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hBW : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hBθ : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).2‖)
      ((Measure.pi fun _ ↦ Pz).prod PA)) :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk (negSwapObj f) Pz W (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA) := by
  have ⟨hLipNeg, hfIntNeg⟩ := negSwap_lip_and_int (Cpw := Cpw) hLip hfInt
  exact ⟨integrable_primalPopRisk_prod hL hW hPopMaxNe hbddCp hCp
      (fun w₁ hw₁ w₂ hw₂ θ₁ h₁ θ₂ h₂ z ↦ hLip w₁ hw₁ w₂ hw₂ θ₁ h₁.2 θ₂ h₂.2 z) hMW hBW
      fun w hw θ hθ ↦ hfInt w hw θ hθ.2,
    integrable_primalPopRisk_prod (alg := fun S ω ↦ ((alg S ω).2, (alg S ω).1)) hL hΘ
      (fun θ hθ ↦ by simpa only [popMaxSet_negSwapObj] using hPopMinNe θ hθ)
      (by simpa only [popMaxSet_negSwapObj] using hbddCpw)
      (by simpa only [popThetaCapacity_negSwapObj] using hCpw) hLipNeg hMθ hBθ hfIntNeg⟩

section Approx1
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]
  [MeasurableSpace Z] {Pz : Measure Z} {f : Hw → Hθ → Z → ℝ} {gθPop : Hw → Hθ → Hθ}
  {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P)
include hP

/-- **Lemma (`approximate1`, `Metric.tex:170-172`, `Appendix.tex:153-159`)**: for `s ≥ 1` steps of
projected gradient ascent on `r(w, ·)` from `P 0` with `0 < γ` and `γ * ℓθθ ≤ 1`:
1. `‖θ_s(w₁) - θ_s(w₂)‖ ≤ s * γ * ℓ * ‖w₁ - w₂‖`, 2. `r(w) - r(w, θ_s(w)) ≤ C_p^2 / (2 * γ * s)`. -/
theorem approximate1 {ℓ ℓθθ Cp γ : ℝ} {s : ℕ}
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1) (hs : 1 ≤ s)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) :
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ‖projAscentIter P (gθPop w₁) γ (P 0) s -
        projAscentIter P (gθPop w₂) γ (P 0) s‖ ≤ (s : ℝ) * γ * ℓ * ‖w₁ - w₂‖) ∧
    (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (projAscentIter P (gθPop w) γ (P 0) s) ≤
      Cp ^ 2 / (2 * γ * (s : ℝ))) :=
  ⟨fun w₁ hw₁ w₂ hw₂ ↦ (norm_projAscentIter_sub_le hP (hPopConc w₁ hw₁) (hPopSmooth w₁ hw₁) hγ.le
    (hγL.trans one_le_two) (fun θ hθ ↦ hPopGradW w₁ hw₁ w₂ hw₂ θ hθ) (hP.mem 0) s).trans_eq
    (mul_assoc _ _ _).symm, fun w hw ↦ apply_sub_projAscentIter_le_capacity_div hP (hPopConc w hw)
    (hPopSmooth w hw) hγ hγL hs (hPopNe w hw) ((le_csSup hbddCp ⟨w, hw, rfl⟩).trans hCp)
    fun _ hθ ↦ primalPopRisk_eq_of_mem_popMaxSet hθ⟩

/-- Specialization of `approximate1` at step size `γ = 1 / ℓθθ` (`Appendix.tex:156-157`). -/
theorem approximate1_inv {ℓ ℓθθ Cp : ℝ} {s : ℕ}
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hℓθθ : 0 < ℓθθ) (hs : 1 ≤ s) (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) :
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ‖projAscentIter P (gθPop w₁) (1 / ℓθθ) (P 0) s -
        projAscentIter P (gθPop w₂) (1 / ℓθθ) (P 0) s‖ ≤ (s : ℝ) * (ℓ / ℓθθ) * ‖w₁ - w₂‖) ∧
    (∀ w ∈ W, primalPopRisk f Pz Θ w -
        popRisk f Pz w (projAscentIter P (gθPop w) (1 / ℓθθ) (P 0) s) ≤
      ℓθθ * Cp ^ 2 / (2 * (s : ℝ))) := by
  have h := approximate1 hP hPopConc hPopSmooth hPopGradW (one_div_pos.mpr hℓθθ)
    (by rw [one_div_mul_cancel hℓθθ.ne']) hs hPopNe hbddCp hCp
  exact ⟨fun w₁ hw₁ w₂ hw₂ ↦ (h.1 w₁ hw₁ w₂ hw₂).trans_eq (by ring),
    fun w hw ↦ (h.2 w hw).trans_eq (by field_simp [hℓθθ.ne'])⟩

end Approx1

private lemma norm_toLp2_pair_sub_le {Hw Hθ : Type*} [NormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] {w₁ w₂ : Hw} {θ₁ θ₂ : Hθ} {κ : ℝ} (h : ‖θ₁ - θ₂‖ ≤ κ * ‖w₁ - w₂‖) :
    ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖ ≤ Real.sqrt (κ ^ 2 + 1) * ‖w₁ - w₂‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  simp only [← sq]; rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  change ‖w₁ - w₂‖ ^ 2 + ‖θ₁ - θ₂‖ ^ 2 ≤ _; nlinarith [sq_nonneg ‖w₁ - w₂‖]

/-- **Lemma (`virtual1`, `Appendix.tex:183-189`)**: the virtual algorithm `(w_S^A, θ_s(w_S^A))`
in `WithLp 2 (Hw × Hθ)` is `ε * √((s * γ * ℓ)^2 + 1)`-stable. -/
theorem virtual1 {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] [MeasurableSpace ΩA] {PA : Measure ΩA} {gθPop : Hw → Hθ → Hθ}
    {W : Set Hw} {P : Hθ → Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {ℓ γ ε : ℝ} {s : ℕ}
    (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hSens : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ‖projAscentIter P (gθPop w₁) γ (P 0) s -
        projAscentIter P (gθPop w₂) γ (P 0) s‖ ≤ (s : ℝ) * γ * ℓ * ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg) (hAlgMeasS : ∀ S, AEStronglyMeasurable (fun ω ↦ (alg S ω).1) PA)
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    IsStableMinAlg (ε * Real.sqrt (((s : ℝ) * γ * ℓ) ^ 2 + 1)) PA
      (fun S ω ↦ WithLp.toLp 2 ((alg S ω).1, projAscentIter P (gθPop (alg S ω).1) γ (P 0) s)) := by
  let θs w := projAscentIter P (gθPop w) γ (P 0) s; let M := Real.sqrt (((s : ℝ) * γ * ℓ) ^ 2 + 1)
  have hcont : ContinuousOn (fun w : Hw ↦ WithLp.toLp 2 (w, θs w)) W :=
    (WithLp.prod_continuous_toLp 2 Hw Hθ).continuousOn.comp (continuousOn_id.prodMk
      (continuousOn_of_norm_sub_le (abs_nonneg _) fun w hw w' hw' ↦ (hSens w hw w' hw').trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))) (mapsTo_univ _ _)
  refine isStableMinAlg_iff.mpr ⟨mul_nonneg hStab.1 (Real.sqrt_nonneg _), fun S S' hnb ↦ ?_⟩
  have hm (R : Fin n → Z) := aestronglyMeasurable_eval_of_continuousOn
    (fun w (_ : ΩA) ↦ WithLp.toLp 2 (w, θs w)) (hAlgMeasS R) (fun ω ↦ hW R ω)
    (fun _ _ ↦ aestronglyMeasurable_const) fun _ ↦ hcont
  have hPt (ω : ΩA) : ‖WithLp.toLp 2 ((alg S ω).1, θs (alg S ω).1) -
      WithLp.toLp 2 ((alg S' ω).1, θs (alg S' ω).1)‖ ≤ M * ‖(alg S ω).1 - (alg S' ω).1‖ :=
    norm_toLp2_pair_sub_le (hSens _ (hW S ω) _ (hW S' ω))
  have hmono := integral_mono (((hIntNorm S S' hnb).const_mul M).mono' ((hm S).sub (hm S')).norm
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hPt ω))
    ((hIntNorm S S' hnb).const_mul M) hPt
  rw [integral_const_mul] at hmono
  exact hmono.trans ((mul_le_mul_of_nonneg_left (hStab.2 S S' hnb).1 (Real.sqrt_nonneg _)).trans_eq
    (mul_comm _ _))

private lemma easy_gen_core {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {Θ : Set Hθ}
    {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {θbar : Hw → Hθ} {Cp M ε : ℝ} (hn : 1 ≤ n)
    (hM : 0 ≤ M) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hθbarMem : ∀ w ∈ W, θbar w ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hfLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ z, |f w₁ (θbar w₁) z - f w₂ (θbar w₂) z| ≤ M * ‖w₁ - w₂‖)
    (hStab : IsStableAlg ε PA alg)
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRiskMin (fun w z ↦ f w (θbar w) z) Pz PA (fun S ω ↦ (alg S ω).1)| ≤ ε * M ∧
    Integrable (fun p : (Fin n → Z) × ΩA ↦ popRisk f Pz (alg p.1 p.2).1 (θbar (alg p.1 p.2).1))
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun p : (Fin n → Z) × ΩA ↦ empRisk f p.1 (alg p.1 p.2).1 (θbar (alg p.1 p.2).1))
      ((Measure.pi fun _ ↦ Pz).prod PA) := by
  let w₀ := (alg (fun _ ↦ (nonempty_of_isProbabilityMeasure Pz).some)
    (nonempty_of_isProbabilityMeasure PA).some).1
  obtain ⟨hIntPop, hIntEmp⟩ := integrable_eval_prod_and_coord hM w₀ (hW _ _) hAlgMeasProd
    (fun p ↦ hW p.1 p.2) hAlgBound (fun w hw ↦ hfInt w hw _ (hθbarMem w hw)) hfLipW
  refine ⟨(thm_hardt hn hM hW hfLipW hStab.isStableMinAlg_fst hIntPop hIntEmp hIntNorm).trans_eq
    (mul_comm _ _), by simpa only [popRisk_def] using hIntPop.integral_prod_left,
    by simpa only [empRisk_def] using
      (integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul (n : ℝ)⁻¹⟩

section NCCMain
variable {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
  [InnerProductSpace ℝ Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z}
  [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ}
  {gθPop : Hw → Hθ → Hθ} {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ} {n : ℕ}
  {alg : (Fin n → Z) → ΩA → Hw × Hθ}

omit [NormedAddCommGroup Hw] [IsProbabilityMeasure Pz] in
private lemma ncc_mem {ℓθθ Cp : ℝ} (hP : TauCeti.IsConvexProj Θ P)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) {γ : ℝ} (hγ : 0 ≤ γ) (hγL : γ * ℓθθ ≤ 2) (s : ℕ)
    {w : Hw} (hw : w ∈ W) :
    projAscentIter P (gθPop w) γ (P 0) s ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ :=
  projAscentIter_mem_closedBall_capacity hP (hPopConc w hw) (hPopSmooth w hw) hγ hγL
    (hPopNe w hw) ((le_csSup hbddCp ⟨w, hw, rfl⟩).trans hCp) s

private lemma easy_gen1_aux {ℓ ℓθθ Cp L γ ε : ℝ} {s : ℕ} (hn : 1 ≤ n)
    (hP : TauCeti.IsConvexProj Θ P) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1) (hs : 1 ≤ s)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S', Neighboring S S' → Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    let θbar w := projAscentIter P (gθPop w) γ (P 0) s
    (∀ w ∈ W, θbar w ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ) ∧
    (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (θbar w) ≤ Cp ^ 2 / (2 * γ * (s : ℝ))) ∧
    |genErrPrimalRiskMin (fun w z ↦ f w (θbar w) z) Pz PA (fun S ω ↦ (alg S ω).1)| ≤
      ε * (L * ((s : ℝ) * γ * ℓ + 1)) ∧
    Integrable (fun p : (Fin n → Z) × ΩA ↦ popRisk f Pz (alg p.1 p.2).1 (θbar (alg p.1 p.2).1))
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun p : (Fin n → Z) × ΩA ↦ empRisk f p.1 (alg p.1 p.2).1 (θbar (alg p.1 p.2).1))
      ((Measure.pi fun _ ↦ Pz).prod PA) := by
  intro θbar
  have happrox := approximate1 hP hPopConc hPopSmooth hPopGradW hγ hγL hs hPopNe hbddCp hCp
  have hmem : ∀ w ∈ W, θbar w ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ := fun w hw ↦
    ncc_mem hP hPopConc hPopSmooth hPopNe hbddCp hCp hγ.le (hγL.trans one_le_two) s hw
  have hc := easy_gen_core (M := L * ((s : ℝ) * γ * ℓ + 1)) hn (mul_nonneg hL (by positivity)) hW
    hmem hfInt (fun w₁ hw₁ w₂ hw₂ z ↦
      ((hLip w₁ hw₁ w₂ hw₂ _ (hmem w₁ hw₁) _ (hmem w₂ hw₂) z).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl (happrox.1 w₁ hw₁ w₂ hw₂)) hL)).trans_eq
        (by ring)) hStab hAlgMeasProd hAlgBound hIntNorm
  exact ⟨hmem, happrox.2, hc.1, hc.2.1, hc.2.2⟩

/-- **Lemma (`easy-generalization1`, additive Lipschitz form, `Appendix.tex:191-199`)**:
`|E_S E_A [r(w_S^A, θ_s(w_S^A)) - r_S(w_S^A, θ_s(w_S^A))]| ≤ ε * L * (s * γ * ℓ + 1)`. -/
theorem easy_generalization1 {ℓ ℓθθ Cp L γ ε : ℝ} {s : ℕ} (hn : 1 ≤ n)
    (hP : TauCeti.IsConvexProj Θ P) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1) (hs : 1 ≤ s)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRiskMin (fun w z ↦ f w (projAscentIter P (gθPop w) γ (P 0) s) z) Pz PA
        (fun S ω ↦ (alg S ω).1)| ≤ ε * L * ((s : ℝ) * γ * ℓ + 1) :=
  (easy_gen1_aux hn hP hℓ hL hW hPopConc hPopSmooth hPopGradW hγ hγL hs hPopNe hbddCp hCp hLip
    hStab hfInt hAlgMeasProd hAlgBound hIntNorm).2.2.1.trans_eq (by ring)

/-- **Lemma (`easy-generalization1`, Euclidean product form, `Appendix.tex:191-199`)**: when
`f(·, ·; z)` is `L`-Lipschitz in `WithLp 2 (Hw × Hθ)`,
`|E_S E_A [r(w_S^A, θ_s(w_S^A)) - r_S(w_S^A, θ_s(w_S^A))]| ≤ ε * L * √((s * γ * ℓ)^2 + 1)`. -/
theorem easy_generalization1_sqrt {ℓ ℓθθ Cp L γ ε : ℝ} {s : ℕ} (hn : 1 ≤ n)
    (hP : TauCeti.IsConvexProj Θ P) (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1) (hs : 1 ≤ s)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip2 : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hStab : IsStableAlg ε PA alg)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) :
    |genErrPrimalRiskMin (fun w z ↦ f w (projAscentIter P (gθPop w) γ (P 0) s) z) Pz PA
        (fun S ω ↦ (alg S ω).1)| ≤ ε * L * Real.sqrt (((s : ℝ) * γ * ℓ) ^ 2 + 1) := by
  have happrox := approximate1 hP hPopConc hPopSmooth hPopGradW hγ hγL hs hPopNe hbddCp hCp
  have hmem : ∀ w ∈ W,
      projAscentIter P (gθPop w) γ (P 0) s ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ :=
    fun w hw ↦ ncc_mem hP hPopConc hPopSmooth hPopNe hbddCp hCp hγ.le (hγL.trans one_le_two) s hw
  refine (easy_gen_core hn (mul_nonneg hL (Real.sqrt_nonneg _)) hW hmem hfInt
    (fun w₁ hw₁ w₂ hw₂ z ↦ ((hLip2 w₁ hw₁ w₂ hw₂ _ (hmem w₁ hw₁) _ (hmem w₂ hw₂) z).trans
      (mul_le_mul_of_nonneg_left (norm_toLp2_pair_sub_le (happrox.1 w₁ hw₁ w₂ hw₂)) hL)).trans_eq
      (by ring)) hStab hAlgMeasProd hAlgBound hIntNorm).1.trans_eq (by ring)

/-- **Lemma (`main1`, `Metric.tex:170-172`, `Appendix.tex:201-212`)**: for any `ε`-stable algorithm
`alg` on a nonconvex–concave minimax problem with capacity `C_p`,
`ζ_{gen}^P(A) ≤ √(4 L ℓ C_p^2) √ε + ε L`. -/
theorem lemma_main1 {ℓ ℓθθ Cp L ε : ℝ} (hn : 1 ≤ n) (hP : TauCeti.IsConvexProj Θ P) (hℓ : 0 ≤ ℓ)
    (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hBddEmp : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA)
    (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA)) :
    genErrPrimalRisk f Pz Θ PA alg ≤ Real.sqrt (4 * L * ℓ * Cp ^ 2) * Real.sqrt ε + ε * L := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz; have hε := hStab.1
  have hIntPopP := integrable_primalPopRisk_prod hL hW hPopNe hbddCp hCp hLip hAlgMeasProd
    hAlgBound hfInt
  have hbound : ∀ η > 0,
      genErrPrimalRisk f Pz Θ PA alg ≤ η * (ε * L * ℓ) + (Cp ^ 2 / 2) / η + ε * L := by
    intro η hη; obtain ⟨hs, hγpos, hγL, hsγ⟩ := chooseAscentSteps_spec ℓθθ hη
    set s := (chooseAscentSteps ℓθθ η).1; set γ := (chooseAscentSteps ℓθθ η).2
    let θbar w := projAscentIter P (gθPop w) γ (P 0) s
    obtain ⟨hmem, hopt, heasy, hIntPopBar, hIntEmpBar⟩ := easy_gen1_aux hn hP hℓ hL hW hPopConc
      hPopSmooth hPopGradW hγpos hγL hs hPopNe hbddCp hCp hLip hStab hfInt hAlgMeasProd
      hAlgBound hIntNorm
    have hGenEq : genErrPrimalRisk f Pz Θ PA alg = ∫ p, (primalPopRisk f Pz Θ (alg p.1 p.2).1 -
        primalEmpRisk f Θ p.1 (alg p.1 p.2).1) ∂(PS.prod PA) := by
      rw [genErrPrimalRisk_def]; exact (integral_prod _ (hIntPopP.sub hIntEmpRisk)).symm
    have hMinEq : genErrPrimalRiskMin (fun w z ↦ f w (θbar w) z) Pz PA (fun S ω ↦ (alg S ω).1) =
        ∫ p, (popRisk f Pz (alg p.1 p.2).1 (θbar (alg p.1 p.2).1) -
          empRisk f p.1 (alg p.1 p.2).1 (θbar (alg p.1 p.2).1)) ∂(PS.prod PA) := by
      rw [genErrPrimalRiskMin_def]
      simpa only [Pi.sub_apply, popRiskMin_apply, popRisk_def, empRiskMin_apply, empRisk_def] using
        (integral_prod _ (hIntPopBar.sub hIntEmpBar)).symm
    have hmono := integral_mono (hIntPopP.sub hIntEmpRisk)
      ((hIntPopBar.sub hIntEmpBar).add (integrable_const (Cp ^ 2 / (2 * γ * s)))) fun p ↦ by
      have := hopt (alg p.1 p.2).1 (hW p.1 p.2)
      have hemp : empRisk f p.1 (alg p.1 p.2).1 (θbar (alg p.1 p.2).1) ≤
          primalEmpRisk f Θ p.1 (alg p.1 p.2).1 := by
        rw [primalEmpRisk_def]
        exact le_csSup (hBddEmp p.1 _ (hW p.1 p.2)) ⟨_, (hmem _ (hW p.1 p.2)).2, rfl⟩
      simp only [Pi.sub_apply, Pi.add_apply]; linarith
    have hadd := integral_add (hIntPopBar.sub hIntEmpBar) (integrable_const (Cp ^ 2 / (2 * γ * s)))
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hadd hmono
    rw [hadd, ← hGenEq, ← hMinEq] at hmono
    refine (hmono.trans (add_le_add ((le_abs_self _).trans heasy) le_rfl)).trans_eq ?_
    rw [show ε * (L * ((s : ℝ) * γ * ℓ + 1)) + Cp ^ 2 / (2 * γ * (s : ℝ)) =
      ((s : ℝ) * γ) * (ε * L * ℓ) + Cp ^ 2 / (2 * ((s : ℝ) * γ)) + ε * L by ring, hsγ]; ring
  have hmain := le_of_forall_pos_mul_add_div (mul_nonneg (mul_nonneg hε hL) hℓ) (by positivity)
    hbound
  have hsq : Real.sqrt (4 * (ε * L * ℓ) * (Cp ^ 2 / 2)) ≤
      Real.sqrt (4 * L * ℓ * Cp ^ 2) * Real.sqrt ε := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 4 * L * ℓ * Cp ^ 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (mul_nonneg hε hL) hℓ, sq_nonneg Cp])
  linarith

end NCCMain

end NonconvexConcavePrimalRisk

section PrimalMinErrorAndGap

section MinGap
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]

private lemma aestronglyMeasurable_projAscentIter [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {Θ : Set Hθ}
    {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P) {n : ℕ} (w : Hw) {ℓθθ γ : ℝ} (hℓ : 0 ≤ ℓθθ)
    (hSmooth : ∀ z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f w θ z) (fun θ ↦ gθ w θ z))
    (hgMeas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun z ↦ gθ w θ z) Pz) (s : ℕ) :
    AEStronglyMeasurable (fun S : Fin n → Z ↦ projAscentIter P (empGradθ gθ S w) γ (P 0) s)
      (Measure.pi fun _ ↦ Pz) := by
  induction s with
  | zero => simp only [projAscentIter_zero]; exact aestronglyMeasurable_const
  | succ s ih =>
    simp_rw [projAscentIter_succ, projAscentStep_apply]
    refine aestronglyMeasurable_eval_of_continuousOn
      (fun (θ : Hθ) (S : Fin n → Z) ↦ P (θ + γ • empGradθ gθ S w θ)) ih
      (fun S ↦ projAscentIter_mem hP _ γ (hP.mem 0) s)
      (fun θ hθ ↦ hP.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_const.add
          ((aestronglyMeasurable_empAvg (gθ w θ) (hgMeas θ hθ)).const_smul γ)))
      fun S ↦ (hP.continuous.comp (continuous_id.add (continuous_const.smul
        ((lipschitzWith_iff_dist_le_mul (K := Real.toNNReal ℓθθ)).mpr fun θ₁ θ₂ ↦ by
          simpa only [dist_eq_norm, Real.coe_toNNReal ℓθθ hℓ] using
            (hasLipschitzGrad_empRisk_snd S w hℓ fun i ↦
              hSmooth (S i)).lipschitz θ₁ θ₂).continuous))).continuousOn

section
variable {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ}
  (hP : TauCeti.IsConvexProj Θ P) {n : ℕ} {wStar : Hw} (hwStar : wStar ∈ W)
include hP hwStar

/-- **Lemma (`approximate2`, `Appendix.tex:238-264`)**: for `s ≥ 1` steps of projected gradient
ascent on `r_S(w^*, ·)` from `P 0` with `0 < γ` and `γ * ℓθθ ≤ 1`:
1. `‖θtilde S - θtilde S'‖ ≤ 2 * s * γ * L_θ^* / n`,
2. `r_S(w^*) - r_S(w^*, θtilde S) ≤ C_e^2 / (2 * γ * s)`. -/
theorem approximate2 {ℓθθ Ce LθStar γ : ℝ} {s : ℕ} (hℓ : 0 ≤ ℓθθ)
    (hConc : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmooth : ∀ z : Z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hGradθ : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar) (hγ : 0 < γ) (hγL : γ * ℓθθ ≤ 1)
    (hs : 1 ≤ s) (hEmpNe : ∀ S : Fin n → Z, (empMaxSet f Θ S wStar).Nonempty)
    (hbddCe : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce) :
    (∀ S S' : Fin n → Z, Neighboring S S' →
        ‖projAscentIter P (empGradθ gθ S wStar) γ (P 0) s -
          projAscentIter P (empGradθ gθ S' wStar) γ (P 0) s‖ ≤
        2 * (s : ℝ) * γ * LθStar / (n : ℝ)) ∧
    (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar -
        empRisk f S wStar (projAscentIter P (empGradθ gθ S wStar) γ (P 0) s) ≤
      Ce ^ 2 / (2 * γ * (s : ℝ))) := by
  refine ⟨fun S S' ⟨i₀, hi₀⟩ ↦ ?_, fun S ↦ apply_sub_projAscentIter_le_capacity_div hP
    (concaveOn_empRisk S wStar convex_univ fun i ↦ hConc (S i))
    (hasLipschitzGrad_empRisk_snd S wStar hℓ fun i ↦ hSmooth (S i)) hγ hγL hs (hEmpNe S)
    ((le_csSup hbddCe ⟨(S, wStar), ⟨mem_univ S, hwStar⟩, rfl⟩).trans hCe)
    fun _ hθ ↦ primalEmpRisk_eq_of_mem_empMaxSet hθ⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i₀)
  have hgradDiff : ∀ θ ∈ Θ,
      ‖empGradθ gθ S wStar θ - empGradθ gθ S' wStar θ‖ ≤ 2 * LθStar / (n : ℝ) := fun θ hθ ↦ by
    rw [empGradθ_apply, empGradθ_apply, ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single
      i₀ (fun j _ hj ↦ by rw [hi₀ j hj, sub_self]) (fun h ↦ absurd (Finset.mem_univ i₀) h),
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hdiff : ‖gθ wStar θ (S i₀) - gθ wStar θ (S' i₀)‖ ≤ 2 * LθStar :=
      (norm_sub_le _ _).trans (by linarith [hGradθ θ hθ (S i₀), hGradθ θ hθ (S' i₀)])
    exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  exact (norm_projAscentIter_sub_le hP (concaveOn_empRisk S wStar convex_univ fun i ↦ hConc (S i))
    (hasLipschitzGrad_empRisk_snd S wStar hℓ fun i ↦ hSmooth (S i)) hγ.le (hγL.trans one_le_two)
    hgradDiff (hP.mem 0) s).trans_eq (by ring)

/-- Specialization of `approximate2` at step size `γ = 1 / ℓθθ` (`Appendix.tex:241-242`). -/
theorem approximate2_inv {ℓθθ Ce LθStar : ℝ} {s : ℕ} (hℓθθ : 0 < ℓθθ)
    (hConc : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmooth : ∀ z : Z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hGradθ : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar) (hs : 1 ≤ s)
    (hEmpNe : ∀ S : Fin n → Z, (empMaxSet f Θ S wStar).Nonempty)
    (hbddCe : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce) :
    (∀ S S' : Fin n → Z, Neighboring S S' →
        ‖projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s -
          projAscentIter P (empGradθ gθ S' wStar) (1 / ℓθθ) (P 0) s‖ ≤
        2 * (s : ℝ) * LθStar / ((n : ℝ) * ℓθθ)) ∧
    (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar -
        empRisk f S wStar (projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s) ≤
      ℓθθ * Ce ^ 2 / (2 * (s : ℝ))) := by
  have h := approximate2 hP hwStar hℓθθ.le hConc hSmooth hGradθ (one_div_pos.mpr hℓθθ)
    (by rw [one_div_mul_cancel hℓθθ.ne']) hs hEmpNe hbddCe hCe
  exact ⟨fun S S' hnb ↦ (h.1 S S' hnb).trans_eq (by field_simp [hℓθθ.ne']),
    fun S ↦ (h.2 S).trans_eq (by field_simp [hℓθθ.ne'])⟩

end

/-- **Lemma 13 (`virtual2`, `Appendix.tex:265-270`, repaired)**: the virtual algorithm
`\tilde{A}(S) = (w^*, \tilde{\theta}_S)` with `s` steps of projected gradient ascent at step size
`1 / ℓθθ` is `2 * s * L_θ^* / (n * ℓθθ)`-stable under `IsStableAlg` (correcting the squared
`(L_θ^*)^2` typo in `Appendix.tex:269`; see `not_virtual2_stable_sq`). -/
theorem virtual2 [SeminormedAddCommGroup Hw] {ΩA : Type*} [MeasurableSpace ΩA] {PA : Measure ΩA}
    [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {Θ : Set Hθ}
    {P : Hθ → Hθ} {n s : ℕ} {wStar : Hw} {ℓθθ LθStar : ℝ} (hP : TauCeti.IsConvexProj Θ P)
    (hℓθθ : 0 < ℓθθ) (hLθ : 0 ≤ LθStar)
    (hConc : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmooth : ∀ z : Z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hGradθ : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar) :
    IsStableAlg (2 * (s : ℝ) * LθStar / ((n : ℝ) * ℓθθ)) PA
      (fun (S : Fin n → Z) _ ↦ (wStar, projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s)) :=
  isStableAlg_iff.mpr ⟨by positivity, fun S S' ⟨i₀, hi₀⟩ ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i₀)
    have hgradDiff : ∀ θ ∈ Θ,
        ‖empGradθ gθ S wStar θ - empGradθ gθ S' wStar θ‖ ≤ 2 * LθStar / (n : ℝ) := fun θ hθ ↦ by
      rw [empGradθ_apply, empGradθ_apply, ← smul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hi₀ j hj, sub_self])
          (fun h ↦ absurd (Finset.mem_univ i₀) h),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      have hdiff : ‖gθ wStar θ (S i₀) - gθ wStar θ (S' i₀)‖ ≤ 2 * LθStar :=
        (norm_sub_le _ _).trans (by linarith [hGradθ θ hθ (S i₀), hGradθ θ hθ (S' i₀)])
      exact (mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
    have hbd : ‖projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s -
          projAscentIter P (empGradθ gθ S' wStar) (1 / ℓθθ) (P 0) s‖ ≤
        2 * (s : ℝ) * LθStar / ((n : ℝ) * ℓθθ) :=
      (norm_projAscentIter_sub_le hP
        (concaveOn_empRisk S wStar convex_univ fun i ↦ hConc (S i))
        (hasLipschitzGrad_empRisk_snd S wStar hℓθθ.le fun i ↦ hSmooth (S i))
        (one_div_pos.mpr hℓθθ).le (by rw [one_div_mul_cancel hℓθθ.ne']; exact one_le_two)
        hgradDiff (hP.mem 0) s).trans_eq (by field_simp [hℓθθ.ne'])
    simp only [sub_self, norm_zero, integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact ⟨by positivity, hbd⟩⟩

/-- **Equation (`\eqref{tildeoriginal}`, `Appendix.tex:271-274`)**: applying Hardt–Recht–Singer
(`thm_hardt`) to the virtual algorithm `\tilde{A}` of `virtual2` yields
`|E_S[r_S(w^*, \tilde{\theta}_S) - r(w^*, \tilde{\theta}_S)]| ≤ 2 * s * (L_θ^*)^2 / (n * ℓθθ)`. -/
theorem tildeoriginal [SeminormedAddCommGroup Hw] [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ}
    {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ} {n s : ℕ} {wStar : Hw} {ℓθθ Ce LθStar : ℝ}
    (hn : 1 ≤ n) (hwStar : wStar ∈ W) (hP : TauCeti.IsConvexProj Θ P) (hℓθθ : 0 < ℓθθ)
    (hConc : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmooth : ∀ z : Z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hgMeas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun z ↦ gθ wStar θ z) Pz)
    (hLipθ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖)
    (hGradθ : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar)
    (hfInt : ∀ θ ∈ Θ, Integrable (f wStar θ) Pz)
    (hEmpNe : ∀ S : Fin n → Z, (empMaxSet f Θ S wStar).Nonempty)
    (hbddCe : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce) :
    let θtilde (S : Fin n → Z) := projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s
    |∫ S : Fin n → Z, (empRisk f S wStar (θtilde S) - popRisk f Pz wStar (θtilde S))
        ∂(Measure.pi fun _ : Fin n ↦ Pz)| ≤
      2 * (s : ℝ) * LθStar ^ 2 / ((n : ℝ) * ℓθθ) := by
  intro θtilde
  let PS := Measure.pi fun _ : Fin n ↦ Pz; let PA : Measure Unit := Measure.dirac ()
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Pz
  have hLθnn : 0 ≤ LθStar := (norm_nonneg (gθ wStar (P 0) z₀)).trans (hGradθ (P 0) (hP.mem 0) z₀)
  have hθMem : ∀ S, θtilde S ∈ Θ := fun S ↦ projAscentIter_mem hP _ (1 / ℓθθ) (hP.mem 0) s
  have hθBall : ∀ S, θtilde S ∈ closedBall (0 : Hθ) (2 * Ce + 1) ∩ Θ := fun S ↦
    projAscentIter_mem_closedBall_capacity hP
      (concaveOn_empRisk S wStar convex_univ fun i ↦ hConc (S i))
      (hasLipschitzGrad_empRisk_snd S wStar hℓθθ.le fun i ↦ hSmooth (S i))
      (one_div_pos.mpr hℓθθ).le (by rw [one_div_mul_cancel hℓθθ.ne']; exact one_le_two)
      (hEmpNe S) ((le_csSup hbddCe ⟨(S, wStar), ⟨mem_univ S, hwStar⟩, rfl⟩).trans hCe) s
  have hθMeas : AEStronglyMeasurable θtilde PS :=
    aestronglyMeasurable_projAscentIter hP wStar hℓθθ.le hSmooth hgMeas s
  have hqmp := Measure.quasiMeasurePreserving_fst (μ := PS) (ν := PA)
  have huBound : Integrable (fun p : (Fin n → Z) × Unit ↦ ‖θtilde p.1‖) (PS.prod PA) :=
    (integrable_const (2 * Ce + 1)).mono' (hθMeas.comp_quasiMeasurePreserving hqmp).norm
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs, abs_norm, mem_closedBall, dist_zero_right] using
          (hθBall p.1).1)
  obtain ⟨hIntPop, hIntEmp⟩ := integrable_eval_prod_and_coord hLθnn (P 0) (hP.mem 0)
    (hθMeas.comp_quasiMeasurePreserving hqmp) (fun p ↦ hθMem p.1) huBound hfInt hLipθ
  have hVirt := virtual2 (PA := PA) (n := n) (s := s) hP hℓθθ hLθnn hConc hSmooth hGradθ
  have hStab : IsStableMinAlg (2 * (s : ℝ) * LθStar / ((n : ℝ) * ℓθθ)) PA (fun S _ ↦ θtilde S) :=
    isStableMinAlg_iff.mpr ⟨hVirt.1, fun S S' hnb ↦ (hVirt.2 S S' hnb).2⟩
  have hhardt := thm_hardt hn hLθnn (fun S _ ↦ hθMem S) hLipθ hStab hIntPop hIntEmp
    fun _ _ _ ↦ integrable_const _
  have hneg : ∫ S, (empRisk f S wStar (θtilde S) - popRisk f Pz wStar (θtilde S)) ∂PS =
      -genErrPrimalRiskMin (fun θ z ↦ f wStar θ z) Pz PA (fun S _ ↦ θtilde S) := by
    rw [genErrPrimalRiskMin_def, ← integral_neg]; congr 1; ext S
    rw [integral_dirac, popRiskMin_apply, popRisk_def, empRiskMin_apply, empRisk_def]; ring
  rw [hneg, abs_neg]
  exact hhardt.trans_eq (by ring)

/-- **Errata witness for Lemma 13 (`Appendix.tex:268-270`)**: the literal claim
`ε_sta(\tilde{A}) = 2 * s * (L_θ^*)^2 / (n * ℓθθ)` fails under `IsStableAlg` (e.g. for
`f(w, θ; z) = ±(1/2) * θ` on `Θ = [-1, 1]` with `L_θ^* = 1/2, ℓθθ = 1, s = n = 1`, where
`‖\tilde{θ}_S - \tilde{θ}_{S'}‖ = 1 > 1/2 = 2 * s * (L_θ^*)^2 / (n * ℓθθ)`). -/
theorem not_virtual2_stable_sq : ∃ (f : ℝ → ℝ → Bool → ℝ) (gθ : ℝ → ℝ → Bool → ℝ)
    (W Θ : Set ℝ) (P : ℝ → ℝ) (wStar ℓθθ Ce LθStar : ℝ) (n s : ℕ),
    1 ≤ n ∧ 1 ≤ s ∧ 0 < ℓθθ ∧ 0 ≤ LθStar ∧ wStar ∈ W ∧ TauCeti.IsConvexProj Θ P ∧
    (∀ z : Bool, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z)) ∧
    (∀ z : Bool, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z)) ∧
    (∀ θ ∈ Θ, ∀ z : Bool, ‖gθ wStar θ z‖ ≤ LθStar) ∧
    (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Bool, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖) ∧
    (∀ S : Fin n → Bool, (empMaxSet f Θ S wStar).Nonempty) ∧
    BddAbove ((fun p : (Fin n → Bool) × ℝ ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)) ∧
    empThetaCapacity f W Θ n ≤ Ce ∧
    ¬ IsStableAlg (2 * (s : ℝ) * LθStar ^ 2 / ((n : ℝ) * ℓθθ)) (Measure.dirac ())
      (fun (S : Fin n → Bool) _ ↦
        (wStar, projAscentIter P (empGradθ gθ S wStar) (1 / ℓθθ) (P 0) s)) := by
  let c : Bool → ℝ := fun z ↦ if z then (1 / 2 : ℝ) else -(1 / 2)
  let f : ℝ → ℝ → Bool → ℝ := fun _ θ z ↦ c z * θ
  let gθ : ℝ → ℝ → Bool → ℝ := fun _ _ z ↦ c z
  let W : Set ℝ := {0}; let Θ : Set ℝ := Set.Icc (-1) 1
  let P : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hP : TauCeti.IsConvexProj Θ P := by
    rw [TauCeti.isConvexProj_iff]; intro z
    refine ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
    simp only [RCLike.inner_apply, conj_trivial, P]; rcases lt_or_ge z (-1) with h | h
    · rw [min_eq_right (h.le.trans (by norm_num)), max_eq_left h.le]; nlinarith [hy.1]
    rcases le_or_gt z 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h, sub_self, mul_zero]
    · rw [min_eq_left h'.le, max_eq_right (by norm_num)]; nlinarith [hy.2]
  have hempMax (S : Fin 1 → Bool) :
      (if S 0 then (1 : ℝ) else -1) ∈ empMaxSet f Θ S 0 := by
    refine ⟨by split_ifs <;> norm_num [Θ], fun θ hθ ↦ ?_⟩
    simp only [empRisk_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, f, c]
    cases S 0 <;> simp <;> linarith [hθ.1, hθ.2]
  have hinfLe (S : Fin 1 → Bool) (w : ℝ) : infDist (0 : ℝ) (empMaxSet f Θ S w) ≤ 1 := by
    have hmem : (if S 0 then (1 : ℝ) else -1) ∈ empMaxSet f Θ S w := by
      simpa [mem_empMaxSet_iff, isMaxOn_iff, empRisk_def, f] using hempMax S
    exact (infDist_le_dist_of_mem hmem).trans (by split_ifs <;> norm_num [Real.dist_eq])
  refine ⟨f, gθ, W, Θ, P, 0, 1, 1, 1 / 2, 1, 1, le_rfl, le_rfl, zero_lt_one, by norm_num, rfl, hP,
    fun z ↦ ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq (by
      dsimp only [f]; simp only [smul_eq_mul]; ring)⟩,
    fun z ↦ ⟨zero_le_one, fun θ ↦ ((hasFDerivAt_id θ).const_mul (c z)).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp [gθ, innerSL_apply_apply]; ring),
      fun _ _ ↦ by simp [gθ]⟩,
    fun _ _ z ↦ by cases z <;> norm_num [gθ, c],
    fun θ₁ _ θ₂ _ z ↦ by
      dsimp only [f]; rw [← mul_sub, abs_mul, Real.norm_eq_abs]
      cases z <;> norm_num [c],
    fun S ↦ ⟨_, hempMax S⟩,
    ⟨1, by rintro _ ⟨⟨S, w⟩, _, rfl⟩; exact hinfLe S w⟩,
    csSup_le ⟨infDist 0 (empMaxSet f Θ (fun _ ↦ true) 0), (fun _ ↦ true, 0),
      ⟨mem_univ _, rfl⟩, rfl⟩ (by rintro _ ⟨⟨S, w⟩, _, rfl⟩; exact hinfLe S w), ?_⟩
  intro hStab
  let S : Fin 1 → Bool := fun _ ↦ true; let S' : Fin 1 → Bool := fun _ ↦ false
  have hnb : Neighboring S S' := ⟨0, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩
  have hbd := (hStab.2 S S' hnb).2
  have hS : projAscentIter P (empGradθ gθ S 0) (1 / (1 : ℝ)) (P 0) 1 = 1 / 2 := by
    simp [projAscentIter_succ, projAscentStep_apply, empGradθ_apply, gθ, c, S, P]; norm_num
  have hS' : projAscentIter P (empGradθ gθ S' 0) (1 / (1 : ℝ)) (P 0) 1 = -(1 / 2) := by
    simp [projAscentIter_succ, projAscentStep_apply, empGradθ_apply, gθ, c, S', P]; norm_num
  simp only [integral_dirac, hS, hS'] at hbd
  norm_num at hbd

/-- **Lemma (`min-gap`, `Appendix.tex:227-291`)**:
`E_S[inf_{w ∈ W} r_S(w) - inf_{w ∈ W} r(w)] ≤ 4 L_θ^* C_e / √n`. -/
theorem lemma_min_gap [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ}
    {n : ℕ} {wStar : Hw} {ℓθθ Ce LθStar : ℝ} (hn : 1 ≤ n) (hwStar : wStar ∈ W)
    (hwStarMin : IsMinOn (primalPopRisk f Pz Θ) W wStar) (hP : TauCeti.IsConvexProj Θ P)
    (hℓθθ : 0 ≤ ℓθθ) (hConc : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmooth : ∀ z : Z, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hgMeas : ∀ θ ∈ Θ, AEStronglyMeasurable (fun z ↦ gθ wStar θ z) Pz)
    (hLipθ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖)
    (hGradθ : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar)
    (hfInt : ∀ θ ∈ Θ, Integrable (f wStar θ) Pz)
    (hPopBdd : BddAbove ((fun θ ↦ popRisk f Pz wStar θ) '' Θ))
    (hEmpNe : ∀ S : Fin n → Z, (empMaxSet f Θ S wStar).Nonempty)
    (hbddCe : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce)
    (hBddW : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ S '' W))
    (hIntInfEmp : Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W))
      (Measure.pi fun _ ↦ Pz)) :
    ∫ S : Fin n → Z, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
      ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤ 4 * LθStar * Ce / Real.sqrt (n : ℝ) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz; let PA : Measure Unit := Measure.dirac ()
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Pz
  have hLθnn : 0 ≤ LθStar := (norm_nonneg (gθ wStar (P 0) z₀)).trans (hGradθ (P 0) (hP.mem 0) z₀)
  have hCenn : 0 ≤ Ce := infDist_nonneg.trans
    ((le_csSup hbddCe ⟨(fun _ ↦ z₀, wStar), ⟨mem_univ _, hwStar⟩, rfl⟩).trans hCe)
  have hpopInfEq : sInf (primalPopRisk f Pz Θ '' W) = primalPopRisk f Pz Θ wStar :=
    IsLeast.csInf_eq ⟨⟨wStar, hwStar, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hwStarMin hw⟩
  have hbound : ∀ η > 0,
      ∫ S, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) ∂PS ≤
        η * (2 * LθStar ^ 2 / (n : ℝ)) + (Ce ^ 2 / 2) / η + 0 := by
    intro η hη; obtain ⟨hs, hγpos, hγL, hsγ⟩ := chooseAscentSteps_spec ℓθθ hη
    set s := (chooseAscentSteps ℓθθ η).1; set γ := (chooseAscentSteps ℓθθ η).2
    let θtilde (S : Fin n → Z) := projAscentIter P (empGradθ gθ S wStar) γ (P 0) s
    have happrox := approximate2 hP hwStar hℓθθ hConc hSmooth hGradθ hγpos hγL hs hEmpNe hbddCe hCe
    have hθMem : ∀ S, θtilde S ∈ Θ := fun S ↦ projAscentIter_mem hP _ γ (hP.mem 0) s
    have hθBall : ∀ S, θtilde S ∈ closedBall (0 : Hθ) (2 * Ce + 1) ∩ Θ := fun S ↦
      projAscentIter_mem_closedBall_capacity hP
        (concaveOn_empRisk S wStar convex_univ fun i ↦ hConc (S i))
        (hasLipschitzGrad_empRisk_snd S wStar hℓθθ fun i ↦ hSmooth (S i)) hγpos.le
        (hγL.trans one_le_two) (hEmpNe S)
        ((le_csSup hbddCe ⟨(S, wStar), ⟨mem_univ S, hwStar⟩, rfl⟩).trans hCe) s
    have hθMeas : AEStronglyMeasurable θtilde PS :=
      aestronglyMeasurable_projAscentIter hP wStar hℓθθ hSmooth hgMeas s
    have hqmp := Measure.quasiMeasurePreserving_fst (μ := PS) (ν := PA)
    have huBound : Integrable (fun p : (Fin n → Z) × Unit ↦ ‖θtilde p.1‖) (PS.prod PA) :=
      (integrable_const (2 * Ce + 1)).mono' (hθMeas.comp_quasiMeasurePreserving hqmp).norm
        (Eventually.of_forall fun p ↦ by
          simpa only [Real.norm_eq_abs, abs_norm, mem_closedBall, dist_zero_right] using
            (hθBall p.1).1)
    obtain ⟨hIntPop, hIntEmp⟩ := integrable_eval_prod_and_coord hLθnn (P 0) (hP.mem 0)
      (hθMeas.comp_quasiMeasurePreserving hqmp) (fun p ↦ hθMem p.1) huBound hfInt hLipθ
    have hStab : IsStableMinAlg (2 * η * LθStar / (n : ℝ)) PA (fun S _ ↦ θtilde S) :=
      isStableMinAlg_iff.mpr ⟨by positivity, fun S S' hnb ↦ by
        simpa only [PA, integral_dirac] using (happrox.1 S S' hnb).trans_eq
          (by rw [show 2 * (s : ℝ) * γ * LθStar / n = 2 * ((s : ℝ) * γ) * LθStar / n by ring,
            hsγ])⟩
    have hhardt := thm_hardt hn hLθnn (fun S _ ↦ hθMem S) hLipθ hStab hIntPop hIntEmp
      fun _ _ _ ↦ integrable_const _
    have hPopθInt : Integrable (fun S ↦ popRisk f Pz wStar (θtilde S)) PS := by
      simpa only [Function.comp_def, popRisk_def] using
        (measurePreserving_prodMk_dirac PS).integrable_comp_of_integrable hIntPop.integral_prod_left
    have hEmpθInt : Integrable (fun S ↦ empRisk f S wStar (θtilde S)) PS := by
      simpa only [Function.comp_def, empRisk_def] using
        (measurePreserving_prodMk_dirac PS).integrable_comp_of_integrable
          ((integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul (n : ℝ)⁻¹)
    have hmono := integral_mono
      (hIntInfEmp.sub (integrable_const (sInf (primalPopRisk f Pz Θ '' W))))
      ((hEmpθInt.sub hPopθInt).add (integrable_const (Ce ^ 2 / (2 * γ * s)))) fun S ↦ by
      have h1 := csInf_le (hBddW S) ⟨wStar, hwStar, rfl⟩; have h2 := happrox.2 S
      have h3 : popRisk f Pz wStar (θtilde S) ≤ primalPopRisk f Pz Θ wStar := by
        rw [primalPopRisk_def]; exact le_csSup hPopBdd ⟨θtilde S, hθMem S, rfl⟩
      simp only [Pi.sub_apply, Pi.add_apply]; linarith
    have hadd := integral_add (hEmpθInt.sub hPopθInt) (integrable_const (Ce ^ 2 / (2 * γ * s)))
    have hneg : ∫ S, (empRisk f S wStar (θtilde S) - popRisk f Pz wStar (θtilde S)) ∂PS =
        -genErrPrimalRiskMin (fun θ z ↦ f wStar θ z) Pz PA (fun S _ ↦ θtilde S) := by
      rw [genErrPrimalRiskMin_def, ← integral_neg]; congr 1; ext S
      rw [integral_dirac, popRiskMin_apply, popRisk_def, empRiskMin_apply, empRisk_def]; ring
    simp only [Pi.add_apply, Pi.sub_apply, integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hadd hmono
    rw [hadd, hneg] at hmono
    refine (hmono.trans (add_le_add ((neg_le_abs _).trans hhardt) le_rfl)).trans_eq ?_
    rw [show LθStar * (2 * η * LθStar / (n : ℝ)) + Ce ^ 2 / (2 * γ * (s : ℝ)) =
      η * (2 * LθStar ^ 2 / (n : ℝ)) + (Ce ^ 2 / 2) / ((s : ℝ) * γ) + 0 by ring, hsγ]
  have hmain := le_of_forall_pos_mul_add_div
    (div_nonneg (mul_nonneg zero_le_two (sq_nonneg LθStar)) (Nat.cast_nonneg n)) (by positivity)
    hbound
  rw [add_zero, show 4 * (2 * LθStar ^ 2 / (n : ℝ)) * (Ce ^ 2 / 2) =
      (2 * LθStar * Ce / Real.sqrt (n : ℝ)) ^ 2 by
    rw [div_pow, Real.sq_sqrt (Nat.cast_pos.mpr hn).le]; ring, Real.sqrt_sq (by positivity)]
    at hmain
  exact hmain.trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hLθnn hCenn])
    (Real.sqrt_nonneg _))

end MinGap

/-- **Theorem (`main3`, `Metric.tex:186-189`, `Appendix.tex:292`)**: for an `ε`-stable algorithm
`alg` on a nonconvex–concave minimax problem,
`ζ_{gen}^{PG}(A) ≤ √(4 L ℓ C_p^2) √ε + ε L + 4 L_θ^* C_e / √n`. -/
theorem thm_main3 {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ}
    {gθ : Hw → Hθ → Z → Hθ} {gθPop : Hw → Hθ → Hθ} {W : Set Hw} {Θ : Set Hθ} {P : Hθ → Hθ}
    {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {wStar : Hw} {ℓ ℓθθ Cp Ce L LθStar ε : ℝ}
    (hn : 1 ≤ n) (hP : TauCeti.IsConvexProj Θ P) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L)
    (hW : ∀ S ω, (alg S ω).1 ∈ W) (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hBddEmp : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA)
    (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgInt : ∀ S : Fin n → Z, Integrable
      (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA)
    (hwStar : wStar ∈ W) (hwStarMin : IsMinOn (primalPopRisk f Pz Θ) W wStar)
    (hConcStar : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmoothStar : ∀ z : Z,
      TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hgMeasStar : ∀ θ ∈ Θ, AEStronglyMeasurable (fun z ↦ gθ wStar θ z) Pz)
    (hLipθStar : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖)
    (hGradθStar : ∀ θ ∈ Θ, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar)
    (hfIntStar : ∀ θ ∈ Θ, Integrable (f wStar θ) Pz)
    (hPopBddStar : BddAbove ((fun θ ↦ popRisk f Pz wStar θ) '' Θ))
    (hEmpNeStar : ∀ S : Fin n → Z, (empMaxSet f Θ S wStar).Nonempty)
    (hbddCe : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce)
    (hBddW : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ S '' W))
    (hIntInfEmp : Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W))
      (Measure.pi fun _ ↦ Pz)) :
    genErrPrimalGap f Pz W Θ PA alg ≤ Real.sqrt (4 * L * ℓ * Cp ^ 2) * Real.sqrt ε + ε * L +
        4 * LθStar * Ce / Real.sqrt (n : ℝ) := by
  have hIntPopP := integrable_primalPopRisk_prod hL hW hPopNe hbddCp hCp hLip hAlgMeasProd
    hAlgBound hfInt
  have hDecomp := genErrPrimalGap_eq_add (hIntPopP.sub hIntEmpRisk).integral_prod_left
    (hIntInfEmp.sub (integrable_const _)) hAlgInt
  have h1 := lemma_main1 hn hP hℓ hL hW hPopConc hPopSmooth hPopGradW hPopNe hbddCp hCp hLip
    hStab hfInt hBddEmp hAlgMeasProd hAlgBound hIntNorm hIntEmpRisk
  have h2 := lemma_min_gap hn hwStar hwStarMin hP (hPopSmooth wStar hwStar).nonneg hConcStar
    hSmoothStar hgMeasStar hLipθStar hGradθStar hfIntStar hPopBddStar hEmpNeStar hbddCe hCe hBddW
    hIntInfEmp
  linarith

end PrimalMinErrorAndGap

section PrimalDualConvexConcave

/-- **Theorem (`thm:pd_cc`, `Appendix.tex:615-632`)**: for an `ε`-stable algorithm `alg` on a
convex–concave minimax problem with capacities `C_p` and `C_p^w`,
`ζ_{gen}^{PD}(A) ≤ (√(4 L ℓ C_p^2) + √(4 L ℓ (C_p^w)^2)) √ε + 2 ε L`. -/
theorem thm_pd_cc {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA]
    {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA]
    {f : Hw → Hθ → Z → ℝ} {gwPop : Hw → Hθ → Hw} {gθPop : Hw → Hθ → Hθ} {W : Set Hw}
    {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ}
    {ℓ ℓww ℓθθ Cp Cpw L ε : ℝ} (hn : 1 ≤ n) (hℓ : 0 ≤ ℓ) (hL : 0 ≤ L)
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hW : ∀ S ω, (alg S ω).1 ∈ W) (hΘ : ∀ S ω, (alg S ω).2 ∈ Θ)
    (hPopConcθ : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopConvW : ∀ θ ∈ Θ, ConvexOn ℝ univ (fun w ↦ popRisk f Pz w θ))
    (hPopSmoothθ : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopSmoothW : ∀ θ ∈ Θ,
      TauCeti.HasLipschitzGrad ℓww (fun w ↦ popRisk f Pz w θ) (fun w ↦ gwPop w θ))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hPopGradθ : ∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖gwPop w θ₁ - gwPop w θ₂‖ ≤ ℓ * ‖θ₁ - θ₂‖)
    (hPopMaxNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) (hPopMinNe : ∀ θ ∈ Θ, (popWMinSet f Pz W θ).Nonempty)
    (hbddCpw : BddAbove ((fun θ ↦ infDist 0 (popWMinSet f Pz W θ)) '' Θ))
    (hCpw : popWCapacity f Pz W Θ ≤ Cpw)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hStab : IsStableAlg ε PA alg) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz)
    (hBddEmpMax : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
    (hBddEmpMin : ∀ S : Fin n → Z, ∀ θ ∈ Θ, BddBelow ((fun w ↦ empRisk f S w θ) '' W))
    (hAlgMeasProdW : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgMeasProdθ : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBoundW : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgBoundθ : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).2‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntNormW : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA)
    (hIntNormθ : ∀ S S' : Fin n → Z, Neighboring S S' →
      Integrable (fun ω ↦ ‖(alg S ω).2 - (alg S' ω).2‖) PA)
    (hIntEmpP : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntEmpDual : Integrable (fun p : (Fin n → Z) × ΩA ↦ dualEmpMin f W p.1 (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hAlgP : ∀ S : Fin n → Z, Integrable
      (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA)
    (hAlgDual : ∀ S : Fin n → Z, Integrable
      (fun ω ↦ dualPopMin f Pz W (alg S ω).2 - dualEmpMin f W S (alg S ω).2) PA) :
    genErrPrimalDual f Pz W Θ PA alg ≤
      (Real.sqrt (4 * L * ℓ * Cp ^ 2) + Real.sqrt (4 * L * ℓ * Cpw ^ 2)) * Real.sqrt ε +
        2 * ε * L := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hLipF : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖) :=
    fun w₁ hw₁ w₂ hw₂ θ₁ h₁ θ₂ h₂ z ↦ hLip w₁ hw₁ w₂ hw₂ θ₁ h₁.2 θ₂ h₂.2 z
  have h1 := lemma_main1 hn hPθ hℓ hL hW hPopConcθ hPopSmoothθ hPopGradW hPopMaxNe hbddCp hCp hLipF
    hStab (fun w hw θ hθ ↦ hfInt w hw θ hθ.2) hBddEmpMax hAlgMeasProdW hAlgBoundW hIntNormW hIntEmpP
  obtain ⟨hLipNeg, hfIntNeg⟩ := negSwap_lip_and_int (Cpw := Cpw) hLip hfInt
  have hIntEmpNeg : Integrable (fun p : (Fin n → Z) × ΩA ↦
      primalEmpRisk (negSwapObj f) W p.1 (alg p.1 p.2).2) (PS.prod PA) := by
    convert hIntEmpDual.neg using 1; ext p; simp [primalEmpRisk_negSwapObj]
  have hpopNeg (θ : Hθ) : popRisk (negSwapObj f) Pz θ = -fun w ↦ popRisk f Pz w θ := by
    ext w; simp [popRisk_negSwapObj]
  have h2 := lemma_main1 (alg := fun S ω ↦ ((alg S ω).2, (alg S ω).1)) hn hPw hℓ hL hΘ
    (fun θ hθ ↦ hpopNeg θ ▸ (hPopConvW θ hθ).neg)
    (fun θ hθ ↦ hpopNeg θ ▸ (hPopSmoothW θ hθ).neg)
    (fun θ₁ h₁ θ₂ h₂ w hw ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]; exact hPopGradθ w hw θ₁ h₁ θ₂ h₂)
    (fun θ hθ ↦ by simpa only [popMaxSet_negSwapObj] using hPopMinNe θ hθ)
    (by simpa only [popMaxSet_negSwapObj] using hbddCpw)
    (by simpa only [popThetaCapacity_negSwapObj] using hCpw) hLipNeg
    ⟨hStab.1, fun S S' hnb ↦ ⟨(hStab.2 S S' hnb).2, (hStab.2 S S' hnb).1⟩⟩
    hfIntNeg (fun S θ hθ ↦ let ⟨M, hM⟩ := hBddEmpMin S θ hθ; ⟨-M, by
      rintro _ ⟨w, hw, rfl⟩; simp only [empRisk_negSwapObj, neg_le_neg_iff]; exact hM ⟨w, hw, rfl⟩⟩)
    hAlgMeasProdθ hAlgBoundθ hIntNormθ hIntEmpNeg
  obtain ⟨hIntPopP, hIntPopNeg⟩ := integrable_primalPopRisk_negSwap hL hW hΘ hPopMaxNe hbddCp hCp
    hPopMinNe hbddCpw hCpw hLip hfInt hAlgMeasProdW hAlgMeasProdθ hAlgBoundW hAlgBoundθ
  have hDecomp := genErrPrimalDual_eq_add (hIntPopP.sub hIntEmpP).integral_prod_left
    (hIntPopNeg.sub hIntEmpNeg).integral_prod_left hAlgP fun S ↦ by
      convert (hAlgDual S).neg using 1
      ext ω; simp [primalPopRisk_negSwapObj, primalEmpRisk_negSwapObj]; ring
  linarith

/-- Integrability of `popPrimalDualRisk` composed with a learner whose component outputs have
integrable norms under bounded capacities and Lipschitz loss. -/
theorem integrable_popPrimalDualRisk_of_lip {Hw Hθ Z ΩA : Type*} [NormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ}
    {W : Set Hw} {Θ : Set Hθ} {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ} {Cp Cpw L : ℝ}
    (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W) (hΘ : ∀ S ω, (alg S ω).2 ∈ Θ)
    (hPopMaxNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) (hPopMinNe : ∀ θ ∈ Θ, (popWMinSet f Pz W θ).Nonempty)
    (hbddCpw : BddAbove ((fun θ ↦ infDist 0 (popWMinSet f Pz W θ)) '' Θ))
    (hCpw : popWCapacity f Pz W Θ ≤ Cpw)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz)
    (hMW : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hMθ : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hBW : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hBθ : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).2‖)
      ((Measure.pi fun _ ↦ Pz).prod PA)) :
    Integrable (fun p : (Fin n → Z) × ΩA ↦
      popPrimalDualRisk f Pz W Θ (alg p.1 p.2).1 (alg p.1 p.2).2)
      ((Measure.pi fun _ ↦ Pz).prod PA) := by
  obtain ⟨hIP, hIN⟩ := integrable_primalPopRisk_negSwap hL hW hΘ hPopMaxNe hbddCp hCp hPopMinNe
    hbddCpw hCpw hLip hfInt hMW hMθ hBW hBθ
  convert hIP.add hIN using 1; ext p
  simp [popPrimalDualRisk_def, primalPopRisk_negSwapObj]; ring

end PrimalDualConvexConcave

end Papers.arxiv_2206_04502

end
