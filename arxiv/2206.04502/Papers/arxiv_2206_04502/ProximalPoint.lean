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
public import Papers.arxiv_2206_04502.ProjectedAscent
public import Papers.arxiv_2206_04502.PrimalGapBounds

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Strong

/-!
# Proximal Point Algorithm Stability, Generalization, and Convergence

Formalizes Appendix D.2–D.3 of Ozdaglar, Pattathil, Zhang, and Zhang (`arXiv:2206.04502v1`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `IsPPAIter`, `ppaIter`, `existsUnique_ppaIter`, `ppaAvgIter`: PPA variational inequality.
* `lemma_ppa_stab`, `lemma_ppa_stab_avg`, `isStableAlg_ppaAvgIter`: PPA stability bounds.
* `thm_ppa_gen`: primal-dual generalization bound for averaged PPA.
* `lemma_ppa_rate`, `thm_ppa_pop_pd_risk`: empirical convergence and population PD risk bound.

Source correspondence: `Appendix.tex:634-659`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2206_04502

section PPAHelpers

private lemma exists_norm_lt_of_infDist_lt {E : Type*} [NormedAddCommGroup E] {S : Set E}
    (hS : S.Nonempty) {C δ : ℝ} (hinf : infDist 0 S ≤ C) (hδ : 0 < δ) : ∃ x ∈ S, ‖x‖ < C + δ := by
  have hlt := infDist_eq_iInf.symm.trans_lt (lt_of_le_of_lt hinf (lt_add_of_pos_right C hδ))
  have : Nonempty S := hS.to_subtype; obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt hlt
  exact ⟨x.1, x.2, by simpa using hx⟩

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

end PPAHelpers

section ProximalPointAlgorithm

section PPAPred
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]

/-- Proximal Point Algorithm (PPA) iterate predicate (`Appendix.tex:634-649`). -/
def IsPPAIter (gw : Hw → Hθ → Z → Hw) (gθ : Hw → Hθ → Z → Hθ) (W : Set Hw) (Θ : Set Hθ) {n : ℕ}
    (S : Fin n → Z) (γ : ℝ) (u₀ : Hw × Hθ) (u : ℕ → Hw × Hθ) : Prop :=
  u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 ∈ W ∧ (u (t + 1)).2 ∈ Θ ∧ ∀ w' ∈ W, ∀ θ' ∈ Θ, 0 ≤
    ⟪(u (t + 1)).1 - (u t).1 + γ • empGradW gw S (u (t + 1)).1 (u (t + 1)).2, w' - (u (t + 1)).1⟫ +
      ⟪(u (t + 1)).2 - (u t).2 - γ • empGradθ gθ S (u (t + 1)).1 (u (t + 1)).2, θ' - (u (t + 1)).2⟫

theorem isPPAIter_def (gw : Hw → Hθ → Z → Hw) (gθ : Hw → Hθ → Z → Hθ) (W : Set Hw) (Θ : Set Hθ)
    {n : ℕ} (S : Fin n → Z) (γ : ℝ) (u₀ : Hw × Hθ) (u : ℕ → Hw × Hθ) :
    IsPPAIter gw gθ W Θ S γ u₀ u = (u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 ∈ W ∧ (u (t + 1)).2 ∈ Θ ∧
      ∀ w' ∈ W, ∀ θ' ∈ Θ, 0 ≤
        ⟪(u (t + 1)).1 - (u t).1 + γ • empGradW gw S (u (t + 1)).1 (u (t + 1)).2,
          w' - (u (t + 1)).1⟫ +
        ⟪(u (t + 1)).2 - (u t).2 - γ • empGradθ gθ S (u (t + 1)).1 (u (t + 1)).2,
          θ' - (u (t + 1)).2⟫) := by unfold IsPPAIter; rfl

section
variable {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ}
  {S : Fin n → Z} {γ : ℝ} {u₀ : Hw × Hθ} {u : ℕ → Hw × Hθ}

@[simp, grind =] theorem isPPAIter_iff : IsPPAIter gw gθ W Θ S γ u₀ u ↔
    u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 ∈ W ∧ (u (t + 1)).2 ∈ Θ ∧ ∀ w' ∈ W, ∀ θ' ∈ Θ, 0 ≤
      ⟪(u (t + 1)).1 - (u t).1 + γ • empGradW gw S (u (t + 1)).1 (u (t + 1)).2,
        w' - (u (t + 1)).1⟫ +
      ⟪(u (t + 1)).2 - (u t).2 - γ • empGradθ gθ S (u (t + 1)).1 (u (t + 1)).2,
        θ' - (u (t + 1)).2⟫ := by unfold IsPPAIter; rfl

theorem IsPPAIter.mem_succ (hu : IsPPAIter gw gθ W Θ S γ u₀ u) (t : ℕ) :
    (u (t + 1)).1 ∈ W ∧ (u (t + 1)).2 ∈ Θ :=
  ⟨((isPPAIter_iff.mp hu).2 t).1, ((isPPAIter_iff.mp hu).2 t).2.1⟩

theorem IsPPAIter.mem (hu : IsPPAIter gw gθ W Θ S γ u₀ u) (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) :
    ∀ t : ℕ, (u t).1 ∈ W ∧ (u t).2 ∈ Θ
  | 0 => (isPPAIter_iff.mp hu).1 ▸ hu₀
  | t + 1 => hu.mem_succ t

end
end PPAPred

private lemma norm_toLp2_neg_snd {Hw Hθ : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    (a : Hw) (b : Hθ) : ‖WithLp.toLp 2 (a, -b)‖ = ‖WithLp.toLp 2 (a, b)‖ := by
  refine le_antisymm ?_ ?_ <;> refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_ <;>
    simp only [← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg,
      le_rfl]

private lemma ppaSet_props {Hw Hθ : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [CompleteSpace Hw] [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ]
    {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} (hPw : TauCeti.IsConvexProj W Pw)
    (hPθ : TauCeti.IsConvexProj Θ Pθ) :
    (WithLp.ofLp ⁻¹' (W ×ˢ Θ) : Set (WithLp 2 (Hw × Hθ))).Nonempty ∧
    IsComplete (WithLp.ofLp ⁻¹' (W ×ˢ Θ) : Set (WithLp 2 (Hw × Hθ))) ∧
    Convex ℝ (WithLp.ofLp ⁻¹' (W ×ˢ Θ) : Set (WithLp 2 (Hw × Hθ))) :=
  ⟨⟨WithLp.toLp 2 (Pw 0, Pθ 0), hPw.mem 0, hPθ.mem 0⟩,
    ((isClosed_of_isConvexProj hPw).prod (isClosed_of_isConvexProj hPθ)).preimage
      (WithLp.prod_continuous_ofLp 2 Hw Hθ) |>.isComplete,
    fun _ hx _ hy _ _ ha hb hab ↦ by simpa only [mem_preimage, mem_prod, WithLp.ofLp_add,
      WithLp.ofLp_smul] using ⟨(convex_of_isConvexProj hPw) hx.1 hy.1 ha hb hab,
        (convex_of_isConvexProj hPθ) hx.2 hy.2 ha hb hab⟩⟩

private lemma monotone_gradPair {Hw Hθ : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] {W : Set Hw} {Θ : Set Hθ} {φ : Hw → Hθ → ℝ}
    {gw : Hw → Hθ → Hw} {gθ : Hw → Hθ → Hθ} {w₁ w₂ : Hw} {θ₁ θ₂ : Hθ} (hw₁ : w₁ ∈ W)
    (hw₂ : w₂ ∈ W) (hθ₁ : θ₁ ∈ Θ) (hθ₂ : θ₂ ∈ Θ) (hConv₁ : ConvexOn ℝ W (fun w ↦ φ w θ₁))
    (hConv₂ : ConvexOn ℝ W (fun w ↦ φ w θ₂)) (hConc₁ : ConcaveOn ℝ Θ (fun θ ↦ φ w₁ θ))
    (hConc₂ : ConcaveOn ℝ Θ (fun θ ↦ φ w₂ θ))
    (hdw₁ : HasFDerivAt (fun w ↦ φ w θ₁) (innerSL ℝ (gw w₁ θ₁)) w₁)
    (hdw₂ : HasFDerivAt (fun w ↦ φ w θ₂) (innerSL ℝ (gw w₂ θ₂)) w₂)
    (hdθ₁ : HasFDerivAt (fun θ ↦ φ w₁ θ) (innerSL ℝ (gθ w₁ θ₁)) θ₁)
    (hdθ₂ : HasFDerivAt (fun θ ↦ φ w₂ θ) (innerSL ℝ (gθ w₂ θ₂)) θ₂) :
    0 ≤ ⟪gw w₁ θ₁ - gw w₂ θ₂, w₁ - w₂⟫ - ⟪gθ w₁ θ₁ - gθ w₂ θ₂, θ₁ - θ₂⟫ := by
  rw [inner_sub_left, inner_sub_left,
    show ⟪gw w₁ θ₁, w₁ - w₂⟫ = -⟪gw w₁ θ₁, w₂ - w₁⟫ by rw [← inner_neg_right, neg_sub],
    show ⟪gθ w₁ θ₁, θ₁ - θ₂⟫ = -⟪gθ w₁ θ₁, θ₂ - θ₁⟫ by rw [← inner_neg_right, neg_sub]]
  linarith [convexOn_add_inner_le_of_hasFDerivAt (g := fun w ↦ gw w θ₁) hConv₁ hw₁ hw₂ hdw₁,
    convexOn_add_inner_le_of_hasFDerivAt (g := fun w ↦ gw w θ₂) hConv₂ hw₂ hw₁ hdw₂,
    concaveOn_le_add_inner_of_hasFDerivAt (g := fun θ ↦ gθ w₁ θ) hConc₁ hθ₁ hθ₂ hdθ₁,
    concaveOn_le_add_inner_of_hasFDerivAt (g := fun θ ↦ gθ w₂ θ) hConc₂ hθ₂ hθ₁ hdθ₂]

section PrivatePPAStep
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ] {f : Hw → Hθ → Z → ℝ}
  {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ} {γ : ℝ}

private def ppaGradOp [Module ℝ Hw] [Module ℝ Hθ] (gw : Hw → Hθ → Z → Hw) (gθ : Hw → Hθ → Z → Hθ)
    (S : Fin n → Z) (γ : ℝ) (uPrev : Hw × Hθ) (x : WithLp 2 (Hw × Hθ)) : WithLp 2 (Hw × Hθ) :=
  WithLp.toLp 2 (x.ofLp.1 - uPrev.1 + γ • empGradW gw S x.ofLp.1 x.ofLp.2,
    x.ofLp.2 - uPrev.2 - γ • empGradθ gθ S x.ofLp.1 x.ofLp.2)

private lemma ppaGradOp_sub [Module ℝ Hw] [Module ℝ Hθ] (S : Fin n → Z) (uPrev : Hw × Hθ)
    (x y : WithLp 2 (Hw × Hθ)) : ppaGradOp gw gθ S γ uPrev x - ppaGradOp gw gθ S γ uPrev y =
      (x - y) + γ • WithLp.toLp 2 (empGradW gw S x.ofLp.1 x.ofLp.2 -
        empGradW gw S y.ofLp.1 y.ofLp.2,
        -(empGradθ gθ S x.ofLp.1 x.ofLp.2 - empGradθ gθ S y.ofLp.1 y.ofLp.2)) := by
  apply WithLp.ofLp_injective; ext <;> simp only [ppaGradOp, WithLp.ofLp_add, WithLp.ofLp_sub,
    WithLp.ofLp_smul, WithLp.ofLp_fst, WithLp.ofLp_snd, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
    Prod.snd_sub, Prod.smul_fst, Prod.smul_snd] <;> module

private lemma ppaGradOp_eq_zero_sub [Module ℝ Hw] [Module ℝ Hθ] (S : Fin n → Z)
    (y x : WithLp 2 (Hw × Hθ)) :
    ppaGradOp gw gθ S γ y.ofLp x = ppaGradOp gw gθ S γ (0, 0) x - y := by
  apply WithLp.ofLp_injective; ext <;> simp only [ppaGradOp, WithLp.ofLp_sub, WithLp.ofLp_toLp,
    Prod.fst_sub, Prod.snd_sub, sub_zero] <;> abel

private lemma norm_empGrad_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Hw → Hθ → Z → E) (S : Fin n → Z) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖g w₁ θ₁ z - g w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) {x y : WithLp 2 (Hw × Hθ)}
    (hx : x.ofLp.1 ∈ W ∧ x.ofLp.2 ∈ Θ) (hy : y.ofLp.1 ∈ W ∧ y.ofLp.2 ∈ Θ) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, g x.ofLp.1 x.ofLp.2 (S i) - (n : ℝ)⁻¹ •
      ∑ i : Fin n, g y.ofLp.1 y.ofLp.2 (S i)‖ ≤ ℓ * (‖(x - y).fst‖ + ‖(x - y).snd‖) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, inv_zero, Finset.univ_eq_empty, Finset.sum_empty, smul_zero,
      sub_self, norm_zero]
    positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxy : ‖(x - y).fst‖ = ‖x.ofLp.1 - y.ofLp.1‖ ∧ ‖(x - y).snd‖ = ‖x.ofLp.2 - y.ofLp.2‖ := by
    simp [← WithLp.ofLp_fst, ← WithLp.ofLp_snd, WithLp.ofLp_sub]
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), hxy.1, hxy.2]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    hg _ hx.1 _ hy.1 _ hx.2 _ hy.2 (S i))) (inv_nonneg.mpr hn_pos.le)).trans_eq
      (by simp [Finset.sum_const, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne'])

section
variable [InnerProductSpace ℝ Hw] [InnerProductSpace ℝ Hθ]

private lemma isVariationalInequalitySol_ppaGradOp_iff {S : Fin n → Z} {uPrev : Hw × Hθ}
    {x : WithLp 2 (Hw × Hθ)} : GameTheory.IsVariationalInequalitySol (WithLp.ofLp ⁻¹' (W ×ˢ Θ))
      (ppaGradOp gw gθ S γ uPrev) x ↔ x.ofLp.1 ∈ W ∧ x.ofLp.2 ∈ Θ ∧ ∀ w' ∈ W, ∀ θ' ∈ Θ,
    0 ≤ ⟪x.ofLp.1 - uPrev.1 + γ • empGradW gw S x.ofLp.1 x.ofLp.2, w' - x.ofLp.1⟫ +
      ⟪x.ofLp.2 - uPrev.2 - γ • empGradθ gθ S x.ofLp.1 x.ofLp.2, θ' - x.ofLp.2⟫ := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨hx, h⟩ ↦ ⟨hx.1, hx.2, fun w' hw' θ' hθ' ↦ ?_⟩,
    fun ⟨hw, hθ, h⟩ ↦ ⟨⟨hw, hθ⟩, fun y hy ↦ ?_⟩⟩
  · simpa only [ppaGradOp, WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      Prod.fst_sub, Prod.snd_sub] using h (WithLp.toLp 2 (w', θ')) ⟨hw', hθ'⟩
  · simpa only [ppaGradOp, WithLp.prod_inner_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      Prod.fst_sub, Prod.snd_sub] using h y.ofLp.1 hy.1 y.ofLp.2 hy.2

section
variable (S : Fin n → Z) (uPrev : Hw × Hθ)

private lemma ppaGradOp_stronglyMonotone (hγ : 0 ≤ γ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ) :
    GameTheory.IsStronglyMonotoneOperatorOn (WithLp.ofLp ⁻¹' (W ×ˢ Θ)) 1
      (ppaGradOp gw gθ S γ uPrev) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x hx y hy
  rw [ppaGradOp_sub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, one_mul]
  have hmon : 0 ≤ inner ℝ (WithLp.toLp 2 (empGradW gw S x.ofLp.1 x.ofLp.2 -
      empGradW gw S y.ofLp.1 y.ofLp.2,
      -(empGradθ gθ S x.ofLp.1 x.ofLp.2 - empGradθ gθ S y.ofLp.1 y.ofLp.2))) (x - y) := by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, WithLp.ofLp_sub, inner_neg_left,
      empGradW_apply, empGradW_apply, empGradθ_apply, empGradθ_apply, ← smul_sub, ← smul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, real_inner_smul_left,
      real_inner_smul_left, sum_inner, sum_inner, ← sub_eq_add_neg, ← mul_sub,
      ← Finset.sum_sub_distrib]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦
      monotone_gradPair (φ := (f · · (S i))) (gw := (gw · · (S i))) (gθ := (gθ · · (S i)))
        hx.1 hy.1 hx.2 hy.2 (hConvW _ hx.2 _) (hConvW _ hy.2 _) (hConcθ _ hx.1 _)
        (hConcθ _ hy.1 _) (hDiffW _ hx.1 _ hx.2 _) (hDiffW _ hy.1 _ hy.2 _)
        (hDiffθ _ hx.1 _ hx.2 _) (hDiffθ _ hy.1 _ hy.2 _))
  linarith [mul_nonneg hγ hmon]

private lemma ppaGradOp_lipschitz {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hγ : 0 ≤ γ)
    (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hLipθ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) :
    ∀ x ∈ (WithLp.ofLp ⁻¹' (W ×ˢ Θ) : Set (WithLp 2 (Hw × Hθ))),
      ∀ y ∈ (WithLp.ofLp ⁻¹' (W ×ˢ Θ) : Set (WithLp 2 (Hw × Hθ))),
      ‖ppaGradOp gw gθ S γ uPrev x - ppaGradOp gw gθ S γ uPrev y‖ ≤ (1 + 2 * γ * ℓ) * ‖x - y‖ := by
  intro x hx y hy; rw [ppaGradOp_sub]
  let Δg := WithLp.toLp 2 (empGradW gw S x.ofLp.1 x.ofLp.2 - empGradW gw S y.ofLp.1 y.ofLp.2,
    -(empGradθ gθ S x.ofLp.1 x.ofLp.2 - empGradθ gθ S y.ofLp.1 y.ofLp.2))
  have hg : ‖Δg‖ ≤ 2 * ℓ * ‖x - y‖ := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_; simp only [← sq]
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (show ‖Δg.fst‖ ≤ ℓ * (‖(x - y).fst‖ + ‖(x - y).snd‖) by
        simpa only [Δg, WithLp.toLp_fst, empGradW_apply] using
          norm_empGrad_sub_le gw S hℓ hLipW hx hy) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _)
      (show ‖Δg.snd‖ ≤ ℓ * (‖(x - y).fst‖ + ‖(x - y).snd‖) by
        simpa only [Δg, WithLp.toLp_snd, norm_neg, empGradθ_apply] using
          norm_empGrad_sub_le gθ S hℓ hLipθ hx hy) 2
    nlinarith [sq_nonneg (‖(x - y).fst‖ - ‖(x - y).snd‖), sq_nonneg ℓ]
  exact (norm_add_le (x - y) (γ • Δg)).trans (by
    rw [norm_smul, Real.norm_of_nonneg hγ]; nlinarith [mul_le_mul_of_nonneg_left hg hγ])

end

private lemma existsUnique_ppaStep [CompleteSpace Hw] [CompleteSpace Hθ] {Pw : Hw → Hw}
    {Pθ : Hθ → Hθ} (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (S : Fin n → Z) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (hγ : 0 < γ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
    (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hLipθ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (uPrev : Hw × Hθ) :
    ∃! uNext : Hw × Hθ, uNext.1 ∈ W ∧ uNext.2 ∈ Θ ∧ ∀ w' ∈ W, ∀ θ' ∈ Θ,
      0 ≤ ⟪uNext.1 - uPrev.1 + γ • empGradW gw S uNext.1 uNext.2, w' - uNext.1⟫ +
        ⟪uNext.2 - uPrev.2 - γ • empGradθ gθ S uNext.1 uNext.2, θ' - uNext.2⟫ := by
  obtain ⟨hKne, hKcomp, hKconv⟩ := ppaSet_props hPw hPθ
  obtain ⟨x, hx, hxUniq⟩ := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hKne hKcomp hKconv zero_lt_one (by linarith [mul_nonneg hγ.le hℓ])
    (ppaGradOp_stronglyMonotone S uPrev hγ.le hConcθ hConvW hDiffW hDiffθ)
    (ppaGradOp_lipschitz S uPrev hℓ hγ.le hLipW hLipθ)
  exact ⟨x.ofLp, isVariationalInequalitySol_ppaGradOp_iff.mp hx, fun uNext huNext ↦ congrArg
    WithLp.ofLp (hxUniq (WithLp.toLp 2 uNext) (isVariationalInequalitySol_ppaGradOp_iff.mpr
      (by simpa only [WithLp.ofLp_toLp] using huNext)))⟩

end
end PrivatePPAStep

section PPAConstruction
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw] [CompleteSpace Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ]

section
variable {f : Hw → Hθ → Z → ℝ} (gw : Hw → Hθ → Z → Hw) (gθ : Hw → Hθ → Z → Hθ) {W : Set Hw}
  {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} (hPw : TauCeti.IsConvexProj W Pw)
  (hPθ : TauCeti.IsConvexProj Θ Pθ) {n : ℕ} (S : Fin n → Z) {ℓ : ℝ} (γ : ℝ) (u₀ : Hw × Hθ)
  (hℓ : 0 ≤ ℓ) (hγ : 0 < γ) (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
  (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
  (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
  (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
  (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
    ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
  (hLipθ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
    ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
include hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ

/-- Canonical unique PPA sequence starting from `u₀` (`Appendix.tex:634-649`). -/
def ppaIter : ℕ → Hw × Hθ := Nat.rec u₀ fun _ uPrev ↦
  (existsUnique_ppaStep hPw hPθ S hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ uPrev).choose

theorem ppaIter_spec : IsPPAIter gw gθ W Θ S γ u₀
    (ppaIter gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ) :=
  ⟨rfl, fun _ ↦
    (existsUnique_ppaStep hPw hPθ S hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ _).choose_spec.1⟩

private lemma ppaIter_eq_aux {u : ℕ → Hw × Hθ} (hu : IsPPAIter gw gθ W Θ S γ u₀ u) : ∀ t : ℕ,
    u t = ppaIter gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ t
  | 0 => hu.1
  | t + 1 =>
    let ih := ppaIter_eq_aux hu t
    let huniq := existsUnique_ppaStep hPw hPθ S hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ
      (ppaIter gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ t)
    (huniq.choose_spec.2 (u (t + 1)) (ih ▸ hu.2 t)).trans (huniq.choose_spec.2 _
      ((ppaIter_spec gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ).2 t)).symm

theorem existsUnique_ppaIter : ∃! u : ℕ → Hw × Hθ, IsPPAIter gw gθ W Θ S γ u₀ u :=
  ⟨ppaIter gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ,
    ppaIter_spec gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ,
    fun _ hu ↦ funext (ppaIter_eq_aux gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ
      hLipW hLipθ hu)⟩

end

theorem ppaIter_eq_of_isPPAIter {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw}
    {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ}
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ) {n : ℕ} (S : Fin n → Z)
    {ℓ γ : ℝ} {u₀ : Hw × Hθ} (hℓ : 0 ≤ ℓ) (hγ : 0 < γ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
    (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hLipθ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    {u : ℕ → Hw × Hθ} (hu : IsPPAIter gw gθ W Θ S γ u₀ u) :
    ∀ t : ℕ, u t = ppaIter gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ t :=
  ppaIter_eq_aux gw gθ hPw hPθ S γ u₀ hℓ hγ hConcθ hConvW hDiffW hDiffθ hLipW hLipθ hu

end PPAConstruction

section PPAAvg
variable {Hw Hθ : Type*}

section
variable [AddCommMonoid Hw] [Module ℝ Hw] [AddCommMonoid Hθ] [Module ℝ Hθ] (u : ℕ → Hw × Hθ) (T : ℕ)

/-- Time-averaged PPA output `(1 / T) ∑_{t=0}^{T-1} u (t + 1)` (`Appendix.tex:651-659`). -/
def ppaAvgIter : Hw × Hθ :=
  ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).1, (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).2)

theorem ppaAvgIter_def : ppaAvgIter u T =
    ((T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).1,
      (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).2) := by unfold ppaAvgIter; rfl

@[simp] theorem ppaAvgIter_fst : (ppaAvgIter u T).1 =
    (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).1 := by unfold ppaAvgIter; rfl

@[simp] theorem ppaAvgIter_snd : (ppaAvgIter u T).2 =
    (T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, (u (t + 1)).2 := by unfold ppaAvgIter; rfl

end

theorem ppaAvgIter_mem [AddCommGroup Hw] [Module ℝ Hw] [AddCommGroup Hθ] [Module ℝ Hθ]
    {W : Set Hw} {Θ : Set Hθ} (hW : Convex ℝ W) (hΘ : Convex ℝ Θ) {u : ℕ → Hw × Hθ} {T : ℕ}
    (hT : 1 ≤ T) (hu : ∀ t ∈ Finset.range T, (u (t + 1)).1 ∈ W ∧ (u (t + 1)).2 ∈ Θ) :
    (ppaAvgIter u T).1 ∈ W ∧ (ppaAvgIter u T).2 ∈ Θ :=
  ⟨convex_avg_mem hW hT fun t ht ↦ (hu t ht).1, convex_avg_mem hΘ hT fun t ht ↦ (hu t ht).2⟩

end PPAAvg

private lemma norm_finset_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ} (hT : 1 ≤ T) (v : ℕ → E) {B : ℝ} (hv : ∀ t ∈ Finset.range T, ‖v t‖ ≤ B) :
    ‖(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, v t‖ ≤ B := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTpos.le)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum hv))
    (inv_nonneg.mpr hTpos.le)).trans_eq
    (by simp [Finset.sum_const, ← mul_assoc, inv_mul_cancel₀ hTpos.ne'])

private lemma norm_ppaAvgIter_le {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] {gw : Hw → Hθ → Z → Hw}
    {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ} {S : Fin n → Z} {γ L : ℝ}
    {u₀ : Hw × Hθ} {u : ℕ → Hw × Hθ} (hu : IsPPAIter gw gθ W Θ S γ u₀ u)
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ L) {T : ℕ}
    (hT : 1 ≤ T) : ‖(ppaAvgIter u T).1‖ ≤ ‖WithLp.toLp 2 u₀‖ + (T : ℝ) * (γ * L) ∧
      ‖(ppaAvgIter u T).2‖ ≤ ‖WithLp.toLp 2 u₀‖ + (T : ℝ) * (γ * L) := by
  have hdiff t : ‖WithLp.toLp 2 (u (t + 1)) - WithLp.toLp 2 (u t)‖ ≤ γ * L := by
    let u₁ := u (t + 1); let Δ := WithLp.toLp 2 u₁ - WithLp.toLp 2 (u t)
    let G := WithLp.toLp 2 (empGradW gw S u₁.1 u₁.2, -empGradθ gθ S u₁.1 u₁.2)
    have hinner : 0 ≤ inner ℝ (Δ + γ • G) (-Δ) := by
      rw [WithLp.prod_inner_apply]; simpa only [Δ, G, WithLp.ofLp_add, WithLp.ofLp_sub,
        WithLp.ofLp_smul, WithLp.ofLp_neg, WithLp.ofLp_toLp, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg,
        smul_neg, ← sub_eq_add_neg, sub_neg_eq_add, neg_sub] using
        (hu.2 t).2.2 (u t).1 (hu.mem hu₀ t).1 (u t).2 (hu.mem hu₀ t).2
    rw [inner_neg_right, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
    have hG : ‖G‖ ≤ L := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [G, empGradW_apply, empGradθ_apply] using hL
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hGeq : G = (n : ℝ)⁻¹ •
          ∑ i : Fin n, WithLp.toLp 2 (gw u₁.1 u₁.2 (S i), -gθ u₁.1 u₁.2 (S i)) := by
        apply WithLp.ofLp_injective; ext <;> simp [G, empGradW_apply, empGradθ_apply,
          Finset.smul_sum, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum]
      rw [hGeq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_toLp2_neg_snd _ _).trans_le (hGradBound _ (hu.mem_succ t).1 _
          (hu.mem_succ t).2 (S i)))) (inv_nonneg.mpr hn_pos.le)).trans_eq
        (by simp [Finset.sum_const, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne'])
    have hGΔ : -inner ℝ G Δ ≤ L * ‖Δ‖ :=
      (neg_le_abs _).trans ((abs_real_inner_le_norm G Δ).trans
        (mul_le_mul_of_nonneg_right hG (norm_nonneg Δ)))
    have hsq : ‖Δ‖ ^ 2 ≤ γ * L * ‖Δ‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hGΔ hγ.le]
    rcases (norm_nonneg Δ).eq_or_lt with h0 | hpos; · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos
  have hstep (t : ℕ) : ‖WithLp.toLp 2 (u t)‖ ≤ ‖WithLp.toLp 2 u₀‖ + (t : ℝ) * (γ * L) :=
    Nat.rec (by simp [hu.1]) (fun k ih ↦ by
      have h2 := norm_add_le (WithLp.toLp 2 (u (k + 1)) - WithLp.toLp 2 (u k)) (WithLp.toLp 2 (u k))
      rw [sub_add_cancel] at h2; push_cast; linarith [hdiff k]) t
  have hbd t (ht : t ∈ Finset.range T) :
      ‖WithLp.toLp 2 (u (t + 1))‖ ≤ ‖WithLp.toLp 2 u₀‖ + (T : ℝ) * (γ * L) := by
    nlinarith [hstep (t + 1), mul_nonneg hγ.le hL,
      (Nat.cast_le.mpr (Finset.mem_range.mp ht) : ((t + 1 : ℕ) : ℝ) ≤ T)]
  exact ⟨by
    simpa only [ppaAvgIter_fst] using norm_finset_avg_le hT (fun t ↦ (u (t + 1)).1)
      fun t ht ↦ (WithLp.norm_fst_le Hw _).trans (hbd t ht), by
    simpa only [ppaAvgIter_snd] using norm_finset_avg_le hT (fun t ↦ (u (t + 1)).2)
      fun t ht ↦ (WithLp.norm_snd_le Hw _).trans (hbd t ht)⟩

private lemma aestronglyMeasurable_ppaIter {Hw Hθ Z : Type*} [NormedAddCommGroup Hw]
    [InnerProductSpace ℝ Hw] [CompleteSpace Hw] [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]
    [CompleteSpace Hθ] [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw}
    {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} (hPw : TauCeti.IsConvexProj W Pw)
    (hPθ : TauCeti.IsConvexProj Θ Pθ) {n : ℕ} {ℓ γ : ℝ} {u₀ : Hw × Hθ}
    {u : (Fin n → Z) → ℕ → Hw × Hθ} (hℓ : 0 ≤ ℓ) (hγ : 0 < γ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
    (hLipW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hLipθ : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hgwMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (gw w θ) Pz)
    (hgθMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (gθ w θ) Pz)
    (hu : ∀ S, IsPPAIter gw gθ W Θ S γ u₀ (u S)) (t : ℕ) :
    AEStronglyMeasurable (fun S : Fin n → Z ↦ u S t) (Measure.pi fun _ : Fin n ↦ Pz) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  suffices h : ∀ t, AEStronglyMeasurable (fun S ↦ WithLp.toLp 2 (u S t)) PS from
    (WithLp.prod_continuous_ofLp 2 Hw Hθ).comp_aestronglyMeasurable (h t)
  intro s; induction s with
  | zero =>
    rw [show (fun S ↦ WithLp.toLp 2 (u S 0)) = fun _ ↦ WithLp.toLp 2 u₀ from
      funext fun S ↦ by rw [(hu S).1]]
    exact aestronglyMeasurable_const
  | succ s ih =>
    let E := WithLp 2 (Hw × Hθ); let K : Set E := WithLp.ofLp ⁻¹' (W ×ˢ Θ)
    obtain ⟨hKne, hKcomp, hKconv⟩ := ppaSet_props hPw hPθ
    let L_op := 1 + 2 * γ * ℓ; have hL_ge : 1 ≤ L_op := by linarith [mul_nonneg hγ.le hℓ]
    let γs := 1 / L_op ^ 2; have hγs : 0 < γs := by positivity
    let P_K := GameTheory.hilbertProjection K hKne hKcomp hKconv
    have hPcont := GameTheory.continuous_hilbertProjection K hKne hKcomp hKconv
    let step (p : E × E) (S : Fin n → Z) : E := P_K (p.1 - γs • ppaGradOp gw gθ S γ p.2.ofLp p.1)
    let seq : ℕ → (Fin n → Z) → E := Nat.rec (fun _ ↦ WithLp.toLp 2 (Pw 0, Pθ 0))
      fun _ prev S ↦ step (prev S, WithLp.toLp 2 (u S s)) S
    have hseqMem (k : ℕ) S : seq k S ∈ K := Nat.rec (fun _ ↦ ⟨hPw.mem 0, hPθ.mem 0⟩)
      (fun _ _ S ↦ GameTheory.hilbertProjection_mem K hKne hKcomp hKconv _) k S
    have hseqMeas (k : ℕ) : AEStronglyMeasurable (seq k) PS := Nat.rec aestronglyMeasurable_const
      (fun k ihk ↦ aestronglyMeasurable_eval_of_continuousOn (K₁ := K ×ˢ (univ : Set E)) step
        (ihk.prodMk ih) (fun S ↦ ⟨hseqMem k S, mem_univ _⟩)
        (fun ⟨x, _⟩ ⟨hx, _⟩ ↦ hPcont.comp_aestronglyMeasurable (aestronglyMeasurable_const.sub (by
          simp only [ppaGradOp, empGradW_apply, empGradθ_apply]
          exact ((WithLp.prod_continuous_toLp 2 Hw Hθ).comp_aestronglyMeasurable
            ((aestronglyMeasurable_const.add ((aestronglyMeasurable_empAvg (n := n)
              (gw x.ofLp.1 x.ofLp.2) (hgwMeas _ hx.1 _ hx.2)).const_smul γ)).prodMk
            (aestronglyMeasurable_const.sub ((aestronglyMeasurable_empAvg (n := n)
              (gθ x.ofLp.1 x.ofLp.2) (hgθMeas _ hx.1 _ hx.2)).const_smul γ)))).const_smul γs)))
        fun S ↦ by
          have hgrad0 := continuousOn_of_norm_sub_le (by linarith)
            (ppaGradOp_lipschitz S (0, 0) hℓ hγ.le hLipW hLipθ)
          rw [show (fun p : E × E ↦ step p S) =
              fun p ↦ P_K (p.1 - γs • (ppaGradOp gw gθ S γ (0, 0) p.1 - p.2)) from
            funext fun p ↦ by simp only [step, ppaGradOp_eq_zero_sub]]
          exact hPcont.comp_continuousOn (continuousOn_fst.sub (((hgrad0.comp
            (continuousOn_fst (s := K ×ˢ (univ : Set E))) fun _ hp ↦ hp.1).sub
              continuousOn_snd).const_smul γs))) k
    refine aestronglyMeasurable_of_tendsto_ae atTop hseqMeas (Eventually.of_forall fun S ↦ ?_)
    let xStar := WithLp.toLp 2 (u S (s + 1))
    have hvi : GameTheory.IsVariationalInequalitySol K (ppaGradOp gw gθ S γ (u S s)) xStar :=
      isVariationalInequalitySol_ppaGradOp_iff.mpr (by
        simpa only [xStar, WithLp.ofLp_toLp] using (hu S).2 s)
    have hfix : P_K (xStar - γs • ppaGradOp gw gθ S γ (u S s) xStar) = xStar :=
      (GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq hKne hKcomp hKconv hγs).mp hvi
    let c := Real.sqrt (1 - 1 / L_op ^ 2)
    have hbound (k : ℕ) : ‖seq k S - xStar‖ ≤ c ^ k * ‖seq 0 S - xStar‖ := by
      induction k with | zero => simp | succ k ihk =>
        have hc := GameTheory.norm_hilbertProjection_sub_smul_le hKne hKcomp hKconv zero_lt_one
          hL_ge (ppaGradOp_stronglyMonotone S (u S s) hγ.le hConcθ hConvW hDiffW hDiffθ)
          (ppaGradOp_lipschitz S (u S s) hℓ hγ.le hLipW hLipθ) (hseqMem k S)
          (by simpa only [xStar, WithLp.ofLp_toLp] using hvi.1)
        rw [show seq (k + 1) S - xStar = P_K (seq k S - γs • ppaGradOp gw gθ S γ (u S s) (seq k S))
          - P_K (xStar - γs • ppaGradOp gw gθ S γ (u S s) xStar) by rw [hfix]]
        exact (hc.trans (mul_le_mul_of_nonneg_left ihk (Real.sqrt_nonneg _))).trans_eq
          (by simp only [one_pow, c, pow_succ']; ring)
    have hc1 : c < 1 := by rw [Real.sqrt_lt' one_pos, one_pow, sub_lt_self_iff]; positivity
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hc1).mul_const _))

section PPAStab
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw}
  {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {n : ℕ}

section
variable {S S' : Fin n → Z} {γ L : ℝ} {u₀ : Hw × Hθ} {u v : ℕ → Hw × Hθ} (hnb : Neighboring S S')
  (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hγ : 0 < γ) (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
  (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
  (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
  (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
  (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ L)
  (hu : IsPPAIter gw gθ W Θ S γ u₀ u) (hv : IsPPAIter gw gθ W Θ S' γ u₀ v)
include hnb hu₀ hγ hConcθ hConvW hDiffW hDiffθ hGradBound hu hv

/-- **Lemma (`lemma:PPA_stab`, `Appendix.tex:634-639`)**: for neighboring `S, S'` and PPA
sequences `u, v` from `u₀ ∈ W ×ˢ Θ`, `‖toLp 2 (u t) - toLp 2 (v t)‖ ≤ 2 * γ * L * t / n`. -/
theorem lemma_ppa_stab (t : ℕ) :
    ‖WithLp.toLp 2 (u t) - WithLp.toLp 2 (v t)‖ ≤ 2 * γ * L * (t : ℝ) / (n : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hnb; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i₀)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hGradBound u₀.1 hu₀.1 u₀.2 hu₀.2 (S i₀))
  induction t with
  | zero => simp [hu.1, hv.1]
  | succ t ih =>
    let u₁ := u (t + 1); let v₁ := v (t + 1); have mU := hu.mem_succ t; have mV := hv.mem_succ t
    let Δn := WithLp.toLp 2 u₁ - WithLp.toLp 2 v₁
    let Δc := WithLp.toLp 2 (u t) - WithLp.toLp 2 (v t)
    let term (i : Fin n) := ⟪gw u₁.1 u₁.2 (S i) - gw v₁.1 v₁.2 (S' i), v₁.1 - u₁.1⟫ -
      ⟪gθ u₁.1 u₁.2 (S i) - gθ v₁.1 v₁.2 (S' i), v₁.2 - u₁.2⟫
    have hr1 (a : Hw) : ⟪a, u₁.1 - v₁.1⟫ = -⟪a, v₁.1 - u₁.1⟫ := by rw [← inner_neg_right, neg_sub]
    have hr2 (b : Hθ) : ⟪b, u₁.2 - v₁.2⟫ = -⟪b, v₁.2 - u₁.2⟫ := by rw [← inner_neg_right, neg_sub]
    have hsum_le : ∑ i : Fin n, term i ≤ 2 * L * ‖Δn‖ := by
      have hoth : ∀ j ∈ Finset.univ.erase i₀, term j ≤ 0 := fun j hj ↦ by
        have hm := monotone_gradPair (φ := (f · · (S j))) (gw := (gw · · (S j)))
          (gθ := (gθ · · (S j))) mU.1 mV.1 mU.2 mV.2 (hConvW _ mU.2 _) (hConvW _ mV.2 _)
          (hConcθ _ mU.1 _) (hConcθ _ mV.1 _) (hDiffW _ mU.1 _ mU.2 _) (hDiffW _ mV.1 _ mV.2 _)
          (hDiffθ _ mU.1 _ mU.2 _) (hDiffθ _ mV.1 _ mV.2 _)
        simp only [term, (hi₀ j (Finset.mem_erase.mp hj).1).symm] at *; rw [hr1, hr2] at hm
        linarith
      have hi0 : term i₀ ≤ 2 * L * ‖Δn‖ := by
        let gU := WithLp.toLp 2 (gw u₁.1 u₁.2 (S i₀), -gθ u₁.1 u₁.2 (S i₀))
        let gV := WithLp.toLp 2 (gw v₁.1 v₁.2 (S' i₀), -gθ v₁.1 v₁.2 (S' i₀))
        have hsub : -gθ u₁.1 u₁.2 (S i₀) - -gθ v₁.1 v₁.2 (S' i₀) =
            -(gθ u₁.1 u₁.2 (S i₀) - gθ v₁.1 v₁.2 (S' i₀)) := by abel
        have hteq : term i₀ = -inner ℝ (gU - gV) Δn := by
          rw [WithLp.prod_inner_apply]; simp only [gU, gV, Δn, WithLp.ofLp_sub, Prod.fst_sub,
            Prod.snd_sub, term]; rw [hsub, inner_neg_left, hr1, hr2]; ring
        have h1 := (norm_sub_le gU gV).trans (add_le_add
          ((norm_toLp2_neg_snd _ _).trans_le (hGradBound _ mU.1 _ mU.2 (S i₀)))
          ((norm_toLp2_neg_snd _ _).trans_le (hGradBound _ mV.1 _ mV.2 (S' i₀))))
        rw [hteq]; nlinarith [neg_le_abs (inner ℝ (gU - gV) Δn),
          abs_real_inner_le_norm (gU - gV) Δn, mul_le_mul_of_nonneg_right h1 (norm_nonneg Δn)]
      rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ i₀)]
      linarith [Finset.sum_nonpos hoth]
    have hvi1 := (hu.2 t).2.2 _ mV.1 _ mV.2; have hvi2 := (hv.2 t).2.2 _ mU.1 _ mU.2
    have hvi_sum : ‖Δn‖ ^ 2 ≤ inner ℝ Δc Δn + γ * (n : ℝ)⁻¹ * ∑ i : Fin n, term i := by
      have hid : inner ℝ (Δn - Δc) (-Δn) + γ * (n : ℝ)⁻¹ * ∑ i : Fin n, term i =
          (⟪u₁.1 - (u t).1 + γ • empGradW gw S u₁.1 u₁.2, v₁.1 - u₁.1⟫ +
            ⟪u₁.2 - (u t).2 - γ • empGradθ gθ S u₁.1 u₁.2, v₁.2 - u₁.2⟫) +
          (⟪v₁.1 - (v t).1 + γ • empGradW gw S' v₁.1 v₁.2, u₁.1 - v₁.1⟫ +
            ⟪v₁.2 - (v t).2 - γ • empGradθ gθ S' v₁.1 v₁.2, u₁.2 - v₁.2⟫) := by
        rw [WithLp.prod_inner_apply]; simp only [Δn, Δc, term, WithLp.ofLp_sub, WithLp.ofLp_neg,
          Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, empGradW_apply, empGradθ_apply,
          inner_add_left, inner_sub_left, real_inner_smul_left, sum_inner, inner_neg_right,
          Finset.sum_sub_distrib, hr1, hr2]; ring
      rw [inner_sub_left, inner_neg_right, inner_neg_right, real_inner_self_eq_norm_sq] at hid
      linarith
    have hsq : ‖Δn‖ ^ 2 ≤ (‖Δc‖ + 2 * γ * L / (n : ℝ)) * ‖Δn‖ := by
      have := (le_abs_self (inner ℝ Δc Δn)).trans (abs_real_inner_le_norm Δc Δn)
      have := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hγ.le (inv_nonneg.mpr hn_pos.le))
      have : (‖Δc‖ + 2 * γ * L / (n : ℝ)) * ‖Δn‖ =
          ‖Δc‖ * ‖Δn‖ + γ * (n : ℝ)⁻¹ * (2 * L * ‖Δn‖) := by ring
      linarith
    rcases (norm_nonneg Δn).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · exact ((le_of_mul_le_mul_right (by simpa only [sq] using hsq) hpos).trans
        (add_le_add ih le_rfl)).trans_eq (by push_cast; ring)

theorem lemma_ppa_stab_avg (T : ℕ) :
    ‖WithLp.toLp 2 (ppaAvgIter u T) - WithLp.toLp 2 (ppaAvgIter v T)‖ ≤
      γ * L * ((T : ℝ) + 1) / (n : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hnb; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Fin.pos i₀)
  have hL : 0 ≤ L := (norm_nonneg _).trans (hGradBound u₀.1 hu₀.1 u₀.2 hu₀.2 (S i₀))
  have hsum (m : ℕ) : ∑ t ∈ Finset.range m, ((t : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 :=
    Nat.rec (by simp) (fun k ih ↦ by rw [Finset.sum_range_succ, ih]; push_cast; ring) m
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have hz : ppaAvgIter u 0 = 0 ∧ ppaAvgIter v 0 = 0 :=
      ⟨by simp [ppaAvgIter], by simp [ppaAvgIter]⟩
    rw [hz.1, hz.2, sub_self, norm_zero]; positivity
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have heq : WithLp.toLp 2 (ppaAvgIter u T) - WithLp.toLp 2 (ppaAvgIter v T) = (T : ℝ)⁻¹ •
      ∑ t ∈ Finset.range T, (WithLp.toLp 2 (u (t + 1)) - WithLp.toLp 2 (v (t + 1))) := by
    apply WithLp.ofLp_injective; ext <;> simp [ppaAvgIter, WithLp.ofLp_sum, Prod.fst_sum,
      Prod.snd_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using lemma_ppa_stab ⟨i₀, hi₀⟩ hu₀ hγ hConcθ hConvW
      hDiffW hDiffθ hGradBound hu hv (t + 1))) (inv_nonneg.mpr hT_pos.le)).trans_eq ?_
  rw [← Finset.sum_div, ← Finset.mul_sum, hsum T]; field_simp [hT_pos.ne', hn_pos.ne']

end

theorem isStableAlg_ppaAvgIter {T : ℕ} {γ L : ℝ} {u₀ : Hw × Hθ} {u : (Fin n → Z) → ℕ → Hw × Hθ}
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hγ : 0 < γ) (hL : 0 ≤ L) (hT : 1 ≤ T)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ L)
    (hu : ∀ S, IsPPAIter gw gθ W Θ S γ u₀ (u S)) :
    IsStableAlg (2 * γ * L * (T : ℝ) / (n : ℝ)) (Measure.dirac ())
      (fun S _ ↦ ppaAvgIter (u S) T) := by
  refine isStableAlg_iff.mpr ⟨by positivity, fun S S' hnb ↦ ?_⟩
  have h1 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith [(Nat.one_le_cast.mpr hT : (1 : ℝ) ≤ T)]
  have hle : ‖WithLp.toLp 2 (ppaAvgIter (u S) T) - WithLp.toLp 2 (ppaAvgIter (u S') T)‖ ≤
      2 * γ * L * (T : ℝ) / (n : ℝ) :=
    (lemma_ppa_stab_avg hnb hu₀ hγ hConcθ hConvW hDiffW hDiffθ hGradBound (hu S) (hu S') T).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (mul_nonneg hγ.le hL))
        (Nat.cast_nonneg n)).trans_eq (by ring))
  simpa only [integral_dirac, ← WithLp.toLp_sub] using
    ⟨(WithLp.norm_fst_le Hw _).trans hle, (WithLp.norm_snd_le Hw _).trans hle⟩

end PPAStab

private lemma norm_integral_sub_le {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz] {f₁ f₂ : Z → E} {C : ℝ}
    (hf₁ : Integrable f₁ Pz) (hf₂ : Integrable f₂ Pz) (hbd : ∀ z, ‖f₁ z - f₂ z‖ ≤ C) :
    ‖(∫ z, f₁ z ∂Pz) - ∫ z, f₂ z ∂Pz‖ ≤ C :=
  integral_sub hf₁ hf₂ ▸ (norm_integral_le_integral_norm _).trans
    ((integral_mono (hf₁.sub hf₂).norm (integrable_const C) hbd).trans (by simp [probReal_univ]))

private lemma hasLipschitzGrad_integral {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Z] {Pz : Measure Z}
    [IsProbabilityMeasure Pz] {φ : E → Z → ℝ} {g : E → Z → E} {ℓ : ℝ} (x₀ : E)
    (hSmooth : ∀ z, TauCeti.HasLipschitzGrad ℓ (φ · z) (g · z))
    (hφMeas : ∀ x, AEStronglyMeasurable (φ x) Pz) (hgMeas : ∀ x, AEStronglyMeasurable (g x) Pz)
    (hφ₀ : Integrable (φ x₀) Pz) (hg₀ : Integrable (g x₀) Pz) :
    (∀ x, Integrable (φ x) Pz) ∧ (∀ x, Integrable (g x) Pz) ∧
      TauCeti.HasLipschitzGrad ℓ (fun x ↦ ∫ z, φ x z ∂Pz) (fun x ↦ ∫ z, g x z ∂Pz) := by
  have hℓ : 0 ≤ ℓ := (hSmooth (nonempty_of_isProbabilityMeasure Pz).some).nonneg
  have hbd (r : ℝ) (z : Z) {y : E} (hy : ‖y - x₀‖ ≤ r) : ‖g y z‖ ≤ ‖g x₀ z‖ + ℓ * r := by
    nlinarith [(norm_le_norm_sub_add (g y z) (g x₀ z)).trans
      (add_le_add ((hSmooth z).lipschitz y x₀) le_rfl), mul_le_mul_of_nonneg_left hy hℓ]
  have hgI x : Integrable (g x) Pz := (hg₀.norm.add (integrable_const (ℓ * ‖x - x₀‖))).mono'
    (hgMeas x) (Eventually.of_forall fun z ↦ hbd ‖x - x₀‖ z le_rfl)
  have hφI x : Integrable (φ x) Pz :=
    ((hφ₀.norm.add (hg₀.norm.const_mul ‖x - x₀‖)).add (integrable_const (ℓ * ‖x - x₀‖ ^ 2))).mono'
      (hφMeas x) (Eventually.of_forall fun z ↦ by
        have hlip := norm_sub_le_of_hasFDerivWithin (convex_closedBall x₀ ‖x - x₀‖)
          (fun y _ ↦ (hSmooth z).hasFDerivAt y)
          (fun y hy ↦ hbd ‖x - x₀‖ z (by simpa only [mem_closedBall, dist_eq_norm] using hy))
          (mem_closedBall.mpr (by rw [dist_eq_norm])) (mem_closedBall_self (norm_nonneg _))
        have : |φ x z| ≤ |φ x z - φ x₀ z| + |φ x₀ z| := by
          simpa only [sub_zero] using abs_sub_le (φ x z) (φ x₀ z) 0
        simp only [Real.norm_eq_abs, Pi.add_apply] at hlip ⊢; nlinarith)
  refine ⟨hφI, hgI, hℓ, fun x ↦ ?_,
    fun x y ↦ norm_integral_sub_le (hgI x) (hgI y) fun z ↦ (hSmooth z).lipschitz x y⟩
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x 1) (F := φ)
    (F' := fun y z ↦ innerSL ℝ (g y z)) (bound := fun z ↦ ‖g x₀ z‖ + ℓ * (1 + ‖x - x₀‖))
    (ball_mem_nhds x zero_lt_one) (Eventually.of_forall hφMeas) (hφI x)
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable (hgMeas x))
    (Eventually.of_forall fun z y hy ↦ (norm_innerSL_real_le _).trans (hbd (1 + ‖x - x₀‖) z
      (by rw [mem_ball, dist_eq_norm] at hy; linarith [norm_sub_le_norm_sub_add_norm_sub y x x₀])))
    (hg₀.norm.add (integrable_const _)) (Eventually.of_forall fun z y _ ↦ (hSmooth z).hasFDerivAt y)
  rwa [(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).integral_comp_comm (hgI x)] at hd

private lemma hasFDerivAt_empRisk_fst {Hw Hθ Z : Type*} [NormedAddCommGroup Hw]
    [InnerProductSpace ℝ Hw] {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw} {n : ℕ}
    (S : Fin n → Z) (w : Hw) (θ : Hθ)
    (hd : ∀ i : Fin n, HasFDerivAt (fun w' ↦ f w' θ (S i)) (innerSL ℝ (gw w θ (S i))) w) :
    HasFDerivAt (fun w' ↦ empRisk f S w' θ) (innerSL ℝ (empGradW gw S w θ)) w := by
  have h2 : innerSL ℝ (empGradW gw S w θ) = (n : ℝ)⁻¹ • ∑ i, innerSL ℝ (gw w θ (S i)) := by
    ext v; simp [empGradW_apply, smul_apply, sum_apply]
  simpa only [empRisk_def, h2] using
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i).const_mul (n : ℝ)⁻¹

private lemma hasFDerivAt_empRisk_snd {Hw Hθ Z : Type*} [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {n : ℕ}
    (S : Fin n → Z) (w : Hw) (θ : Hθ)
    (hd : ∀ i : Fin n, HasFDerivAt (fun θ' ↦ f w θ' (S i)) (innerSL ℝ (gθ w θ (S i))) θ) :
    HasFDerivAt (empRisk f S w) (innerSL ℝ (empGradθ gθ S w θ)) θ := by
  have h2 : innerSL ℝ (empGradθ gθ S w θ) = (n : ℝ)⁻¹ • ∑ i, innerSL ℝ (gθ w θ (S i)) := by
    ext v; simp [empGradθ_apply, smul_apply, sum_apply]
  simpa only [show empRisk f S w = fun θ' ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f w θ' (S i) from rfl, h2]
    using (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd i).const_mul (n : ℝ)⁻¹

/-- **Lemma (`PPA_rate`, `Appendix.tex:651-659`)**: `T`-step time-averaged PPA from `(Pw 0, Pθ 0)`
satisfies `empPrimalDualRisk f W Θ S (w̄_T, θ̄_T) ≤ (C_e^2 + (C_e^w)^2) / (2 * γ * T)`. -/
theorem lemma_ppa_rate {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] {f : Hw → Hθ → Z → ℝ}
    {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw}
    {Pθ : Hθ → Hθ} {n T : ℕ} (S : Fin n → Z) {γ Ce Cew : ℝ} (hT : 1 ≤ T) (hγ : 0 < γ)
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ Θ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ W (fun w ↦ f w θ z))
    (hDiffW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w)
    (hDiffθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ)
    (hEmpMaxNe : ∀ w ∈ W, (empMaxSet f Θ S w).Nonempty) (hbddCe : BddAbove ((fun p :
      (Fin n → Z) × Hw ↦ infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce) (hEmpMinNe : ∀ θ ∈ Θ, (empWMinSet f W S θ).Nonempty)
    (hbddCew : BddAbove ((fun p : (Fin n → Z) × Hθ ↦ infDist 0 (empWMinSet f W p.1 p.2)) ''
      (univ ×ˢ Θ))) (hCew : empWCapacity f W Θ n ≤ Cew) {u : ℕ → Hw × Hθ}
    (hu : IsPPAIter gw gθ W Θ S γ (Pw 0, Pθ 0) u) :
    empPrimalDualRisk f W Θ S (ppaAvgIter u T).1 (ppaAvgIter u T).2 ≤
      (Ce ^ 2 + Cew ^ 2) / (2 * γ * (T : ℝ)) := by
  have hwC := convex_of_isConvexProj hPw; have hθC := convex_of_isConvexProj hPθ
  have havg := ppaAvgIter_mem hwC hθC hT fun t _ ↦ hu.mem_succ t
  have hCe_i := (le_csSup hbddCe ⟨(S, (ppaAvgIter u T).1), ⟨mem_univ S, havg.1⟩, rfl⟩).trans hCe
  have hCew_i := (le_csSup hbddCew ⟨(S, (ppaAvgIter u T).2), ⟨mem_univ S, havg.2⟩, rfl⟩).trans hCew
  have hCenn := infDist_nonneg.trans hCe_i; have hCewnn := infDist_nonneg.trans hCew_i
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hpair (w' : Hw) (θ' : Hθ) (hw' : w' ∈ W) (hθ' : θ' ∈ Θ) :
      empRisk f S (ppaAvgIter u T).1 θ' - empRisk f S w' (ppaAvgIter u T).2 ≤
        (‖Pw 0 - w'‖ ^ 2 + ‖Pθ 0 - θ'‖ ^ 2) / (2 * γ * (T : ℝ)) := by
    let z := WithLp.toLp 2 (w', θ')
    have hstep t : empRisk f S (u (t + 1)).1 θ' - empRisk f S w' (u (t + 1)).2 ≤
        (‖WithLp.toLp 2 (u t) - z‖ ^ 2 - ‖WithLp.toLp 2 (u (t + 1)) - z‖ ^ 2) / (2 * γ) := by
      let u₁ := u (t + 1); let ut := WithLp.toLp 2 (u t); let ut1 := WithLp.toLp 2 u₁
      have hm := hu.mem_succ t
      have hconc := concaveOn_le_add_inner_of_hasFDerivAt (g := fun θ'' ↦ empGradθ gθ S u₁.1 θ'')
        (concaveOn_empRisk S u₁.1 hθC fun i ↦ hConcθ _ hm.1 (S i)) hm.2 hθ'
        (hasFDerivAt_empRisk_snd S u₁.1 u₁.2 fun i ↦ hDiffθ _ hm.1 _ hm.2 (S i))
      have hconv := convexOn_add_inner_le_of_hasFDerivAt (g := fun w'' ↦ empGradW gw S w'' u₁.2)
        (convexOn_empRisk S u₁.2 hwC fun i ↦ hConvW _ hm.2 (S i)) hm.1 hw'
        (hasFDerivAt_empRisk_fst S u₁.1 u₁.2 fun i ↦ hDiffW _ hm.1 _ hm.2 (S i))
      have hsq := norm_add_sq_real (ut1 - ut) (z - ut1)
      rw [show ut1 - ut + (z - ut1) = z - ut by abel, norm_sub_rev z ut, norm_sub_rev z ut1] at hsq
      have hvi := (hu.2 t).2.2 w' hw' θ' hθ'; simp only [inner_add_left, inner_sub_left,
        real_inner_smul_left] at hvi
      have hvp : γ * (inner ℝ (empGradθ gθ S u₁.1 u₁.2) (θ' - u₁.2) -
          inner ℝ (empGradW gw S u₁.1 u₁.2) (w' - u₁.1)) ≤ inner ℝ (ut1 - ut) (z - ut1) := by
        simp only [ut1, ut, z, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
          Prod.snd_sub, inner_sub_left]; linarith
      rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg ‖ut1 - ut‖]
    have hsum := (Finset.sum_le_sum fun t _ ↦ hstep t).trans_eq (by
      rw [← Finset.sum_div, Finset.sum_range_sub' (fun t ↦ ‖WithLp.toLp 2 (u t) - z‖ ^ 2) T])
    have htele : (‖WithLp.toLp 2 (u 0) - z‖ ^ 2 - ‖WithLp.toLp 2 (u T) - z‖ ^ 2) / (2 * γ) ≤
        (‖Pw 0 - w'‖ ^ 2 + ‖Pθ 0 - θ'‖ ^ 2) / (2 * γ) := div_le_div_of_nonneg_right (by
      rw [hu.1, ← WithLp.toLp_sub, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
        WithLp.toLp_snd, Prod.fst_sub, Prod.snd_sub]; exact sub_le_self _ (sq_nonneg _))
      (by positivity)
    have hj1 := convexOn_map_avg_le (convexOn_empRisk S θ' hwC fun i ↦ hConvW θ' hθ' (S i)) hT
      fun t _ ↦ (hu.mem_succ t).1
    have hj2 := concaveOn_le_map_avg (concaveOn_empRisk S w' hθC fun i ↦ hConcθ w' hw' (S i)) hT
      fun t _ ↦ (hu.mem_succ t).2
    have hdiv := div_le_div_of_nonneg_right (hsum.trans htele) hT_pos.le
    rw [Finset.sum_sub_distrib, sub_div, div_eq_inv_mul _ (T : ℝ), div_eq_inv_mul _ (T : ℝ),
      div_div] at hdiv; simp only [ppaAvgIter_fst, ppaAvgIter_snd] at hj1 hj2 ⊢; linarith
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_; let δ := min 1 (γ * (T : ℝ) * η / (Ce + Cew + 1))
  have hδpos : 0 < δ := lt_min zero_lt_one (div_pos (by positivity) (by linarith))
  have hδ2 : δ * (Ce + Cew + 1) ≤ γ * (T : ℝ) * η :=
    (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  obtain ⟨θS, hθSM, hθSN⟩ := exists_norm_lt_of_infDist_lt (hEmpMaxNe _ havg.1) hCe_i hδpos
  obtain ⟨wS, hwSM, hwSN⟩ := exists_norm_lt_of_infDist_lt (hEmpMinNe _ havg.2) hCew_i hδpos
  have hpd := hpair wS θS hwSM.1 hθSM.1; rw [empPrimalDualRisk_def,
    primalEmpRisk_eq_of_mem_empMaxSet hθSM, dualEmpMin_eq_of_mem_empWMinSet hwSM]
  have hsq : ‖Pw 0 - wS‖ ^ 2 + ‖Pθ 0 - θS‖ ^ 2 < (Cew + δ) ^ 2 + (Ce + δ) ^ 2 := add_lt_add
    (sq_lt_sq' (by linarith [norm_nonneg (Pw 0 - wS)])
      ((norm_proj_zero_sub_le hPw hwSM.1).trans_lt hwSN))
    (sq_lt_sq' (by linarith [norm_nonneg (Pθ 0 - θS)])
      ((norm_proj_zero_sub_le hPθ hθSM.1).trans_lt hθSN))
  have hnum : (Cew + δ) ^ 2 + (Ce + δ) ^ 2 ≤ Ce ^ 2 + Cew ^ 2 + 2 * γ * (T : ℝ) * η := by
    nlinarith [mul_le_mul_of_nonneg_left
      (min_le_left 1 (γ * (T : ℝ) * η / (Ce + Cew + 1))) hδpos.le]
  exact hpd.trans_lt (by
    rw [div_lt_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]; linarith)

section PPAGen
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw] [CompleteSpace Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ] [MeasurableSpace Z]
  {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw}
  {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n T : ℕ}
  {ℓ γ Cp Cpw L : ℝ} {u : (Fin n → Z) → ℕ → Hw × Hθ} (hn : 1 ≤ n) (hT : 1 ≤ T) (hγ : 0 < γ)
  (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
  (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ univ (fun θ ↦ f w θ z))
  (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ univ (fun w ↦ f w θ z))
  (hSmoothθ : ∀ w ∈ W, ∀ z, TauCeti.HasLipschitzGrad ℓ (fun θ ↦ f w θ z) (fun θ ↦ gθ w θ z))
  (hSmoothW : ∀ θ ∈ Θ, ∀ z, TauCeti.HasLipschitzGrad ℓ (fun w ↦ f w θ z) (fun w ↦ gw w θ z))
  (hGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z, ‖gθ w₁ θ z - gθ w₂ θ z‖ ≤ ℓ * ‖w₁ - w₂‖)
  (hGradθ : ∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z, ‖gw w θ₁ z - gw w θ₂ z‖ ≤ ℓ * ‖θ₁ - θ₂‖)
  (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ L)
  (hfMeas : ∀ w θ, AEStronglyMeasurable (f w θ) Pz)
  (hgwMeas : ∀ w θ, AEStronglyMeasurable (gw w θ) Pz)
  (hgθMeas : ∀ w θ, AEStronglyMeasurable (gθ w θ) Pz) (hfInt₀ : Integrable (f (Pw 0) (Pθ 0)) Pz)
  (hPopMaxNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
  (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
  (hCp : popThetaCapacity f Pz W Θ ≤ Cp) (hPopMinNe : ∀ θ ∈ Θ, (popWMinSet f Pz W θ).Nonempty)
  (hbddCpw : BddAbove ((fun θ ↦ infDist 0 (popWMinSet f Pz W θ)) '' Θ))
  (hCpw : popWCapacity f Pz W Θ ≤ Cpw)
  (hBddEmpMax : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
  (hBddEmpMin : ∀ S : Fin n → Z, ∀ θ ∈ Θ, BddBelow ((fun w ↦ empRisk f S w θ) '' W))
  (hIntEmpP : Integrable (fun S : Fin n → Z ↦ primalEmpRisk f Θ S (ppaAvgIter (u S) T).1)
    (Measure.pi fun _ ↦ Pz))
  (hIntEmpDual : Integrable (fun S : Fin n → Z ↦ dualEmpMin f W S (ppaAvgIter (u S) T).2)
    (Measure.pi fun _ ↦ Pz)) (hu : ∀ S, IsPPAIter gw gθ W Θ S γ (Pw 0, Pθ 0) (u S))
include hn hT hγ hPw hPθ hConcθ hConvW hSmoothθ hSmoothW hGradW hGradθ hGradBound hfMeas hgwMeas
  hgθMeas hfInt₀ hPopMaxNe hbddCp hCp hPopMinNe hbddCpw hCpw hBddEmpMax hBddEmpMin hIntEmpP
  hIntEmpDual hu

private lemma ppa_pd_cc_prep :
    genErrPrimalDual f Pz W Θ (Measure.dirac ()) (fun S _ ↦ ppaAvgIter (u S) T) ≤
      (Real.sqrt (4 * L * ℓ * Cp ^ 2) + Real.sqrt (4 * L * ℓ * Cpw ^ 2)) *
          Real.sqrt (2 * γ * L * (T : ℝ) / (n : ℝ)) + 4 * γ * L ^ 2 * (T : ℝ) / (n : ℝ) ∧
    Integrable (fun S : Fin n → Z ↦
      popPrimalDualRisk f Pz W Θ (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2)
      (Measure.pi fun _ ↦ Pz) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz; obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure Pz
  have hℓ : 0 ≤ ℓ := (hSmoothW (Pθ 0) (hPθ.mem 0) z₀).nonneg
  have hL : 0 ≤ L := (norm_nonneg _).trans (hGradBound _ (hPw.mem 0) _ (hPθ.mem 0) z₀)
  have hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖) := fun w₁ hw₁ w₂ hw₂ θ₁ h₁ θ₂ h₂ z ↦ by
    have h1 := norm_sub_le_of_hasFDerivWithin (convex_of_isConvexProj hPw)
      (fun w _ ↦ (hSmoothW θ₁ h₁ z).hasFDerivAt w)
      (fun w hw ↦ (WithLp.norm_fst_le Hw _).trans (hGradBound w hw θ₁ h₁ z)) hw₁ hw₂
    have h2 := norm_sub_le_of_hasFDerivWithin (convex_of_isConvexProj hPθ)
      (fun θ _ ↦ (hSmoothθ w₂ hw₂ z).hasFDerivAt θ)
      (fun θ hθ ↦ (WithLp.norm_snd_le Hw _).trans (hGradBound w₂ hw₂ θ hθ z)) h₁ h₂
    linarith [abs_sub_le (f w₁ θ₁ z) (f w₂ θ₁ z) (f w₂ θ₂ z)]
  have hGB0 z := hGradBound _ (hPw.mem 0) _ (hPθ.mem 0) z
  have hgw₀ : Integrable (gw (Pw 0) (Pθ 0)) Pz := (integrable_const L).mono' (hgwMeas _ _)
    (Eventually.of_forall fun z ↦ (WithLp.norm_fst_le Hw _).trans (hGB0 z))
  have hgθ₀ : Integrable (gθ (Pw 0) (Pθ 0)) Pz := (integrable_const L).mono' (hgθMeas _ _)
    (Eventually.of_forall fun z ↦ (WithLp.norm_snd_le Hw _).trans (hGB0 z))
  have hfW₀ := (hasLipschitzGrad_integral (Pw 0) (hSmoothW (Pθ 0) (hPθ.mem 0))
    (fun w ↦ hfMeas w _) (fun w ↦ hgwMeas w _) hfInt₀ hgw₀).1
  have hθP w hw := hasLipschitzGrad_integral (Pθ 0) (hSmoothθ w hw) (hfMeas w) (hgθMeas w) (hfW₀ w)
    ((hgθ₀.norm.add (integrable_const (ℓ * ‖w - Pw 0‖))).mono' (hgθMeas w _)
      (Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply]
        linarith [(norm_le_norm_sub_add (gθ w (Pθ 0) z) (gθ (Pw 0) (Pθ 0) z)).trans
          (add_le_add (hGradW w hw _ (hPw.mem 0) _ (hPθ.mem 0) z) le_rfl)]))
  have hwP θ hθ := hasLipschitzGrad_integral (Pw 0) (hSmoothW θ hθ) (fun w ↦ hfMeas w θ)
    (fun w ↦ hgwMeas w θ) ((hθP _ (hPw.mem 0)).1 θ) ((hgw₀.norm.add
      (integrable_const (ℓ * ‖θ - Pθ 0‖))).mono' (hgwMeas _ θ) (Eventually.of_forall fun z ↦ by
        simp only [Pi.add_apply]
        linarith [(norm_le_norm_sub_add (gw (Pw 0) θ z) (gw (Pw 0) (Pθ 0) z)).trans
          (add_le_add (hGradθ _ (hPw.mem 0) θ hθ _ (hPθ.mem 0) z) le_rfl)]))
  have hLipW' : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gw w₁ θ₁ z - gw w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖) := fun w₁ _ w₂ hw₂ θ₁ h₁ θ₂ h₂ z ↦ by
    linarith [(norm_sub_le_norm_sub_add_norm_sub (gw w₁ θ₁ z) (gw w₂ θ₁ z) (gw w₂ θ₂ z)).trans
      (add_le_add ((hSmoothW θ₁ h₁ z).lipschitz w₁ w₂) (hGradθ w₂ hw₂ θ₁ h₁ θ₂ h₂ z))]
  have hLipθ' : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z,
      ‖gθ w₁ θ₁ z - gθ w₂ θ₂ z‖ ≤ ℓ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖) := fun w₁ hw₁ w₂ _ θ₁ h₁ θ₂ h₂ z ↦ by
    linarith [(norm_sub_le_norm_sub_add_norm_sub (gθ w₁ θ₁ z) (gθ w₁ θ₂ z) (gθ w₂ θ₂ z)).trans
      (add_le_add ((hSmoothθ w₁ hw₁ z).lipschitz θ₁ θ₂) (hGradW w₁ hw₁ _ (by assumption) θ₂ h₂ z))]
  have hCθ' w hw z := (hConcθ w hw z).subset (subset_univ _) (convex_of_isConvexProj hPθ)
  have hCW' θ hθ z := (hConvW θ hθ z).subset (subset_univ _) (convex_of_isConvexProj hPw)
  have hDW : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w :=
    fun _ _ θ hθ z ↦ (hSmoothW θ hθ z).hasFDerivAt _
  have hDθ : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ :=
    fun w hw _ _ z ↦ (hSmoothθ w hw z).hasFDerivAt _
  have hMU t := aestronglyMeasurable_ppaIter hPw hPθ hℓ hγ hCθ' hCW' hDW hDθ hLipW' hLipθ'
    (fun w _ θ _ ↦ hgwMeas w θ) (fun w _ θ _ ↦ hgθMeas w θ) hu t
  have hMW : AEStronglyMeasurable (fun p : (Fin n → Z) × Unit ↦ (ppaAvgIter (u p.1) T).1)
      (PS.prod (Measure.dirac ())) := by
    simp only [ppaAvgIter_fst]
    exact ((Finset.aestronglyMeasurable_fun_sum (Finset.range T) fun t _ ↦
      continuous_fst.comp_aestronglyMeasurable (hMU (t + 1))).const_smul
      (T : ℝ)⁻¹).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst)
  have hMθ : AEStronglyMeasurable (fun p : (Fin n → Z) × Unit ↦ (ppaAvgIter (u p.1) T).2)
      (PS.prod (Measure.dirac ())) := by
    simp only [ppaAvgIter_snd]
    exact ((Finset.aestronglyMeasurable_fun_sum (Finset.range T) fun t _ ↦
      continuous_snd.comp_aestronglyMeasurable (hMU (t + 1))).const_smul
      (T : ℝ)⁻¹).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst)
  have hBbd S := norm_ppaAvgIter_le (hu S) ⟨hPw.mem 0, hPθ.mem 0⟩ hγ hL hGradBound hT
  have hBW : Integrable (fun p : (Fin n → Z) × Unit ↦ ‖(ppaAvgIter (u p.1) T).1‖)
      (PS.prod (Measure.dirac ())) := (integrable_const _).mono' hMW.norm
    (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hBbd p.1).1)
  have hBθ : Integrable (fun p : (Fin n → Z) × Unit ↦ ‖(ppaAvgIter (u p.1) T).2‖)
      (PS.prod (Measure.dirac ())) := (integrable_const _).mono' hMθ.norm
    (Eventually.of_forall fun p ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact (hBbd p.1).2)
  have hMem S := ppaAvgIter_mem (convex_of_isConvexProj hPw) (convex_of_isConvexProj hPθ) hT
    fun t _ ↦ (hu S).mem_succ t
  have hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz := fun w hw θ _ ↦ (hθP w hw).1 θ
  have hpd := thm_pd_cc (alg := fun S _ ↦ ppaAvgIter (u S) T) hn hℓ hL hPw hPθ
    (fun S _ ↦ (hMem S).1) (fun S _ ↦ (hMem S).2)
    (fun w hw ↦ concaveOn_popRisk (hConcθ w hw) fun θ _ ↦ (hθP w hw).1 θ)
    (fun θ hθ ↦ convexOn_popRisk (hConvW θ hθ) fun w _ ↦ (hwP θ hθ).1 w)
    (fun w hw ↦ (hθP w hw).2.2) (fun θ hθ ↦ (hwP θ hθ).2.2)
    (fun w₁ hw₁ w₂ hw₂ θ hθ ↦ norm_integral_sub_le ((hθP w₁ hw₁).2.1 θ)
      ((hθP w₂ hw₂).2.1 θ) fun z ↦ hGradW w₁ hw₁ w₂ hw₂ θ hθ z)
    (fun w hw θ₁ h₁ θ₂ h₂ ↦ norm_integral_sub_le ((hwP θ₁ h₁).2.1 w)
      ((hwP θ₂ h₂).2.1 w) fun z ↦ hGradθ w hw θ₁ h₁ θ₂ h₂ z)
    hPopMaxNe hbddCp hCp hPopMinNe hbddCpw hCpw hLip
    (isStableAlg_ppaAvgIter ⟨hPw.mem 0, hPθ.mem 0⟩ hγ hL hT hCθ' hCW' hDW hDθ hGradBound hu)
    hfInt hBddEmpMax hBddEmpMin hMW hMθ hBW hBθ (fun _ _ _ ↦ integrable_const _)
    (fun _ _ _ ↦ integrable_const _) (measurePreserving_fst.integrable_comp_of_integrable hIntEmpP)
    (measurePreserving_fst.integrable_comp_of_integrable hIntEmpDual)
    (fun _ ↦ integrable_dirac eNorm_lt_top) (fun _ ↦ integrable_dirac eNorm_lt_top)
  have hPopPD := integrable_popPrimalDualRisk_of_lip hL (fun S _ ↦ (hMem S).1)
    (fun S _ ↦ (hMem S).2) hPopMaxNe hbddCp hCp hPopMinNe hbddCpw hCpw hLip hfInt hMW hMθ hBW hBθ
  exact ⟨hpd.trans_eq (by ring),
    (measurePreserving_prodMk_dirac PS).integrable_comp_of_integrable hPopPD⟩

/-- **Theorem (`PPA_gen`, `Appendix.tex:640-649`)**: primal-dual generalization error of `T`-step
time-averaged PPA on a smooth convex–concave saddle problem:
`ζ_{gen}^{PD}(A_PPA) ≤ (√(4 L ℓ C_p^2) + √(4 L ℓ (C_p^w)^2)) √(2 γ L T / n) + 4 γ L^2 T / n`. -/
theorem thm_ppa_gen :
    genErrPrimalDual f Pz W Θ (Measure.dirac ()) (fun S _ ↦ ppaAvgIter (u S) T) ≤
      (Real.sqrt (4 * L * ℓ * Cp ^ 2) + Real.sqrt (4 * L * ℓ * Cpw ^ 2)) *
          Real.sqrt (2 * γ * L * (T : ℝ) / (n : ℝ)) + 4 * γ * L ^ 2 * (T : ℝ) / (n : ℝ) :=
  (ppa_pd_cc_prep hn hT hγ hPw hPθ hConcθ hConvW hSmoothθ hSmoothW hGradW hGradθ hGradBound
    hfMeas hgwMeas hgθMeas hfInt₀ hPopMaxNe hbddCp hCp hPopMinNe hbddCpw hCpw hBddEmpMax
    hBddEmpMin hIntEmpP hIntEmpDual hu).1

end PPAGen

/-- **Theorem (`Appendix.tex:651-659`)**: expected population primal-dual risk of `T`-step
time-averaged PPA with `1 / (2 ℓ) ≤ γ`: `E_S[Δ^{PD}(w̄_T, θ̄_T)] ≤ ℓ (C_e^2 + (C_e^w)^2) / T +`
`(√(4 L ℓ C_p^2) + √(4 L ℓ (C_p^w)^2)) √(2 γ L T / n) + 4 γ L^2 T / n`. -/
theorem thm_ppa_pop_pd_risk {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [CompleteSpace Hw] [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ]
    [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz] {f : Hw → Hθ → Z → ℝ}
    {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw}
    {Pθ : Hθ → Hθ} {n T : ℕ} {ℓ γ Cp Cpw Ce Cew L : ℝ} {u : (Fin n → Z) → ℕ → Hw × Hθ}
    (hn : 1 ≤ n) (hT : 1 ≤ T) (hℓ : 0 < ℓ) (hγℓ : 1 / (2 * ℓ) ≤ γ)
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hConcθ : ∀ w ∈ W, ∀ z, ConcaveOn ℝ univ (fun θ ↦ f w θ z))
    (hConvW : ∀ θ ∈ Θ, ∀ z, ConvexOn ℝ univ (fun w ↦ f w θ z))
    (hSmoothθ : ∀ w ∈ W, ∀ z, TauCeti.HasLipschitzGrad ℓ (fun θ ↦ f w θ z) (fun θ ↦ gθ w θ z))
    (hSmoothW : ∀ θ ∈ Θ, ∀ z, TauCeti.HasLipschitzGrad ℓ (fun w ↦ f w θ z) (fun w ↦ gw w θ z))
    (hGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ∀ z, ‖gθ w₁ θ z - gθ w₂ θ z‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hGradθ : ∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z, ‖gw w θ₁ z - gw w θ₂ z‖ ≤ ℓ * ‖θ₁ - θ₂‖)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ L)
    (hfMeas : ∀ w θ, AEStronglyMeasurable (f w θ) Pz)
    (hgwMeas : ∀ w θ, AEStronglyMeasurable (gw w θ) Pz)
    (hgθMeas : ∀ w θ, AEStronglyMeasurable (gθ w θ) Pz) (hfInt₀ : Integrable (f (Pw 0) (Pθ 0)) Pz)
    (hPopMaxNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp) (hPopMinNe : ∀ θ ∈ Θ, (popWMinSet f Pz W θ).Nonempty)
    (hbddCpw : BddAbove ((fun θ ↦ infDist 0 (popWMinSet f Pz W θ)) '' Θ))
    (hCpw : popWCapacity f Pz W Θ ≤ Cpw)
    (hEmpMaxNe : ∀ S : Fin n → Z, ∀ w ∈ W, (empMaxSet f Θ S w).Nonempty) (hbddCe : BddAbove ((fun
      p : (Fin n → Z) × Hw ↦ infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe : empThetaCapacity f W Θ n ≤ Ce)
    (hEmpMinNe : ∀ S : Fin n → Z, ∀ θ ∈ Θ, (empWMinSet f W S θ).Nonempty) (hbddCew : BddAbove ((fun
      p : (Fin n → Z) × Hθ ↦ infDist 0 (empWMinSet f W p.1 p.2)) '' (univ ×ˢ Θ)))
    (hCew : empWCapacity f W Θ n ≤ Cew)
    (hIntEmpP : Integrable (fun S : Fin n → Z ↦ primalEmpRisk f Θ S (ppaAvgIter (u S) T).1)
      (Measure.pi fun _ ↦ Pz))
    (hIntEmpDual : Integrable (fun S : Fin n → Z ↦ dualEmpMin f W S (ppaAvgIter (u S) T).2)
      (Measure.pi fun _ ↦ Pz)) (hu : ∀ S, IsPPAIter gw gθ W Θ S γ (Pw 0, Pθ 0) (u S)) :
    ∫ S : Fin n → Z, popPrimalDualRisk f Pz W Θ (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2
        ∂(Measure.pi fun _ ↦ Pz) ≤ ℓ * (Ce ^ 2 + Cew ^ 2) / (T : ℝ) +
      (Real.sqrt (4 * L * ℓ * Cp ^ 2) + Real.sqrt (4 * L * ℓ * Cpw ^ 2)) *
        Real.sqrt (2 * γ * L * (T : ℝ) / (n : ℝ)) + 4 * γ * L ^ 2 * (T : ℝ) / (n : ℝ) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hγ : 0 < γ := (div_pos one_pos (by positivity)).trans_le hγℓ
  have hinv : 1 / (2 * γ) ≤ ℓ := by rw [div_le_iff₀ (by positivity)] at hγℓ ⊢; linarith
  obtain ⟨hgen, hPopPDInt⟩ := ppa_pd_cc_prep hn hT hγ hPw hPθ hConcθ hConvW hSmoothθ hSmoothW
    hGradW hGradθ hGradBound hfMeas hgwMeas hgθMeas hfInt₀ hPopMaxNe hbddCp hCp hPopMinNe hbddCpw
    hCpw
    (fun S w hw ↦
      let ⟨θ, hθ⟩ := hEmpMaxNe S w hw; ⟨_, by rintro _ ⟨y, hy, rfl⟩; exact hθ.2 hy⟩)
    (fun S θ hθ ↦ let ⟨w, hw⟩ := hEmpMinNe S θ hθ; ⟨_, by rintro _ ⟨x, hx, rfl⟩; exact hw.2 hx⟩)
    hIntEmpP hIntEmpDual hu
  have hEmpPDInt : Integrable (fun S : Fin n → Z ↦
      empPrimalDualRisk f W Θ S (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2) PS := by
    convert hIntEmpP.sub hIntEmpDual using 1; ext S; simp [empPrimalDualRisk_def]
  have hSplit : ∫ S : Fin n → Z,
        popPrimalDualRisk f Pz W Θ (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2 ∂PS =
      genErrPrimalDual f Pz W Θ (Measure.dirac ()) (fun S _ ↦ ppaAvgIter (u S) T) +
        ∫ S : Fin n → Z,
          empPrimalDualRisk f W Θ S (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2 ∂PS := by
    rw [genErrPrimalDual_def]; simp_rw [integral_dirac]; dsimp only [PS]
    have := integral_add (hPopPDInt.sub hEmpPDInt) hEmpPDInt
    simpa only [Pi.sub_apply, sub_add_cancel]
  have hRateInt : ∫ S : Fin n → Z,
      empPrimalDualRisk f W Θ S (ppaAvgIter (u S) T).1 (ppaAvgIter (u S) T).2 ∂PS ≤
      ℓ * (Ce ^ 2 + Cew ^ 2) / (T : ℝ) := by
    dsimp only [PS]; simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using
      integral_mono hEmpPDInt (integrable_const _) fun S ↦ (lemma_ppa_rate S hT hγ hPw hPθ
        (fun w hw z ↦ (hConcθ w hw z).subset (subset_univ _) (convex_of_isConvexProj hPθ))
        (fun θ hθ z ↦ (hConvW θ hθ z).subset (subset_univ _) (convex_of_isConvexProj hPw))
        (fun _ _ θ hθ z ↦ (hSmoothW θ hθ z).hasFDerivAt _)
        (fun w hw _ _ z ↦ (hSmoothθ w hw z).hasFDerivAt _) (hEmpMaxNe S) hbddCe hCe (hEmpMinNe S)
        hbddCew hCew (hu S)).trans (by
          rw [show (Ce ^ 2 + Cew ^ 2) / (2 * γ * (T : ℝ)) =
            (1 / (2 * γ)) * ((Ce ^ 2 + Cew ^ 2) / T) by ring, show ℓ * (Ce ^ 2 + Cew ^ 2) / (T : ℝ)
            = ℓ * ((Ce ^ 2 + Cew ^ 2) / T) by ring]
          exact mul_le_mul_of_nonneg_right hinv
            (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Nat.cast_nonneg T)))
  linarith

end ProximalPointAlgorithm

end Papers.arxiv_2206_04502

end
