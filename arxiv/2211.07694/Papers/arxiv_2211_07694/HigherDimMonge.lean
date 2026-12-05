module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.HigherDimAssets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2211_07694.PartialOT
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.MeasurableSpace.Metric
import TauCeti.MeasureTheory.OptimalTransport.MeasurableSelection

/-!
# Higher-Dimensional Assets: Repaired Monge Uniqueness (Theorem 26)

This module formalizes the Monge graphical concentration and uniqueness theorem (Theorem 26) of
Section 5 of Ennaji–Mérigot–Nenna–Pass (`arXiv:2211.07694v1`) under standard Lean axioms: the
repaired higher-dimensional Monge graphical concentration and uniqueness theorems under
ray-convexity (or convexity) of the twisted gradient image $D_{x_1} b(x_1, X_2)$, together with an
explicit two-dimensional intended-domain witness. Local Lipschitz submanifold support dimension
bounds (Proposition 28) are proved in `Papers.«arxiv-2211.07694».HigherDimSubmanifold`.

## Main declarations

* `Papers.«arxiv-2211.07694».spectralMeasure_singleton_zero_eq_zero_iff`: equivalence between
  `volume {m ∈ [0, 1] | α m = 0} = 0` and `spectralMeasure α {0} = 0` for bounded spectral
  functions `α`.
* `Papers.«arxiv-2211.07694».exists_mongeMaps_active_of_isRayConvexSet`: for any optimal augmented
  plan `π`, its restriction away from `α = 0` concentrates on a Borel-measurable graph
  `x₁ ↦ (T₀ x₁, T₂ x₁)` over `x₁`, and the active tail marginal concentrates on the graph of `T₂`.
* `Papers.«arxiv-2211.07694».existsUnique_isOptimalRiskCoupling_and_monge_of_isRayConvexSet` and
  `Papers.«arxiv-2211.07694».existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage`:
  repaired Monge graphical concentration and uniqueness of the worst-case spectral risk coupling
  when `volume {m ∈ [0, 1] | α m = 0} = 0` (equivalently `spectralMeasure α {0} = 0`) and
  `gradX1 b x₁ '' X₂` is ray-convex (in particular convex) for each `x₁ ∈ X₁`.
* `Papers.«arxiv-2211.07694».exists_higherDimMonge_witness_dim2`: explicit 2D intended-domain
  witness satisfying all hypotheses of the repaired Monge uniqueness theorem.

## Source correspondence

* Section 5 (`\label{section:hdim}`, `\label{prop: higher dimensional assets monge sol}`,
  lines 739–788):
  `spectralMeasure_singleton_zero_eq_zero_iff`, `exists_mongeMaps_active_of_isRayConvexSet`,
  `existsUnique_isOptimalRiskCoupling_and_monge_of_isRayConvexSet`,
  `existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage`,
  `exists_higherDimMonge_witness_dim2`.

## Formalization notes

* In `arXiv:2211.07694v1`, Section 5 (`\label{prop: higher dimensional assets monge sol}`,
  lines 739–788), the implicit-differentiation proof along `α D_{x_1} b(x_1, x_2) = D u_1(x_1)`
  requires each ray segment between active points in `D_{x_1} b(x_1, X_2)` to remain in
  `D_{x_1} b(x_1, X_2)` (`IsRayConvexSet`, implied by `Convex`). Without ray-convexity, optimal
  risk couplings need neither be of Monge type nor unique (see
  `Papers.«arxiv-2211.07694».counterexample_unmodified_higherDimMonge`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Equivalence of `{α = 0}` nullness conditions -/

/-- For a bounded spectral function `α`, `{m ∈ [0, 1] | α m = 0}` has zero Lebesgue measure if
and only if `spectralMeasure α {0} = 0`. -/
theorem spectralMeasure_singleton_zero_eq_zero_iff {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) :
    volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0 ↔ spectralMeasure α {0} = 0 := by
  have hspec : spectralMeasure α {0} = volume ({m ∈ Set.Ioo (0 : ℝ) 1 | α m = 0}) := by
    rw [spectralMeasure_def,
      Measure.map_apply_of_aemeasurable hα.aemeasurable_restrict_Ioo (measurableSet_singleton 0),
      Measure.restrict_apply' measurableSet_Ioo]
    congr 1; ext m; simp [Set.mem_inter_iff, and_comm]
  rw [hspec]
  have hdiff_sub : {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} \ {m ∈ Set.Ioo (0 : ℝ) 1 | α m = 0} ⊆
      ({0, 1} : Set ℝ) := fun m ⟨⟨hm0, hm1⟩, hnot⟩ ↦ by
    rcases eq_or_lt_of_le hm0.1 with rfl | hgt
    · exact Set.mem_insert 0 _
    · rcases eq_or_lt_of_le hm0.2 with rfl | hlt
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton 1)
      · exact (hnot ⟨⟨hgt, hlt⟩, hm1⟩).elim
  have hdiff_null :
      volume ({m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} \ {m ∈ Set.Ioo (0 : ℝ) 1 | α m = 0}) = 0 :=
    measure_mono_null hdiff_sub ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)
  refine ⟨fun h ↦ measure_mono_null
    (show {m ∈ Set.Ioo (0 : ℝ) 1 | α m = 0} ⊆ {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} from
      fun m hm ↦ ⟨Set.Ioo_subset_Icc_self hm.1, hm.2⟩) h,
    fun h ↦ measure_mono_null (fun m hm ↦ ?_) (measure_union_null h hdiff_null)⟩
  by_cases hI : m ∈ {m ∈ Set.Ioo (0 : ℝ) 1 | α m = 0}
  · exact Or.inl hI
  · exact Or.inr ⟨hm, hI⟩

/-! ### 2. Repaired Theorem 26: Fibrewise uniqueness, Monge concentration, and uniqueness -/

private lemma exists_optimalMultiPlan_aug_dim2 {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : Continuous b) :
    ∃ π, IsOptimalMultiPlan
      (augMarginals α ![μ₁, μ₂]) (effectiveSurplus (fun x ↦ b (x 0, x 1))) π := by
  let E := EuclideanSpace ℝ (Fin n)
  let K : Fin 2 → Set E := ![X₁, X₂]
  let b' : (Fin 2 → E) → ℝ := fun x ↦ b (x 0, x 1)
  have hb'_cont : Continuous b' := hb.comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have _ : ∀ j : Fin 2, IsProbabilityMeasure (![μ₁, μ₂] j) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have hμK : ∀ j : Fin 2, (![μ₁, μ₂] j) (K j) = 1 := Fin.forall_fin_two.mpr ⟨hμ₁X₁, hμ₂X₂⟩
  have hK : ∀ j : Fin 2, IsCompact (K j) := Fin.forall_fin_two.mpr ⟨hX₁, hX₂⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ_pi hK).exists_bound_of_continuousOn hb'_cont.continuousOn
  let M : ℝ := max M₀ 0
  let b_trunc : (Fin 2 → E) → ℝ := fun x ↦ min (b' x) M
  have hb_trunc_cont : Continuous b_trunc := hb'_cont.min continuous_const
  have hae_K : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] →
      ∀ᵐ x ∂γ', x ∈ Set.univ.pi K := fun γ' hγ' ↦ by
    rw [ae_iff]
    have hsub : (Set.univ.pi K)ᶜ ⊆ ⋃ j : Fin 2, Function.eval j ⁻¹' (K j)ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
      obtain ⟨j, hj⟩ := hx; exact Set.mem_iUnion.mpr ⟨j, hj⟩
    refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
    rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl,
      hγ'.marginal_eq j, prob_compl_eq_zero_iff (hK j).isClosed.measurableSet]
    exact hμK j
  have hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] → Integrable b' γ' := by
    intro γ' hγ'; have _ : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
    have hon := hb'_cont.continuousOn.integrableOn_compact (μ := γ') (isCompact_univ_pi hK)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (hae_K γ' hγ')] at hon
  have htrunc_ae : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] → b_trunc =ᵐ[γ'] b' := by
    intro γ' hγ'; filter_upwards [hae_K γ' hγ'] with x hx
    exact min_eq_left ((le_abs_self (b' x)).trans
      ((by simpa using hM₀ x hx : |b' x| ≤ M₀).trans (le_max_left M₀ 0)))
  have htrunc_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] →
      Integrable b_trunc γ' := fun γ' hγ' ↦ (hb_int γ' hγ').congr (htrunc_ae γ' hγ').symm
  obtain ⟨π, hopt_trunc, _⟩ := exists_isOptimalRiskCoupling hα hb_trunc_cont.upperSemicontinuous
    (fun _ ↦ min_le_right _ _) htrunc_int
  have hπ := (isOptimalMultiPlan_iff.mp hopt_trunc).1
  have hsurp_eq : ∀ ρ, TauCeti.Measure.IsMultiCoupling ρ (augMarginals α ![μ₁, μ₂]) →
      ∫ z, effectiveSurplus b' z ∂ρ = ∫ z, effectiveSurplus b_trunc z ∂ρ := fun ρ hρ ↦ by
    refine integral_congr_ae ?_
    have hm : MeasurePreserving
        (fun z : ∀ i : Fin 3, Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E) i ↦
          (fun j : Fin 2 ↦ z j.succ)) ρ (tailMarginal ρ) :=
      ⟨measurable_tailProj, (tailMarginal_def ρ).symm⟩
    filter_upwards [hm.quasiMeasurePreserving.ae
      (htrunc_ae _ (isMultiCoupling_tailMarginal_aug hρ))] with z hz
    rw [effectiveSurplus_apply, effectiveSurplus_apply, hz]
  refine ⟨π, isOptimalMultiPlan_iff.mpr ⟨hπ,
    integrable_effectiveSurplus hα hb'_cont.measurable hπ
      (hb_int _ (isMultiCoupling_tailMarginal_aug hπ)), fun ρ hρ _ ↦ ?_⟩⟩
  rw [hsurp_eq ρ hρ, hsurp_eq π hπ]
  exact (isOptimalMultiPlan_iff.mp hopt_trunc).2.2 ρ hρ
    (integrable_effectiveSurplus hα hb_trunc_cont.measurable hρ
      (htrunc_int _ (isMultiCoupling_tailMarginal_aug hρ)))

private lemma ae_differentiableAt_and_envelope_dim2 {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ac : μ₁ ≪ volume) (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b) :
    ∃ (u₀ : ℝ → ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ),
      Continuous u₀ ∧ Continuous u₁ ∧ Continuous u₂ ∧ ConvexOn ℝ Set.univ u₀ ∧
      (∀ a ∈ Set.Icc (α 0) (α 1), ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂,
        a * b (x₁, x₂) ≤ u₀ a + u₁ x₁ + u₂ x₂) ∧
      (∀ π, IsOptimalMultiPlan
          (augMarginals α ![μ₁, μ₂]) (effectiveSurplus (fun x ↦ b (x 0, x 1))) π →
        ∀ z ∈ π.support,
          (show ℝ from z 0) ∈ Set.Icc (α 0) (α 1) ∧ z 1 ∈ X₁ ∧ z 2 ∈ X₂ ∧
            u₀ (z 0) + u₁ (z 1) + u₂ (z 2) = (show ℝ from z 0) * b (z 1, z 2)) ∧
      (∀ᵐ x₁ ∂μ₁, DifferentiableAt ℝ u₁ x₁) ∧
      (∀ π, IsOptimalMultiPlan
          (augMarginals α ![μ₁, μ₂]) (effectiveSurplus (fun x ↦ b (x 0, x 1))) π →
        ∀ z ∈ π.support, DifferentiableAt ℝ u₁ (z 1) →
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u₁ (z 1)) =
            (show ℝ from z 0) • gradX1 b (z 1) (z 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨u₀, u₁, u₂, hu₀_c, hu₁_c, hu₂_c, hu₀_conv, hu_feas, hu_supp, _, hu₁_sup⟩ :=
    exists_sConjugate_augPotentials_dim2 hX₁ hX₂ hα μ₁ μ₂ hμ₁X₁ hμ₂X₂ hb.continuous
  obtain ⟨R, hX₁_sub⟩ := hX₁.isBounded.subset_ball (0 : E)
  let R' : ℝ := max R 1
  have hX₁_ball : X₁ ⊆ Metric.ball (0 : E) R' :=
    hX₁_sub.trans (Metric.ball_subset_ball (le_max_left R 1))
  obtain ⟨G₀, hG₀⟩ := ((isCompact_closedBall (0 : E) R').prod hX₂).exists_bound_of_continuousOn
    (contDiff_uncurry_gradX1 hb).continuous.continuousOn
  let A₀ : ℝ := max (|α 0|) (|α 1|)
  let L : ℝ≥0 := ⟨A₀ * max G₀ 0, mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))
    (le_max_right G₀ 0)⟩
  have hα_bdd : ∀ a ∈ Set.Icc (α 0) (α 1), |a| ≤ A₀ := fun _ ha ↦ abs_le_max_abs_abs ha.1 ha.2
  have hb_nonempty : Nonempty (Set.Icc (α 0) (α 1) × X₂) := by
    have ha0 : (α 0) ∈ Set.Icc (α 0) (α 1) :=
      ⟨le_rfl, (isBoundedSpectralFunction_iff.mp hα).2 (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_le_one⟩
    have hx₂ : X₂.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      exact zero_ne_one ((h ▸ hμ₂X₂).symm.trans measure_empty).symm
    obtain ⟨x₂, hx₂⟩ := hx₂; exact ⟨(⟨α 0, ha0⟩, ⟨x₂, hx₂⟩)⟩
  have hu₁_bdd : ∀ x₁ : E, BddAbove
      ((fun p : Set.Icc (α 0) (α 1) × X₂ ↦ p.1.1 * b (x₁, p.2.1) - u₀ p.1.1 - u₂ p.2.1) ''
        Set.univ) := fun x₁ ↦ by
    let P : Type := Set.Icc (α 0) (α 1) × X₂
    have _ : CompactSpace (Set.Icc (α 0) (α 1)) := isCompact_iff_compactSpace.mp isCompact_Icc
    have _ : CompactSpace X₂ := isCompact_iff_compactSpace.mp hX₂
    have hp1 : Continuous (fun p : P ↦ (p.1.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hp2 : Continuous (fun p : P ↦ (p.2.1 : E)) := continuous_subtype_val.comp continuous_snd
    have hcont : Continuous (fun p : P ↦ p.1.1 * b (x₁, p.2.1) - u₀ p.1.1 - u₂ p.2.1) :=
      ((hp1.mul (hb.continuous.comp (continuous_const.prodMk hp2))).sub
        (hu₀_c.comp hp1)).sub (hu₂_c.comp hp2)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨C, by rintro _ ⟨p, _, rfl⟩; exact (le_abs_self _).trans (by simpa using hC p trivial)⟩
  have hu₁_lip : LipschitzOnWith L u₁ (Metric.ball (0 : E) R') := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have hstep : ∀ u ∈ Metric.ball (0 : E) R', ∀ v ∈ Metric.ball (0 : E) R',
        u₁ u - u₁ v ≤ (L : ℝ) * dist u v := fun u hu v hv ↦ by
      rw [sub_le_iff_le_add, hu₁_sup u]
      refine csSup_le (Set.image_nonempty.mpr Set.univ_nonempty) ?_
      rintro _ ⟨p, _, rfl⟩
      have hle_v : p.1.1 * b (v, p.2.1) - u₀ p.1.1 - u₂ p.2.1 ≤ u₁ v :=
        (hu₁_sup v).symm ▸ le_csSup (hu₁_bdd v) ⟨p, Set.mem_univ p, rfl⟩
      have hmv : ‖b (u, p.2.1) - b (v, p.2.1)‖ ≤ max G₀ 0 * ‖u - v‖ :=
        (convex_ball (0 : E) R').norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := fun w ↦ b (w, p.2.1))
          (fun w _ ↦ (hasFDerivAt_fst_payoff hb w p.2.1).hasFDerivWithinAt)
          (fun w hw ↦ by
            rw [LinearIsometryEquiv.norm_map]
            exact (hG₀ (w, p.2.1) ⟨Metric.ball_subset_closedBall hw, p.2.2⟩).trans
              (le_max_left G₀ 0)) hv hu
      rw [Real.norm_eq_abs, ← dist_eq_norm] at hmv
      have hdiff : p.1.1 * b (u, p.2.1) - p.1.1 * b (v, p.2.1) ≤ (L : ℝ) * dist u v :=
        calc p.1.1 * b (u, p.2.1) - p.1.1 * b (v, p.2.1)
            ≤ |p.1.1| * |b (u, p.2.1) - b (v, p.2.1)| := by
              rw [← mul_sub, ← abs_mul]; exact le_abs_self _
          _ ≤ A₀ * (max G₀ 0 * dist u v) := mul_le_mul (hα_bdd p.1.1 p.1.2) hmv (abs_nonneg _)
              (le_trans (abs_nonneg _) (le_max_left _ _))
          _ = (L : ℝ) * dist u v := by change _ = (A₀ * max G₀ 0) * _; ring
      change p.1.1 * b (u, p.2.1) - u₀ p.1.1 - u₂ p.2.1 ≤ (L : ℝ) * dist u v + u₁ v
      linarith
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨hstep x hx y hy, dist_comm y x ▸ hstep y hy x hx⟩
  have hae_diff_ball : ∀ᵐ x₁ ∂(volume : Measure E),
      x₁ ∈ Metric.ball (0 : E) R' → DifferentiableAt ℝ u₁ x₁ :=
    LocallyLipschitzOn.ae_differentiableAt_of_mem
      (fun _ _ ↦ ⟨L, Metric.ball (0 : E) R', self_mem_nhdsWithin, hu₁_lip⟩) isOpen_ball
  have hae_diff_μ₁ : ∀ᵐ x₁ ∂μ₁, DifferentiableAt ℝ u₁ x₁ := by
    filter_upwards [hμ₁_ac hae_diff_ball,
      ae_iff.mpr ((prob_compl_eq_zero_iff hX₁.isClosed.measurableSet).mpr hμ₁X₁)] with x₁ h1 h2
    exact h1 (hX₁_ball h2)
  refine ⟨u₀, u₁, u₂, hu₀_c, hu₁_c, hu₂_c, hu₀_conv, hu_feas, ?_, hae_diff_μ₁, ?_⟩
  · intro π hopt z hz; obtain ⟨hz0, hz1, hz2, hzeq⟩ := hu_supp π hopt z hz
    exact ⟨hz0, hz1, hz2, by simpa using hzeq⟩
  · intro π hopt z hz hdiff_z
    obtain ⟨hz0, _, hz2, hzeq⟩ := hu_supp π hopt z hz
    let a0 : ℝ := z 0; let x1 : E := z 1; let x2 : E := z 2
    have hzeq' : u₀ a0 + u₁ x1 + u₂ x2 = a0 * b (x1, x2) := by simpa [a0, x1, x2] using hzeq
    have hmin : IsLocalMin (fun y₁ : E ↦ u₁ y₁ - a0 * b (y₁, x2)) x1 :=
      Filter.Eventually.of_forall fun y₁ ↦ by
        have hle_y₁ : a0 * b (y₁, x2) - u₀ a0 - u₂ x2 ≤ u₁ y₁ := by
          rw [hu₁_sup y₁]
          exact le_csSup (hu₁_bdd y₁) ⟨(⟨a0, hz0⟩, ⟨x2, hz2⟩), Set.mem_univ _, rfl⟩
        have h1 : u₁ x1 - a0 * b (x1, x2) = -(u₀ a0 + u₂ x2) := by rw [← hzeq']; ring
        have h2 : -(u₀ a0 + u₂ x2) ≤ u₁ y₁ - a0 * b (y₁, x2) := by linarith only [hle_y₁]
        exact h1.trans_le h2
    have hzero := hmin.hasFDerivAt_eq_zero
      (hdiff_z.hasFDerivAt.sub ((hasFDerivAt_fst_payoff hb (z 1) (z 2)).const_smul a0))
    rw [sub_eq_zero.mp hzero, map_smul, LinearIsometryEquiv.symm_apply_apply]

private lemma fibrewise_unique_active_of_isRayConvexSet {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (_hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (_hα : IsBoundedSpectralFunction α)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (htwist : ∀ x₁ ∈ X₁, Set.InjOn (gradX1 b x₁) X₂)
    (hdiff : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, IsMixedDiffPos b x₁ x₂)
    (hray : ∀ x₁ ∈ X₁, IsRayConvexSet (gradX1 b x₁ '' X₂))
    {u₀ : ℝ → ℝ} {u₁ u₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_feas : ∀ a ∈ Set.Icc (α 0) (α 1), ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂,
      a * b (x₁, x₂) ≤ u₀ a + u₁ x₁ + u₂ x₂)
    {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X₁) (hdu₁ : DifferentiableAt ℝ u₁ x₁)
    {a₁ a₂ : ℝ} {y₁ y₂ : EuclideanSpace ℝ (Fin n)}
    (ha₁_mem : a₁ ∈ Set.Icc (α 0) (α 1)) (ha₂_mem : a₂ ∈ Set.Icc (α 0) (α 1))
    (ha₁_pos : 0 < a₁) (ha₂_pos : 0 < a₂)
    (hy₁_mem : y₁ ∈ X₂) (hy₂_mem : y₂ ∈ X₂)
    (heq₁ : u₀ a₁ + u₁ x₁ + u₂ y₁ = a₁ * b (x₁, y₁))
    (heq₂ : u₀ a₂ + u₁ x₁ + u₂ y₂ = a₂ * b (x₁, y₂))
    (hgrad₁ : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u₁ x₁) =
      a₁ • gradX1 b x₁ y₁)
    (hgrad₂ : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm (fderiv ℝ u₁ x₁) =
      a₂ • gradX1 b x₁ y₂) :
    a₁ = a₂ ∧ y₁ = y₂ := by
  let E := EuclideanSpace ℝ (Fin n)
  let _ := hdu₁
  let g₁ : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u₁ x₁)
  have hsame : ∀ {a : ℝ} {x y : E}, a₁ = a → x ∈ X₂ → y ∈ X₂ →
      g₁ = a₁ • gradX1 b x₁ x → g₁ = a • gradX1 b x₁ y → 0 < a → x = y := by
    intro a x y rfl hx hy hgx hgy ha
    have hEq : gradX1 b x₁ x = gradX1 b x₁ y := by
      apply smul_right_injective E ha.ne'
      exact hgx.symm.trans hgy
    exact htwist x₁ hx₁ hx hy hEq
  have hlt_contra : ∀ {c₁ c₂ : ℝ} {w₁ w₂ : E},
      c₁ ∈ Set.Icc (α 0) (α 1) → c₂ ∈ Set.Icc (α 0) (α 1) →
      0 < c₁ → c₁ < c₂ → w₁ ∈ X₂ → w₂ ∈ X₂ →
      u₀ c₁ + u₁ x₁ + u₂ w₁ = c₁ * b (x₁, w₁) →
      u₀ c₂ + u₁ x₁ + u₂ w₂ = c₂ * b (x₁, w₂) →
      g₁ = c₁ • gradX1 b x₁ w₁ → g₁ = c₂ • gradX1 b x₁ w₂ → False := by
    intro c₁ c₂ w₁ w₂ hc₁_mem hc₂_mem hc₁_pos hc₁_lt hw₁_mem hw₂_mem hcw₁ hcw₂ hgw₁ hgw₂
    have hc₂_pos : 0 < c₂ := hc₁_pos.trans hc₁_lt
    have hdual_le : (c₂ - c₁) * (b (x₁, w₁) - b (x₁, w₂)) ≤ 0 := by
      have hf1 := hu_feas c₁ hc₁_mem x₁ hx₁ w₂ hw₂_mem
      have hf2 := hu_feas c₂ hc₂_mem x₁ hx₁ w₁ hw₁_mem
      have hsum : (c₂ - c₁) * (b (x₁, w₁) - b (x₁, w₂)) =
          (c₁ * b (x₁, w₂) - (u₀ c₁ + u₁ x₁ + u₂ w₂)) +
            (c₂ * b (x₁, w₁) - (u₀ c₂ + u₁ x₁ + u₂ w₁)) +
            ((u₀ c₁ + u₁ x₁ + u₂ w₁ - c₁ * b (x₁, w₁)) +
              (u₀ c₂ + u₁ x₁ + u₂ w₂ - c₂ * b (x₁, w₂))) := by ring
      linarith
    have hb_le : b (x₁, w₁) ≤ b (x₁, w₂) := by
      have hdiff_le : b (x₁, w₁) - b (x₁, w₂) ≤ 0 :=
        nonpos_of_mul_nonpos_right hdual_le (sub_pos.mpr hc₁_lt)
      linarith
    let G : E → E := gradX1 b x₁
    have hG_cont : Continuous G :=
      (contDiff_uncurry_gradX1 hb).continuous.comp (continuous_const.prodMk continuous_id)
    let Im : Set E := G '' X₂
    have _ : CompactSpace X₂ := isCompact_iff_compactSpace.mp hX₂
    let e_bij : X₂ ≃ Im := (htwist x₁ hx₁).bijOn_image.equiv
    have he_cont : Continuous e_bij :=
      (hG_cont.comp continuous_subtype_val).subtype_mk fun p ↦ ⟨p.1, p.2, rfl⟩
    let h_homeo : X₂ ≃ₜ Im := he_cont.homeoOfEquivCompactToT2
    have hv : G w₂ ∈ Im := ⟨w₂, hw₂_mem, rfl⟩
    have hcv_eq : (c₂ / c₁) • G w₂ = G w₁ := by
      have h1 : G w₁ = c₁⁻¹ • g₁ := by rw [hgw₁, inv_smul_smul₀ hc₁_pos.ne']
      have h2 : G w₂ = c₂⁻¹ • g₁ := by rw [hgw₂, inv_smul_smul₀ hc₂_pos.ne']
      rw [h1, h2, smul_smul]
      congr 1
      field_simp [hc₁_pos.ne', hc₂_pos.ne']
    have hcv : (c₂ / c₁) • G w₂ ∈ Im := hcv_eq ▸ ⟨w₁, hw₁_mem, rfl⟩
    have hc_ge : 1 ≤ c₂ / c₁ := (one_le_div hc₁_pos).mpr hc₁_lt.le
    have hray_pt : ∀ t ∈ Set.Icc c₁ c₂, t⁻¹ • g₁ ∈ Im := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le hc₁_pos ht.1
      have hs_mem : c₂ / t ∈ Set.Icc (1 : ℝ) (c₂ / c₁) :=
        ⟨(one_le_div ht_pos).mpr ht.2, div_le_div_of_nonneg_left hc₂_pos.le hc₁_pos ht.1⟩
      have hseg := (isRayConvexSet_iff.mp (hray x₁ hx₁)) (G w₂) hv (c₂ / c₁) hc_ge hcv (c₂ / t)
        hs_mem
      have h_eq : (c₂ / t) • G w₂ = t⁻¹ • g₁ := by
        have h2 : G w₂ = c₂⁻¹ • g₁ := by rw [hgw₂, inv_smul_smul₀ hc₂_pos.ne']
        rw [h2, smul_smul]
        congr 1
        field_simp [ht_pos.ne', hc₂_pos.ne']
      exact h_eq ▸ hseg
    let y : ℝ → E := fun t ↦
      (h_homeo.symm ⟨(projIcc c₁ c₂ hc₁_lt.le t : ℝ)⁻¹ • g₁,
        hray_pt _ (projIcc c₁ c₂ hc₁_lt.le t).2⟩).1
    have hy_cont : Continuous y := by
      have hinv_cont : Continuous (fun t : ℝ ↦ (projIcc c₁ c₂ hc₁_lt.le t : ℝ)⁻¹ • g₁) :=
        ((continuous_subtype_val.comp continuous_projIcc).inv₀ fun t ↦
          (lt_of_lt_of_le hc₁_pos (projIcc c₁ c₂ hc₁_lt.le t).2.1).ne').smul continuous_const
      exact continuous_subtype_val.comp (h_homeo.symm.continuous.comp
        (hinv_cont.subtype_mk fun t ↦ hray_pt _ (projIcc c₁ c₂ hc₁_lt.le t).2))
    have hy_mem : ∀ t ∈ Set.Icc c₁ c₂, y t ∈ X₂ := fun t _ ↦
      (h_homeo.symm _).2
    have hG_y : ∀ t ∈ Set.Icc c₁ c₂, G (y t) = t⁻¹ • g₁ := fun t ht ↦ by
      have happ : h_homeo (h_homeo.symm ⟨(projIcc c₁ c₂ hc₁_lt.le t : ℝ)⁻¹ • g₁,
          hray_pt _ (projIcc c₁ c₂ hc₁_lt.le t).2⟩) =
          ⟨(projIcc c₁ c₂ hc₁_lt.le t : ℝ)⁻¹ • g₁,
            hray_pt _ (projIcc c₁ c₂ hc₁_lt.le t).2⟩ :=
        h_homeo.apply_symm_apply _
      have hval := congr_arg Subtype.val happ
      change G (y t) = (projIcc c₁ c₂ hc₁_lt.le t : ℝ)⁻¹ • g₁ at hval
      simpa [projIcc_of_mem hc₁_lt.le ht] using hval
    have hy_c₁ : y c₁ = w₁ := by
      apply htwist x₁ hx₁ (hy_mem c₁ ⟨le_rfl, hc₁_lt.le⟩) hw₁_mem
      change G (y c₁) = G w₁
      rw [hG_y c₁ ⟨le_rfl, hc₁_lt.le⟩, hgw₁, inv_smul_smul₀ hc₁_pos.ne']
    have hy_c₂ : y c₂ = w₂ := by
      apply htwist x₁ hx₁ (hy_mem c₂ ⟨hc₁_lt.le, le_rfl⟩) hw₂_mem
      change G (y c₂) = G w₂
      rw [hG_y c₂ ⟨hc₁_lt.le, le_rfl⟩, hgw₂, inv_smul_smul₀ hc₂_pos.ne']
    have hcomp_deriv : ∀ t ∈ Set.Ioo c₁ c₂,
        ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = mixedHessian12 b x₁ (y t) ∧
          HasDerivAt (fun s ↦ b (x₁, y s))
            (-t⁻¹ * inner ℝ (gradX2 b x₁ (y t)) (e.symm (G (y t)))) t ∧
          0 < inner ℝ (gradX2 b x₁ (y t)) (e.symm (G (y t))) := by
      intro t ht
      have ht_icc : t ∈ Set.Icc c₁ c₂ := Set.Ioo_subset_Icc_self ht
      have ht_pos : 0 < t := lt_of_lt_of_le hc₁_pos ht_icc.1
      obtain ⟨e, he_mh, he_pos⟩ := isMixedDiffPos_iff.mp (hdiff x₁ hx₁ (y t) (hy_mem t ht_icc))
      have hG_fd : HasFDerivAt G e.toContinuousLinearMap (y t) := by
        rw [he_mh]; exact hasFDerivAt_gradX1_snd hb x₁ (y t)
      have hG_diff : (fun s : ℝ ↦ G (y s) - G (y t) - e (y s - y t)) =o[𝓝 t]
          fun s ↦ y s - y t := by
        have ho := hasFDerivAt_iff_isLittleO.mp hG_fd
        exact ho.comp_tendsto (hy_cont.continuousAt)
      have hinv_diff : (fun s : ℝ ↦ e.symm (G (y s) - G (y t)) - (y s - y t)) =o[𝓝 t]
          fun s ↦ y s - y t := by
        have h1 : (fun s : ℝ ↦ e.symm (G (y s) - G (y t) - e (y s - y t))) =o[𝓝 t]
            fun s ↦ y s - y t :=
          (e.symm.toContinuousLinearMap.isBigO_comp _ _).trans_isLittleO hG_diff
        refine h1.congr' (Filter.Eventually.of_forall fun s ↦ ?_) Filter.EventuallyEq.rfl
        simp [map_sub, e.symm_apply_apply]
      have hG_line : HasDerivAt (fun s : ℝ ↦ s⁻¹ • g₁) (-(t ^ 2)⁻¹ • g₁) t := by
        have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(t ^ 2)⁻¹) t :=
          hasDerivAt_inv ht_pos.ne'
        simpa using hinv.smul_const g₁
      have hG_ev : (fun s ↦ G (y s)) =ᶠ[𝓝 t] fun s ↦ s⁻¹ • g₁ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact hG_y s (Set.Ioo_subset_Icc_self hs)
      have hG_y_deriv : HasDerivAt (fun s ↦ G (y s)) (-(t ^ 2)⁻¹ • g₁) t :=
        hG_line.congr_of_eventuallyEq hG_ev
      have hG_bigO : (fun s ↦ G (y s) - G (y t)) =O[𝓝 t] fun s ↦ s - t :=
        hG_y_deriv.isBigO_sub
      have hy_bigO : (fun s ↦ y s - y t) =O[𝓝 t] fun s ↦ s - t := by
        have h2 : (fun s ↦ e.symm (G (y s) - G (y t))) =O[𝓝 t] fun s ↦ s - t :=
          (e.symm.toContinuousLinearMap.isBigO_comp _ _).trans hG_bigO
        have h_half : ∀ᶠ s in 𝓝 t,
            ‖e.symm (G (y s) - G (y t)) - (y s - y t)‖ ≤ (1 / 2 : ℝ) * ‖y s - y t‖ :=
          hinv_diff.bound (by norm_num)
        have h_est : ∀ᶠ s in 𝓝 t, ‖y s - y t‖ ≤ 2 * ‖e.symm (G (y s) - G (y t))‖ := by
          filter_upwards [h_half] with s hs
          have htri := norm_sub_le (e.symm (G (y s) - G (y t)))
            (e.symm (G (y s) - G (y t)) - (y s - y t))
          rw [sub_sub_cancel] at htri
          linarith
        obtain ⟨C, _, hC_ev⟩ := Asymptotics.isBigO_iff'.mp h2
        rw [Asymptotics.isBigO_iff]
        refine ⟨2 * C, ?_⟩
        filter_upwards [h_est, hC_ev] with s hs1 hs2
        have hmul : 2 * ‖e.symm (G (y s) - G (y t))‖ ≤ 2 * (C * ‖s - t‖) := by gcongr
        exact hs1.trans (hmul.trans_eq (by ring))
      have hy_littleO : (fun s ↦ e.symm (G (y s) - G (y t)) - (y s - y t)) =o[𝓝 t]
          fun s ↦ s - t :=
        hinv_diff.trans_isBigO hy_bigO
      have heG_deriv : HasDerivAt (fun s ↦ e.symm (G (y s)))
          (e.symm (-(t ^ 2)⁻¹ • g₁)) t :=
        e.symm.hasFDerivAt.comp_hasDerivAt t hG_y_deriv
      have hy_deriv : HasDerivAt y (e.symm (-(t ^ 2)⁻¹ • g₁)) t := by
        rw [hasDerivAt_iff_isLittleO]
        have ho_e := (hasDerivAt_iff_isLittleO.mp heG_deriv)
        have ho_e' : (fun s ↦ e.symm (G (y s) - G (y t)) -
            (s - t) • e.symm (-(t ^ 2)⁻¹ • g₁)) =o[𝓝 t] fun s ↦ s - t := by
          refine ho_e.congr' (Filter.Eventually.of_forall fun s ↦ ?_) Filter.EventuallyEq.rfl
          dsimp only
          rw [map_sub]
        have hsub := ho_e'.sub hy_littleO
        refine hsub.congr' (Filter.Eventually.of_forall fun s ↦ ?_) Filter.EventuallyEq.rfl
        module
      have hderiv_eq : e.symm (-(t ^ 2)⁻¹ • g₁) = -t⁻¹ • e.symm (G (y t)) := by
        rw [hG_y t ht_icc, map_smul, map_smul, smul_smul]
        congr 1
        field_simp [ht_pos.ne']
      have hb_comp : HasDerivAt (fun s ↦ b (x₁, y s))
          ((InnerProductSpace.toDual ℝ E) (gradX2 b x₁ (y t)) (e.symm (-(t ^ 2)⁻¹ • g₁))) t :=
        (hasFDerivAt_snd_payoff hb x₁ (y t)).comp_hasDerivAt t hy_deriv
      have hb_val :
          (InnerProductSpace.toDual ℝ E) (gradX2 b x₁ (y t)) (e.symm (-(t ^ 2)⁻¹ • g₁)) =
            -t⁻¹ * inner ℝ (gradX2 b x₁ (y t)) (e.symm (G (y t))) := by
        rw [hderiv_eq, InnerProductSpace.toDual_apply_apply, inner_smul_right]
      refine ⟨e, he_mh, hb_val ▸ hb_comp, he_pos⟩
    have hcont_on : ContinuousOn (fun s ↦ b (x₁, y s)) (Set.Icc c₁ c₂) :=
      (hb.continuous.comp (continuous_const.prodMk hy_cont)).continuousOn
    have hderiv_neg : ∀ t ∈ interior (Set.Icc c₁ c₂), deriv (fun s ↦ b (x₁, y s)) t < 0 := by
      intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, _, hd, hpos⟩ := hcomp_deriv t ht
      rw [hd.deriv]
      have ht_pos : 0 < t := lt_of_lt_of_le hc₁_pos ht.1.le
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr ht_pos)) hpos
    have hanti : StrictAntiOn (fun s ↦ b (x₁, y s)) (Set.Icc c₁ c₂) :=
      strictAntiOn_of_deriv_neg (convex_Icc c₁ c₂) hcont_on hderiv_neg
    have hstrict : b (x₁, y c₂) < b (x₁, y c₁) :=
      hanti (Set.left_mem_Icc.mpr hc₁_lt.le) (Set.right_mem_Icc.mpr hc₁_lt.le) hc₁_lt
    rw [hy_c₁, hy_c₂] at hstrict
    linarith
  rcases lt_trichotomy a₁ a₂ with hlt | rfl | hgt
  · exact (hlt_contra ha₁_mem ha₂_mem ha₁_pos hlt hy₁_mem hy₂_mem heq₁ heq₂ hgrad₁ hgrad₂).elim
  · exact ⟨rfl, hsame rfl hy₁_mem hy₂_mem hgrad₁ hgrad₂ ha₁_pos⟩
  · exact (hlt_contra ha₂_mem ha₁_mem ha₂_pos hgt hy₂_mem hy₁_mem heq₂ heq₁ hgrad₂ hgrad₁).elim

/-- **Repaired Theorem 26 (active graphical concentration)**: on compact sets `X₁, X₂ ⊆ ℝⁿ` with
$C^2$ payoff `b`, bounded spectral function `α`, probability marginal `μ₁ ≪ volume` on `X₁`, and
probability marginal `μ₂` on `X₂`, assume the twist condition (`InjOn (gradX1 b x₁) X₂`),
`IsMixedDiffPos b x₁ x₂` on `X₁ × X₂`, and ray-convexity `IsRayConvexSet (gradX1 b x₁ '' X₂)` for
each `x₁ ∈ X₁`. Then for every optimal augmented plan `π`, there exist Borel-measurable maps
`T₀ : EuclideanSpace ℝ (Fin n) → ℝ` and `T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)`
(`∀ x₁, T₂ x₁ ∈ X₂`) such that `(π.restrict {z | 0 < (show ℝ from z 0)})`-almost everywhere we
have `z 0 = T₀ (z 1) ∧ z 2 = T₂ (z 1)`, and the active tail marginal concentrates on the graph of
`T₂`. -/
theorem exists_mongeMaps_active_of_isRayConvexSet {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ac : μ₁ ≪ volume) (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (htwist : ∀ x₁ ∈ X₁, Set.InjOn (gradX1 b x₁) X₂)
    (hdiff : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, IsMixedDiffPos b x₁ x₂)
    (hray : ∀ x₁ ∈ X₁, IsRayConvexSet (gradX1 b x₁ '' X₂))
    {π : Measure (∀ i : Fin 3,
      Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin n)) i)}
    (hopt : IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂])
      (effectiveSurplus (fun x ↦ b (x 0, x 1))) π) :
    ∃ (T₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (T₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      Measurable T₀ ∧ Measurable T₂ ∧ (∀ x₁, T₂ x₁ ∈ X₂) ∧
      (∀ᵐ z ∂(π.restrict {z | 0 < (show ℝ from z 0)}),
        (show ℝ from z 0) = T₀ (z 1) ∧ z 2 = T₂ (z 1)) ∧
      (∀ᵐ x ∂(tailMarginal (π.restrict {z | 0 < (show ℝ from z 0)})), x 1 = T₂ (x 0)) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin 3 → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E)
  obtain ⟨u₀, u₁, u₂, hu₀_c, hu₁_c, hu₂_c, _, hu_feas, hu_supp, hdiff_μ₁, henv⟩ :=
    ae_differentiableAt_and_envelope_dim2 hX₁ hX₂ hα hμ₁_ac hμ₁X₁ hμ₂X₂ hb
  let A_pos : Set (∀ i : Fin 3, Y i) := {z | 0 < (show ℝ from z 0)}
  have hA_meas : MeasurableSet A_pos := measurableSet_lt measurable_const (measurable_pi_apply 0)
  let π_pos : Measure (∀ i : Fin 3, Y i) := π.restrict A_pos
  have hπ := (isOptimalMultiPlan_iff.mp hopt).1
  have _ : IsProbabilityMeasure (augMarginals α ![μ₁, μ₂] 0) :=
    (augMarginals_zero α ![μ₁, μ₂]).symm ▸ isProbabilityMeasure_spectralMeasure hα
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure 0
  have _ : IsFiniteMeasure π_pos := inferInstance
  let proj : (∀ i : Fin 3, Y i) → E × (ℝ × E) := fun z ↦ (z 1, (z 0, z 2))
  have hproj_meas : Measurable proj :=
    (measurable_pi_apply 1).prodMk ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2))
  let ρ : Measure (E × (ℝ × E)) := π_pos.map proj
  have _ : IsFiniteMeasure ρ := inferInstance
  have hρ_coup : TauCeti.IsCoupling ρ ρ.fst ρ.snd := ⟨rfl, rfl⟩
  let rieszGrad : (E → ℝ) → E → E := fun u x ↦
    (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)
  have hriesz_meas : Measurable (rieszGrad u₁) := by
    let coordMap : E → Fin n → ℝ := fun y r ↦ fderiv ℝ u₁ y (EuclideanSpace.single r 1)
    have hcoord_meas : Measurable coordMap :=
      Measurable.of_eval fun r ↦ measurable_fderiv_apply_const ℝ u₁ (EuclideanSpace.single r 1)
    have heq : rieszGrad u₁ = (WithLp.toLp 2) ∘ coordMap := by
      ext y r
      have hin : inner ℝ (rieszGrad u₁ y) (EuclideanSpace.single r 1) =
          fderiv ℝ u₁ y (EuclideanSpace.single r 1) := InnerProductSpace.toDual_symm_apply
      rw [PiLp.inner_apply, Finset.sum_eq_single r (fun k _ hkr ↦ by
        have h0 : (EuclideanSpace.single r (1 : ℝ)) k = 0 := by
          change (PiLp.single 2 r (1 : ℝ) : E).ofLp k = 0
          rw [PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hkr]
        rw [h0, inner_zero_right]) (fun hr ↦ (hr (Finset.mem_univ r)).elim)] at hin
      simpa using hin
    rw [heq]; exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp hcoord_meas
  obtain ⟨N₁, hN₁_sub, hN₁_meas, hN₁_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hdiff_μ₁)
  let S_good : Set (E × (ℝ × E)) :=
    {q | q.1 ∈ X₁ ∧ q.1 ∉ N₁ ∧ q.2.1 ∈ Set.Icc (α 0) (α 1) ∧ 0 < q.2.1 ∧ q.2.2 ∈ X₂ ∧
      u₀ q.2.1 + u₁ q.1 + u₂ q.2.2 = q.2.1 * b (q.1, q.2.2) ∧
      rieszGrad u₁ q.1 = q.2.1 • gradX1 b q.1 q.2.2}
  have hS_meas : MeasurableSet S_good :=
    (hX₁.isClosed.measurableSet.preimage measurable_fst).inter <|
      (hN₁_meas.compl.preimage measurable_fst).inter <|
      (measurableSet_Icc.preimage measurable_snd.fst).inter <|
      (measurableSet_lt measurable_const measurable_snd.fst).inter <|
      (hX₂.isClosed.measurableSet.preimage measurable_snd.snd).inter <|
      (measurableSet_eq_fun
        (((hu₀_c.measurable.comp measurable_snd.fst).add
          (hu₁_c.measurable.comp measurable_fst)).add (hu₂_c.measurable.comp measurable_snd.snd))
        (measurable_snd.fst.mul
          (hb.continuous.measurable.comp (measurable_fst.prodMk measurable_snd.snd)))).inter <|
      measurableSet_eq_fun (hriesz_meas.comp measurable_fst)
        (measurable_snd.fst.smul ((contDiff_uncurry_gradX1 hb).continuous.measurable.comp
          (measurable_fst.prodMk measurable_snd.snd)))
  have hπ_supp : ∀ᵐ z ∂π, z ∈ π.support := ae_iff.mpr π.measure_compl_support
  have hae_notN₁ : ∀ᵐ x₁ ∂μ₁, x₁ ∉ N₁ := ae_iff.mpr (by simpa using hN₁_null)
  have hπ_notN₁ : ∀ᵐ z ∂π, z 1 ∉ N₁ :=
    (⟨measurable_pi_apply (1 : Fin 3), (hπ.marginal_eq 1).trans (augMarginals_succ α ![μ₁, μ₂] 0)⟩ :
      MeasurePreserving (fun z : ∀ i : Fin 3, Y i ↦ (z 1 : E)) π μ₁).quasiMeasurePreserving.ae
      hae_notN₁
  have hdiff_of_notN₁ : ∀ x₁ : E, x₁ ∉ N₁ → DifferentiableAt ℝ u₁ x₁ :=
    fun _ hx₁ ↦ by_contra fun hnd ↦ hx₁ (hN₁_sub hnd)
  have hρ_ae : ∀ᵐ q ∂ρ, q ∈ S_good :=
    (ae_map_iff hproj_meas.aemeasurable hS_meas).mpr <| by
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hπ_supp,
        ae_restrict_of_ae hπ_notN₁] with z hzA hz_supp hzN
      obtain ⟨hz0, hz1, hz2, hzeq⟩ := hu_supp π hopt z hz_supp
      exact ⟨hz1, hzN, hz0, hzA, hz2, hzeq, henv π hopt z hz_supp (hdiff_of_notN₁ (z 1) hzN)⟩
  have hsub_fib : ∀ᵐ x₁ ∂ρ.fst, {p : ℝ × E | (x₁, p) ∈ S_good}.Subsingleton :=
    Filter.Eventually.of_forall fun x₁ _ hp _ hq ↦ by
      have hres := fibrewise_unique_active_of_isRayConvexSet hX₁ hX₂ hα hb htwist hdiff hray
        hu_feas hp.1 (hdiff_of_notN₁ x₁ hp.2.1) hp.2.2.1 hq.2.2.1 hp.2.2.2.1 hq.2.2.2.1
        hp.2.2.2.2.1 hq.2.2.2.2.1 hp.2.2.2.2.2.1 hq.2.2.2.2.2.1 hp.2.2.2.2.2.2 hq.2.2.2.2.2.2
      exact Prod.ext hres.1 hres.2
  obtain ⟨T_pair, hT_pair_meas, _, hρ_graph⟩ :=
    hρ_coup.exists_graphPlan_of_ae_exists_condKernel_eq_dirac
      ((hρ_coup.ae_exists_condKernel_eq_dirac hρ_ae hsub_fib).mono fun _ ⟨_, _, h⟩ ↦ ⟨_, h⟩)
  have hx₂_ne : X₂.Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
    exact zero_ne_one ((h ▸ hμ₂X₂).symm.trans measure_empty).symm
  obtain ⟨x₂₀, hx₂₀⟩ := hx₂_ne
  let T₀ : E → ℝ := fun x₁ ↦ (T_pair x₁).1
  let T₂ : E → E := fun x₁ ↦ if (T_pair x₁).2 ∈ X₂ then (T_pair x₁).2 else x₂₀
  have hT₀_meas : Measurable T₀ := measurable_fst.comp hT_pair_meas
  have hT₂_meas : Measurable T₂ :=
    Measurable.ite (hX₂.isClosed.measurableSet.preimage (measurable_snd.comp hT_pair_meas))
      (measurable_snd.comp hT_pair_meas) measurable_const
  have hT₂_mem : ∀ x₁, T₂ x₁ ∈ X₂ := fun x₁ ↦ by
    dsimp only [T₂]; split_ifs with hx <;> [exact hx; exact hx₂₀]
  have hρ_ae_graph : ∀ᵐ q ∂ρ, q.2 = T_pair q.1 := by
    rw [hρ_graph, TauCeti.graphPlan_def]
    exact (ae_map_iff (measurable_id.prodMk hT_pair_meas).aemeasurable
      (measurableSet_eq_fun measurable_snd (hT_pair_meas.comp measurable_fst))).mpr
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hae_pos_pair : ∀ᵐ z ∂π_pos, ((z 0 : ℝ), (z 2 : E)) = T_pair (z 1) := by
    simpa [proj] using
      (⟨hproj_meas, rfl⟩ : MeasurePreserving proj π_pos ρ).quasiMeasurePreserving.ae
        hρ_ae_graph
  have hae_pos : ∀ᵐ z ∂π_pos, (show ℝ from z 0) = T₀ (z 1) ∧ z 2 = T₂ (z 1) := by
    filter_upwards [hae_pos_pair, ae_restrict_of_ae hπ_supp] with z hpair hz
    refine ⟨congr_arg Prod.fst hpair, ?_⟩
    have hz2_eq : (z 2 : E) = (T_pair (z 1)).2 := congr_arg Prod.snd hpair
    have hz2_mem : (T_pair (z 1)).2 ∈ X₂ := hz2_eq ▸ (hu_supp π hopt z hz).2.2.1
    change (z 2 : E) = if (T_pair (z 1)).2 ∈ X₂ then (T_pair (z 1)).2 else x₂₀
    rw [hz2_eq, ite_eq_left_iff.mpr fun hnot ↦ absurd hz2_mem hnot]
  have hae_tail : ∀ᵐ x ∂(tailMarginal π_pos), x 1 = T₂ (x 0) := by
    rw [tailMarginal_def]
    refine (ae_map_iff measurable_tailProj.aemeasurable
      (measurableSet_eq_fun (measurable_pi_apply (1 : Fin 2))
        (hT₂_meas.comp (measurable_pi_apply (0 : Fin 2))))).mpr ?_
    filter_upwards [hae_pos] with z ⟨_, hz2⟩ using hz2
  exact ⟨T₀, T₂, hT₀_meas, hT₂_meas, hT₂_mem, hae_pos, hae_tail⟩

/-- **Repaired Theorem 26 (Monge graphical concentration and uniqueness)**: under the assumptions
of `exists_mongeMaps_active_of_isRayConvexSet`, if `volume {m ∈ [0, 1] | α m = 0} = 0`
(equivalently `spectralMeasure α {0} = 0`), then there exists a unique optimal worst-case
spectral risk coupling `γ` for `(α, b, ![μ₁, μ₂])`, and there exists a Borel-measurable map
`T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` (`∀ x₁, T x₁ ∈ X₂`) such that
`γ = μ₁.map (fun x₁ ↦ ![x₁, T x₁])` and `γ`-almost everywhere `x 1 = T (x 0)`. -/
theorem existsUnique_isOptimalRiskCoupling_and_monge_of_isRayConvexSet {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hα_nz : volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ac : μ₁ ≪ volume) (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (htwist : ∀ x₁ ∈ X₁, Set.InjOn (gradX1 b x₁) X₂)
    (hdiff : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, IsMixedDiffPos b x₁ x₂)
    (hray : ∀ x₁ ∈ X₁, IsRayConvexSet (gradX1 b x₁ '' X₂)) :
    (∃! γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ) ∧
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable T ∧ (∀ x₁, T x₁ ∈ X₂) ∧
      ∀ γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ →
        γ = μ₁.map (fun x₁ ↦ ![x₁, T x₁]) ∧ ∀ᵐ x ∂γ, x 1 = T (x 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let Y : Fin 3 → Type := Fin.cases (motive := fun _ ↦ Type) ℝ (fun _ : Fin 2 ↦ E)
  let b' : (Fin 2 → E) → ℝ := fun x ↦ b (x 0, x 1)
  have hb'_cont : Continuous b' :=
    hb.continuous.comp ((continuous_apply 0).prodMk (continuous_apply 1))
  have _ : ∀ j : Fin 2, IsProbabilityMeasure (![μ₁, μ₂] j) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have hK : ∀ j : Fin 2, IsCompact (![X₁, X₂] j) := Fin.forall_fin_two.mpr ⟨hX₁, hX₂⟩
  have hμK : ∀ j : Fin 2, (![μ₁, μ₂] j) (![X₁, X₂] j) = 1 :=
    Fin.forall_fin_two.mpr ⟨hμ₁X₁, hμ₂X₂⟩
  have hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' ![μ₁, μ₂] → Integrable b' γ' := by
    intro γ' hγ'; have _ : IsProbabilityMeasure γ' := hγ'.isProbabilityMeasure 0
    have hnull : γ' (Set.univ.pi ![X₁, X₂])ᶜ = 0 := by
      refine measure_mono_null
        (t := ⋃ j : Fin 2, Function.eval j ⁻¹' (![X₁, X₂] j)ᶜ)
        (fun x hx ↦ ?_) (measure_iUnion_null fun j : Fin 2 ↦ ?_)
      · rw [Set.mem_compl_iff, Set.mem_univ_pi, not_forall] at hx
        obtain ⟨j, hj⟩ := hx; exact Set.mem_iUnion.mpr ⟨j, hj⟩
      · rw [← Measure.map_apply (measurable_pi_apply j) (hK j).isClosed.measurableSet.compl,
          hγ'.marginal_eq j, prob_compl_eq_zero_iff (hK j).isClosed.measurableSet]
        exact hμK j
    have hon := hb'_cont.continuousOn.integrableOn_compact (μ := γ') (isCompact_univ_pi hK)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull)] at hon
  have hspec0 : spectralMeasure α {0} = 0 :=
    (spectralMeasure_singleton_zero_eq_zero_iff hα).mp hα_nz
  have hopt_monge : ∀ (π : Measure (∀ i : Fin 3, Y i)),
      IsOptimalMultiPlan (augMarginals α ![μ₁, μ₂]) (effectiveSurplus b') π →
      ∃ T₂ : E → E, Measurable T₂ ∧ (∀ x₁, T₂ x₁ ∈ X₂) ∧
        (tailMarginal π : Measure (Fin 2 → E)) = μ₁.map (fun x₁ ↦ ![x₁, T₂ x₁]) ∧
        ∀ᵐ x ∂(tailMarginal π : Measure (Fin 2 → E)), x 1 = T₂ (x 0) := fun π hopt ↦ by
    obtain ⟨_, T₂, _, hT₂_meas, hT₂_mem, _, hae_tail_pos⟩ :=
      exists_mongeMaps_active_of_isRayConvexSet hX₁ hX₂ hα hμ₁_ac hμ₁X₁ hμ₂X₂ hb htwist hdiff hray
        hopt
    have hπ := (isOptimalMultiPlan_iff.mp hopt).1
    let A_pos : Set (∀ i : Fin 3, Y i) := {z | 0 < (show ℝ from z 0)}
    have hae0 : ∀ᵐ a ∂(spectralMeasure α), 0 < a := by
      have hae_nn : ∀ᵐ a ∂(spectralMeasure α), 0 ≤ a := by
        rw [spectralMeasure_def]
        refine (ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Ici).mpr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
        exact (isBoundedSpectralFunction_iff.mp hα).1 m (Set.Ioo_subset_Icc_self hm)
      have hae_ne0 : ∀ᵐ a ∂(spectralMeasure α), a ≠ 0 := ae_iff.mpr (by simpa using hspec0)
      filter_upwards [hae_nn, hae_ne0] with a ha0 hne
      exact lt_of_le_of_ne ha0 (Ne.symm hne)
    have hrestrict_eq : π.restrict A_pos = π := Measure.restrict_eq_self_of_ae_mem
      ((⟨measurable_pi_apply (0 : Fin 3),
          (hπ.marginal_eq 0).trans (augMarginals_zero α ![μ₁, μ₂])⟩ :
        MeasurePreserving (fun z : ∀ i : Fin 3, Y i ↦ (z 0 : ℝ)) π
          (spectralMeasure α)).quasiMeasurePreserving.ae hae0)
    have hae_tail : ∀ᵐ x ∂(tailMarginal π : Measure (Fin 2 → E)), x 1 = T₂ (x 0) := by
      rwa [← hrestrict_eq]
    let γ : Measure (Fin 2 → E) := tailMarginal π
    have hγ := isMultiCoupling_tailMarginal_aug hπ
    have hgT_meas : Measurable (fun x₁ : E ↦ (![x₁, T₂ x₁] : Fin 2 → E)) :=
      Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, hT₂_meas⟩)
    have hae_id : (id : (Fin 2 → E) → (Fin 2 → E)) =ᵐ[γ]
        ((fun x₁ ↦ ![x₁, T₂ x₁]) ∘ Function.eval 0) := by
      filter_upwards [hae_tail] with x hx; funext j; fin_cases j <;> [rfl; exact hx]
    have hγ0 : γ.map (Function.eval 0) = μ₁ := hγ.marginal_eq 0
    have hγ_eq : γ = μ₁.map (fun x₁ ↦ ![x₁, T₂ x₁]) :=
      calc γ = γ.map id := Measure.map_id.symm
        _ = γ.map ((fun x₁ ↦ ![x₁, T₂ x₁]) ∘ Function.eval 0) := Measure.map_congr hae_id
        _ = (γ.map (Function.eval 0)).map (fun x₁ ↦ ![x₁, T₂ x₁]) :=
            (Measure.map_map hgT_meas (measurable_pi_apply 0)).symm
        _ = μ₁.map (fun x₁ ↦ ![x₁, T₂ x₁]) := by rw [hγ0]
    exact ⟨T₂, hT₂_meas, hT₂_mem, hγ_eq, hae_tail⟩
  obtain ⟨π₀, hopt₀⟩ := exists_optimalMultiPlan_aug_dim2 hX₁ hX₂ hα μ₁ μ₂ hμ₁X₁ hμ₂X₂ hb.continuous
  obtain ⟨T, hT_meas, hT_mem, htail₀_eq, _⟩ := hopt_monge π₀ hopt₀
  let γ₀ : Measure (Fin 2 → E) := tailMarginal π₀
  have hγ₀_opt : IsOptimalRiskCoupling α b' ![μ₁, μ₂] γ₀ :=
    ((isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα hb'_cont.measurable
      hb_int).mp hopt₀).2.1
  have hγ_char : ∀ γ, IsOptimalRiskCoupling α b' ![μ₁, μ₂] γ →
      γ = γ₀ ∧ ∀ᵐ x ∂γ, x 1 = T (x 0) := fun γ hγ_opt ↦ by
    obtain ⟨hγ, hγ_int, hγ_max⟩ := isOptimalRiskCoupling_iff.mp hγ_opt
    have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure 0
    have _ : IsProbabilityMeasure γ₀ :=
      (isOptimalRiskCoupling_iff.mp hγ₀_opt).1.isProbabilityMeasure 0
    have hof_half : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    let γ_mid : Measure (Fin 2 → E) := (2⁻¹ : ℝ≥0∞) • γ₀ + (2⁻¹ : ℝ≥0∞) • γ
    have hγ_mid_eq : γ_mid = ENNReal.ofReal (1 - (1 / 2 : ℝ)) • γ₀ +
        ENNReal.ofReal (1 / 2 : ℝ) • γ := by
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hof_half]
    have hγ_mid_coup : TauCeti.Measure.IsMultiCoupling γ_mid ![μ₁, μ₂] := ⟨fun j ↦ by
      dsimp only [γ_mid]
      rw [Measure.map_add _ _ (measurable_pi_apply j),
        Measure.map_smul (2⁻¹ : ℝ≥0∞) (measurable_pi_apply j).aemeasurable,
        Measure.map_smul (2⁻¹ : ℝ≥0∞) (measurable_pi_apply j).aemeasurable,
        (isOptimalRiskCoupling_iff.mp hγ₀_opt).1.marginal_eq j, hγ.marginal_eq j,
        ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]⟩
    have hconc := spectralRiskMeasure_map_convex_comb_le (t := (1 / 2 : ℝ)) hα hb'_cont.measurable
      (isOptimalRiskCoupling_iff.mp hγ₀_opt).2.1 hγ_int ⟨by norm_num, by norm_num⟩
    rw [← hγ_mid_eq] at hconc
    have hval_eq : ProbabilityTheory.spectralRiskMeasure α (γ.map b') =
        ProbabilityTheory.spectralRiskMeasure α (γ₀.map b') :=
      le_antisymm ((isOptimalRiskCoupling_iff.mp hγ₀_opt).2.2 γ hγ hγ_int)
        (hγ_max γ₀ (isOptimalRiskCoupling_iff.mp hγ₀_opt).1
          (isOptimalRiskCoupling_iff.mp hγ₀_opt).2.1)
    have hmid_opt : IsOptimalRiskCoupling α b' ![μ₁, μ₂] γ_mid :=
      isOptimalRiskCoupling_iff.mpr ⟨hγ_mid_coup, hb_int _ hγ_mid_coup, fun γ' hγ' hγ'_int ↦
        ((isOptimalRiskCoupling_iff.mp hγ₀_opt).2.2 γ' hγ' hγ'_int).trans (by linarith)⟩
    obtain ⟨π_mid, hπ_mid_coup, htail_mid, _, hmono_mid⟩ :=
      exists_isMultiCoupling_tailMarginal_eq_isMonotoneSupport2D α hb'_cont.measurable hγ_mid_coup
    obtain ⟨T_mid, hT_mid_meas, _, _, hae_mid⟩ := hopt_monge π_mid
      ((isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα hb'_cont.measurable
        hb_int).mpr ⟨hπ_mid_coup, htail_mid.symm ▸ hmid_opt, hmono_mid⟩)
    rw [htail_mid] at hae_mid
    have hnull_mid : γ_mid {x : Fin 2 → E | x 1 ≠ T_mid (x 0)} = 0 := ae_iff.mp hae_mid
    have hnull_γ₀ : γ₀ {x : Fin 2 → E | x 1 ≠ T_mid (x 0)} = 0 := by
      dsimp only [γ_mid] at hnull_mid
      rw [add_apply, smul_apply, smul_eq_mul, add_eq_zero] at hnull_mid
      exact (mul_eq_zero.mp hnull_mid.1).resolve_left (by norm_num)
    have hnull_γ : γ {x : Fin 2 → E | x 1 ≠ T_mid (x 0)} = 0 := by
      dsimp only [γ_mid] at hnull_mid
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, add_eq_zero] at hnull_mid
      exact (mul_eq_zero.mp hnull_mid.2).resolve_left (by norm_num)
    have hg_mid_meas : Measurable (fun x₁ : E ↦ (![x₁, T_mid x₁] : Fin 2 → E)) :=
      Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, hT_mid_meas⟩)
    have hrec : ∀ {ρ : Measure (Fin 2 → E)}, TauCeti.Measure.IsMultiCoupling ρ ![μ₁, μ₂] →
        (∀ᵐ x ∂ρ, x 1 = T_mid (x 0)) → ρ = μ₁.map (fun x₁ ↦ ![x₁, T_mid x₁]) :=
        fun {ρ} hρ hae_ρ ↦ by
      have hae_id : (id : (Fin 2 → E) → (Fin 2 → E)) =ᵐ[ρ]
          ((fun x₁ ↦ ![x₁, T_mid x₁]) ∘ Function.eval 0) := by
        filter_upwards [hae_ρ] with x hx; funext j; fin_cases j <;> [rfl; exact hx]
      calc ρ = ρ.map id := Measure.map_id.symm
        _ = ρ.map ((fun x₁ ↦ ![x₁, T_mid x₁]) ∘ Function.eval 0) := Measure.map_congr hae_id
        _ = (ρ.map (Function.eval 0)).map (fun x₁ ↦ ![x₁, T_mid x₁]) :=
            (Measure.map_map hg_mid_meas (measurable_pi_apply 0)).symm
        _ = μ₁.map (fun x₁ ↦ ![x₁, T_mid x₁]) := by rw [hρ.marginal_eq 0]; rfl
    have hγ_eq_γ₀ : γ = γ₀ := (hrec hγ (ae_iff.mpr hnull_γ)).trans
      (hrec (isOptimalRiskCoupling_iff.mp hγ₀_opt).1 (ae_iff.mpr hnull_γ₀)).symm
    have hae_γ₀ : ∀ᵐ x ∂γ₀, x 1 = T (x 0) := by
      have hm_T : MeasurableSet {x : Fin 2 → E | x 1 = T (x 0)} :=
        measurableSet_eq_fun (measurable_pi_apply (1 : Fin 2))
          (hT_meas.comp (measurable_pi_apply (0 : Fin 2)))
      have hgT : Measurable (fun x₁ : E ↦ (![x₁, T x₁] : Fin 2 → E)) :=
        Measurable.of_eval (Fin.forall_fin_two.mpr ⟨measurable_id, hT_meas⟩)
      dsimp only [γ₀]; rw [htail₀_eq]
      exact (ae_map_iff hgT.aemeasurable hm_T).mpr (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact ⟨hγ_eq_γ₀, hγ_eq_γ₀ ▸ hae_γ₀⟩
  refine ⟨⟨γ₀, hγ₀_opt, fun γ hγ ↦ (hγ_char γ hγ).1⟩, T, hT_meas, hT_mem, fun γ hγ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hγ_char γ hγ; exact ⟨h1.trans htail₀_eq, h2⟩

/-- **Repaired Theorem 26 (convex gradient-image corollary)**: when `gradX1 b x₁ '' X₂` is convex
for every `x₁ ∈ X₁`, ray-convexity holds automatically via `Convex.isRayConvexSet`, yielding a
unique optimal spectral risk coupling concentrated on the graph of a Borel-measurable map `T`. -/
theorem existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage {n : ℕ}
    {X₁ X₂ : Set (EuclideanSpace ℝ (Fin n))} (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂)
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    (hα_nz : volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0)
    {μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hμ₁_ac : μ₁ ≪ volume) (hμ₁X₁ : μ₁ X₁ = 1) (hμ₂X₂ : μ₂ X₂ = 1)
    {b : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContDiff ℝ 2 b)
    (htwist : ∀ x₁ ∈ X₁, Set.InjOn (gradX1 b x₁) X₂)
    (hdiff : ∀ x₁ ∈ X₁, ∀ x₂ ∈ X₂, IsMixedDiffPos b x₁ x₂)
    (hconv : ∀ x₁ ∈ X₁, Convex ℝ (gradX1 b x₁ '' X₂)) :
    (∃! γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ) ∧
    ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable T ∧ (∀ x₁, T x₁ ∈ X₂) ∧
      ∀ γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ₁, μ₂] γ →
        γ = μ₁.map (fun x₁ ↦ ![x₁, T x₁]) ∧ ∀ᵐ x ∂γ, x 1 = T (x 0) :=
  existsUnique_isOptimalRiskCoupling_and_monge_of_isRayConvexSet hX₁ hX₂ hα hα_nz hμ₁_ac hμ₁X₁
    hμ₂X₂ hb htwist hdiff fun x₁ hx₁ ↦ Convex.isRayConvexSet (hconv x₁ hx₁)

/-- **2D intended-domain non-vacuity witness for repaired Theorem 26**: on `[1, 2]^2 ⊆ ℝ²` with
bilinear payoff `b (x₁, x₂) = inner ℝ x₁ x₂`, positive spectral weight `α m = 1 / 2 + m`, and
normalized Lebesgue marginals on `[1, 2]^2`, every hypothesis of
`existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage` holds jointly, yielding a unique
optimal spectral risk coupling concentrated on a Borel-measurable Monge graph. -/
theorem exists_higherDimMonge_witness_dim2 :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let box : Set E2 := {x : E2 | x 0 ∈ Set.Icc (1 : ℝ) 2 ∧ x 1 ∈ Set.Icc (1 : ℝ) 2}
    let b : E2 × E2 → ℝ := fun p ↦ inner ℝ p.1 p.2
    let α : ℝ → ℝ := fun m ↦ 1 / 2 + m
    let μ : Measure E2 := volume.restrict box
    IsCompact box ∧ Convex ℝ box ∧ (interior box).Nonempty ∧ ContDiff ℝ 2 b ∧
      (∀ x₁ ∈ box, Set.InjOn (gradX1 b x₁) box) ∧
      (∀ x₁ ∈ box, ∀ x₂ ∈ box, IsMixedDiffPos b x₁ x₂) ∧
      (∀ x₁ ∈ box, Convex ℝ (gradX1 b x₁ '' box)) ∧
      IsNormalizedBoundedSpectrum α ∧
      volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0 ∧
      IsProbabilityMeasure μ ∧ μ ≪ volume ∧ μ box = 1 ∧
      (∃! γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ, μ] γ) ∧
      ∃ T : E2 → E2,
        Measurable T ∧ (∀ x₁, T x₁ ∈ box) ∧
        ∀ γ, IsOptimalRiskCoupling α (fun x ↦ b (x 0, x 1)) ![μ, μ] γ →
          γ = μ.map (fun x₁ ↦ ![x₁, T x₁]) ∧ ∀ᵐ x ∂γ, x 1 = T (x 0) := by
  intro E2 box b α μ
  have hbox_closed : IsClosed box :=
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
  have hbox_comp : IsCompact box := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E2) 4) hbox_closed fun x hx ↦ ?_
    rw [mem_closedBall, dist_zero_right]
    have h0 : |x 0| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1.1], hx.1.2⟩
    have h1 : |x 1| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2.1], hx.2.2⟩
    have hsq : ‖x‖ ^ 2 ≤ 4 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    nlinarith [norm_nonneg x]
  have hbox_conv : Convex ℝ box :=
    ((convex_Icc (1 : ℝ) 2).linear_preimage
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
      ((convex_Icc (1 : ℝ) 2).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)
  have hbox_int : (interior box).Nonempty := by
    let U : Set E2 := {x : E2 | x 0 ∈ Set.Ioo (1 : ℝ) 2 ∧ x 1 ∈ Set.Ioo (1 : ℝ) 2}
    refine ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 / 2, 3 / 2], mem_interior.mpr ⟨U,
      fun _ hx ↦ ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩,
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
        (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)), ?_⟩⟩
    simp only [U, Set.mem_ofPred_eq, Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hb_smooth : ContDiff ℝ 2 b := isBoundedBilinearMap_inner.contDiff
  have hgrad1 : ∀ x₁ x₂ : E2, gradX1 b x₁ x₂ = x₂ := fun x₁ x₂ ↦ by
    let L : E2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E2 x₂
    have hfd : HasFDerivAt (fun y₁ : E2 ↦ b (y₁, x₂)) L x₁ := by
      rw [show (fun y₁ : E2 ↦ b (y₁, x₂)) = L by funext y₁; simp [b, L, real_inner_comm]]
      exact L.hasFDerivAt
    rw [gradX1_def, hfd.fderiv]; exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply x₂
  have hgrad2 : ∀ x₁ x₂ : E2, gradX2 b x₁ x₂ = x₁ := fun x₁ x₂ ↦ by
    let L : E2 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E2 x₁
    have hfd : HasFDerivAt (fun y₂ : E2 ↦ b (x₁, y₂)) L x₂ := by
      rw [show (fun y₂ : E2 ↦ b (x₁, y₂)) = L by funext y₂; simp [b, L]]
      exact L.hasFDerivAt
    rw [gradX2_def, hfd.fderiv]; exact (InnerProductSpace.toDual ℝ E2).symm_apply_apply x₁
  have htwist : ∀ x₁ ∈ box, Set.InjOn (gradX1 b x₁) box := fun x₁ _ _ _ _ _ h ↦ by
    rwa [hgrad1, hgrad1] at h
  have hconv_im : ∀ x₁ ∈ box, Convex ℝ (gradX1 b x₁ '' box) := fun x₁ _ ↦ by
    rwa [show gradX1 b x₁ '' box = box by ext y; simp [hgrad1]]
  have hdiff : ∀ x₁ ∈ box, ∀ x₂ ∈ box, IsMixedDiffPos b x₁ x₂ := fun x₁ hx₁ x₂ hx₂ ↦ by
    have hmh : mixedHessian12 b x₁ x₂ = ContinuousLinearMap.id ℝ E2 := by
      rw [mixedHessian12_def, show (fun y₂ ↦ gradX1 b x₁ y₂) = id from funext (hgrad1 x₁)]
      exact (ContinuousLinearMap.id ℝ E2).hasFDerivAt.fderiv
    refine isMixedDiffPos_iff.mpr ⟨ContinuousLinearEquiv.refl ℝ E2, hmh.symm, ?_⟩
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      hgrad1, hgrad2, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    nlinarith [hx₁.1.1, hx₁.2.1, hx₂.1.1, hx₂.2.1]
  have hα_norm : IsNormalizedBoundedSpectrum α := by
    refine isNormalizedBoundedSpectrum_iff.mpr ⟨isBoundedSpectralFunction_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · intro m hm; dsimp [α]; linarith [hm.1]
    · intro m₁ _ m₂ _ hle; dsimp [α]; linarith
    · have heq : ∫ m in Set.Ioo (0 : ℝ) 1, α m =
          ∫ m in (0 : ℝ)..1, (fun _ : ℝ ↦ (1 / 2 : ℝ)) m + id m := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]; rfl
      rw [heq, intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_id : Continuous (fun m : ℝ ↦ m)).intervalIntegrable 0 1)]
      simp [integral_id]; norm_num
  have hα_bdd := (isNormalizedBoundedSpectrum_iff.mp hα_norm).1
  have hα_nz : volume {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = 0 := by
    have hempty : {m ∈ Set.Icc (0 : ℝ) 1 | α m = 0} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun m ⟨hm, heq⟩ ↦ by dsimp [α] at heq; linarith [hm.1]
    rw [hempty, measure_empty]
  have hvol_box : volume box = 1 := by
    have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) volume volume :=
      PiLp.volume_preserving_toLp (Fin 2)
    have hpre : (WithLp.toLp 2 : (Fin 2 → ℝ) → E2) ⁻¹' box =
        Set.univ.pi ![Set.Icc 1 2, Set.Icc 1 2] := by
      ext v; simp only [Set.mem_preimage, box, Set.mem_univ_pi, Fin.forall_fin_two]; rfl
    rw [← hmp.measure_preimage hbox_closed.measurableSet.nullMeasurableSet,
      hpre, volume_pi_pi, Fin.prod_univ_two]
    simp [Real.volume_Icc]; norm_num
  have hprob_μ : IsProbabilityMeasure μ :=
    ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, hvol_box]⟩
  have hμ_ac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hμ_box : μ box = 1 := by dsimp [μ]; rw [Measure.restrict_apply_self, hvol_box]
  obtain ⟨huniq, hmonge⟩ := existsUnique_isOptimalRiskCoupling_and_monge_of_convex_gradImage
    hbox_comp hbox_comp hα_bdd hα_nz hμ_ac hμ_box hμ_box hb_smooth htwist hdiff hconv_im
  exact ⟨hbox_comp, hbox_conv, hbox_int, hb_smooth, htwist, hdiff, hconv_im,
    hα_norm, hα_nz, hprob_μ, hμ_ac, hμ_box, huniq, hmonge⟩


end Papers.arxiv_2211_07694
