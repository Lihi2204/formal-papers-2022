module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.C1Regularity
public import Papers.arxiv_2201_10100.PreliminaryEstimates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2201_10100.HalfPlaneCut
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Topology.EMetricSpace.CurveLength

/-!
# Curvature Bound Constant and Chord-Oscillation Variational Estimate

Explicit curvature / tangent-Lipschitz constant `c11CurvatureBoundConst`, orientation reversal and
periodic extension of arc-length parameterizations, and the chord-cap competitor variational bound
(`fig14.png`, `\eqref{De2}`–`\eqref{E4}`) controlling the cubic $L^2$ oscillation of unit-speed
boundary tangents on energy minimizers (`ratio.tex`,
`arXiv:2201.10100`).

## Main declarations

- `c11CurvatureBoundConst`, `c11CurvatureBoundConst_def`, `c11CurvatureBoundConst_zero_right`,
  `c11CurvatureBoundConst_pos`
- `IsPeriodicArcLengthParam.comp_neg`, `IsArcLengthParam.exists_isPeriodicArcLengthParam_eqOn`
- `chordOscillation_integral_le_of_pos_orientation`

## Source correspondence

- Section 4 (chord-cap competitor estimates in Lemma , Figure ,
  `\eqref{De2}`–`\eqref{fH}`, lines 1073–1234)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 1. Curvature Constant and Arc-Length Parameterization Symmetry / Extension -/

section CurvatureConstAndArcLength

/-- Uniform derivative-Lipschitz / curvature upper-bound constant
$C(p, \lambda) = 16 \sqrt{2} \, C_2(p, \lambda)$ for unit-speed boundary parameterizations of
minimizers of `penalizedAvgDistEnergy p lam`. -/
noncomputable def c11CurvatureBoundConst (p lam : ℝ) : ℝ := 16 * √2 * ratioUpperBoundConst p lam

/-- Definitional unfolding of `c11CurvatureBoundConst`. -/
theorem c11CurvatureBoundConst_def (p lam : ℝ) :
    c11CurvatureBoundConst p lam = 16 * √2 * ratioUpperBoundConst p lam := (rfl)

/-- At zero penalty weight `lam = 0`, `c11CurvatureBoundConst p 0` vanishes. -/
@[simp, grind =]
theorem c11CurvatureBoundConst_zero_right (p : ℝ) : c11CurvatureBoundConst p 0 = 0 := by
  rw [c11CurvatureBoundConst_def, ratioUpperBoundConst_zero_right, mul_zero]

/-- Positivity of `c11CurvatureBoundConst p lam` when `0 ≤ p` and `0 < lam`. -/
theorem c11CurvatureBoundConst_pos {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    0 < c11CurvatureBoundConst p lam := by
  rw [c11CurvatureBoundConst_def]; have := ratioUpperBoundConst_pos hp hlam; positivity

/-- Reversing orientation (`t ↦ γ (-t)`) preserves periodic arc-length parameterizations of
`frontier Ω`. -/
theorem IsPeriodicArcLengthParam.comp_neg {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) :
    IsPeriodicArcLengthParam Ω (fun t ↦ γ (-t)) := by
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, hinj, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  have hper_neg : Function.Periodic (fun t ↦ γ (-t)) P := fun t ↦ by
    dsimp only; rw [show -(t + P) = (-t - P) + 0 by ring, add_zero, ← hper (-t - P)]; congr 1; ring
  rw [isPeriodicArcLengthParam_iff, isArcLengthParam_iff]
  refine ⟨hper_neg, hP, (hγ.continuous.comp continuous_neg).continuousOn,
    by simpa using (hper_neg 0).symm, ?_, ?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    let φ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else P - s
    have hφ_mem : ∀ s ∈ Ico 0 P, φ s ∈ Ico 0 P := fun s hs ↦ by
      dsimp only [φ]; split_ifs with hs0
      · exact ⟨le_rfl, hP⟩
      · exact ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hs0)]⟩
    have hγ_φ : ∀ s ∈ Ico 0 P, γ (φ s) = γ (-s) := fun s _ ↦ by
      dsimp only [φ]; split_ifs with hs0 <;>
        [simp [hs0]; rw [show P - s = -s + P by ring, hper (-s)]]
    have hφ_eq : φ s₁ = φ s₂ :=
      hinj (hφ_mem s₁ hs₁) (hφ_mem s₂ hs₂) ((hγ_φ s₁ hs₁).trans (heq.trans (hγ_φ s₂ hs₂).symm))
    dsimp only [φ] at hφ_eq; split_ifs at hφ_eq with h1 h2 h2
    · exact h1.trans h2.symm
    · linarith [hs₂.2]
    · linarith [hs₁.2]
    · linarith
  · have himg_neg : (fun t : ℝ ↦ -t) '' Icc 0 P = Icc (-P) (-P + P) := by
      ext u; simp only [mem_image]
      exact ⟨fun ⟨t, ⟨ht0, htP⟩, htu⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨huP, hu0⟩ ↦ ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩⟩
    rw [← image_image γ (fun t : ℝ ↦ -t) (Icc 0 P), himg_neg, hper.image_Icc hP (-P),
      hγ.range_eq_frontier]
  · intro s t _ hst _
    have hcomp := eVariationOn.comp_eq_of_antitoneOn γ (fun u : ℝ ↦ -u)
      (t := Icc s t) (fun _ _ _ _ h ↦ neg_le_neg h)
    have himg : (fun u : ℝ ↦ -u) '' Icc s t = Icc (-t) (-s) := by
      ext u; simp only [mem_image]
      exact ⟨fun ⟨v, ⟨hv1, hv2⟩, hvu⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hu1, hu2⟩ ↦ ⟨-u, ⟨by linarith, by linarith⟩, neg_neg u⟩⟩
    simpa only [Function.comp_def, himg, hγ.eVariationOn_Icc (neg_le_neg hst), sub_neg_eq_add,
      add_comm (-s) t, ← sub_eq_add_neg] using hcomp

/-- Every arc-length parameterization `γ` of `frontier Ω` on `[0, ℋ¹(∂Ω)]` coincides on
`[0, ℋ¹(∂Ω)]` with a periodic arc-length parameterization `γ_per` defined on all of `ℝ`. -/
theorem IsArcLengthParam.exists_isPeriodicArcLengthParam_eqOn
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsArcLengthParam Ω γ) :
    ∃ γ_per : ℝ → EuclideanSpace ℝ (Fin 2),
      IsPeriodicArcLengthParam Ω γ_per ∧
        Set.EqOn γ_per γ (Set.Icc 0 (μHE[1] (frontier Ω)).toReal) := by
  obtain ⟨hL, hcont, hclosed, hinj, himg, hvar⟩ := isArcLengthParam_iff.mp hγ
  set L : ℝ := (μHE[1] (frontier Ω)).toReal
  have : Fact (0 < L) := ⟨hL⟩
  let γ_per : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ AddCircle.liftIco L 0 γ (t : AddCircle L)
  have hper : Function.Periodic γ_per L := fun t ↦ by simp [γ_per]
  have heqOn : EqOn γ_per γ (Icc 0 L) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · calc γ_per L = γ_per (0 + L) := by rw [zero_add]
        _ = γ_per 0 := hper 0
        _ = γ 0 := AddCircle.liftIco_coe_apply (by simp [hL])
        _ = γ L := hclosed
    · exact AddCircle.liftIco_coe_apply (by simpa using ⟨ht.1, hlt⟩)
  refine ⟨γ_per, isPeriodicArcLengthParam_iff.mpr ⟨hper, isArcLengthParam_iff.mpr
    ⟨hL, hcont.congr heqOn, ?_, hinj.congr (heqOn.symm.mono Ico_subset_Icc_self),
      (image_congr heqOn).trans himg, fun s t hs hst ht ↦ ?_⟩⟩, heqOn⟩
  · rw [heqOn ⟨le_rfl, hL.le⟩, heqOn ⟨hL.le, le_rfl⟩, hclosed]
  · rw [eVariationOn.eq_of_eqOn (heqOn.mono (Icc_subset_Icc hs ht))]; exact hvar hs hst ht

end CurvatureConstAndArcLength

/-! ### 2. Chord-Oscillation Variational Bound on Energy Minimizers -/

section ChordOscillation

private lemma subset_left_or_right_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {S M₁ M₂ : Set X} (hS : IsPreconnected S) (hM₁ : IsClosed M₁) (hM₂ : IsClosed M₂)
    (hunion : S ⊆ M₁ ∪ M₂) (hdisj : Disjoint S (M₁ ∩ M₂)) :
    S ⊆ M₁ ∨ S ⊆ M₂ := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let A : Set S := (↑) ⁻¹' M₁
  have hA_compl : Aᶜ = (↑) ⁻¹' M₂ := by
    ext ⟨x, hx⟩; simp only [A, mem_compl_iff, mem_preimage]
    exact ⟨fun hn1 ↦ (hunion hx).resolve_left hn1,
      fun hm2 hm1 ↦ hdisj.le_bot ⟨hx, hm1, hm2⟩⟩
  have hA_open : IsOpen A :=
    isClosed_compl_iff.mp (hA_compl.symm ▸ (hM₂.preimage continuous_subtype_val))
  rcases isClopen_iff.mp ⟨hM₁.preimage continuous_subtype_val, hA_open⟩ with hA_empty | hA_univ
  · right; intro x hx
    have hnot : (⟨x, hx⟩ : S) ∈ Aᶜ := fun hm ↦ by
      have : (⟨x, hx⟩ : S) ∈ (∅ : Set S) := hA_empty ▸ hm
      exact Set.notMem_empty _ this
    exact Set.ext_iff.mp hA_compl ⟨x, hx⟩ |>.mp hnot
  · left; intro x hx
    exact Set.ext_iff.mp hA_univ ⟨x, hx⟩ |>.mpr trivial

private lemma image_Icc_eq_segment_of_subset {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) {a b : ℝ}
    (hab : a < b) (hba_lt : b - a < (μHE[1] (frontier Ω)).toReal)
    (hsub : segment ℝ (γ a) (γ b) ⊆ γ '' Icc a b) :
    γ '' Icc a b = segment ℝ (γ a) (γ b) := by
  refine Subset.antisymm (fun y hy ↦ ?_) hsub
  obtain ⟨s₀, hs₀, rfl⟩ := hy
  by_contra hs₀_not
  have hsub_ab : Icc a b ⊆ Ico a (a + (μHE[1] (frontier Ω)).toReal) :=
    fun s hs ↦ ⟨hs.1, hs.2.trans_lt (by linarith)⟩
  have hinj : InjOn γ (Icc a b) := (hγ.injOn_Ico a).mono hsub_ab
  have ha_lt : a < s₀ := lt_of_le_of_ne hs₀.1 fun h ↦ hs₀_not (h ▸ left_mem_segment ℝ _ _)
  have hs₀_lt : s₀ < b := lt_of_le_of_ne hs₀.2 fun h ↦ hs₀_not (h ▸ right_mem_segment ℝ _ _)
  set M₁ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc a s₀
  set M₂ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc s₀ b
  have hunion : M₁ ∪ M₂ = γ '' Icc a b := by
    rw [← image_union, Icc_union_Icc_eq_Icc ha_lt.le hs₀_lt.le]
  have hinter : M₁ ∩ M₂ ⊆ {γ s₀} := by
    rintro z ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩
    have heq := hinj ⟨hu₁.1, hu₁.2.trans hs₀_lt.le⟩ ⟨ha_lt.le.trans hu₂.1, hu₂.2⟩ hu₂_eq.symm
    simp [le_antisymm hu₁.2 (heq ▸ hu₂.1)]
  have hdisj : Disjoint (segment ℝ (γ a) (γ b)) (M₁ ∩ M₂) :=
    Set.disjoint_left.mpr fun z hz hzm ↦ hs₀_not ((mem_singleton_iff.mp (hinter hzm)) ▸ hz)
  rcases subset_left_or_right_of_isPreconnected (convex_segment (γ a) (γ b)).isPreconnected
      (isCompact_Icc.image hγ.continuous).isClosed (isCompact_Icc.image hγ.continuous).isClosed
      (hunion.symm ▸ hsub) hdisj with h₁ | h₂
  · obtain ⟨u, hu, hub⟩ := h₁ (right_mem_segment ℝ (γ a) (γ b))
    linarith [hinj ⟨hu.1, hu.2.trans hs₀_lt.le⟩ ⟨hab.le, le_rfl⟩ hub, hu.2]
  · obtain ⟨u, hu, hua⟩ := h₂ (left_mem_segment ℝ (γ a) (γ b))
    linarith [hinj ⟨ha_lt.le.trans hu.1, hu.2⟩ ⟨le_rfl, hab.le⟩ hua, hu.1]

private lemma norm_sub_eq_of_segment_subset_image {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) {a b : ℝ}
    (hab : a < b) (hba_lt : b - a < (μHE[1] (frontier Ω)).toReal)
    (hsub : segment ℝ (γ a) (γ b) ⊆ γ '' Icc a b) :
    ‖γ b - γ a‖ = b - a := by
  have heq := image_Icc_eq_segment_of_subset hγ hab hba_lt hsub
  have hsub_oo : Ioo a b ⊆ Ico a (a + (μHE[1] (frontier Ω)).toReal) :=
    fun s hs ↦ ⟨hs.1.le, hs.2.trans (by linarith)⟩
  have hinj_Ioo : InjOn γ (Ioo a b) := (hγ.injOn_Ico a).mono hsub_oo
  have hmeas : ENNReal.ofReal (b - a) = ENNReal.ofReal ‖γ b - γ a‖ := by
    rw [← hγ.eVariationOn_Icc hab.le,
      hγ.continuous.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image hinj_Ioo,
      heq, euclideanHausdorffMeasure_one_segment]
  have hreal := congrArg ENNReal.toReal hmeas
  rwa [ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), ENNReal.toReal_ofReal (norm_nonneg _),
    eq_comm] at hreal

private lemma chord_eq_arc_length_of_segment_subset_frontier {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) {t₀ h : ℝ}
    (hh_pos : 0 < h) (hh_lt : h < (μHE[1] (frontier Ω)).toReal / 2)
    (hseg : segment ℝ (γ t₀) (γ (t₀ + h)) ⊆ frontier Ω) :
    ‖γ (t₀ + h) - γ t₀‖ = h := by
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, -, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  set w₁ : EuclideanSpace ℝ (Fin 2) := γ t₀
  set w₂ : EuclideanSpace ℝ (Fin 2) := γ (t₀ + h)
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
    linarith [hγ.injOn_Ico t₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ heq]
  set K₁ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc t₀ (t₀ + h)
  set K₂ : Set (EuclideanSpace ℝ (Fin 2)) := γ '' Icc (t₀ + h) (t₀ + P)
  have hunion : K₁ ∪ K₂ = frontier Ω := by
    rw [← image_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith),
      hper.image_Icc hP t₀, hγ.range_eq_frontier]
  have hinter : K₁ ∩ K₂ ⊆ {w₁, w₂} := by
    rintro z ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hs₂_eq⟩⟩
    rcases lt_or_eq_of_le hs₂.2 with hs₂_lt | rfl
    · have heq := hγ.injOn_Ico t₀ ⟨hs₁.1, by linarith [hs₁.2]⟩
        ⟨by linarith [hs₂.1], hs₂_lt⟩ hs₂_eq.symm
      exact Or.inr (by simp [le_antisymm hs₁.2 (heq ▸ hs₂.1), w₂])
    · rw [mem_insert_iff, ← hs₂_eq]; exact Or.inl (hper t₀)
  have hdisj : Disjoint (openSegment ℝ w₁ w₂) (K₁ ∩ K₂) := by
    rw [Set.disjoint_left]
    rintro z ⟨a, b, ha, hb, hab, rfl⟩ hzk
    rcases hinter hzk with heq | heq
    · apply hw_ne
      have hsub : b • (w₂ - w₁) = 0 := by
        calc b • (w₂ - w₁) = (a • w₁ + b • w₂) - (a + b) • w₁ := by module
          _ = w₁ - w₁ := by rw [heq, hab, one_smul]
          _ = 0 := sub_self w₁
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left hb.ne')).symm
    · apply hw_ne
      have hsub : a • (w₁ - w₂) = 0 := by
        calc a • (w₁ - w₂) = (a • w₁ + b • w₂) - (a + b) • w₂ := by module
          _ = w₂ - w₂ := by rw [heq, hab, one_smul]
          _ = 0 := sub_self w₂
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left ha.ne')
  have hopen_sub : openSegment ℝ w₁ w₂ ⊆ K₁ ∪ K₂ :=
    (openSegment_subset_segment ℝ w₁ w₂).trans (hunion.symm ▸ hseg)
  rcases subset_left_or_right_of_isPreconnected (convex_openSegment w₁ w₂).isPreconnected
      (isCompact_Icc.image hγ.continuous).isClosed (isCompact_Icc.image hγ.continuous).isClosed
      hopen_sub hdisj with h₁ | h₂
  · have hseg_K₁ : segment ℝ w₁ w₂ ⊆ K₁ := by
      rw [← insert_endpoints_openSegment ℝ w₁ w₂]
      exact insert_subset ⟨t₀, ⟨le_rfl, by linarith⟩, rfl⟩
        (insert_subset ⟨t₀ + h, ⟨by linarith, le_rfl⟩, rfl⟩ h₁)
    simpa [w₁, w₂] using norm_sub_eq_of_segment_subset_image hγ (by linarith) (by linarith) hseg_K₁
  · exfalso
    have hγP : γ (t₀ + P) = w₁ := hper t₀
    have hseg_K₂ : segment ℝ (γ (t₀ + h)) (γ (t₀ + P)) ⊆ K₂ := by
      rw [hγP, segment_symm ℝ w₂ w₁, ← insert_endpoints_openSegment ℝ w₁ w₂]
      exact insert_subset ⟨t₀ + P, ⟨by linarith, le_rfl⟩, hγP⟩
        (insert_subset ⟨t₀ + h, ⟨le_rfl, by linarith⟩, rfl⟩ h₂)
    have hlen₂ := norm_sub_eq_of_segment_subset_image hγ (a := t₀ + h) (b := t₀ + P)
      (by linarith) (by linarith) hseg_K₂
    rw [hγP, norm_sub_rev] at hlen₂
    have hlip : ‖w₂ - w₁‖ ≤ h := by
      simpa [w₁, w₂, dist_eq_norm, Real.dist_eq, abs_of_nonneg hh_pos.le] using
        hγ.lipschitzWith_one.dist_le_mul (t₀ + h) t₀
    linarith

private lemma inner_perpUnit_perpUnit (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪perpUnit u, perpUnit v⟫ = ‖u‖⁻¹ * ‖v‖⁻¹ * ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, perpUnit_apply_zero, perpUnit_apply_one]; ring

private lemma neg_on_Ioo_of_ne_zero {φ : ℝ → ℝ} (hφ : Continuous φ) {a b s₀ : ℝ}
    (hno_zero : ∀ s ∈ Ioo a b, φ s ≠ 0) (hs₀ : s₀ ∈ Ioo a b) (hs₀_neg : φ s₀ < 0) :
    ∀ s ∈ Ioo a b, φ s < 0 := fun s hs ↦ by
  by_contra hnot_neg
  have hs_pos : 0 < φ s := lt_of_le_of_ne (not_lt.mp hnot_neg) (hno_zero s hs).symm
  rcases le_total s₀ s with hle | hge
  · obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc hle hφ.continuousOn ⟨hs₀_neg.le, hs_pos.le⟩
    exact hno_zero c ⟨hs₀.1.trans_le hc.1, hc.2.trans_lt hs.2⟩ hφc
  · obtain ⟨c, hc, hφc⟩ := intermediate_value_Icc' hge hφ.continuousOn ⟨hs₀_neg.le, hs_pos.le⟩
    exact hno_zero c ⟨hs.1.trans_le hc.1, hc.2.trans_lt hs₀.2⟩ hφc

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ ξ in a..b, g ξ) ^ 2 ≤ (b - a) * ∫ ξ in a..b, g ξ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set L : ℝ := b - a
    have hL_pos : 0 < L := sub_pos.mpr hlt
    set I₁ : ℝ := ∫ ξ in a..b, g ξ
    set μ : ℝ := L⁻¹ * I₁
    have hint_g : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
    have hint_g2 : IntervalIntegrable (fun ξ ↦ g ξ ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    have hnn : 0 ≤ ∫ ξ in a..b, (g ξ - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun ξ _ ↦ sq_nonneg _
    have hexp : ∀ ξ : ℝ, (g ξ - μ) ^ 2 = g ξ ^ 2 - (2 * μ * g ξ - μ ^ 2) := fun ξ ↦ by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_sub hint_g2
      ((hint_g.const_mul (2 * μ)).sub intervalIntegrable_const),
      intervalIntegral.integral_sub (hint_g.const_mul (2 * μ)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hcalc : 2 * μ * I₁ - L * μ ^ 2 = L⁻¹ * I₁ ^ 2 := by
      dsimp only [μ]; have := hL_pos.ne'; field_simp; ring
    change 0 ≤ (∫ ξ in a..b, g ξ ^ 2) - (2 * μ * I₁ - L * μ ^ 2) at hnn
    rw [hcalc, sub_nonneg] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hL_pos.le
    rwa [mul_inv_cancel_left₀ hL_pos.ne'] at hmul

private lemma frontier_negChordArc_eq_image_Icc {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) (hK : (toPlanarConvexBody hΩ).IsSmooth)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ)
    (hderiv : ∀ t, HasDerivAt γ (perpUnit ((toPlanarConvexBody hΩ).outerNormal hK (γ t))) t)
    {t₀ h : ℝ} (hh_pos : 0 < h) (hh_lt : h < (μHE[1] (frontier Ω)).toReal / 2)
    (hcut : ¬ segment ℝ (γ t₀) (γ (t₀ + h)) ⊆ frontier Ω) :
    frontier Ω ∩ {x | ⟪x - γ t₀, perpUnit (γ (t₀ + h) - γ t₀)⟫ ≤ 0} =
      γ '' Icc t₀ (t₀ + h) := by
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  have hclosed : IsClosed Ω := isClosed_of_mem_planarAdmissibleSet hΩ
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hP, -, -, -, -, -⟩ := isArcLengthParam_iff.mp harc
  set P : ℝ := (μHE[1] (frontier Ω)).toReal
  set K := toPlanarConvexBody hΩ
  set n := K.outerNormal hK
  set w₁ : EuclideanSpace ℝ (Fin 2) := γ t₀
  set w₂ : EuclideanSpace ℝ (Fin 2) := γ (t₀ + h)
  set ν : EuclideanSpace ℝ (Fin 2) := perpUnit (w₂ - w₁)
  have hw₁_fr : w₁ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self t₀
  have hw₂_fr : w₂ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self (t₀ + h)
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
    have := hγ.injOn_Ico t₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ heq
    linarith
  have hopen_int : openSegment ℝ w₁ w₂ ⊆ interior Ω :=
    (not_segment_subset_frontier_iff hcomp hconv hw₁_fr hw₂_fr).mp hcut
  have hseg_eq : Ω ∩ {x | ⟪x - w₁, ν⟫ = 0} = segment ℝ w₁ w₂ :=
    inter_inner_perpUnit_eq_zero_eq_segment hcomp hconv hw₁_fr hw₂_fr hw_ne hcut
  let φ : ℝ → ℝ := fun s ↦ ⟪γ s - w₁, ν⟫
  have hφ_cont : Continuous φ := (hγ.continuous.sub continuous_const).inner continuous_const
  have hφ_zero_iff : ∀ s ∈ Ico t₀ (t₀ + P), φ s = 0 → s = t₀ ∨ s = t₀ + h := fun s hs h0 ↦ by
    have hγs_fr : γ s ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self s
    have hγs_seg : γ s ∈ segment ℝ w₁ w₂ := hseg_eq ▸ ⟨hclosed.frontier_subset hγs_fr, h0⟩
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hγs_seg
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp only [zero_smul, zero_add, one_smul] at heq
      exact Or.inr (hγ.injOn_Ico t₀ hs ⟨by linarith, by linarith⟩ heq.symm)
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simp only [one_smul, zero_smul, add_zero] at heq
        exact Or.inl (hγ.injOn_Ico t₀ hs ⟨le_rfl, by linarith⟩ heq.symm)
      · exact (hγs_fr.2 (heq ▸ hopen_int ⟨a, b, ha_pos, hb_pos, hab, rfl⟩)).elim
  have hn_inner_neg : ⟪n w₁, w₂ - w₁⟫ < 0 := by
    set m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂
    have hm_int : m ∈ interior Ω :=
      hopen_int ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior m hm_int
    have hw₁K : w₁ ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [K, coe_toPlanarConvexBody] using hw₁_fr
    have hn_norm : ‖n w₁‖ = 1 := K.norm_outerNormal hK hw₁K
    have hy_mem : m + (r / 2) • n w₁ ∈ K := by
      rw [mem_toPlanarConvexBody]
      refine interior_subset (hr_ball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), hn_norm, mul_one]
      linarith
    have hle := K.inner_le_outerNormal hK hw₁K hy_mem
    have hsub : m + (r / 2) • n w₁ - w₁ = (1 / 2 : ℝ) • (w₂ - w₁) + (r / 2) • n w₁ := by
      dsimp only [m]; module
    have hle' : ⟪n w₁, m + (r / 2) • n w₁ - w₁⟫ ≤ 0 := by rw [inner_sub_right]; linarith
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn_norm] at hle'
    linarith
  set slope₀ : ℝ := ⟪perpUnit (n w₁), ν⟫
  have hslope_neg : slope₀ < 0 := by
    have hw₁K : w₁ ∈ frontier (K : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [K, coe_toPlanarConvexBody] using hw₁_fr
    have hn_norm : ‖n w₁‖ = 1 := K.norm_outerNormal hK hw₁K
    have hw_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm)
    dsimp only [slope₀, ν]
    rw [inner_perpUnit_perpUnit, hn_norm, inv_one, one_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hw_pos) hn_inner_neg
  have hφ_deriv : ∀ s : ℝ, γ s = w₁ → HasDerivAt φ slope₀ s := fun s hs_eq ↦ by
    have hd := HasDerivAt.inner ℝ ((hderiv s).sub_const w₁) (hasDerivAt_const s ν)
    exact hd.congr_deriv (by simp [slope₀, hs_eq])
  have hφ_neg_left : ∀ s ∈ Ioo t₀ (t₀ + h), φ s < 0 := by
    have hd0 := hasDerivAt_iff_tendsto_slope_zero.mp (hφ_deriv t₀ rfl)
    have hφ0 : φ t₀ = 0 := by simp [φ, w₁]
    have htend : Tendsto (fun u : ℝ ↦ u⁻¹ * φ (t₀ + u)) (𝓝[>] 0) (𝓝 slope₀) := by
      refine (hd0.mono_left (nhdsWithin_mono 0 fun _ hu ↦ ne_of_gt hu)).congr fun u ↦ ?_
      simp [hφ0, smul_eq_mul]
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 h ∧ u⁻¹ * φ (t₀ + u) < 0 :=
      (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT hh_pos)).and
        (htend.eventually (gt_mem_nhds hslope_neg))
    obtain ⟨u, ⟨hu_pos, hu_lt⟩, hu_neg⟩ := hev.exists
    have hφ_tu : φ (t₀ + u) < 0 := by
      have := mul_lt_mul_of_pos_left hu_neg hu_pos
      rwa [mul_zero, mul_inv_cancel_left₀ hu_pos.ne'] at this
    exact neg_on_Ioo_of_ne_zero hφ_cont
      (fun s hs h0 ↦ by
        rcases hφ_zero_iff s ⟨hs.1.le, by linarith [hs.2]⟩ h0 with rfl | heq <;>
          linarith [hs.1, hs.2])
      ⟨by linarith, by linarith⟩ hφ_tu
  have hφ_pos_right : ∀ s ∈ Ioo (t₀ + h) (t₀ + P), 0 < φ s := by
    have hγP : γ (t₀ + P) = w₁ := hper t₀
    have hdP := hasDerivAt_iff_tendsto_slope_zero.mp (hφ_deriv (t₀ + P) hγP)
    have hφP : φ (t₀ + P) = 0 := by simp [φ, hγP, w₁]
    have htend : Tendsto (fun u : ℝ ↦ u⁻¹ * φ (t₀ + P + u)) (𝓝[<] 0) (𝓝 slope₀) := by
      refine (hdP.mono_left (nhdsWithin_mono 0 fun _ hu ↦ ne_of_lt hu)).congr fun u ↦ ?_
      simp [hφP, smul_eq_mul]
    have hev : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ioo (-(P - h)) 0 ∧ u⁻¹ * φ (t₀ + P + u) < 0 :=
      (Filter.eventually_mem_set.mpr (Ioo_mem_nhdsLT (a := -(P - h)) (by linarith))).and
        (htend.eventually (gt_mem_nhds hslope_neg))
    obtain ⟨u, ⟨hu_gt, hu_neg_u⟩, hu_neg⟩ := hev.exists
    have hφ_Pu : 0 < φ (t₀ + P + u) := by
      have := mul_lt_mul_of_neg_left hu_neg hu_neg_u
      rwa [mul_zero, mul_inv_cancel_left₀ hu_neg_u.ne] at this
    have hneg_all := neg_on_Ioo_of_ne_zero (a := t₀ + h) (b := t₀ + P) hφ_cont.neg
      (fun s hs h0 ↦ by
        rcases hφ_zero_iff s ⟨by linarith [hs.1], hs.2⟩ (neg_eq_zero.mp h0) with rfl | heq <;>
          linarith [hs.1, hs.2])
      (s₀ := t₀ + P + u) ⟨by linarith, by linarith⟩ (neg_lt_zero.mpr hφ_Pu)
    exact fun s hs ↦ neg_lt_zero.mp (hneg_all s hs)
  refine Subset.antisymm (fun x ⟨hx_fr, hx_le⟩ ↦ ?_) ?_
  · have himg_Icc : γ '' Icc t₀ (t₀ + P) = frontier Ω := by
      rw [hper.image_Icc hP t₀, hγ.range_eq_frontier]
    obtain ⟨s, hs, rfl⟩ := himg_Icc ▸ hx_fr
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt_P
    · exact ⟨t₀, ⟨le_rfl, by linarith⟩, (hper t₀).symm⟩
    · rcases le_or_gt s (t₀ + h) with hs_le | hs_gt
      · exact ⟨s, ⟨hs.1, hs_le⟩, rfl⟩
      · exact (not_lt_of_ge (show φ s ≤ 0 from hx_le) (hφ_pos_right s ⟨hs_gt, hs_lt_P⟩)).elim
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨hγ.range_eq_frontier ▸ mem_range_self s, ?_⟩
    rcases eq_or_lt_of_le hs.1 with rfl | hs_gt
    · simp [w₁]
    · rcases lt_or_eq_of_le hs.2 with hs_lt | rfl
      · exact (hφ_neg_left s ⟨hs_gt, hs_lt⟩).le
      · change ⟪w₂ - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0
        rw [inner_self_perpUnit]

private lemma volume_real_cap_le_two_mul_h_mul_sqrt {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Ω ∈ planarAdmissibleSet) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPeriodicArcLengthParam Ω γ)
    (hderiv : ∀ t, HasDerivAt γ (deriv γ t) t) (hderiv_cont : Continuous (deriv γ))
    {t₀ h : ℝ} (hh_pos : 0 < h)
    (hw_ne : γ t₀ ≠ γ (t₀ + h)) (hcut : ¬ segment ℝ (γ t₀) (γ (t₀ + h)) ⊆ frontier Ω)
    (hfr_arc : frontier Ω ∩ {x | ⟪x - γ t₀, perpUnit (γ (t₀ + h) - γ t₀)⟫ ≤ 0} =
      γ '' Icc t₀ (t₀ + h)) :
    let e := ‖γ (t₀ + h) - γ t₀‖⁻¹ • (γ (t₀ + h) - γ t₀)
    let W := ∫ s in t₀..(t₀ + h), ‖deriv γ s - e‖ ^ 2
    volume.real {x ∈ Ω | ⟪x - γ t₀, perpUnit (γ (t₀ + h) - γ t₀)⟫ < 0} ≤ 2 * h * √(h * W) := by
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  set w₁ : EuclideanSpace ℝ (Fin 2) := γ t₀; set w₂ : EuclideanSpace ℝ (Fin 2) := γ (t₀ + h)
  set v : EuclideanSpace ℝ (Fin 2) := w₂ - w₁
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hw_ne.symm
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set e : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v; set ν : EuclideanSpace ℝ (Fin 2) := perpUnit v
  set W : ℝ := ∫ s in t₀..(t₀ + h), ‖deriv γ s - e‖ ^ 2
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  set H : ℝ := √(h * W); have hH_nn : 0 ≤ H := Real.sqrt_nonneg _
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hν_norm : ‖ν‖ = 1 := norm_perpUnit hv_ne
  have horth : ⟪e, ν⟫ = 0 := by rw [real_inner_smul_left, inner_self_perpUnit, mul_zero]
  have hw₁_fr : w₁ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self t₀
  have hw₂_fr : w₂ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self (t₀ + h)
  have hcut_symm : ¬ segment ℝ w₂ w₁ ⊆ frontier Ω := segment_symm ℝ w₁ w₂ ▸ hcut
  set C_neg : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ {x | 0 ≤ ⟪x - w₂, perpUnit (w₁ - w₂)⟫}
  have hC_neg_mem : C_neg ∈ planarAdmissibleSet := mem_planarAdmissibleSet.mpr
    ⟨isCompact_chordHalfPlaneCut hcomp w₂ w₁, convex_chordHalfPlaneCut hconv w₂ w₁,
      dimH_chordHalfPlaneCut hcomp hconv hw₂_fr hw₁_fr hw_ne.symm hcut_symm⟩
  have hside_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      ⟪x - w₂, perpUnit (w₁ - w₂)⟫ = -⟪x - w₁, ν⟫ := fun x ↦ by
    have hsub : x - w₂ = (x - w₁) - v := by dsimp only [v]; abel
    have hneg : w₁ - w₂ = -v := by dsimp only [v]; abel
    rw [hsub, hneg, perpUnit_neg, inner_neg_right, inner_sub_left, inner_self_perpUnit, sub_zero]
  have hcap_sub_C : {x ∈ Ω | ⟪x - w₁, ν⟫ < 0} ⊆ C_neg :=
    fun x ⟨hxΩ, hx_lt⟩ ↦ ⟨hxΩ, by change 0 ≤ ⟪x - w₂, perpUnit (w₁ - w₂)⟫; rw [hside_eq]; linarith⟩
  set R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | ⟪x - w₁, e⟫ ∈ Icc (-h) h ∧ ⟪x - w₁, -ν⟫ ∈ Icc 0 H}
  have hR_conv : Convex ℝ R := by
    rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ a b ha hb hab
    have hcomb : a • x + b • y - w₁ = a • (x - w₁) + b • (y - w₁) := by
      rw [show a • x + b • y - w₁ = a • x + b • y - (a + b) • w₁ by rw [hab, one_smul]]; module
    exact ⟨by rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              exact convex_Icc (-h) h hx1 hy1 ha hb hab,
           by rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
              exact convex_Icc 0 H hx2 hy2 ha hb hab⟩
  have hw₁_R : w₁ ∈ R := ⟨by simp [hh_pos.le], by simp [hH_nn]⟩
  have hw₂_R : w₂ ∈ R := by
    have hve : ⟪v, e⟫ = ‖v‖ := by
      dsimp only [e]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hv_pos.ne']
    have hv_le_h : ‖v‖ ≤ h := by
      simpa [v, w₁, w₂, dist_eq_norm, Real.dist_eq, abs_of_nonneg hh_pos.le] using
        hγ.lipschitzWith_one.dist_le_mul (t₀ + h) t₀
    refine ⟨by change ⟪v, e⟫ ∈ Icc (-h) h; rw [hve]; exact ⟨by linarith [hv_pos], hv_le_h⟩, ?_⟩
    change ⟪v, -ν⟫ ∈ Icc 0 H; rw [inner_neg_right, inner_self_perpUnit, neg_zero]
    exact ⟨le_rfl, hH_nn⟩
  have harc_R : γ '' Icc t₀ (t₀ + h) ⊆ R := by
    rintro _ ⟨s, hs, rfl⟩
    have hlip_s : ‖γ s - w₁‖ ≤ h := by
      have hs_le : ‖γ s - γ t₀‖ ≤ s - t₀ := by
        simpa [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)] using
          hγ.lipschitzWith_one.dist_le_mul s t₀
      linarith [hs.2]
    have he_abs : |⟪γ s - w₁, e⟫| ≤ h :=
      (abs_real_inner_le_norm _ _).trans (by rw [he_norm, mul_one]; exact hlip_s)
    have h_nn : 0 ≤ ⟪γ s - w₁, -ν⟫ := by
      have hmem : γ s ∈ frontier Ω ∩ {x | ⟪x - w₁, ν⟫ ≤ 0} := hfr_arc.symm ▸ mem_image_of_mem γ hs
      rw [inner_neg_right]; linarith [show ⟪γ s - w₁, ν⟫ ≤ 0 from hmem.2]
    let g : ℝ → ℝ := fun ξ ↦ ⟪deriv γ ξ - e, -ν⟫
    have hg_cont : Continuous g := (hderiv_cont.sub continuous_const).inner continuous_const
    have hftc : ⟪γ s - w₁, -ν⟫ = ∫ ξ in t₀..s, g ξ := by
      have hd : ∀ ξ ∈ uIcc t₀ s, HasDerivAt (fun ξ ↦ ⟪γ ξ - w₁, -ν⟫) (g ξ) ξ := fun ξ _ ↦
        (HasDerivAt.inner ℝ ((hderiv ξ).sub_const w₁) (hasDerivAt_const ξ (-ν))).congr_deriv
          (by simp [g, inner_sub_left, horth])
      simpa [w₁] using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hg_cont.intervalIntegrable t₀ s)).symm
    have hg_sq_le : ∀ ξ : ℝ, g ξ ^ 2 ≤ ‖deriv γ ξ - e‖ ^ 2 := fun ξ ↦ by
      have habs : |g ξ| ≤ ‖deriv γ ξ - e‖ :=
        (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_neg, hν_norm, mul_one])
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsq_le : ⟪γ s - w₁, -ν⟫ ^ 2 ≤ h * W := by
      have hcs := sq_intervalIntegral_le hg_cont hs.1
      have hint_osc : ∀ a b, IntervalIntegrable (fun ξ ↦ ‖deriv γ ξ - e‖ ^ 2) volume a b :=
        fun a b ↦ (((hderiv_cont.sub continuous_const).norm.pow 2).intervalIntegrable a b)
      have hint_mono1 : (∫ ξ in t₀..s, g ξ ^ 2) ≤ ∫ ξ in t₀..s, ‖deriv γ ξ - e‖ ^ 2 :=
        intervalIntegral.integral_mono_on hs.1 ((hg_cont.pow 2).intervalIntegrable _ _)
          (hint_osc _ _) fun ξ _ ↦ hg_sq_le ξ
      have hint_mono2 : (∫ ξ in t₀..s, ‖deriv γ ξ - e‖ ^ 2) ≤ W :=
        intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
          (Eventually.of_forall fun _ ↦ sq_nonneg _) (hint_osc _ _)
      have hint_nn : 0 ≤ ∫ ξ in t₀..s, g ξ ^ 2 :=
        intervalIntegral.integral_nonneg hs.1 fun _ _ ↦ sq_nonneg _
      rw [hftc]
      calc (∫ ξ in t₀..s, g ξ) ^ 2 ≤ (s - t₀) * ∫ ξ in t₀..s, g ξ ^ 2 := hcs
        _ ≤ h * ∫ ξ in t₀..s, g ξ ^ 2 := mul_le_mul_of_nonneg_right (by linarith [hs.2]) hint_nn
        _ ≤ h * W := mul_le_mul_of_nonneg_left (hint_mono1.trans hint_mono2) hh_pos.le
    exact ⟨abs_le.mp he_abs, h_nn, Real.le_sqrt_of_sq_le hsq_le⟩
  have hfrC_sub_R : frontier C_neg ⊆ R := by
    rw [frontier_chordHalfPlaneCut hcomp hconv hw₂_fr hw₁_fr hw_ne.symm hcut_symm,
      segment_symm ℝ w₂ w₁]
    refine union_subset ?_ (hR_conv.segment_subset hw₁_R hw₂_R)
    refine Subset.trans (fun x ⟨hx_fr, (hx_pos : 0 < ⟪x - w₂, perpUnit (w₁ - w₂)⟫)⟩ ↦ ?_)
      (hfr_arc.trans_subset harc_R)
    exact ⟨hx_fr, by change ⟪x - w₁, ν⟫ ≤ 0; linarith [hside_eq x]⟩
  have hC_sub_R : C_neg ⊆ R :=
    convexHull_frontier_of_mem_planarAdmissibleSet hC_neg_mem ▸ convexHull_min hfrC_sub_R hR_conv
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun u ↦ w₁ + u 0 • e + u 1 • (-ν)
  have hψ_iso : Isometry ψ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hdiff : ψ u₁ - ψ u₂ = (u₁ 0 - u₂ 0) • e + (u₁ 1 - u₂ 1) • (-ν) := by
      dsimp only [ψ]; module
    have h1 : ‖(u₁ 0 - u₂ 0) • e‖ = |u₁ 0 - u₂ 0| := by
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs]
    have h2 : ‖(u₁ 1 - u₂ 1) • (-ν)‖ = |u₁ 1 - u₂ 1| := by
      rw [norm_smul, norm_neg, hν_norm, mul_one, Real.norm_eq_abs]
    rw [hdiff, norm_add_sq_real, h1, h2, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, inner_neg_right, horth, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp
  set B : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 ∈ Icc (-h) h ∧ u 1 ∈ Icc 0 H}
  have hR_sub_ψB : R ⊆ ψ '' B := fun x ⟨hx1, hx2⟩ ↦ by
    refine ⟨WithLp.toLp 2 ![⟪x - w₁, e⟫, ⟪x - w₁, -ν⟫], ⟨hx1, hx2⟩, ?_⟩
    have hexp := eq_inner_smul_add_inner_perpUnit_smul hv_ne (x - w₁)
    simp only [ψ, Matrix.cons_val_zero, Matrix.cons_val_one, inner_neg_right, smul_neg, neg_smul,
      neg_neg, add_assoc]
    change w₁ + (⟪x - w₁, e⟫ • e + ⟪x - w₁, ν⟫ • ν) = x
    rw [← hexp, add_sub_cancel]
  let eqv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α := ℝ))
  have hmp : MeasurePreserving eqv volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have himg_eqv : eqv '' B = Icc (-h) h ×ˢ Icc 0 H := by
    ext ⟨a, b⟩
    simp only [B, eqv, mem_image, mem_ofPred_eq, mem_prod, MeasurableEquiv.trans_apply,
      MeasurableEquiv.coe_toLp_symm, MeasurableEquiv.finTwoArrow_apply, Prod.mk.injEq]
    exact ⟨fun ⟨u, ⟨hu0, hu1⟩, h0, h1⟩ ↦ ⟨h0 ▸ hu0, h1 ▸ hu1⟩,
      fun ⟨ha, hb⟩ ↦ ⟨WithLp.toLp 2 ![a, b], ⟨ha, hb⟩, rfl, rfl⟩⟩
  have hvol_eqv : volume B = volume (eqv '' B) := by
    rw [← hmp.map_eq, MeasurableEquiv.map_apply, MeasurableEquiv.preimage_image]
  have hvol_B : volume (ψ '' B) = ENNReal.ofReal (2 * h * H) := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      hψ_iso.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      hvol_eqv, himg_eqv, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      Real.volume_Icc, ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono (hcap_sub_C.trans (hC_sub_R.trans hR_sub_ψB))) |>.trans_eq hvol_B)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

/-- **Chord-oscillation variational bound** for positively oriented periodic arc-length
parameterizations of energy minimizers: on every sub-arc `[t₀, t₀ + h]` of length
`0 < h < ℋ¹(∂Ω) / 2`, the `L²` deviation of `deriv γ` from the unit chord direction is at most
`(4 * ratioUpperBoundConst p lam) ^ 2 * h ^ 3`. -/
theorem chordOscillation_integral_le_of_pos_orientation {p lam : ℝ} (hp : 0 ≤ p)
    (hlam : 0 < lam) {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ)
    (hderiv : ∀ t, HasDerivAt γ
      (perpUnit ((toPlanarConvexBody hmin.mem_planarAdmissibleSet).outerNormal
        (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ t))) t)
    (hderiv_cont : Continuous (deriv γ)) {t₀ h : ℝ}
    (hh : h ∈ Set.Ioo 0 ((μHE[1] (frontier Ω)).toReal / 2)) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      ∫ s in t₀..(t₀ + h), ‖deriv γ s - v‖ ^ 2 ≤
        (4 * ratioUpperBoundConst p lam) ^ 2 * h ^ 3 := by
  obtain ⟨hh_pos, hh_lt⟩ := hh
  have hΩ : Ω ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet
  have hcomp : IsCompact Ω := isCompact_of_mem_planarAdmissibleSet hΩ
  have hconv : Convex ℝ Ω := convex_of_mem_planarAdmissibleSet hΩ
  set P : ℝ := (μHE[1] (frontier Ω)).toReal; set A : ℝ := (μHE[2] Ω).toReal
  set w₁ : EuclideanSpace ℝ (Fin 2) := γ t₀; set w₂ : EuclideanSpace ℝ (Fin 2) := γ (t₀ + h)
  have hw_ne : w₁ ≠ w₂ := fun heq ↦ by
    linarith [hγ.injOn_Ico t₀ ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ heq]
  have hv_pos : 0 < ‖w₂ - w₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw_ne.symm)
  set e : EuclideanSpace ℝ (Fin 2) := ‖w₂ - w₁‖⁻¹ • (w₂ - w₁); refine ⟨e, ?_⟩
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hderiv_val : ∀ s : ℝ, deriv γ s =
      perpUnit ((toPlanarConvexBody hΩ).outerNormal
        (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ s)) :=
    fun s ↦ (hderiv s).deriv
  have hnorm_deriv : ∀ s : ℝ, ‖deriv γ s‖ = 1 := fun s ↦ by
    have hs_fr : γ s ∈ frontier ((toPlanarConvexBody hΩ) : Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [coe_toPlanarConvexBody, ← hγ.range_eq_frontier] using mem_range_self s
    have hn_s := (toPlanarConvexBody hΩ).norm_outerNormal
      (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) hs_fr
    rw [hderiv_val s]; exact norm_perpUnit fun h0 ↦ by simp [h0] at hn_s
  set W : ℝ := ∫ s in t₀..(t₀ + h), ‖deriv γ s - e‖ ^ 2
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
  have hW_eq : W = 2 * (h - ‖w₂ - w₁‖) := by
    have hpt : ∀ s : ℝ, ‖deriv γ s - e‖ ^ 2 = 2 - 2 * ⟪deriv γ s, e⟫ := fun s ↦ by
      rw [norm_sub_sq_real, hnorm_deriv s, he_norm]; ring
    have hftc : (∫ s in t₀..(t₀ + h), ⟪deriv γ s, e⟫) = ‖w₂ - w₁‖ := by
      have hd : ∀ s ∈ uIcc t₀ (t₀ + h), HasDerivAt (fun s ↦ ⟪γ s - w₁, e⟫) ⟪deriv γ s, e⟫ s :=
        fun s _ ↦ (HasDerivAt.inner ℝ (((hderiv s).congr_deriv (hderiv_val s).symm).sub_const w₁)
          (hasDerivAt_const s e)).congr_deriv (by simp)
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hderiv_cont.inner continuous_const).intervalIntegrable t₀ (t₀ + h))
      have hve : ⟪w₂ - w₁, e⟫ = ‖w₂ - w₁‖ := by
        dsimp only [e]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hv_pos.ne']
      simpa [w₁, w₂, hve] using hint_eq
    dsimp only [W]; simp_rw [hpt]
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (((hderiv_cont.inner continuous_const).const_mul 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hftc, smul_eq_mul]; ring
  by_cases hseg : segment ℝ w₁ w₂ ⊆ frontier Ω
  · rw [hW_eq, chord_eq_arc_length_of_segment_subset_frontier hγ hh_pos hh_lt hseg, sub_self,
      mul_zero]; positivity
  · have hK := isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin
    have hfr_arc := frontier_negChordArc_eq_image_Icc hΩ hK hγ hderiv hh_pos hh_lt hseg
    have hcap_vol := volume_real_cap_le_two_mul_h_mul_sqrt hΩ hγ
      (fun t ↦ (hderiv t).congr_deriv (hderiv_val t).symm) hderiv_cont hh_pos hw_ne hseg hfr_arc
    have hw₁_fr : w₁ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self t₀
    have hw₂_fr : w₂ ∈ frontier Ω := hγ.range_eq_frontier ▸ mem_range_self (t₀ + h)
    set Ω_pos : Set (EuclideanSpace ℝ (Fin 2)) := Ω ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}
    have hΩ_pos_mem : Ω_pos ∈ planarAdmissibleSet := mem_planarAdmissibleSet.mpr
      ⟨isCompact_chordHalfPlaneCut hcomp w₁ w₂, convex_chordHalfPlaneCut hconv w₁ w₂,
        dimH_chordHalfPlaneCut hcomp hconv hw₁_fr hw₂_fr hw_ne hseg⟩
    have hdist_le : averageDistTerm p Ω_pos ≤ averageDistTerm p Ω := by
      rw [averageDistTerm_def, averageDistTerm_def]
      exact setIntegral_infDist_frontier_rpow_chordCut_le hcomp w₁ w₂ hp
    have henergy_le := hmin.le_of_mem hΩ_pos_mem
    rw [penalizedAvgDistEnergy_def, penalizedAvgDistEnergy_def] at henergy_le
    have hrat_le : perimeterAreaRatio Ω ≤ perimeterAreaRatio Ω_pos :=
      le_of_mul_le_mul_left (by linarith) hlam
    set P_pos : ℝ := (μHE[1] (frontier Ω_pos)).toReal
    set A_pos : ℝ := (μHE[2] Ω_pos).toReal
    have hA_pos : 0 < A := area_pos_of_mem_planarAdmissibleSet hΩ
    have hA_pos_pos : 0 < A_pos := area_pos_of_mem_planarAdmissibleSet hΩ_pos_mem
    rw [perimeterAreaRatio_def, perimeterAreaRatio_def] at hrat_le
    have hcross : P * A_pos ≤ P_pos * A := (div_le_div_iff₀ hA_pos hA_pos_pos).mp hrat_le
    have hper_diff_le : P - P_pos ≤ perimeterAreaRatio Ω * (A - A_pos) := by
      rw [perimeterAreaRatio_def, div_mul_eq_mul_div, le_div_iff₀ hA_pos]
      linarith
    have harc_len : (μHE[1] (frontier Ω ∩ {x | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0})).toReal = h := by
      have hsub_oo : Ioo t₀ (t₀ + h) ⊆ Ico t₀ (t₀ + P) :=
        fun s hs ↦ ⟨hs.1.le, hs.2.trans (by linarith)⟩
      have hinj_Ioo : InjOn γ (Ioo t₀ (t₀ + h)) := (hγ.injOn_Ico t₀).mono hsub_oo
      rw [hfr_arc,
        ← hγ.continuous.continuousOn.eVariationOn_eq_euclideanHausdorffMeasure_image hinj_Ioo,
        hγ.eVariationOn_Icc (by linarith), add_sub_cancel_left, ENNReal.toReal_ofReal hh_pos.le]
    have hP_sub : P - P_pos = (1 / 2 : ℝ) * W := by
      have hsub := toReal_euclideanHausdorffMeasure_one_frontier_sub hcomp hconv hw₁_fr hw₂_fr
        hw_ne hseg (perimeter_lt_top_of_mem_planarAdmissibleSet hΩ)
      dsimp only [P, P_pos, Ω_pos]; rw [hsub, harc_len, hW_eq]; ring
    have hA_sub_eq : A - A_pos = volume.real {x ∈ Ω | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
      dsimp only [A, A_pos, Ω_pos]
      rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← Measure.real, ← Measure.real,
        volume_real_sub_chordHalfPlaneCut hcomp w₁ w₂]
    have hA_sub_nn : 0 ≤ A - A_pos := hA_sub_eq ▸ measureReal_nonneg
    have hA_sub_le : A - A_pos ≤ 2 * h * √(h * W) := hA_sub_eq ▸ hcap_vol
    set R_ub : ℝ := ratioUpperBoundConst p lam
    have hR_pos : 0 < R_ub := ratioUpperBoundConst_pos hp hlam
    have hrat_ub : perimeterAreaRatio Ω ≤ R_ub :=
      perimeterAreaRatio_le_of_isEnergyMinimizer hp hlam hmin
    have hW_bound : W ≤ 4 * R_ub * h * √(h * W) := by
      have h1 : (1 / 2 : ℝ) * W ≤ R_ub * (2 * h * √(h * W)) := by
        calc (1 / 2 : ℝ) * W = P - P_pos := hP_sub.symm
          _ ≤ perimeterAreaRatio Ω * (A - A_pos) := hper_diff_le
          _ ≤ R_ub * (2 * h * √(h * W)) := mul_le_mul hrat_ub hA_sub_le hA_sub_nn hR_pos.le
      linarith
    have hW_sq : W ^ 2 ≤ (4 * R_ub) ^ 2 * h ^ 3 * W := by
      calc W ^ 2 ≤ (4 * R_ub * h * √(h * W)) ^ 2 := pow_le_pow_left₀ hW_nn hW_bound 2
        _ = (4 * R_ub * h) ^ 2 * √(h * W) ^ 2 := mul_pow _ _ 2
        _ = (4 * R_ub * h) ^ 2 * (h * W) := by rw [Real.sq_sqrt (by positivity)]
        _ = (4 * R_ub) ^ 2 * h ^ 3 * W := by ring
    rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · rw [← hW0]; positivity
    · exact le_of_mul_le_mul_right (by simpa only [sq] using hW_sq) hW_pos

end ChordOscillation

end Papers.arxiv_2201_10100
