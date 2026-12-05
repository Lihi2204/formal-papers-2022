module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_01972.HawkesPseudoChaosCoeff

import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# First Chaos Kernel Comparison Formula for Linear Hawkes Processes (Discussion 4.8)

Formalizes Discussion 4.8 (`\label{discussion:avantageforHawkes}`) in Section 4.2 of Hillairet
and Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972v1`) under
standard Lean axioms:

- Single-point insertion monotonicity of `hawkesHENN` (`hawkesHENN_le_hawkesHENN_insertPt`).
- Volterra resolvent expectation bound and integrability for single-point insertion
  (`lintegral_hawkesHENN_insertPt_lt_top`, `integrable_hawkesH_insertPt`).
- Exact first chaos-kernel representation for `hawkesH μ Φ T` at $x_1 = (t_1, \theta_1)$ with
  $0 < t_1 \le T$: $f_1^{H_T}(x_1) = \mathbb{P}(\theta_1 \le \lambda_{t_1}) +
  \int_{(t_1, T]} \mathbb{E}[D_{x_1} \lambda_s]\,ds$ (`chaosKernel_one_hawkesH_eq`).

## Main declarations

- `Papers.«arxiv-2209.01972».hawkesHENN_le_hawkesHENN_insertPt`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesHENN_insertPt_lt_top`,
  `Papers.«arxiv-2209.01972».integrable_hawkesH_insertPt`,
  `Papers.«arxiv-2209.01972».chaosKernel_one_hawkesH_eq`.

## Source correspondence

- `main.tex`:
  - `\label{discussion:avantageforHawkes}` (`main.tex:930-946`): `chaosKernel_one_hawkesH_eq`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972


/-! ### 3. First Chaos Kernel of `hawkesH` -/

private lemma tsum_pts_insertPt_enn_le (ω : ConfigX) (z : SpaceX) (f : SpaceX → ℝ≥0∞) :
    (∑' y : (ω.insertPt z).pts, f y.1) ≤ f z + ∑' y : ω.pts, f y.1 := by
  by_cases hzω : z ∈ ω.pts
  · rw [PointConfig.insertPt_of_mem hzω]; exact le_add_self
  · exact (tsum_pts_insertPt_enn_eq hzω f).le

/-- Pointwise monotonicity of `hawkesHENN` under single-point insertion. -/
theorem hawkesHENN_le_hawkesHENN_insertPt (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) (x₁ : SpaceX)
    (ω : ConfigX) :
    hawkesHENN μ Φ T ω ≤ hawkesHENN μ Φ T (ω.insertPt x₁) := by
  rw [hawkesHENN_apply, hawkesHENN_apply]
  let inc : ω.pts → (ω.insertPt x₁).pts := fun y ↦
    ⟨y.1, (PointConfig.pts_insertPt x₁ ω).symm ▸ Set.mem_insert_of_mem x₁ y.2⟩
  have hinc : Function.Injective inc :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : (ω.insertPt x₁).pts → SpaceX) h)
  have hsub : ω.pts ⊆ (ω.insertPt x₁).pts := fun z hz ↦
    (PointConfig.pts_insertPt x₁ ω).symm ▸ Set.mem_insert_of_mem x₁ hz
  let f₂ : (ω.insertPt x₁).pts → ℝ≥0∞ := fun y ↦
    if (0 : ℝ≥0) < y.1.1 ∧ y.1.1 ≤ T ∧
        (y.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ y.1.1 (ω.insertPt x₁) then 1 else 0
  refine (tsum_le_tsum (g := fun y ↦ f₂ (inc y)) fun y ↦ ?_).trans
    (tsum_comp_le_tsum_of_injective hinc f₂)
  dsimp only [f₂, inc]; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd ⟨h1.1, h1.2.1, h1.2.2.trans (hawkesLambdaENN_mono_pts μ Φ hsub y.1.1)⟩ h2
  · exact zero_le
  · exact le_rfl

private lemma insertPt_comm_pc (x y : SpaceX) (ω : ConfigX) :
    (ω.insertPt x).insertPt y = (ω.insertPt y).insertPt x := by
  ext z; simp only [PointConfig.pts_insertPt, Set.mem_insert_iff]; tauto

private lemma lintegral_nnvolume_ite_eq_set {P : ℝ≥0 → Prop} [DecidablePred P]
    {A : Set ℝ} (hAm : MeasurableSet A) (hAsub : A ⊆ Set.Ici 0)
    (hiff : ∀ s : ℝ≥0, P s ↔ (s : ℝ) ∈ A) {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ s : ℝ≥0, (if P s then g s else 0) ∂nnvolume) = ∫⁻ r in A, g r.toNNReal := by
  have hcomp : (fun s : ℝ≥0 ↦ if P s then g s else 0) =
      fun s : ℝ≥0 ↦ A.indicator (fun r : ℝ ↦ g r.toNNReal) (s : ℝ) := funext fun s ↦ by
    by_cases hs : P s <;> simp [hs, (hiff s).mp, mt (hiff s).mpr]
  rw [hcomp, ← lintegral_map (f := A.indicator fun r ↦ g r.toNNReal)
      ((hg.comp measurable_real_toNNReal).indicator hAm) NNReal.continuous_coe.measurable,
    TauCeti.map_coe_nnvolume, lintegral_indicator hAm, Measure.restrict_restrict_of_subset hAsub]

private lemma lintegral_tsum_pts_mecke_of_eq {P : ℝ≥0 → Prop} [DecidablePred P]
    {A : Set ℝ} (hAm : MeasurableSet A) (hAsub : A ⊆ Set.Ici 0)
    (hiff : ∀ s : ℝ≥0, P s ↔ (s : ℝ) ∈ A)
    {F : SpaceX × ConfigX → ℝ≥0∞} (hFm : Measurable F)
    (hF_ins : ∀ (z : SpaceX) (ω : ConfigX), F (z, ω.insertPt z) = F (z, ω))
    {g : ℝ≥0 → ℝ≥0∞} (hgm : Measurable g)
    (hs_eq : ∀ s : ℝ≥0, (∫⁻ θ : ℝ≥0, ∫⁻ ω, F ((s, θ), ω) ∂poissonP ∂nnvolume) =
      if P s then g s else 0) :
    (∫⁻ ω, ∑' y : ω.pts, F (y.1, ω) ∂poissonP) = ∫⁻ r in A, g r.toNNReal := by
  have hmecke := lintegral_tsum_poissonConfigMeasure (1 : ℝ≥0) lebesgueX hFm
  simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hmecke
  change (∫⁻ ω, ∑' y : ω.pts, F (y.1, ω) ∂poissonP) = _
  rw [hmecke]
  simp_rw [hF_ins, lebesgueX_def]
  rw [lintegral_prod _ hFm.lintegral_prod_right'.aemeasurable]
  simp_rw [hs_eq]
  exact lintegral_nnvolume_ite_eq_set hAm hAsub hiff hgm

private lemma lintegral_tsum_pts_mecke_insertPt {P : ℝ≥0 → Prop} [DecidablePred P]
    {A : Set ℝ} (hAm : MeasurableSet A) (hAsub : A ⊆ Set.Ici 0)
    (hiff : ∀ s : ℝ≥0, P s ↔ (s : ℝ) ∈ A) (hPm : MeasurableSet {s : ℝ≥0 | P s})
    {W : ℝ≥0 → ℝ≥0∞} (hWm : Measurable W) {L : ℝ≥0 → ConfigX → ℝ≥0∞}
    (hLm : Measurable (Function.uncurry L))
    (hL_ins : ∀ (z : SpaceX) (ω : ConfigX), L z.1 (ω.insertPt z) = L z.1 ω) :
    (∫⁻ ω, ∑' y : ω.pts,
      (if P y.1.1 ∧ (y.1.2 : ℝ≥0∞) ≤ L y.1.1 ω then W y.1.1 else 0) ∂poissonP) =
      ∫⁻ r in A, W r.toNNReal * ∫⁻ ω, L r.toNNReal ω ∂poissonP := by
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  let F : SpaceX × ConfigX → ℝ≥0∞ := fun q ↦
    if P q.1.1 ∧ (q.1.2 : ℝ≥0∞) ≤ L q.1.1 q.2 then W q.1.1 else 0
  have hFm : Measurable F := Measurable.ite
    ((hPm.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
        (hLm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    (hWm.comp (measurable_fst.comp measurable_fst)) measurable_const
  refine lintegral_tsum_pts_mecke_of_eq hAm hAsub hiff hFm
    (fun z ω ↦ by dsimp only [F]; rw [hL_ins z ω]) (hWm.mul hLm.lintegral_prod_right') fun s ↦ ?_
  by_cases hs : P s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
    have hsub_m : Measurable fun p : ℝ≥0 × ConfigX ↦
        if (p.1 : ℝ≥0∞) ≤ L s p.2 then W s else 0 :=
      Measurable.ite (measurableSet_le (hm_enn.comp measurable_fst)
        (hLm.comp (measurable_const.prodMk measurable_snd))) measurable_const measurable_const
    rw [show (fun θ : ℝ≥0 ↦ ∫⁻ ω, F ((s, θ), ω) ∂poissonP) = fun θ : ℝ≥0 ↦
          ∫⁻ ω, (if (θ : ℝ≥0∞) ≤ L s ω then W s else 0) ∂poissonP from
        funext fun θ ↦ lintegral_congr fun ω ↦ by dsimp only [F]; simp only [hs, true_and],
      lintegral_lintegral_swap hsub_m.aemeasurable]
    simp_rw [show ∀ ω, (∫⁻ θ : ℝ≥0, (if (θ : ℝ≥0∞) ≤ L s ω then W s else 0) ∂nnvolume) =
        W s * L s ω from fun ω ↦ by
      rw [show (fun θ : ℝ≥0 ↦ if (θ : ℝ≥0∞) ≤ L s ω then W s else 0) =
          ({θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ L s ω}).indicator (fun _ ↦ W s) from
          funext fun θ ↦ by by_cases h : (θ : ℝ≥0∞) ≤ L s ω <;> simp [h],
        lintegral_indicator (measurableSet_le hm_enn measurable_const), lintegral_const,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, TauCeti.nnvolume_setOf_coe_le]]
    exact lintegral_const_mul _ (hLm.comp (measurable_const.prodMk measurable_id))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    exact (lintegral_congr fun _ ↦ (lintegral_congr fun _ ↦ by
      dsimp only [F]; exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 hs).trans
      lintegral_zero).trans lintegral_zero

private def hawkesResolventENN (Φ : ℝ → ℝ) (y : ℝ) : ℝ≥0∞ :=
  ∑' m : ℕ, halfLineConvPowENN (fun z ↦ ENNReal.ofReal (Φ z)) m y

private lemma measurable_hawkesResolventENN {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    Measurable (hawkesResolventENN Φ) :=
  Measurable.tsum fun m ↦ measurable_halfLineConvPowENN (ENNReal.measurable_ofReal.comp hΦ) m

private lemma add_lintegral_Ioc_hawkesResolventENN_le {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    {w : ℝ} (hw : 0 ≤ w) :
    ENNReal.ofReal (Φ w) +
      ∫⁻ u in Set.Ioc 0 w, ENNReal.ofReal (Φ (w - u)) * hawkesResolventENN Φ u ≤
      hawkesResolventENN Φ w := by
  let Φe : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Φ y)
  have hΦe : Measurable Φe := ENNReal.measurable_ofReal.comp hΦ
  have hsum_int : (∫⁻ u in Set.Ioc 0 w, Φe (w - u) * hawkesResolventENN Φ u) =
      ∑' m : ℕ, ∫⁻ u in Set.Ioc 0 w, Φe (w - u) * halfLineConvPowENN Φe m u := by
    simp_rw [show ∀ u : ℝ, Φe (w - u) * hawkesResolventENN Φ u =
      ∑' m : ℕ, Φe (w - u) * halfLineConvPowENN Φe m u from fun u ↦ ENNReal.tsum_mul_left.symm]
    exact lintegral_tsum fun m ↦ ((hΦe.comp (measurable_const.sub measurable_id)).mul
      (measurable_halfLineConvPowENN hΦe m)).aemeasurable
  have htsum_split : halfLineConvPowENN Φe 0 w + ∑' m : ℕ, halfLineConvPowENN Φe (m + 1) w =
      hawkesResolventENN Φ w := by
    change halfLineConvPowENN Φe 0 w + ∑' m : ℕ, halfLineConvPowENN Φe (m + 1) w =
      ∑' m : ℕ, halfLineConvPowENN Φe m w
    conv_lhs => arg 2; rw [ENNReal.tsum_eq_iSup_nat]
    conv_rhs => rw [ENNReal.tsum_eq_iSup_nat]
    rw [ENNReal.add_iSup]
    refine le_antisymm (iSup_le fun N ↦ ?_) (iSup_le fun N ↦ ?_)
    · rw [add_comm, ← Finset.sum_range_succ' (f := fun m ↦ halfLineConvPowENN Φe m w)]
      exact le_iSup (fun n ↦ ∑ m ∈ Finset.range n, halfLineConvPowENN Φe m w) (N + 1)
    · cases N with
      | zero => simp
      | succ n =>
        rw [Finset.sum_range_succ' (f := fun m ↦ halfLineConvPowENN Φe m w), add_comm]
        exact le_iSup (fun k ↦ halfLineConvPowENN Φe 0 w +
          ∑ m ∈ Finset.range k, halfLineConvPowENN Φe (m + 1) w) n
  calc Φe w + ∫⁻ u in Set.Ioc 0 w, Φe (w - u) * hawkesResolventENN Φ u
      = halfLineConvPowENN Φe 0 w +
          ∑' m : ℕ, ∫⁻ u in Set.Ioc 0 w, Φe (w - u) * halfLineConvPowENN Φe m u := by
        rw [halfLineConvPowENN_zero, Set.indicator_of_mem (Set.mem_Ici.mpr hw), hsum_int]
    _ ≤ halfLineConvPowENN Φe 0 w + ∑' m : ℕ, halfLineConvPowENN Φe (m + 1) w :=
        add_le_add le_rfl (tsum_le_tsum fun m ↦ by
          rw [halfLineConvPowENN_succ, halfLineConvENN_apply]
          exact (lintegral_mono_set Set.Ioc_subset_Icc_self).trans_eq
            (setLIntegral_congr_fun measurableSet_Icc fun _ _ ↦ mul_comm _ _))
    _ = hawkesResolventENN Φ w := htsum_split

private lemma lintegral_Ici_hawkesResolventENN_lt_top {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∫⁻ u in Set.Ici (0 : ℝ), hawkesResolventENN Φ u < ⊤ := by
  let Φe : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Φ y)
  have hΦe : Measurable Φe := ENNReal.measurable_ofReal.comp hΦ.measurable
  change (∫⁻ u in Set.Ici (0 : ℝ), ∑' m : ℕ, halfLineConvPowENN Φe m u) < ⊤
  rw [lintegral_tsum fun m ↦ (measurable_halfLineConvPowENN hΦe m).aemeasurable]
  simp_rw [lintegral_Ici_halfLineConvPowENN hΦe]
  rw [show ∫⁻ x in Set.Ici (0 : ℝ), Φe x = ENNReal.ofReal (l1Norm Φ) from by
    rw [l1Norm_apply, ofReal_integral_eq_lintegral_ofReal hΦ.integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ici hΦ.nonneg)],
    ENNReal.tsum_geometric_add_one]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [ENNReal.inv_lt_top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hΦ.l1Norm_nonneg,
    l1Norm_apply]
  exact ENNReal.ofReal_pos.mpr hΦ.one_sub_integral_pos

private lemma lintegral_Ioc_sub_le_l1Norm {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (s : ℝ≥0) :
    ∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ), ENNReal.ofReal (Φ ((s : ℝ) - r)) ≤
      ENNReal.ofReal (l1Norm Φ) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_sub_left_eq_self _ (s : ℝ)]
  refine (lintegral_mono (g := (Set.Ici (0 : ℝ)).indicator fun y ↦ ENNReal.ofReal (Φ y))
      fun u ↦ ?_).trans ?_
  · by_cases hu : (s : ℝ) - u ∈ Set.Ioc 0 (s : ℝ)
    · have hu0 : 0 ≤ u := by linarith [hu.2]
      rw [Set.indicator_of_mem hu, sub_sub_cancel, Set.indicator_of_mem (Set.mem_Ici.mpr hu0)]
    · rw [Set.indicator_of_notMem hu]; exact zero_le
  · rw [lintegral_indicator measurableSet_Ici, l1Norm_apply,
      ofReal_integral_eq_lintegral_ofReal hΦ.integrableOn
        (ae_restrict_of_forall_mem measurableSet_Ici hΦ.nonneg)]

private lemma lintegral_Ioc_ite_shift (a s : ℝ≥0) (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ),
      if (0 : ℝ≥0) < a ∧ a < r.toNNReal then g (r - (a : ℝ)) else 0) =
      if (0 : ℝ≥0) < a ∧ a < s then ∫⁻ u in Set.Ioc 0 ((s : ℝ) - (a : ℝ)), g u else 0 := by
  by_cases ha : (0 : ℝ≥0) < a ∧ a < s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_indicator measurableSet_Ioc, ← lintegral_add_left_eq_self _ (a : ℝ)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Ioc 0 ((s : ℝ) - (a : ℝ))
    · have hmem : (a : ℝ) + u ∈ Set.Ioc (0 : ℝ) (s : ℝ) :=
        ⟨add_pos_of_nonneg_of_pos a.coe_nonneg hu.1, by linarith [hu.2]⟩
      have hlt : (0 : ℝ≥0) < a ∧ a < ((a : ℝ) + u).toNNReal :=
        ⟨ha.1, by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hmem.1.le]; linarith [hu.1]⟩
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h, add_sub_cancel_left]
    · rw [Set.indicator_of_notMem hu]
      by_cases hmem : (a : ℝ) + u ∈ Set.Ioc (0 : ℝ) (s : ℝ)
      · have hnot : ¬ ((0 : ℝ≥0) < a ∧ a < ((a : ℝ) + u).toNNReal) := fun h ↦ by
          have h1 := h.2
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hmem.1.le] at h1
          exact hu ⟨by linarith, by linarith [hmem.2]⟩
        rw [Set.indicator_of_mem hmem, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      · rw [Set.indicator_of_notMem hmem]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, ← lintegral_indicator measurableSet_Ioc]
    refine (lintegral_congr fun r ↦ ?_).trans lintegral_zero
    by_cases hr : r ∈ Set.Ioc (0 : ℝ) (s : ℝ)
    · have hnot : ¬ ((0 : ℝ≥0) < a ∧ a < r.toNNReal) :=
        fun h ↦ ha ⟨h.1, h.2.trans_le (Real.toNNReal_le_iff_le_coe.mpr hr.2)⟩
      rw [Set.indicator_of_mem hr, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    · rw [Set.indicator_of_notMem hr]

private lemma lintegral_hawkesLambdaIterENN_insertPt_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (x₁ : SpaceX) :
    ∀ (k : ℕ) (s : ℝ≥0),
      ∫⁻ ω, hawkesLambdaIterENN μ Φ k s (ω.insertPt x₁) ∂poissonP ≤
        ENNReal.ofReal (μ / (1 - l1Norm Φ)) +
          if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then
            hawkesResolventENN Φ ((s : ℝ) - (x₁.1 : ℝ)) else 0
  | 0, _ => by simp only [hawkesLambdaIterENN_zero, lintegral_zero, zero_le]
  | k + 1, s => by
    let Φe : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Φ y)
    have hΦe : Measurable Φe := ENNReal.measurable_ofReal.comp hΦ.measurable
    let L : ℝ≥0 → ConfigX → ℝ≥0∞ := fun t ω ↦ hawkesLambdaIterENN μ Φ k t (ω.insertPt x₁)
    have hLm : Measurable (Function.uncurry L) :=
      (measurable_hawkesLambdaIterENN_uncurry μ hΦ.measurable k).comp
        (measurable_fst.prodMk
          (measurable_insertPt_pair.comp (measurable_const.prodMk measurable_snd)))
    have hpt (ω : ConfigX) : hawkesLambdaIterENN μ Φ (k + 1) s (ω.insertPt x₁) ≤
        (ENNReal.ofReal μ +
          if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then Φe ((s : ℝ) - (x₁.1 : ℝ)) else 0) +
        ∑' y : ω.pts,
          if ((0 : ℝ≥0) < y.1.1 ∧ y.1.1 < s) ∧ (y.1.2 : ℝ≥0∞) ≤ L y.1.1 ω
            then Φe ((s : ℝ) - (y.1.1 : ℝ)) else 0 := by
      rw [hawkesLambdaIterENN_succ, add_assoc]
      refine add_le_add le_rfl ?_
      let g : SpaceX → ℝ≥0∞ := fun y ↦
        if (0 : ℝ≥0) < y.1 ∧ y.1 < s ∧ (y.2 : ℝ≥0∞) ≤ L y.1 ω
          then Φe ((s : ℝ) - (y.1 : ℝ)) else 0
      refine (tsum_pts_insertPt_enn_le ω x₁ g).trans (add_le_add
        (by dsimp only [g]; split_ifs with h1 h2 h2 <;> simp_all)
        (le_of_eq (tsum_congr fun y ↦ by
          dsimp only [g]
          by_cases h0 : (0 : ℝ≥0) < y.1.1 <;> by_cases hs : y.1.1 < s <;> simp [h0, hs])))
    have hPm : MeasurableSet {t : ℝ≥0 | (0 : ℝ≥0) < t ∧ t < s} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt measurable_id measurable_const)
    have hWm : Measurable fun t : ℝ≥0 ↦ Φe ((s : ℝ) - (t : ℝ)) :=
      hΦe.comp (measurable_const.sub NNReal.continuous_coe.measurable)
    have hmecke := lintegral_tsum_pts_mecke_insertPt measurableSet_Ioo
      (fun (_ : ℝ) h ↦ h.1.le)
      (fun t : ℝ≥0 ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_pos.mpr h1, NNReal.coe_lt_coe.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_pos.mp h1, NNReal.coe_lt_coe.mp h2⟩⟩)
      hPm hWm hLm (fun z ω ↦ by
        dsimp only [L]; rw [insertPt_comm_pc, hawkesLambdaIterENN_insertPt_of_le μ Φ k le_rfl])
    have hsum_le : (∫⁻ ω, hawkesLambdaIterENN μ Φ (k + 1) s (ω.insertPt x₁) ∂poissonP) ≤
        (ENNReal.ofReal μ +
          if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then Φe ((s : ℝ) - (x₁.1 : ℝ)) else 0) +
        ∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ),
          Φe ((s : ℝ) - r) * (ENNReal.ofReal (μ / (1 - l1Norm Φ)) +
            if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < r.toNNReal then
              hawkesResolventENN Φ (r - (x₁.1 : ℝ)) else 0) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hmecke]
      refine add_le_add le_rfl ((lintegral_mono_set Set.Ioo_subset_Ioc_self).trans
        (setLIntegral_mono' measurableSet_Ioc fun r hr ↦ ?_))
      have hle := lintegral_hawkesLambdaIterENN_insertPt_le hμ hΦ x₁ k r.toNNReal
      rw [Real.coe_toNNReal r hr.1.le] at hle ⊢
      exact mul_le_mul_of_nonneg_left hle zero_le
    have hsplit : (∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ),
          Φe ((s : ℝ) - r) * (ENNReal.ofReal (μ / (1 - l1Norm Φ)) +
            if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < r.toNNReal then
              hawkesResolventENN Φ (r - (x₁.1 : ℝ)) else 0)) =
        (∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ), Φe ((s : ℝ) - r)) *
            ENNReal.ofReal (μ / (1 - l1Norm Φ)) +
          if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then
            ∫⁻ u in Set.Ioc 0 ((s : ℝ) - (x₁.1 : ℝ)),
              Φe (((s : ℝ) - (x₁.1 : ℝ)) - u) * hawkesResolventENN Φ u else 0 := by
      have hm1 : Measurable fun r : ℝ ↦ Φe ((s : ℝ) - r) :=
        hΦe.comp (measurable_const.sub measurable_id)
      simp_rw [mul_add]
      rw [lintegral_add_left (f := fun r ↦ Φe ((s : ℝ) - r) * ENNReal.ofReal (μ / (1 - l1Norm Φ)))
          (hm1.mul measurable_const), lintegral_mul_const _ hm1]
      congr 1
      rw [show (∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ), Φe ((s : ℝ) - r) *
            if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < r.toNNReal then
              hawkesResolventENN Φ (r - (x₁.1 : ℝ)) else 0) =
          ∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ),
            if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < r.toNNReal then
              Φe (((s : ℝ) - (x₁.1 : ℝ)) - (r - (x₁.1 : ℝ))) *
                hawkesResolventENN Φ (r - (x₁.1 : ℝ)) else 0 from
          setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
            rw [mul_ite, mul_zero, sub_sub_sub_cancel_right],
        lintegral_Ioc_ite_shift x₁.1 s
          fun u ↦ Φe (((s : ℝ) - (x₁.1 : ℝ)) - u) * hawkesResolventENN Φ u]
    have hconst_part : ENNReal.ofReal μ + (∫⁻ r in Set.Ioc (0 : ℝ) (s : ℝ), Φe ((s : ℝ) - r)) *
        ENNReal.ofReal (μ / (1 - l1Norm Φ)) ≤ ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
      have h1pos : 0 < 1 - l1Norm Φ := sub_pos.mpr hΦ.l1Norm_lt_one
      refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (lintegral_Ioc_sub_le_l1Norm hΦ s) zero_le)).trans_eq ?_
      rw [← ENNReal.ofReal_mul hΦ.l1Norm_nonneg,
        ← ENNReal.ofReal_add hμ (mul_nonneg hΦ.l1Norm_nonneg (div_nonneg hμ h1pos.le))]
      congr 1; field_simp; ring
    have hres_part : (if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then Φe ((s : ℝ) - (x₁.1 : ℝ)) else 0) +
        (if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then ∫⁻ u in Set.Ioc 0 ((s : ℝ) - (x₁.1 : ℝ)),
            Φe (((s : ℝ) - (x₁.1 : ℝ)) - u) * hawkesResolventENN Φ u else 0) ≤
        if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then
          hawkesResolventENN Φ ((s : ℝ) - (x₁.1 : ℝ)) else 0 := by
      by_cases hx : (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s
      · simp only [hx]
        exact add_lintegral_Ioc_hawkesResolventENN_le hΦ.measurable
          (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hx.2.le))
      · simp only [hx, ↓reduceIte, add_zero, le_rfl]
    refine hsum_le.trans ?_
    rw [hsplit, add_add_add_comm]; exact add_le_add hconst_part hres_part

private lemma lintegral_hawkesLambdaENN_insertPt_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (x₁ : SpaceX) (s : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaENN μ Φ s (ω.insertPt x₁) ∂poissonP ≤
      ENNReal.ofReal (μ / (1 - l1Norm Φ)) +
        if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 < s then
          hawkesResolventENN Φ ((s : ℝ) - (x₁.1 : ℝ)) else 0 := by
  simp_rw [hawkesLambdaENN_apply]
  have hm : ∀ k : ℕ, Measurable fun ω : ConfigX ↦ hawkesLambdaIterENN μ Φ k s (ω.insertPt x₁) :=
    fun k ↦ (measurable_hawkesLambdaIterENN_uncurry μ hΦ.measurable k).comp
      (measurable_const.prodMk
        (measurable_insertPt_pair.comp (measurable_const.prodMk measurable_id)))
  rw [lintegral_iSup hm (fun k₁ k₂ hk ω ↦ monotone_hawkesLambdaIterENN μ Φ s (ω.insertPt x₁) hk)]
  exact iSup_le fun k ↦ lintegral_hawkesLambdaIterENN_insertPt_le hμ hΦ x₁ k s

/-- Finiteness of $\mathbb{E}[H_T^{\mathrm{ENN}}(\omega + \delta_{x_1})]$ for any subcritical
kernel and any point `x₁ : SpaceX`. -/
theorem lintegral_hawkesHENN_insertPt_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (T : ℝ≥0) (x₁ : SpaceX) :
    ∫⁻ ω, hawkesHENN μ Φ T (ω.insertPt x₁) ∂poissonP < ⊤ := by
  let L : ℝ≥0 → ConfigX → ℝ≥0∞ := fun t ω ↦ hawkesLambdaENN μ Φ t (ω.insertPt x₁)
  have hLm : Measurable (Function.uncurry L) :=
    (measurable_hawkesLambdaENN_uncurry μ hΦ.measurable).comp
      (measurable_fst.prodMk
        (measurable_insertPt_pair.comp (measurable_const.prodMk measurable_snd)))
  have hpt (ω : ConfigX) : hawkesHENN μ Φ T (ω.insertPt x₁) ≤ (1 : ℝ≥0∞) +
      ∑' y : ω.pts, if ((0 : ℝ≥0) < y.1.1 ∧ y.1.1 ≤ T) ∧ (y.1.2 : ℝ≥0∞) ≤ L y.1.1 ω
        then (1 : ℝ≥0∞) else 0 := by
    rw [hawkesHENN_apply]
    let g : SpaceX → ℝ≥0∞ := fun y ↦
      if (0 : ℝ≥0) < y.1 ∧ y.1 ≤ T ∧ (y.2 : ℝ≥0∞) ≤ L y.1 ω then 1 else 0
    refine (tsum_pts_insertPt_enn_le ω x₁ g).trans
      (add_le_add (by dsimp only [g]; split_ifs <;> simp) (le_of_eq (tsum_congr fun y ↦ by
        dsimp only [g]
        by_cases h0 : (0 : ℝ≥0) < y.1.1 <;> by_cases hT : y.1.1 ≤ T <;> simp [h0, hT])))
  have hPm : MeasurableSet {t : ℝ≥0 | (0 : ℝ≥0) < t ∧ t ≤ T} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  have hWm : Measurable (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) := measurable_const
  have hmecke := lintegral_tsum_pts_mecke_insertPt measurableSet_Ioc
    (fun (_ : ℝ) h ↦ h.1.le)
    (fun t : ℝ≥0 ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_pos.mpr h1, NNReal.coe_le_coe.mpr h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_pos.mp h1, NNReal.coe_le_coe.mp h2⟩⟩)
    hPm hWm hLm (fun z ω ↦ by
      dsimp only [L]; rw [insertPt_comm_pc, hawkesLambdaENN_insertPt_of_le μ Φ le_rfl])
  simp only [one_mul] at hmecke
  have hIoc_le : (∫⁻ r in Set.Ioc (0 : ℝ) (T : ℝ), ∫⁻ ω, L r.toNNReal ω ∂poissonP) ≤
      ENNReal.ofReal (μ / (1 - l1Norm Φ)) * ENNReal.ofReal (T : ℝ) +
        ∫⁻ u in Set.Ici (0 : ℝ), hawkesResolventENN Φ u := by
    refine (setLIntegral_mono' measurableSet_Ioc fun r _ ↦
      lintegral_hawkesLambdaENN_insertPt_le hμ hΦ x₁ r.toNNReal).trans ?_
    rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
      setLIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [Real.coe_toNNReal r hr.1.le],
      lintegral_Ioc_ite_shift x₁.1 T (hawkesResolventENN Φ)]
    refine add_le_add le_rfl ?_
    split_ifs
    · exact lintegral_mono_set fun _ hu ↦ Set.mem_Ici.mpr hu.1.le
    · exact zero_le
  have hle : (∫⁻ ω, hawkesHENN μ Φ T (ω.insertPt x₁) ∂poissonP) ≤
      (1 : ℝ≥0∞) + (ENNReal.ofReal (μ / (1 - l1Norm Φ)) * ENNReal.ofReal (T : ℝ) +
        ∫⁻ u in Set.Ici (0 : ℝ), hawkesResolventENN Φ u) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, hmecke]
    exact add_le_add le_rfl hIoc_le
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
      lintegral_Ici_hawkesResolventENN_lt_top hΦ⟩⟩)

/-- Integrability of `ω ↦ hawkesH μ Φ T (ω.insertPt x₁)` under `poissonP`. -/
theorem integrable_hawkesH_insertPt {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (T : ℝ≥0) (x₁ : SpaceX) :
    Integrable (fun ω ↦ hawkesH μ Φ T (ω.insertPt x₁)) poissonP := by
  have hm : Measurable fun ω : ConfigX ↦ hawkesH μ Φ T (ω.insertPt x₁) :=
    (measurable_hawkesH μ hΦ.measurable T).comp
      (measurable_insertPt_pair.comp (measurable_const.prodMk measurable_id))
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
    (lintegral_hawkesHENN_insertPt_lt_top hμ hΦ T x₁)
  rw [Real.eNorm_eq_ofReal (hawkesH_nonneg μ Φ T _), hawkesH_apply]
  exact ENNReal.ofReal_toReal_le

/-- First-order chaos kernel formula for `hawkesH μ Φ T` at `x₁ = (t₁, θ₁)` with `0 < t₁ ≤ T`:
$$f_1^{H_T}(x_1) = \mathbb{P}(\theta_1 \le \lambda_{t_1}) +
\int_{(t_1, T]} \mathbb{E}[D_{x_1} \lambda_s]\,ds.$$ -/
theorem chaosKernel_one_hawkesH_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (T : ℝ≥0) (x₁ : SpaceX) (hx₀ : 0 < x₁.1) (hxT : x₁.1 ≤ T) :
    chaosKernel 1 (hawkesH μ Φ T) (fun _ ↦ x₁) =
      (poissonP {ω | (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω}).toReal +
        ∫ s in Set.Ioc (x₁.1 : ℝ) (T : ℝ),
          ∫ ω, diffOne x₁ (hawkesLambda μ Φ s.toNNReal) ω ∂poissonP := by
  have hm_ins : Measurable fun ω : ConfigX ↦ ω.insertPt x₁ :=
    measurable_insertPt_pair.comp (measurable_const.prodMk measurable_id)
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  have hmH_ins : Measurable fun ω : ConfigX ↦ hawkesHENN μ Φ T (ω.insertPt x₁) :=
    (measurable_hawkesHENN μ hΦ.measurable T).comp hm_ins
  have hI1_lt := lintegral_hawkesHENN_insertPt_lt_top hμ hΦ T x₁
  have hI0_lt := lintegral_hawkesHENN_lt_top hμ hΦ T
  have hae_H_ins : ∀ᵐ ω ∂poissonP, hawkesHENN μ Φ T (ω.insertPt x₁) < ⊤ :=
    ae_lt_top hmH_ins hI1_lt.ne
  have hck : chaosKernel 1 (hawkesH μ Φ T) (fun _ ↦ x₁) =
      (∫⁻ ω, hawkesHENN μ Φ T (ω.insertPt x₁) ∂poissonP).toReal -
        (∫⁻ ω, hawkesHENN μ Φ T ω ∂poissonP).toReal := by
    rw [chaosKernel_apply]
    simp_rw [iterDiff_succ, diffOne_def, iterDiff_zero, addOnePoint_def]
    rw [integral_sub (integrable_hawkesH_insertPt hμ hΦ T x₁) (integrable_hawkesH hμ hΦ T),
      hawkesH_def, integral_toReal hmH_ins.aemeasurable hae_H_ins,
      integral_toReal (measurable_hawkesHENN μ hΦ.measurable T).aemeasurable
        (ae_hawkesHENN_lt_top hμ hΦ T)]
  let A_fn : ConfigX → ℝ≥0∞ := fun ω ↦
    if (x₁.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x₁.1 ω then 1 else 0
  let F : SpaceX × ConfigX → ℝ≥0∞ := fun q ↦
    if x₁.1 < q.1.1 ∧ q.1.1 ≤ T ∧
        hawkesLambdaENN μ Φ q.1.1 q.2 < (q.1.2 : ℝ≥0∞) ∧
        (q.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.1.1 (q.2.insertPt x₁)
      then 1 else 0
  let B_fn : ConfigX → ℝ≥0∞ := fun ω ↦ ∑' y : ω.pts, F (y.1, ω)
  have hsub_ins : ∀ ω : ConfigX, ω.pts ⊆ (ω.insertPt x₁).pts := fun ω z hz ↦
    (PointConfig.pts_insertPt x₁ ω).symm ▸ Set.mem_insert_of_mem x₁ hz
  have hae_split : ∀ᵐ ω ∂poissonP,
      hawkesHENN μ Φ T (ω.insertPt x₁) = hawkesHENN μ Φ T ω + A_fn ω + B_fn ω := by
    filter_upwards [ae_poissonP_notMem_pts (fun _ : Fin 1 ↦ x₁)] with ω hxω
    rw [hawkesHENN_apply, tsum_pts_insertPt_enn_eq (hxω 0) (fun z ↦
      if (0 : ℝ≥0) < z.1 ∧ z.1 ≤ T ∧ (z.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ z.1 (ω.insertPt x₁)
        then (1 : ℝ≥0∞) else 0)]
    have hfirst : (if (0 : ℝ≥0) < x₁.1 ∧ x₁.1 ≤ T ∧
          (x₁.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x₁.1 (ω.insertPt x₁) then (1 : ℝ≥0∞) else 0) =
        A_fn ω := by
      dsimp only [A_fn]; rw [hawkesLambdaENN_insertPt_of_le μ Φ le_rfl ω]
      simp only [hx₀, hxT, true_and]
    have hrest : (∑' y : ω.pts,
        if (0 : ℝ≥0) < y.1.1 ∧ y.1.1 ≤ T ∧
            (y.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ y.1.1 (ω.insertPt x₁)
          then (1 : ℝ≥0∞) else 0) = hawkesHENN μ Φ T ω + B_fn ω := by
      rw [hawkesHENN_apply, ← tsum_add]
      refine tsum_congr fun y ↦ ?_
      dsimp only [F]
      by_cases hy0 : (0 : ℝ≥0) < y.1.1 ∧ y.1.1 ≤ T
      · by_cases hyx : x₁.1 < y.1.1
        · have hmono := hawkesLambdaENN_mono_pts μ Φ (hsub_ins ω) y.1.1
          by_cases h1 : (y.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ y.1.1 ω
          · simp only [hy0, hyx, h1, h1.trans hmono, not_lt_of_ge h1,
              and_true, and_false, ↓reduceIte, add_zero]
          · have h1' := lt_of_not_ge h1
            by_cases h2 : (y.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ y.1.1 (ω.insertPt x₁)
            · simp only [hy0, hyx, h1, h1', h2, and_true, and_false, ↓reduceIte, zero_add]
            · simp only [hy0, hyx, h1, h2, and_false, ↓reduceIte, add_zero]
        · rw [hawkesLambdaENN_insertPt_of_le μ Φ (not_lt.mp hyx) ω]
          simp only [hyx, false_and, ↓reduceIte, add_zero]
      · have hyx : ¬ (x₁.1 < y.1.1 ∧ y.1.1 ≤ T) := fun h ↦ hy0 ⟨hx₀.trans h.1, h.2⟩
        simp only [← and_assoc, hy0, hyx, false_and, ↓reduceIte, add_zero]
    rw [hfirst, hrest]; ring
  have hA_eq : (∫⁻ ω, A_fn ω ∂poissonP) = poissonP {ω | (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω} := by
    rw [← lintegral_indicator_one
      (measurableSet_le measurable_const (measurable_hawkesLambda μ hΦ.measurable x₁.1))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_hawkesLambdaENN_lt_top hμ hΦ x₁.1] with ω hω
    have hiff : (x₁.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x₁.1 ω ↔
        (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω := by
      rw [hawkesLambda_apply, coe_le_iff_coe_le_toReal hω.ne]
    by_cases h : (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω
    · rw [Set.indicator_of_mem h, Pi.one_apply]; dsimp only [A_fn]
      exact ite_eq_left_iff.mpr fun h' ↦ absurd (hiff.mpr h) h'
    · rw [Set.indicator_of_notMem h]; dsimp only [A_fn]
      exact ite_eq_right_iff.mpr fun h' ↦ absurd (hiff.mp h') h
  have hmL := measurable_hawkesLambdaENN_uncurry μ hΦ.measurable
  have hFm : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
        ((measurableSet_lt (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
            (hm_enn.comp (measurable_snd.comp measurable_fst))).inter
          (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
            (hmL.comp ((measurable_fst.comp measurable_fst).prodMk
              (hm_ins.comp measurable_snd)))))))
    measurable_const measurable_const
  have hm_diff_nn : Measurable fun p : ℝ≥0 × ConfigX ↦ diffOne x₁ (hawkesLambda μ Φ p.1) p.2 := by
    rw [show (fun p : ℝ≥0 × ConfigX ↦ diffOne x₁ (hawkesLambda μ Φ p.1) p.2) =
        fun p ↦ hawkesLambda μ Φ p.1 (p.2.insertPt x₁) - hawkesLambda μ Φ p.1 p.2 from
      funext fun p ↦ by rw [diffOne_def, addOnePoint_def]]
    exact ((measurable_hawkesLambda_uncurry μ hΦ.measurable).comp
        (measurable_fst.prodMk (hm_ins.comp measurable_snd))).sub
      ((measurable_hawkesLambda_uncurry μ hΦ.measurable).comp
        (measurable_fst.prodMk measurable_snd))
  have hB_mecke : (∫⁻ ω, B_fn ω ∂poissonP) =
      ∫⁻ r in Set.Ioc (x₁.1 : ℝ) (T : ℝ),
        ∫⁻ ω, ENNReal.ofReal (diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω) ∂poissonP := by
    refine lintegral_tsum_pts_mecke_of_eq (P := fun s : ℝ≥0 ↦ x₁.1 < s ∧ s ≤ T) measurableSet_Ioc
      (fun _ h ↦ x₁.1.coe_nonneg.trans h.1.le)
      (fun s ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_lt_coe.mpr h1, NNReal.coe_le_coe.mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨NNReal.coe_lt_coe.mp h1, NNReal.coe_le_coe.mp h2⟩⟩)
      hFm (fun z ω ↦ by
        dsimp only [F]
        rw [hawkesLambdaENN_insertPt_of_le μ Φ le_rfl ω, insertPt_comm_pc,
          hawkesLambdaENN_insertPt_of_le μ Φ le_rfl (ω.insertPt x₁)])
      (ENNReal.measurable_ofReal.comp hm_diff_nn).lintegral_prod_right' fun s ↦ ?_
    by_cases hs : x₁.1 < s ∧ s ≤ T
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]
      have hsub_m : Measurable fun p : ℝ≥0 × ConfigX ↦
          if hawkesLambdaENN μ Φ s p.2 < (p.1 : ℝ≥0∞) ∧
              (p.1 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s (p.2.insertPt x₁)
            then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite ((measurableSet_lt (hmL.comp (measurable_const.prodMk measurable_snd))
              (hm_enn.comp measurable_fst)).inter
            (measurableSet_le (hm_enn.comp measurable_fst)
              (hmL.comp (measurable_const.prodMk (hm_ins.comp measurable_snd)))))
          measurable_const measurable_const
      rw [show (fun θ : ℝ≥0 ↦ ∫⁻ ω, F ((s, θ), ω) ∂poissonP) = fun θ : ℝ≥0 ↦
            ∫⁻ ω, (if hawkesLambdaENN μ Φ s ω < (θ : ℝ≥0∞) ∧
                (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s (ω.insertPt x₁)
              then (1 : ℝ≥0∞) else 0) ∂poissonP from
          funext fun θ ↦ lintegral_congr fun ω ↦ by
            dsimp only [F]; simp only [hs.1, hs.2, true_and],
        lintegral_lintegral_swap hsub_m.aemeasurable]
      refine lintegral_congr_ae ?_
      filter_upwards [hae_H_ins] with ω hω_ins
      have hmono := hawkesLambdaENN_mono_pts μ Φ (hsub_ins ω) s
      have hb_lt := hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top hω_ins hs.2
      have ha_lt : hawkesLambdaENN μ Φ s ω < ⊤ := lt_of_le_of_lt hmono hb_lt
      let Sa : Set ℝ≥0 := {θ | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω}
      let Sb : Set ℝ≥0 := {θ | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s (ω.insertPt x₁)}
      have hind : (fun θ : ℝ≥0 ↦
          if hawkesLambdaENN μ Φ s ω < (θ : ℝ≥0∞) ∧
              (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s (ω.insertPt x₁)
            then (1 : ℝ≥0∞) else 0) = (Sb \ Sa).indicator 1 := funext fun θ ↦ by
        by_cases hθ : θ ∈ Sb \ Sa
        · rw [Set.indicator_of_mem hθ, Pi.one_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨lt_of_not_ge hθ.2, hθ.1⟩ h]
        · rw [Set.indicator_of_notMem hθ]
          exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2, not_le_of_gt h.1⟩ hθ
      have hSa_m : MeasurableSet Sa := measurableSet_le hm_enn measurable_const
      have hSaSb : Sa ⊆ Sb := fun _ hθ ↦ hθ.trans hmono
      rw [hind, lintegral_indicator_one ((measurableSet_le hm_enn measurable_const).diff hSa_m),
        measure_sdiff hSaSb hSa_m.nullMeasurableSet
          (by rw [TauCeti.nnvolume_setOf_coe_le]; exact ha_lt.ne),
        TauCeti.nnvolume_setOf_coe_le, TauCeti.nnvolume_setOf_coe_le,
        ← ENNReal.ofReal_toReal hb_lt.ne, ← ENNReal.ofReal_toReal ha_lt.ne,
        ← ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, Function.comp_apply, diffOne_def,
        addOnePoint_def, hawkesLambda_apply, hawkesLambda_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
      exact (lintegral_congr fun _ ↦ (lintegral_congr fun _ ↦ by
        dsimp only [F]; exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hs).trans
        lintegral_zero).trans lintegral_zero
  have hB_lt : (∫⁻ ω, B_fn ω ∂poissonP) < ⊤ := lt_of_le_of_lt (by
    rw [lintegral_congr_ae hae_split]; exact lintegral_mono fun ω ↦ le_add_self) hI1_lt
  have hae_nonneg : ∀ r ∈ Set.Ioc (x₁.1 : ℝ) (T : ℝ),
      0 ≤ᵐ[poissonP] fun ω ↦ diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω := fun r hr ↦ by
    filter_upwards [hae_H_ins] with ω hω_ins
    rw [diffOne_def, addOnePoint_def]
    exact sub_nonneg.mpr (hawkesLambda_mono_pts μ Φ (hsub_ins ω)
      (hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top hω_ins (Real.toNNReal_le_iff_le_coe.mpr hr.2)))
  have hB_eq : (∫⁻ ω, B_fn ω ∂poissonP) = ENNReal.ofReal (∫ r in Set.Ioc (x₁.1 : ℝ) (T : ℝ),
      ∫ ω, diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω ∂poissonP) := by
    have hm_D : Measurable fun p : ℝ × ConfigX ↦
        diffOne x₁ (hawkesLambda μ Φ p.1.toNNReal) p.2 :=
      hm_diff_nn.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
    have hae_fin_r : ∀ᵐ r ∂(volume.restrict (Set.Ioc (x₁.1 : ℝ) (T : ℝ))),
        (∫⁻ ω, ENNReal.ofReal (diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω) ∂poissonP) < ⊤ :=
      ae_lt_top (ENNReal.measurable_ofReal.comp hm_D).lintegral_prod_right'
        (by rw [← hB_mecke]; exact hB_lt.ne)
    have hae_inner_eq : ∀ᵐ r ∂(volume.restrict (Set.Ioc (x₁.1 : ℝ) (T : ℝ))),
        (∫⁻ ω, ENNReal.ofReal (diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω) ∂poissonP) =
          ENNReal.ofReal (∫ ω, diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω ∂poissonP) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_fin_r] with r hr hlt
      exact (ofReal_integral_eq_lintegral_ofReal
        ⟨(hm_D.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, by
          rw [HasFiniteIntegral, lintegral_congr_ae (by
            filter_upwards [hae_nonneg r hr] with ω hω; exact Real.eNorm_eq_ofReal hω)]
          exact hlt⟩ (hae_nonneg r hr)).symm
    have hnonneg_outer : 0 ≤ᵐ[volume.restrict (Set.Ioc (x₁.1 : ℝ) (T : ℝ))] fun r : ℝ ↦
        ∫ ω, diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω ∂poissonP := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact integral_nonneg_of_ae (hae_nonneg r hr)
    have hint_on : IntegrableOn (fun r : ℝ ↦
        ∫ ω, diffOne x₁ (hawkesLambda μ Φ r.toNNReal) ω ∂poissonP) (Set.Ioc (x₁.1 : ℝ) (T : ℝ)) :=
      ⟨hm_D.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, by
        rw [HasFiniteIntegral, lintegral_congr_ae (by
          filter_upwards [hnonneg_outer, hae_inner_eq] with r hr hre
          rw [Real.eNorm_eq_ofReal hr, ← hre]), ← hB_mecke]
        exact hB_lt⟩
    rw [ofReal_integral_eq_lintegral_ofReal hint_on hnonneg_outer, hB_mecke]
    exact lintegral_congr_ae hae_inner_eq
  have hmA : Measurable A_fn := Measurable.ite
    (measurableSet_le measurable_const (measurable_hawkesLambdaENN μ hΦ.measurable x₁.1))
    measurable_const measurable_const
  have hmB : Measurable B_fn := (measurable_tsum_pts_prod (X := Unit)
    (hFm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).comp
    ((measurable_const (a := ())).prodMk measurable_id)
  have hI1_eq : (∫⁻ ω, hawkesHENN μ Φ T (ω.insertPt x₁) ∂poissonP) =
      (∫⁻ ω, hawkesHENN μ Φ T ω ∂poissonP) +
        (poissonP {ω | (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω}) +
        ENNReal.ofReal (∫ s in Set.Ioc (x₁.1 : ℝ) (T : ℝ),
          ∫ ω, diffOne x₁ (hawkesLambda μ Φ s.toNNReal) ω ∂poissonP) := by
    rw [lintegral_congr_ae hae_split, lintegral_add_right _ hmB,
      lintegral_add_right _ hmA, hA_eq, ← hB_eq]
  have hP_ne : poissonP {ω | (x₁.2 : ℝ) ≤ hawkesLambda μ Φ x₁.1 ω} ≠ ⊤ :=
    (measure_mono (Set.subset_univ _)).trans_lt (by simp) |>.ne
  rw [hck, hI1_eq,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hI0_lt.ne, hP_ne⟩) ENNReal.ofReal_ne_top,
    ENNReal.toReal_add hI0_lt.ne hP_ne, add_assoc, add_sub_cancel_left,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun r hr ↦
      integral_nonneg_of_ae (hae_nonneg r hr))]

end Papers.arxiv_2209_01972
