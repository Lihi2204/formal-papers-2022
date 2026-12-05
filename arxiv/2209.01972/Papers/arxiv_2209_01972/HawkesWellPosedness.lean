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

public import Papers.arxiv_2209_01972.HawkesSDE

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Well-Posedness, Integrability, and Volterra Resolvent Mean of the Hawkes SDE

Formalizes the expectation bounds, exact Volterra resolvent mean formulas, and almost-sure
finiteness for the Picard solution `(hawkesH μ Φ, hawkesLambda μ Φ)` from Section 4 of
Hillairet and Réveillac, *On the chaotic expansion for counting processes* (`arXiv:2209.01972`)
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaIterENN_succ`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaIterENN_eq`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaIterENN_le_sum`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaIterENN_le`.
- `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaENN_eq`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaENN_le`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesLambdaENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_hawkesLambdaENN_lt_top`,
  `Papers.«arxiv-2209.01972».integrable_hawkesLambda`,
  `Papers.«arxiv-2209.01972».integral_hawkesLambda_eq`.
- `Papers.«arxiv-2209.01972».lintegral_hawkesHENN_eq`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesHENN_le`,
  `Papers.«arxiv-2209.01972».lintegral_hawkesHENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_hawkesHENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_forall_hawkesHENN_lt_top`,
  `Papers.«arxiv-2209.01972».ae_forall_hawkesLambdaENN_lt_top`,
  `Papers.«arxiv-2209.01972».integrable_hawkesH`,
  `Papers.«arxiv-2209.01972».integral_hawkesH_eq`.

## Source correspondence

- `main.tex`:
  - `\label{prop:Phin}`, `\label{eq:Hawkes}` (`main.tex:728-736, 824-832`):
    `integral_hawkesLambda_eq`, `integral_hawkesH_eq`, `ae_forall_hawkesHENN_lt_top`,
    `ae_forall_hawkesLambdaENN_lt_top`.

## Formalization notes

None.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Recursive Mecke Formula and Exact Volterra Resolvent Mean -/

private lemma lintegral_nnvolume_le_eq_ofReal_wp (c : ℝ) :
    ∫⁻ θ : ℝ≥0, (if (θ : ℝ) ≤ c then (1 : ℝ≥0∞) else 0) ∂nnvolume = ENNReal.ofReal c := by
  by_cases hc : 0 ≤ c
  · have hiff : ∀ θ : ℝ≥0, ((θ : ℝ) ≤ c ↔ (θ : ℝ≥0∞) ≤ ENNReal.ofReal c) := fun θ ↦ by
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff hc]
    have hset : {θ : ℝ≥0 | (θ : ℝ) ≤ c} = {θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ ENNReal.ofReal c} := by
      ext θ; exact hiff θ
    have heq : (fun θ : ℝ≥0 ↦ if (θ : ℝ) ≤ c then (1 : ℝ≥0∞) else 0) =
        ({θ : ℝ≥0 | (θ : ℝ) ≤ c}).indicator 1 := funext fun θ ↦ by
      by_cases h : (θ : ℝ) ≤ c <;> simp [h]
    rw [heq, lintegral_indicator_one
      (measurableSet_le NNReal.continuous_coe.measurable measurable_const),
      hset, TauCeti.nnvolume_setOf_coe_le]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hc)]
    convert lintegral_zero (μ := nnvolume) with θ
    exact ite_eq_right_iff.mpr fun h ↦ absurd (θ.coe_nonneg.trans h) hc

private lemma lintegral_lebesgueX_nnvolume_eq {g : ℝ≥0 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s : ℝ≥0, (if 0 < s then g s else 0) ∂nnvolume = ∫⁻ r in Set.Ioi (0 : ℝ), g r.toNNReal := by
  let G : ℝ → ℝ≥0∞ := (Set.Ioi (0 : ℝ)).indicator (fun r ↦ g r.toNNReal)
  have hGm : Measurable G := (hg.comp measurable_real_toNNReal).indicator measurableSet_Ioi
  have hcomp : (fun s : ℝ≥0 ↦ if 0 < s then g s else 0) = fun s : ℝ≥0 ↦ G (s : ℝ) :=
    funext fun s ↦ by
      by_cases hs : 0 < s
      · have hsr : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr hs
        simp [G, hs, hsr]
      · have hsr : ¬ (0 : ℝ) < (s : ℝ) := fun h ↦ hs (NNReal.coe_pos.mp h)
        simp [G, hs, hsr]
  rw [hcomp, ← lintegral_map hGm NNReal.continuous_coe.measurable, TauCeti.map_coe_nnvolume,
    lintegral_indicator measurableSet_Ioi,
    Measure.restrict_restrict_of_subset (Set.Ioi_subset_Ici_self : Set.Ioi (0 : ℝ) ⊆ Set.Ici 0)]

/-- Exact recursive Mecke formula for $\mathbb{E}[\lambda_t^{(k+1)}]$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem lintegral_hawkesLambdaIterENN_succ (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (k : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaIterENN μ Φ (k + 1) t ω ∂poissonP = ENNReal.ofReal μ +
      ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (Φ ((t : ℝ) - r)) *
        ∫⁻ ω, hawkesLambdaIterENN μ Φ k r.toNNReal ω ∂poissonP := by
  have hm_coe : Measurable ((↑) : ℝ≥0 → ℝ) := NNReal.continuous_coe.measurable
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  have hmL := measurable_hawkesLambdaIterENN_uncurry μ hΦ k
  have h_eq (ω : ConfigX) : hawkesLambdaIterENN μ Φ (k + 1) t ω =
      ENNReal.ofReal μ + ∑' x : ω.pts,
        if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1.1 : ℝ))) else 0 :=
    hawkesLambdaIterENN_succ μ Φ k t ω
  let F : SpaceX × ConfigX → ℝ≥0∞ := fun q ↦
    if (0 : ℝ≥0) < q.1.1 ∧ q.1.1 < t ∧ (q.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k q.1.1 q.2
      then ENNReal.ofReal (Φ ((t : ℝ) - (q.1.1 : ℝ))) else 0
  have hFm : Measurable F := by
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp
      (hΦ.comp (measurable_const.sub (hm_coe.comp (measurable_fst.comp measurable_fst)))))
      measurable_const
    exact (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_lt (measurable_fst.comp measurable_fst) measurable_const).inter
        (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
          (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
  have hm_sum : Measurable fun ω : ConfigX ↦ ∑' x : ω.pts, F (x.1, ω) :=
    (measurable_tsum_pts_prod (X := Unit) (hFm.comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst)))).comp
      ((measurable_const (a := ())).prodMk measurable_id)
  rw [lintegral_congr (fun ω ↦ h_eq ω), lintegral_add_right _ hm_sum, lintegral_const,
    measure_univ, mul_one]
  congr 1
  have hmecke := lintegral_tsum_poissonConfigMeasure (1 : ℝ≥0) lebesgueX hFm
  simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hmecke
  rw [hmecke]
  have h_ins : ∀ (x : SpaceX) (ω : ConfigX),
      F (x, ω.insertPt x) =
        if (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
            (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω
          then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) else 0 := fun x ω ↦ by
    dsimp only [F]
    rw [hawkesLambdaIterENN_insertPt_of_le μ Φ k le_rfl ω]
  simp_rw [h_ins]
  have h_outer : ∀ (x : SpaceX),
      (∫⁻ ω, (if (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω
        then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) else 0) ∂poissonP) =
      if (0 : ℝ≥0) < x.1 ∧ x.1 < t then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) *
        ∫⁻ ω, (if (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω then (1 : ℝ≥0∞) else 0)
          ∂poissonP else 0 := fun x ↦ by
    by_cases hx : (0 : ℝ≥0) < x.1 ∧ x.1 < t
    · simp only [hx, true_and, ↓reduceIte]
      have hm_ind : Measurable fun ω : ConfigX ↦
          if (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω then (1 : ℝ≥0∞) else 0 :=
        Measurable.ite (measurableSet_le measurable_const
          (hmL.comp (measurable_const.prodMk measurable_id))) measurable_const measurable_const
      rw [← lintegral_const_mul _ hm_ind]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hle : (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω <;> simp [hle]
    · rcases not_and_or.mp hx with h | h <;> simp [h]
  simp_rw [h_outer, lebesgueX_def]
  have h_prod_m : Measurable fun x : SpaceX ↦
      if (0 : ℝ≥0) < x.1 ∧ x.1 < t then ENNReal.ofReal (Φ ((t : ℝ) - (x.1 : ℝ))) *
        ∫⁻ ω, (if (x.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k x.1 ω then (1 : ℝ≥0∞) else 0)
          ∂poissonP else 0 := by
    have hm_set : MeasurableSet {x : SpaceX | (0 : ℝ≥0) < x.1 ∧ x.1 < t} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    have hm_ind2 : Measurable fun p : SpaceX × ConfigX ↦
        if (p.1.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k p.1.1 p.2 then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
        (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        measurable_const measurable_const
    exact Measurable.ite hm_set ((ENNReal.measurable_ofReal.comp
      (hΦ.comp (measurable_const.sub (hm_coe.comp measurable_fst)))).mul
        hm_ind2.lintegral_prod_right') measurable_const
  rw [lintegral_prod _ h_prod_m.aemeasurable]
  have h_s (s : ℝ≥0) : (∫⁻ θ : ℝ≥0,
      (if (0 : ℝ≥0) < s ∧ s < t then ENNReal.ofReal (Φ ((t : ℝ) - (s : ℝ))) *
        ∫⁻ ω, (if (θ : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s ω then (1 : ℝ≥0∞) else 0)
          ∂poissonP else 0) ∂nnvolume) =
      if (0 : ℝ≥0) < s then
        (if s < t then ENNReal.ofReal (Φ ((t : ℝ) - (s : ℝ))) *
          ∫⁻ ω, hawkesLambdaIterENN μ Φ k s ω ∂poissonP else 0) else 0 := by
    by_cases hs0 : (0 : ℝ≥0) < s
    · by_cases hst : s < t
      · simp only [hs0, hst, and_self, ↓reduceIte]
        have hm_swap : Measurable fun p : ℝ≥0 × ConfigX ↦
            if (p.1 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s p.2 then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_le (hm_enn.comp measurable_fst)
            (hmL.comp (measurable_const.prodMk measurable_snd))) measurable_const measurable_const
        rw [lintegral_const_mul _ hm_swap.lintegral_prod_right',
          lintegral_lintegral_swap hm_swap.aemeasurable]
        congr 1; refine lintegral_congr fun ω ↦ ?_
        have hm1 : MeasurableSet {θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s ω} :=
          measurableSet_le hm_enn measurable_const
        have hind : (fun θ : ℝ≥0 ↦
            if (θ : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s ω then (1 : ℝ≥0∞) else 0) =
            ({θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s ω}).indicator 1 :=
          funext fun θ ↦ by by_cases h : (θ : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k s ω <;> simp [h]
        rw [hind, lintegral_indicator_one hm1, TauCeti.nnvolume_setOf_coe_le]
      · simp [hs0, hst]
    · simp [hs0]
  simp_rw [h_s]
  have hm_g : Measurable fun s : ℝ≥0 ↦
      if s < t then ENNReal.ofReal (Φ ((t : ℝ) - (s : ℝ))) *
        ∫⁻ ω, hawkesLambdaIterENN μ Φ k s ω ∂poissonP else 0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((ENNReal.measurable_ofReal.comp (hΦ.comp (measurable_const.sub hm_coe))).mul
        (hmL.lintegral_prod_right')) measurable_const
  rw [lintegral_lebesgueX_nnvolume_eq hm_g, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  have hne : ∀ᵐ r ∂volume, r ≠ (t : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with r hrt_ne
  by_cases hr0 : 0 < r
  · have hrt : r.toNNReal < t ↔ r < (t : ℝ) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal r hr0.le]
    by_cases hr_lt : r < (t : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr0, hr_lt.le⟩),
        ite_eq_left_iff.mpr fun h ↦ absurd (hrt.mpr hr_lt) h, Real.coe_toNNReal r hr0.le]
    · have hr_not_le : ¬ r ≤ (t : ℝ) := fun h ↦ hr_lt (lt_of_le_of_ne h hrt_ne)
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
        Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr_not_le h.2),
        ite_eq_right_iff.mpr fun h ↦ absurd (hrt.mp h) hr_lt]
  · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0),
      Set.indicator_of_notMem (show r ∉ Set.Ioc (0 : ℝ) (t : ℝ) from fun h ↦ hr0 h.1)]

private lemma setLIntegral_Ioc_conv_step {Φe P : ℝ → ℝ≥0∞} (hΦe : Measurable Φe)
    (hP : Measurable P) (t : ℝ) :
    ∫⁻ r in Set.Ioc 0 t, Φe (t - r) * ∫⁻ u in Set.Ioc 0 r, P u =
      ∫⁻ w in Set.Ioc 0 t, halfLineConvENN P Φe w := by
  have hm_sub : Measurable fun r ↦ ∫⁻ u in Set.Ioc 0 r, P u := by
    let G : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1}.indicator (fun q ↦ P q.2)
    have hGm : Measurable G := (hP.comp measurable_snd).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst))
    have heq : (fun r ↦ ∫⁻ u in Set.Ioc 0 r, P u) = fun r ↦ ∫⁻ u, G (r, u) := funext fun r ↦ by
      rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun u ↦ ?_
      by_cases hu : 0 < u ∧ u ≤ r <;> simp [G, hu]
    rw [heq]; exact hGm.lintegral_prod_right'
  have h_sub_t : ∫⁻ r in Set.Ioc 0 t, Φe (t - r) * ∫⁻ u in Set.Ioc 0 r, P u =
      ∫⁻ y in Set.Ioc 0 t, Φe y * ∫⁻ u in Set.Ioc 0 (t - y), P u := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_sub_left_eq_self _ t]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ y ∂volume, y ≠ 0 ∧ y ≠ t :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hne] with y ⟨hy0, hyt⟩
    by_cases hy : 0 < y ∧ y < t
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨sub_pos.mpr hy.2, sub_le_self t hy.1.le⟩),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hy.1, hy.2.le⟩), sub_sub_cancel]
    · have hn1 : t - y ∉ Set.Ioc 0 t := fun h ↦
        hy ⟨lt_of_le_of_ne (by linarith [h.2]) (Ne.symm hy0), by linarith [h.1]⟩
      have hn2 : y ∉ Set.Ioc 0 t := fun h ↦ hy ⟨h.1, lt_of_le_of_ne h.2 hyt⟩
      rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
  rw [h_sub_t]
  have h_shift (y : ℝ) : ∫⁻ u in Set.Ioc 0 (t - y), P u = ∫⁻ w in Set.Ioc y t, P (w - y) := by
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_left_eq_self (fun w ↦ (Set.Ioc y t).indicator (fun z ↦ P (z - y)) w) y]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : 0 < u ∧ u ≤ t - y
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr hu),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_add_of_pos_right y hu.1,
          add_le_of_le_sub_left hu.2⟩), add_sub_cancel_left]
    · have hn : y + u ∉ Set.Ioc y t := fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hn]
  simp_rw [h_shift]
  let Tset : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ t}
  let K : ℝ × ℝ → ℝ≥0∞ := Tset.indicator fun p ↦ Φe p.1 * P (p.2 - p.1)
  have hKm : Measurable K := ((hΦe.comp measurable_fst).mul
    (hP.comp (measurable_snd.sub measurable_fst))).indicator
    ((measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)))
  have h_lhs : (∫⁻ y in Set.Ioc 0 t, Φe y * ∫⁻ w in Set.Ioc y t, P (w - y)) =
      ∫⁻ y, ∫⁻ w, K (y, w) := by
    rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ Set.Ioc 0 t
    · have hm_Pw : Measurable fun w ↦ P (w - y) := hP.comp (measurable_id.sub measurable_const)
      rw [Set.indicator_of_mem hy, ← lintegral_const_mul (Φe y) hm_Pw,
        ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun w ↦ ?_
      dsimp only [K]
      by_cases hw : w ∈ Set.Ioc y t
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (⟨hy.1, hw.1, hw.2⟩ : (y, w) ∈ Tset)]
      · rw [Set.indicator_of_notMem hw,
          Set.indicator_of_notMem (show (y, w) ∉ Tset from fun h ↦ hw ⟨h.2.1, h.2.2⟩)]
    · rw [Set.indicator_of_notMem hy]
      refine ((lintegral_congr fun w ↦ Set.indicator_of_notMem
        (show (y, w) ∉ Tset from fun h ↦ hy ⟨h.1, h.2.1.le.trans h.2.2⟩) _).trans
        lintegral_zero).symm
  rw [h_lhs, lintegral_lintegral_swap (f := fun y w ↦ K (y, w)) hKm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun w ↦ ?_
  by_cases hw : w ∈ Set.Ioc 0 t
  · rw [Set.indicator_of_mem hw, halfLineConvENN_comm, halfLineConvENN_apply,
      ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ y ∂volume, y ≠ 0 ∧ y ≠ w :=
      (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
    filter_upwards [hne] with y ⟨hy0, hyw⟩
    by_cases hy : 0 < y ∧ y < w
    · dsimp only [K]
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy.1.le, hy.2.le⟩),
        Set.indicator_of_mem (⟨hy.1, hy.2, hw.2⟩ : (y, w) ∈ Tset)]
    · have hn1 : (y, w) ∉ Tset := fun h ↦ hy ⟨h.1, h.2.1⟩
      have hn2 : y ∉ Set.Icc 0 w := fun h ↦
        hy ⟨lt_of_le_of_ne h.1 (Ne.symm hy0), lt_of_le_of_ne h.2 hyw⟩
      simp [K, hn1, Set.indicator_of_notMem hn2]
  · rw [Set.indicator_of_notMem hw]
    exact (lintegral_congr fun y ↦ Set.indicator_of_notMem
      (show (y, w) ∉ Tset from fun h ↦ hw ⟨h.1.trans h.2.1, h.2.2⟩) _).trans lintegral_zero

/-- Exact `ℝ≥0∞` expectation formula for the $(k+1)$-th Picard iterate via `halfLineConvPowENN`.
-/
theorem lintegral_hawkesLambdaIterENN_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) :
    ∀ (k : ℕ) (t : ℝ≥0), ∫⁻ ω, hawkesLambdaIterENN μ Φ (k + 1) t ω ∂poissonP =
      ENNReal.ofReal μ * (1 + ∑ m ∈ Finset.range k,
        ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ),
          halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) m u)
  | 0, t => by
    rw [lintegral_hawkesLambdaIterENN_succ μ hΦ 0 t]
    simp
  | k + 1, t => by
    let Φe : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Φ y)
    have hΦe : Measurable Φe := ENNReal.measurable_ofReal.comp hΦ
    have hm_sub : ∀ m : ℕ, Measurable fun r : ℝ ↦
        ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u := fun m ↦ by
      let G : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1}.indicator
        (fun q ↦ halfLineConvPowENN Φe m q.2)
      have hGm : Measurable G :=
        ((measurable_halfLineConvPowENN hΦe m).comp measurable_snd).indicator
          ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst))
      have heq : (fun r ↦ ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u) =
          fun r ↦ ∫⁻ u, G (r, u) := funext fun r ↦ by
        rw [← lintegral_indicator measurableSet_Ioc]; refine lintegral_congr fun u ↦ ?_
        by_cases hu : 0 < u ∧ u ≤ r <;> simp [G, hu]
      rw [heq]; exact hGm.lintegral_prod_right'
    rw [lintegral_hawkesLambdaIterENN_succ μ hΦ (k + 1) t]
    have h_inner : ∀ r ∈ Set.Ioc (0 : ℝ) (t : ℝ),
        Φe ((t : ℝ) - r) * ∫⁻ ω, hawkesLambdaIterENN μ Φ (k + 1) r.toNNReal ω ∂poissonP =
        ENNReal.ofReal μ * (Φe ((t : ℝ) - r) + ∑ m ∈ Finset.range k,
          Φe ((t : ℝ) - r) * ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u) := by
      intro r hr
      rw [lintegral_hawkesLambdaIterENN_eq hμ hΦ k r.toNNReal, Real.coe_toNNReal r hr.1.le]
      dsimp only [Φe]; simp_rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hm_rhs : Measurable fun r : ℝ ↦ Φe ((t : ℝ) - r) + ∑ m ∈ Finset.range k,
        Φe ((t : ℝ) - r) * ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u :=
      (hΦe.comp (measurable_const.sub measurable_id)).add
        (Finset.measurable_sum _ fun m _ ↦
          (hΦe.comp (measurable_const.sub measurable_id)).mul (hm_sub m))
    have hm_Φt : Measurable fun r : ℝ ↦ Φe ((t : ℝ) - r) :=
      hΦe.comp (measurable_const.sub measurable_id)
    rw [setLIntegral_congr_fun measurableSet_Ioc h_inner,
      lintegral_const_mul (ENNReal.ofReal μ) hm_rhs, lintegral_add_left hm_Φt]
    have hsum_int : (∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), ∑ m ∈ Finset.range k,
        Φe ((t : ℝ) - r) * ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u) =
        ∑ m ∈ Finset.range k, ∫⁻ w in Set.Ioc (0 : ℝ) (t : ℝ),
          halfLineConvPowENN Φe (m + 1) w := by
      rw [lintegral_finsetSum (f := fun m r ↦ Φe ((t : ℝ) - r) *
          ∫⁻ u in Set.Ioc (0 : ℝ) r, halfLineConvPowENN Φe m u) _ fun m _ ↦
        hm_Φt.mul (hm_sub m)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simpa [halfLineConvPowENN_succ] using setLIntegral_Ioc_conv_step hΦe
        (measurable_halfLineConvPowENN hΦe m) (t : ℝ)
    have h0 : ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), Φe ((t : ℝ) - r) =
        ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ), halfLineConvPowENN Φe 0 u := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_sub_left_eq_self _ (t : ℝ)]
      refine lintegral_congr_ae ?_
      have hne : ∀ᵐ u ∂volume, u ≠ 0 ∧ u ≠ (t : ℝ) :=
        (ae_iff.mpr (by simp)).and (ae_iff.mpr (by simp))
      filter_upwards [hne] with u ⟨hu0, hut⟩
      by_cases hu : 0 < u ∧ u < (t : ℝ)
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨sub_pos.mpr hu.2, sub_le_self _ hu.1.le⟩),
          Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, hu.2.le⟩), sub_sub_cancel,
          halfLineConvPowENN_zero, Set.indicator_of_mem (Set.mem_Ici.mpr hu.1.le)]
      · have hn1 : (t : ℝ) - u ∉ Set.Ioc 0 (t : ℝ) := fun h ↦
          hu ⟨lt_of_le_of_ne (by linarith [h.2]) (Ne.symm hu0), by linarith [h.1]⟩
        have hn2 : u ∉ Set.Ioc 0 (t : ℝ) := fun h ↦ hu ⟨h.1, lt_of_le_of_ne h.2 hut⟩
        rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
    rw [hsum_int, h0, Finset.sum_range_succ', ← add_assoc]
    conv_lhs =>
      arg 1; rw [← mul_one (ENNReal.ofReal μ)]
    rw [← mul_add]; congr 1; ring

private lemma lintegral_ofReal_hawkes_wp {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∫⁻ x in Set.Ici (0 : ℝ), ENNReal.ofReal (Φ x) = ENNReal.ofReal (l1Norm Φ) := by
  rw [l1Norm_apply, ofReal_integral_eq_lintegral_ofReal hΦ.integrableOn
    (ae_restrict_of_forall_mem measurableSet_Ici hΦ.nonneg)]

/-- Subcritical geometric sum bound on $\mathbb{E}[\lambda_t^{(k)}]$. -/
theorem lintegral_hawkesLambdaIterENN_le_sum {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (k : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaIterENN μ Φ k t ω ∂poissonP ≤
      ENNReal.ofReal μ * ∑ m ∈ Finset.range k, (ENNReal.ofReal (l1Norm Φ)) ^ m := by
  cases k with
  | zero => simp
  | succ k =>
    rw [lintegral_hawkesLambdaIterENN_eq hμ hΦ.measurable k t, Finset.sum_range_succ', pow_zero,
      add_comm _ 1]
    gcongr with m
    refine (lintegral_mono_set (show Set.Ioc (0 : ℝ) (t : ℝ) ⊆ Set.Ici 0 from
      fun _ h ↦ h.1.le)).trans ?_
    have hm_Φe : Measurable fun y : ℝ ↦ ENNReal.ofReal (Φ y) :=
      ENNReal.measurable_ofReal.comp hΦ.measurable
    rw [lintegral_Ici_halfLineConvPowENN hm_Φe, lintegral_ofReal_hawkes_wp hΦ]

/-- Uniform subcritical $L^1$ bound $\mathbb{E}[\lambda_t^{(k)}] \le \mu / (1 - \|\Phi\|_1)$. -/
theorem lintegral_hawkesLambdaIterENN_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (k : ℕ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaIterENN μ Φ k t ω ∂poissonP ≤ ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
  refine (lintegral_hawkesLambdaIterENN_le_sum hμ hΦ k t).trans ?_
  calc ENNReal.ofReal μ * ∑ m ∈ Finset.range k, (ENNReal.ofReal (l1Norm Φ)) ^ m
    _ ≤ ENNReal.ofReal μ * ∑' m : ℕ, (ENNReal.ofReal (l1Norm Φ)) ^ m :=
        mul_le_mul_of_nonneg_left (sum_le_tsum _) zero_le
    _ = ENNReal.ofReal μ * (1 - ENNReal.ofReal (l1Norm Φ))⁻¹ := by
        rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
        have h1pos : 0 < 1 - l1Norm Φ := sub_pos.mpr hΦ.l1Norm_lt_one
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hΦ.l1Norm_nonneg,
          ← ENNReal.ofReal_inv_of_pos h1pos, ← ENNReal.ofReal_mul hμ, div_eq_mul_inv]

/-- Exact `ℝ≥0∞` expectation identity for $\lambda_t^{\mathrm{ENN}}$ via `halfLineConvPowENN`. -/
theorem lintegral_hawkesLambdaENN_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ)
    (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaENN μ Φ t ω ∂poissonP = ENNReal.ofReal μ * (1 + ∑' m : ℕ,
      ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ),
        halfLineConvPowENN (fun y ↦ ENNReal.ofReal (Φ y)) m u) := by
  have heq : ∀ ω : ConfigX, hawkesLambdaENN μ Φ t ω =
      ⨆ k : ℕ, hawkesLambdaIterENN μ Φ (k + 1) t ω := fun ω ↦ by
    rw [hawkesLambdaENN_apply]
    refine le_antisymm (iSup_le fun k ↦ ?_)
      (iSup_le fun k ↦ le_iSup (fun j ↦ hawkesLambdaIterENN μ Φ j t ω) (k + 1))
    cases k with
    | zero => rw [hawkesLambdaIterENN_zero]; exact zero_le
    | succ k => exact le_iSup (fun j ↦ hawkesLambdaIterENN μ Φ (j + 1) t ω) k
  simp_rw [heq]
  rw [lintegral_iSup (f := fun k ω ↦ hawkesLambdaIterENN μ Φ (k + 1) t ω)
    (fun k ↦ (measurable_hawkesLambdaIterENN_uncurry μ hΦ (k + 1)).comp
      (measurable_const.prodMk measurable_id))
    (fun k₁ k₂ hk ω ↦ monotone_hawkesLambdaIterENN μ Φ t ω (Nat.add_le_add_right hk 1))]
  simp_rw [lintegral_hawkesLambdaIterENN_eq hμ hΦ _ t]
  rw [← ENNReal.mul_iSup, ← ENNReal.add_iSup, ENNReal.tsum_eq_iSup_nat]

/-- Uniform subcritical bound $\mathbb{E}[\lambda_t^{\mathrm{ENN}}] \le \mu / (1 - \|\Phi\|_1)$. -/
theorem lintegral_hawkesLambdaENN_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaENN μ Φ t ω ∂poissonP ≤ ENNReal.ofReal (μ / (1 - l1Norm Φ)) := by
  simp_rw [hawkesLambdaENN_apply]
  rw [lintegral_iSup (f := fun k ω ↦ hawkesLambdaIterENN μ Φ k t ω)
    (fun k ↦ (measurable_hawkesLambdaIterENN_uncurry μ hΦ.measurable k).comp
      (measurable_const.prodMk measurable_id))
    (fun k₁ k₂ hk ω ↦ monotone_hawkesLambdaIterENN μ Φ t ω hk)]
  exact iSup_le fun k ↦ lintegral_hawkesLambdaIterENN_le hμ hΦ k t

theorem lintegral_hawkesLambdaENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesLambdaENN μ Φ t ω ∂poissonP < ⊤ :=
  (lintegral_hawkesLambdaENN_le hμ hΦ t).trans_lt ENNReal.ofReal_lt_top

theorem ae_hawkesLambdaENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, hawkesLambdaENN μ Φ t ω < ⊤ :=
  ae_lt_top (measurable_hawkesLambdaENN μ hΦ.measurable t)
    (lintegral_hawkesLambdaENN_lt_top hμ hΦ t).ne

/-- Integrability of `hawkesLambda μ Φ t` under `poissonP`. -/
theorem integrable_hawkesLambda {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : Integrable (hawkesLambda μ Φ t) poissonP := by
  refine ⟨(measurable_hawkesLambda μ hΦ.measurable t).aestronglyMeasurable, ?_⟩
  dsimp only [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_hawkesLambdaENN_lt_top hμ hΦ t)
  rw [Real.eNorm_eq_ofReal (hawkesLambda_nonneg μ Φ t ω), hawkesLambda_apply]
  exact ENNReal.ofReal_toReal_le

/-- Exact Volterra resolvent mean formula
$\mathbb{E}[\lambda_t] = \mu \left(1 + \int_{(0, t]} \Psi(r)\,dr\right)$. -/
theorem integral_hawkesLambda_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∫ ω, hawkesLambda μ Φ t ω ∂poissonP =
      μ * (1 + ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), resolventKernel Φ r) := by
  have hmL := measurable_hawkesLambdaENN μ hΦ.measurable t
  rw [hawkesLambda_def, integral_toReal hmL.aemeasurable (ae_hawkesLambdaENN_lt_top hμ hΦ t),
    lintegral_hawkesLambdaENN_eq hμ hΦ.measurable t]
  let Φe : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Φ y)
  have hΦe : Measurable Φe := ENNReal.measurable_ofReal.comp hΦ.measurable
  have htsum : (∑' m : ℕ, ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ), halfLineConvPowENN Φe m u) =
      ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ), ∑' m : ℕ, halfLineConvPowENN Φe m u :=
    (lintegral_tsum fun m ↦ (measurable_halfLineConvPowENN hΦe m).aemeasurable).symm
  have hpsi : ∫⁻ u in Set.Ioc (0 : ℝ) (t : ℝ), ∑' m : ℕ, halfLineConvPowENN Φe m u =
      ENNReal.ofReal (∫ r in Set.Ioc (0 : ℝ) (t : ℝ), resolventKernel Φ r) := by
    have hint_on : IntegrableOn (resolventKernel Φ) (Set.Ioc 0 (t : ℝ)) :=
      (integrableOn_resolventKernel hΦ).mono_set (fun _ h ↦ h.1.le)
    rw [ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦ resolventKernel_nonneg Φ r)]
    refine lintegral_congr_ae ?_
    have hae_fin : ∀ᵐ u ∂(volume.restrict (Set.Ici (0 : ℝ))),
        (∑' m : ℕ, halfLineConvPowENN Φe m u) < ⊤ := by
      refine ae_lt_top (Measurable.tsum fun m ↦ measurable_halfLineConvPowENN hΦe m) ?_
      rw [lintegral_tsum fun m ↦ (measurable_halfLineConvPowENN hΦe m).aemeasurable]
      simp_rw [lintegral_Ici_halfLineConvPowENN hΦe]
      dsimp only [Φe]; rw [lintegral_ofReal_hawkes_wp hΦ, ENNReal.tsum_geometric_add_one]
      refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
      rw [ENNReal.inv_lt_top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hΦ.l1Norm_nonneg,
        l1Norm_apply]
      exact ENNReal.ofReal_pos.mpr hΦ.one_sub_integral_pos
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun _ h ↦ h.1.le) hae_fin] with
      u hu_fin
    rw [resolventKernel_apply, halfLineResolvent_apply, ENNReal.ofReal_toReal hu_fin.ne]
  rw [htsum, hpsi, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
    (setIntegral_nonneg measurableSet_Ioc fun r _ ↦ resolventKernel_nonneg Φ r),
    ← ENNReal.ofReal_mul hμ,
    ENNReal.toReal_ofReal (mul_nonneg hμ (add_nonneg zero_le_one
      (setIntegral_nonneg measurableSet_Ioc fun r _ ↦ resolventKernel_nonneg Φ r)))]

/-- Exact Mecke formula $\mathbb{E}[H_t^{\mathrm{ENN}}] = \int_{(0, t]}
\mathbb{E}[\lambda_r^{\mathrm{ENN}}]\,dr$. -/
theorem lintegral_hawkesHENN_eq (μ : ℝ) {Φ : ℝ → ℝ} (hΦ : Measurable Φ) (t : ℝ≥0) :
    ∫⁻ ω, hawkesHENN μ Φ t ω ∂poissonP =
      ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP := by
  have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
  have hmL := measurable_hawkesLambdaENN_uncurry μ hΦ
  let F : SpaceX × ConfigX → ℝ≥0∞ := fun q ↦
    if (0 : ℝ≥0) < q.1.1 ∧ q.1.1 ≤ t ∧ (q.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.1.1 q.2
      then 1 else 0
  have hFm : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
      ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
        (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
          (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))
    measurable_const measurable_const
  have hmecke := lintegral_tsum_poissonConfigMeasure (1 : ℝ≥0) lebesgueX hFm
  simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hmecke
  have heq : (fun ω : ConfigX ↦ hawkesHENN μ Φ t ω) = fun ω ↦ ∑' x : ω.pts, F (x.1, ω) :=
    funext fun ω ↦ hawkesHENN_apply μ Φ t ω
  rw [heq, hmecke]
  have h_ins : ∀ (x : SpaceX) (ω : ConfigX),
      F (x, ω.insertPt x) =
        if (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω
          then 1 else 0 := fun x ω ↦ by
    dsimp only [F]; rw [hawkesLambdaENN_insertPt_of_le μ Φ le_rfl ω]
  simp_rw [h_ins, lebesgueX_def]
  have h_outer : Measurable fun x : ℝ≥0 × ℝ≥0 ↦ ∫⁻ ω,
      (if (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω
        then (1 : ℝ≥0∞) else 0) ∂poissonP := by
    have hm_ind : Measurable fun q : SpaceX × ConfigX ↦
        if (0 : ℝ≥0) < q.1.1 ∧ q.1.1 ≤ t ∧ (q.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.1.1 q.2
          then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite
        ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
            (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
              (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))
        measurable_const measurable_const
    exact hm_ind.lintegral_prod_right'
  rw [lintegral_prod _ h_outer.aemeasurable]
  have h_s (s : ℝ≥0) : (∫⁻ θ : ℝ≥0, ∫⁻ ω,
      (if (0 : ℝ≥0) < s ∧ s ≤ t ∧ (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω
        then (1 : ℝ≥0∞) else 0) ∂poissonP ∂nnvolume) =
      if (0 : ℝ≥0) < s then
        (if s ≤ t then ∫⁻ ω, hawkesLambdaENN μ Φ s ω ∂poissonP else 0) else 0 := by
    by_cases hs0 : (0 : ℝ≥0) < s
    · by_cases hst : s ≤ t
      · simp only [hs0, hst, true_and, ↓reduceIte]
        have hm_swap : Measurable fun p : ℝ≥0 × ConfigX ↦
            if (p.1 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s p.2 then (1 : ℝ≥0∞) else 0 :=
          Measurable.ite (measurableSet_le (hm_enn.comp measurable_fst)
            (hmL.comp (measurable_const.prodMk measurable_snd))) measurable_const measurable_const
        rw [lintegral_lintegral_swap (f := fun (θ : ℝ≥0) (ω : ConfigX) ↦
          if (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω then (1 : ℝ≥0∞) else 0) hm_swap.aemeasurable]
        refine lintegral_congr fun ω ↦ ?_
        have hm1 : MeasurableSet {θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω} :=
          measurableSet_le hm_enn measurable_const
        have hind : (fun θ : ℝ≥0 ↦
            if (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω then (1 : ℝ≥0∞) else 0) =
            ({θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω}).indicator 1 := by
          funext θ
          by_cases h : (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ s ω
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', Set.indicator_of_mem h, Pi.one_apply]
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, Set.indicator_of_notMem h]
        rw [hind, lintegral_indicator_one hm1, TauCeti.nnvolume_setOf_coe_le]
      · simp [hs0, hst]
    · simp [hs0]
  simp_rw [h_s]
  have hm_g : Measurable fun s : ℝ≥0 ↦
      if s ≤ t then ∫⁻ ω, hawkesLambdaENN μ Φ s ω ∂poissonP else 0 :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) hmL.lintegral_prod_right'
      measurable_const
  rw [lintegral_lebesgueX_nnvolume_eq hm_g, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr0 : 0 < r
  · have hrt : r.toNNReal ≤ t ↔ r ≤ (t : ℝ) := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0.le]
    by_cases hrl : r ≤ (t : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hr0, hrl⟩),
        ite_eq_left_iff.mpr fun h ↦ absurd (hrt.mpr hrl) h]
    · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0),
        Set.indicator_of_notMem (fun (h : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hrl h.2),
        ite_eq_right_iff.mpr fun h ↦ absurd (hrt.mp h) hrl]
  · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0),
      Set.indicator_of_notMem (show r ∉ Set.Ioc (0 : ℝ) (t : ℝ) from fun h ↦ hr0 h.1)]

/-- Subcritical bound $\mathbb{E}[H_t^{\mathrm{ENN}}] \le \frac{\mu t}{1 - \|\Phi\|_1}$. -/
theorem lintegral_hawkesHENN_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∫⁻ ω, hawkesHENN μ Φ t ω ∂poissonP ≤
      ENNReal.ofReal ((μ * (t : ℝ)) / (1 - l1Norm Φ)) := by
  rw [lintegral_hawkesHENN_eq μ hΦ.measurable t]
  calc ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP
    _ ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (μ / (1 - l1Norm Φ)) :=
        setLIntegral_mono' measurableSet_Ioc fun r _ ↦ lintegral_hawkesLambdaENN_le hμ hΦ _
    _ = ENNReal.ofReal (μ / (1 - l1Norm Φ)) * ENNReal.ofReal (t : ℝ) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ = ENNReal.ofReal ((μ * (t : ℝ)) / (1 - l1Norm Φ)) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hμ (sub_nonneg.mpr hΦ.l1Norm_lt_one.le))]; ring_nf

theorem lintegral_hawkesHENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : ∫⁻ ω, hawkesHENN μ Φ t ω ∂poissonP < ⊤ :=
  (lintegral_hawkesHENN_le hμ hΦ t).trans_lt ENNReal.ofReal_lt_top

theorem ae_hawkesHENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : ∀ᵐ ω ∂poissonP, hawkesHENN μ Φ t ω < ⊤ :=
  ae_lt_top (measurable_hawkesHENN μ hΦ.measurable t) (lintegral_hawkesHENN_lt_top hμ hΦ t).ne

/-- Almost surely under `poissonP`, `hawkesHENN μ Φ t ω < ⊤` simultaneously for all `t : ℝ≥0`. -/
theorem ae_forall_hawkesHENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0, hawkesHENN μ Φ t ω < ⊤ := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ ae_hawkesHENN_lt_top hμ hΦ (n : ℝ≥0)] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
  have hle : t ≤ (n : ℝ≥0) := NNReal.coe_le_coe.mp (by simpa using hn)
  exact (hawkesHENN_mono μ Φ ω hle).trans_lt (hω n)

/-- Almost surely under `poissonP`, `hawkesLambdaENN μ Φ t ω < ⊤` simultaneously for all
`t : ℝ≥0`. -/
theorem ae_forall_hawkesLambdaENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, ∀ t : ℝ≥0, hawkesLambdaENN μ Φ t ω < ⊤ := by
  filter_upwards [ae_forall_hawkesHENN_lt_top hμ hΦ] with ω hω t
  have hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite :=
    (finite_of_hawkesHENN_lt_top (hω t)).subset fun x ⟨hx, h0, hlt, hle⟩ ↦ ⟨hx, h0, hlt.le, hle⟩
  exact (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ hfin).1

/-- Integrability of `hawkesH μ Φ t` under `poissonP`. -/
theorem integrable_hawkesH {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) : Integrable (hawkesH μ Φ t) poissonP := by
  refine ⟨(measurable_hawkesH μ hΦ.measurable t).aestronglyMeasurable, ?_⟩
  dsimp only [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (lintegral_hawkesHENN_lt_top hμ hΦ t)
  rw [Real.eNorm_eq_ofReal (hawkesH_nonneg μ Φ t ω), hawkesH_apply]
  exact ENNReal.ofReal_toReal_le

/-- Exact expectation identity $\mathbb{E}[H_t] = \int_{(0, t]} \mathbb{E}[\lambda_r]\,dr$. -/
theorem integral_hawkesH_eq {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∫ ω, hawkesH μ Φ t ω ∂poissonP =
      ∫ r in Set.Ioc (0 : ℝ) (t : ℝ), ∫ ω, hawkesLambda μ Φ r.toNNReal ω ∂poissonP := by
  have hmH := measurable_hawkesHENN μ hΦ.measurable t
  rw [hawkesH_def, integral_toReal hmH.aemeasurable (ae_hawkesHENN_lt_top hμ hΦ t),
    lintegral_hawkesHENN_eq μ hΦ.measurable t]
  have hm_r : Measurable fun r : ℝ ↦ ∫⁻ ω, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP :=
    ((measurable_hawkesLambdaENN_uncurry μ hΦ.measurable).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have h_ae_lt : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))),
      (∫⁻ ω, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP) < ⊤ :=
    Filter.Eventually.of_forall fun r ↦ lintegral_hawkesLambdaENN_lt_top hμ hΦ r.toNNReal
  rw [← integral_toReal hm_r.aemeasurable h_ae_lt]
  refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
  rw [hawkesLambda_def, integral_toReal (measurable_hawkesLambdaENN μ hΦ.measurable _).aemeasurable
    (ae_hawkesLambdaENN_lt_top hμ hΦ _)]

end Papers.arxiv_2209_01972
