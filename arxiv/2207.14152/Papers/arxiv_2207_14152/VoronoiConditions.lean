module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Voronoi Optimality Conditions and Existence of Optimal Quantizers

This module formalizes Proposition 1.1, exact optimal codebook cardinality,
and compact-interval existence of optimal $n$-means for `arXiv:2207.14152`.

## Main declarations

- `voronoi_measure_pos`: every Voronoi cell of an optimal $n$-means on $\mathbb{R}^d$ has
  strictly positive measure (`\label{prop0}(i)`).
- `voronoi_frontier_measure_zero`: the boundary of every Voronoi cell of an optimal $n$-means on
  $\mathbb{R}^d$ has zero measure (`\label{prop0}(ii)`).
- `optimal_quantizer_centroid`: every point of an optimal $n$-means on $\mathbb{R}^d$ equals
  the conditional expectation over its Voronoi cell (`\label{prop0}(iii)`).
- `card_eq_of_isOptimalQuantizer`: an optimal $n$-means on $\mathbb{R}^d$ has cardinality
  exactly $n$ (Section 1).
- `voronoi_measure_pos_of_inner`, `card_eq_of_isOptimalQuantizer_of_inner`,
  `voronoi_frontier_measure_zero_of_inner`, `optimal_quantizer_centroid_of_inner`: inner-product
  space versions used both on $\mathbb{R}^d$ and directly on $\mathbb{R}$.
- `exists_isOptimalQuantizer_of_support_Icc`: existence of an optimal $n$-means contained in
  $[u, v]$ for any probability measure supported on $[u, v]$.

## Source correspondence

- `07.28.2022.Overlap_mixed_distribution.tex` (`arXiv:2207.14152`):
  - `\label{prop0}`: `voronoi_measure_pos`, `voronoi_frontier_measure_zero`,
    `optimal_quantizer_centroid`.
  - Section 1 (card = $n$ remark, L212): `card_eq_of_isOptimalQuantizer`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2207_14152

private lemma integrable_minSqDist {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (α : Finset E) :
    Integrable (fun x : E ↦ minSqDist α x) P := by
  by_cases hα : α.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hα
    have hdom : Integrable (fun x : E ↦ (‖x‖ + ‖a₀‖) ^ 2) P := by
      have hid : Integrable (fun x : E ↦ ‖x‖ ^ 2) P := hP2.norm.integrable_sq
      have hlin : Integrable (fun x : E ↦ ‖x‖) P := (hP2.integrable one_le_two).norm
      have hexp : (fun x : E ↦ (‖x‖ + ‖a₀‖) ^ 2) =
          (fun x ↦ ‖x‖ ^ 2 + 2 * ‖a₀‖ * ‖x‖) + fun _ ↦ ‖a₀‖ ^ 2 := by
        ext x
        simp only [Pi.add_apply]
        ring
      rw [hexp]
      exact (hid.add (hlin.const_mul (2 * ‖a₀‖))).add (integrable_const _)
    refine hdom.mono' (continuous_minSqDist α).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (minSqDist_nonneg α x)]
    calc
      minSqDist α x ≤ ‖x - a₀‖ ^ 2 := minSqDist_le ha₀ x
      _ ≤ (‖x‖ + ‖a₀‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  · have hα_emp : α = ∅ := Finset.not_nonempty_iff_eq_empty.mp hα
    have heq : (fun x : E ↦ minSqDist α x) = fun _ ↦ 0 := by
      ext x; rw [hα_emp, minSqDist_empty]
    rw [heq]
    exact integrable_zero _ _ _

private lemma distortionError_lt_of_ae_le_of_ball {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) {α α' : Finset E}
    (hle : ∀ᵐ x ∂P, minSqDist α' x ≤ minSqDist α x)
    {y : E} (hy : y ∈ P.support) {r : ℝ} (hr : 0 < r)
    (hstrict : ∀ x ∈ Metric.ball y r, minSqDist α' x < minSqDist α x) :
    distortionError P α' < distortionError P α := by
  have hPU_pos : 0 < P (Metric.ball y r) :=
    (Measure.mem_support_iff_forall y).mp hy (Metric.ball y r) (Metric.ball_mem_nhds y hr)
  have hint : Integrable (fun x : E ↦ minSqDist α x - minSqDist α' x) P :=
    (integrable_minSqDist hP2 α).sub (integrable_minSqDist hP2 α')
  have hnonneg : 0 ≤ᵐ[P] fun x : E ↦ minSqDist α x - minSqDist α' x :=
    hle.mono fun x hx ↦ sub_nonneg.mpr hx
  have hsub : Metric.ball y r ⊆ Function.support (fun x : E ↦ minSqDist α x - minSqDist α' x) := by
    intro x hx
    exact sub_ne_zero.mpr (hstrict x hx).ne'
  have hsupp_pos : 0 < P (Function.support (fun x : E ↦ minSqDist α x - minSqDist α' x)) :=
    lt_of_lt_of_le hPU_pos (measure_mono hsub)
  have hpos : 0 < ∫ x : E, (minSqDist α x - minSqDist α' x) ∂P :=
    (integral_pos_iff_support_of_nonneg_ae hnonneg hint).mpr hsupp_pos
  rw [integral_sub (integrable_minSqDist hP2 α) (integrable_minSqDist hP2 α')] at hpos
  exact sub_pos.mp hpos

private lemma strict_ball_insert {E : Type*} [NormedAddCommGroup E]
    {α α' : Finset E} (hα_ne : α.Nonempty) {y : E} (hyα : y ∉ α) (hyα' : y ∈ α') :
    let d := (α.image (fun c ↦ ‖y - c‖)).min' (hα_ne.image _)
    0 < d ∧ ∀ x ∈ Metric.ball y (d / 3), minSqDist α' x < minSqDist α x := by
  intro d
  have hd_pos : 0 < d := by
    rw [Finset.lt_min'_iff]
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun hcy ↦ hyα (hcy ▸ hc))
  refine ⟨hd_pos, fun x hxU ↦ ?_⟩
  have hxy : ‖x - y‖ < d / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hxU
  have hleft : minSqDist α' x < (d / 3) ^ 2 := by
    calc
      minSqDist α' x ≤ ‖x - y‖ ^ 2 := minSqDist_le hyα' x
      _ < (d / 3) ^ 2 := pow_lt_pow_left₀ hxy (norm_nonneg _) (by decide)
  obtain ⟨c, hcα, hmin⟩ := exists_mem_minSqDist_eq hα_ne x
  have hdc : d ≤ ‖y - c‖ := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hcα)
  have hxc : 2 * d / 3 ≤ ‖x - c‖ := by
    have htri : ‖y - c‖ ≤ ‖y - x‖ + ‖x - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - c)
    rw [norm_sub_rev y x] at htri
    linarith
  have hright : (2 * d / 3) ^ 2 ≤ minSqDist α x := by
    rw [hmin]
    exact pow_le_pow_left₀ (by positivity) hxc 2
  have hlt_sq : (d / 3) ^ 2 < (2 * d / 3) ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
  linarith

/-- Every Voronoi cell of an optimal $n$-means for a Borel probability measure with infinite
support and finite second moment has strictly positive measure (`\label{prop0}(i)`,
general normed-space form). -/
theorem voronoi_measure_pos_of_inner {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (hsupp : P.support.Infinite)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {a : E} (ha : a ∈ α) :
    0 < P (Metric.voronoiCell (α : Set E) a) := by
  classical
  by_contra hzero
  rw [not_lt, nonpos_iff_eq_zero] at hzero
  obtain ⟨y, hy_supp, hyα⟩ := (hsupp.sdiff α.finite_toSet).nonempty
  have hα_ne : α.Nonempty := ⟨a, ha⟩
  let d := (α.image (fun c ↦ ‖y - c‖)).min' (hα_ne.image _)
  let α' := insert y (α.erase a)
  have hball := strict_ball_insert hα_ne hyα (Finset.mem_insert_self y (α.erase a))
  have hα'_card1 : 1 ≤ α'.card := Finset.one_le_card.mpr ⟨y, Finset.mem_insert_self _ _⟩
  have hα'_cardn : α'.card ≤ n := by
    calc
      α'.card ≤ (α.erase a).card + 1 := Finset.card_insert_le _ _
      _ = α.card := Finset.card_erase_add_one ha
      _ ≤ n := hopt.2.1
  have hle_ae : ∀ᵐ x ∂P, minSqDist α' x ≤ minSqDist α x := by
    have hV_null : ∀ᵐ x ∂P, x ∉ Metric.voronoiCell (α : Set E) a := by
      simp only [ae_iff, not_not]
      exact hzero
    filter_upwards [hV_null] with x hxV
    rw [Metric.mem_voronoiCell_iff, not_forall] at hxV
    obtain ⟨b, hb⟩ := hxV
    rw [not_forall] at hb
    obtain ⟨hbα, hdist⟩ := hb
    rw [not_le] at hdist
    have hba : b ≠ a := fun h ↦ by subst h; exact lt_irrefl _ hdist
    have hbα' : b ∈ α' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hba, hbα⟩)
    obtain ⟨c, hcα, hmin⟩ := exists_mem_minSqDist_eq hα_ne x
    rw [hmin]
    by_cases hca : c = a
    · subst hca
      calc
        minSqDist α' x ≤ ‖x - b‖ ^ 2 := minSqDist_le hbα' x
        _ ≤ ‖x - c‖ ^ 2 := by
          rw [← dist_eq_norm x b, ← dist_eq_norm x c]
          exact pow_le_pow_left₀ dist_nonneg hdist.le 2
    · have hcα' : c ∈ α' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hca, hcα⟩)
      exact minSqDist_le hcα' x
  have hlt_int := distortionError_lt_of_ae_le_of_ball hP2 hle_ae hy_supp
    (div_pos hball.1 (by norm_num)) hball.2
  exact not_lt.mpr (hopt.le_distortionError hα'_card1 hα'_cardn) hlt_int

/-- Every Voronoi cell of an optimal $n$-means on $\mathbb{R}^d$ has strictly positive measure
(`\label{prop0}(i)`). -/
theorem voronoi_measure_pos {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalQuantizer P n α) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    0 < P (Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a) :=
  voronoi_measure_pos_of_inner hP2 hsupp hopt ha

/-- Any optimal $n$-means ($n \ge 1$) for a Borel probability measure with infinite support and
finite second moment has cardinality exactly $n$ (general normed-space form). -/
theorem card_eq_of_isOptimalQuantizer_of_inner {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure E} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : E → E) 2 P) (hsupp : P.support.Infinite)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α) :
    α.card = n := by
  classical
  by_contra hne
  have hlt : α.card < n := lt_of_le_of_ne hopt.2.1 hne
  have hα_ne : α.Nonempty := Finset.card_pos.mp hopt.1
  obtain ⟨y, hy_supp, hyα⟩ := (hsupp.sdiff α.finite_toSet).nonempty
  let α' := insert y α
  have hball := strict_ball_insert hα_ne hyα (Finset.mem_insert_self y α)
  have hα'_card1 : 1 ≤ α'.card := Finset.one_le_card.mpr ⟨y, Finset.mem_insert_self _ _⟩
  have hα'_cardn : α'.card ≤ n := by
    rw [Finset.card_insert_of_notMem hyα]
    exact hlt
  have hle_ae : ∀ᵐ x ∂P, minSqDist α' x ≤ minSqDist α x := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    obtain ⟨c, hcα, hmin⟩ := exists_mem_minSqDist_eq hα_ne x
    rw [hmin]
    exact minSqDist_le (Finset.mem_insert_of_mem hcα) x
  have hlt_int := distortionError_lt_of_ae_le_of_ball hP2 hle_ae hy_supp
    (div_pos hball.1 (by norm_num)) hball.2
  exact not_lt.mpr (hopt.le_distortionError hα'_card1 hα'_cardn) hlt_int

/-- Any optimal $n$-means ($n \ge 1$) on $\mathbb{R}^d$ for a Borel probability measure with
infinite support and finite second moment has cardinality exactly $n$ (Section 1, L212). -/
theorem card_eq_of_isOptimalQuantizer {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalQuantizer P n α) :
    α.card = n :=
  card_eq_of_isOptimalQuantizer_of_inner hP2 hsupp hopt

private lemma setIntegral_sub_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
    {P : Measure E} {V : Set E} (hPV : P V ≠ ∞)
    (hint_id : IntegrableOn (fun x : E ↦ x) V P)
    (hint_sq : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2) V P) (w : E) :
    ∫ x in V, ‖x - w‖ ^ 2 ∂P =
      (∫ x in V, ‖x‖ ^ 2 ∂P) - 2 * ⟪w, ∫ x in V, x ∂P⟫ + P.real V * ‖w‖ ^ 2 := by
  have hint_in : IntegrableOn (fun x : E ↦ 2 * ⟪w, x⟫) V P :=
    ((innerSL ℝ w).integrable_comp hint_id).const_mul 2
  have hsub : IntegrableOn (fun x : E ↦ ‖x‖ ^ 2 - 2 * ⟪w, x⟫) V P := hint_sq.sub hint_in
  have hexp : (fun x : E ↦ ‖x - w‖ ^ 2) = fun x ↦ (‖x‖ ^ 2 - 2 * ⟪w, x⟫) + ‖w‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real, real_inner_comm x w]
  rw [hexp, integral_add hsub (integrableOn_const hPV), integral_sub hint_sq hint_in,
    integral_const_mul, integral_inner hint_id w, integral_const, smul_eq_mul]
  simp [Measure.real]

private lemma centroid_eq_of_partition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {Q : ↥α → Set E} (hQ_meas : ∀ c, MeasurableSet (Q c))
    (hQ_sub : ∀ c, Q c ⊆ Metric.voronoiCell (α : Set E) c.1)
    (hQ_univ : (⋃ c : ↥α, Q c) = Set.univ)
    (c : ↥α) (hc_pos : 0 < P (Q c)) :
    ∫ x in Q c, x ∂P = P.real (Q c) • c.1 := by
  classical
  let V := Q c
  have hV_meas : MeasurableSet V := hQ_meas c
  have hPV_ne_zero : P V ≠ 0 := hc_pos.ne'
  have hPV_ne_top : P V ≠ ∞ := measure_ne_top P V
  let m : ℝ := P.real V
  have hm_pos : 0 < m := ENNReal.toReal_pos hPV_ne_zero hPV_ne_top
  set z : E := m⁻¹ • ∫ x in V, x ∂P with hz_def
  have hmz : m • z = ∫ x in V, x ∂P := by
    rw [hz_def, smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hint_id : Integrable (fun x : E ↦ x) P := hP2.integrable one_le_two
  have hint_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P := hP2.norm.integrable_sq
  have hparallel :
      ∫ x in V, ‖x - c.1‖ ^ 2 ∂P = (∫ x in V, ‖x - z‖ ^ 2 ∂P) + m * ‖z - c.1‖ ^ 2 := by
    have h1 := setIntegral_sub_norm_sq hPV_ne_top hint_id.integrableOn hint_sq.integrableOn c.1
    have h2 := setIntegral_sub_norm_sq hPV_ne_top hint_id.integrableOn hint_sq.integrableOn z
    rw [← hmz, real_inner_smul_right] at h1
    rw [← hmz, real_inner_smul_right, real_inner_self_eq_norm_sq] at h2
    have hnorm : ‖z - c.1‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪c.1, z⟫ + ‖c.1‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm z c.1]
    change ∫ x in V, ‖x - c.1‖ ^ 2 ∂P =
        (∫ x in V, ‖x‖ ^ 2 ∂P) - 2 * (m * ⟪c.1, z⟫) + m * ‖c.1‖ ^ 2 at h1
    change ∫ x in V, ‖x - z‖ ^ 2 ∂P =
        (∫ x in V, ‖x‖ ^ 2 ∂P) - 2 * (m * ‖z‖ ^ 2) + m * ‖z‖ ^ 2 at h2
    rw [h1, h2, hnorm]
    ring
  let α' := insert z (α.erase c.1)
  have hα'_card1 : 1 ≤ α'.card := Finset.one_le_card.mpr ⟨z, Finset.mem_insert_self _ _⟩
  have hα'_cardn : α'.card ≤ n := by
    calc
      α'.card ≤ (α.erase c.1).card + 1 := Finset.card_insert_le _ _
      _ = α.card := Finset.card_erase_add_one c.2
      _ ≤ n := hopt.2.1
  have h_on_V : ∫ x in V, minSqDist α' x ∂P ≤ ∫ x in V, ‖x - z‖ ^ 2 ∂P := by
    have hint_z : IntegrableOn (fun x : E ↦ ‖x - z‖ ^ 2) V P := by
      have hexp : (fun x : E ↦ ‖x - z‖ ^ 2) = fun x ↦ (‖x‖ ^ 2 - 2 * ⟪z, x⟫) + ‖z‖ ^ 2 := by
        ext x
        rw [norm_sub_sq_real, real_inner_comm x z]
      rw [hexp]
      exact (hint_sq.integrableOn.sub
        (((innerSL ℝ z).integrable_comp hint_id.integrableOn).const_mul 2)).add
        (integrableOn_const hPV_ne_top)
    refine setIntegral_mono_on (integrable_minSqDist hP2 α').integrableOn hint_z hV_meas
      fun x _ ↦ minSqDist_le (Finset.mem_insert_self _ _) x
  have h_on_Vc : ∫ x in Vᶜ, minSqDist α' x ∂P ≤ ∫ x in Vᶜ, minSqDist α x ∂P := by
    refine setIntegral_mono_on (integrable_minSqDist hP2 α').integrableOn
      (integrable_minSqDist hP2 α).integrableOn hV_meas.compl fun x hxVc ↦ ?_
    have hx_univ : x ∈ ⋃ d : ↥α, Q d := by rw [hQ_univ]; trivial
    obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx_univ
    have hdc : d ≠ c := fun h ↦ hxVc (by subst h; exact hd)
    have hdc' : d.1 ≠ c.1 := fun h ↦ hdc (Subtype.ext h)
    have hdα' : d.1 ∈ α' := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hdc', d.2⟩)
    rw [minSqDist_eq_of_mem_voronoiCell d.2 (hQ_sub d hd)]
    exact minSqDist_le hdα' x
  have hV_eq : ∫ x in V, minSqDist α x ∂P = ∫ x in V, ‖x - c.1‖ ^ 2 ∂P :=
    setIntegral_congr_fun hV_meas fun x hxV ↦ minSqDist_eq_of_mem_voronoiCell c.2 (hQ_sub c hxV)
  have hsplit' := integral_add_compl hV_meas (integrable_minSqDist hP2 α')
  have hsplit := integral_add_compl hV_meas (integrable_minSqDist hP2 α)
  have hopt_le : distortionError P α ≤ distortionError P α' :=
    hopt.le_distortionError hα'_card1 hα'_cardn
  have hsq_nonpos : m * ‖z - c.1‖ ^ 2 ≤ 0 := by
    rw [distortionError_def, distortionError_def] at hopt_le
    linarith [hsplit', hsplit, h_on_V, h_on_Vc, hV_eq, hparallel, hopt_le]
  have hzc0 : ‖z - c.1‖ = 0 := by
    by_contra hne
    have hpos : 0 < m * ‖z - c.1‖ ^ 2 := mul_pos hm_pos (sq_pos_of_ne_zero hne)
    linarith
  have hzc : z = c.1 := sub_eq_zero.mp (norm_eq_zero.mp hzc0)
  rw [← hmz, hzc]

private lemma voronoi_inter_measure_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {a b : E} (ha : a ∈ α) (hb : b ∈ α) (hab : a ≠ b) :
    P (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) = 0 := by
  classical
  let V : E → Set E := fun x ↦ Metric.voronoiCell (α : Set E) x
  let B : Set E := V a ∩ V b
  by_contra hne0
  have hPB_pos : 0 < P B := pos_iff_ne_zero.mpr hne0
  have hPB_real_pos : 0 < P.real B := ENNReal.toReal_pos hne0 (measure_ne_top P B)
  let S : Finset E := (α.erase a).erase b
  let e := Fintype.equivFin S
  let Q₀ : Fin (Fintype.card S) → Set E := fun i ↦
    (V (e.symm i).1 \ (V a ∪ V b)) \
      ⋃ j : {j : Fin (Fintype.card S) // j < i}, V (e.symm j.1).1
  let Q₁ : ↥α → Set E := fun c ↦
    if c.1 = a then V a
    else if c.1 = b then V b \ V a
    else if hc : c.1 ∈ S then Q₀ (e ⟨c.1, hc⟩)
    else ∅
  let Q₂ : ↥α → Set E := fun c ↦
    if c.1 = a then V a \ V b
    else if c.1 = b then V b
    else if hc : c.1 ∈ S then Q₀ (e ⟨c.1, hc⟩)
    else ∅
  have hV_meas : ∀ x, MeasurableSet (V x) := fun x ↦
    (Metric.isClosed_voronoiCell (α : Set E) x).measurableSet
  have hQ₀_meas : ∀ i, MeasurableSet (Q₀ i) := fun i ↦
    ((hV_meas _).diff ((hV_meas a).union (hV_meas b))).diff
      (MeasurableSet.iUnion fun j ↦ hV_meas _)
  have hQ₁_meas : ∀ c, MeasurableSet (Q₁ c) := fun c ↦ by
    dsimp only [Q₁]
    split_ifs
    exacts [hV_meas a, (hV_meas b).diff (hV_meas a), hQ₀_meas _, MeasurableSet.empty]
  have hQ₂_meas : ∀ c, MeasurableSet (Q₂ c) := fun c ↦ by
    dsimp only [Q₂]
    split_ifs
    exacts [(hV_meas a).diff (hV_meas b), hV_meas b, hQ₀_meas _, MeasurableSet.empty]
  have hQ₁_sub : ∀ c, Q₁ c ⊆ V c.1 := fun c ↦ by
    dsimp only [Q₁]
    split_ifs with h1 h2 hc
    · rw [h1]
    · rw [h2]; exact Set.sdiff_subset
    · intro x hx
      simpa using hx.1.1
    · exact Set.empty_subset _
  have hQ₂_sub : ∀ c, Q₂ c ⊆ V c.1 := fun c ↦ by
    dsimp only [Q₂]
    split_ifs with h1 h2 hc
    · rw [h1]; exact Set.sdiff_subset
    · rw [h2]
    · intro x hx
      simpa using hx.1.1
    · exact Set.empty_subset _
  have hQ₀_cover : ∀ x, x ∉ V a ∪ V b → ∃ i, x ∈ Q₀ i := by
    intro x hxab
    have hx_cov : x ∈ ⋃ z ∈ (α : Set E), V z := by
      rw [Metric.iUnion_voronoiCell_of_finite α.finite_toSet ⟨a, ha⟩]
      trivial
    simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hx_cov
    obtain ⟨z, hzα, hxz⟩ := hx_cov
    have hza : z ≠ a := fun h ↦ hxab (Or.inl (h ▸ hxz))
    have hzb : z ≠ b := fun h ↦ hxab (Or.inr (h ▸ hxz))
    have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzα⟩⟩
    let T : Finset (Fin (Fintype.card S)) := Finset.univ.filter fun i ↦ x ∈ V (e.symm i).1
    have hT_ne : T.Nonempty := ⟨e ⟨z, hzS⟩, by
      simp only [T, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
      exact hxz⟩
    let i₀ := T.min' hT_ne
    have hi₀ : i₀ ∈ T := Finset.min'_mem T hT_ne
    refine ⟨i₀, ⟨(Finset.mem_filter.mp hi₀).2, hxab⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro j hxj
    exact not_lt.mpr (Finset.min'_le T j.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)) j.2
  have hQ₁_univ : (⋃ c : ↥α, Q₁ c) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxa : x ∈ V a
    · exact ⟨⟨a, ha⟩, by simp [Q₁, hxa]⟩
    · by_cases hxb : x ∈ V b
      · exact ⟨⟨b, hb⟩, by simp [Q₁, hab.symm, hxb, hxa]⟩
      · obtain ⟨i, hxi⟩ := hQ₀_cover x (fun h ↦ h.elim hxa hxb)
        let z := (e.symm i).1
        have hzS : z ∈ S := (e.symm i).2
        have hzα : z ∈ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS).2).2
        have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS).2).1
        have hzb : z ≠ b := (Finset.mem_erase.mp hzS).1
        have he_eq : e ⟨z, hzS⟩ = i := by simp [z]
        refine ⟨⟨z, hzα⟩, ?_⟩
        dsimp only [Q₁]
        rw [ite_eq_right hza, ite_eq_right hzb, dite_eq_left hzS, he_eq]
        exact hxi
  have hQ₂_univ : (⋃ c : ↥α, Q₂ c) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxb : x ∈ V b
    · exact ⟨⟨b, hb⟩, by simp [Q₂, hab.symm, hxb]⟩
    · by_cases hxa : x ∈ V a
      · exact ⟨⟨a, ha⟩, by simp [Q₂, hxa, hxb]⟩
      · obtain ⟨i, hxi⟩ := hQ₀_cover x (fun h ↦ h.elim hxa hxb)
        let z := (e.symm i).1
        have hzS : z ∈ S := (e.symm i).2
        have hzα : z ∈ α := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS).2).2
        have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS).2).1
        have hzb : z ≠ b := (Finset.mem_erase.mp hzS).1
        have he_eq : e ⟨z, hzS⟩ = i := by simp [z]
        refine ⟨⟨z, hzα⟩, ?_⟩
        dsimp only [Q₂]
        rw [ite_eq_right hza, ite_eq_right hzb, dite_eq_left hzS, he_eq]
        exact hxi
  have hQ₁_a : Q₁ ⟨a, ha⟩ = V a := by simp [Q₁]
  have hQ₂_a : Q₂ ⟨a, ha⟩ = V a \ V b := by simp [Q₂]
  have hQ₁_b : Q₁ ⟨b, hb⟩ = V b \ V a := by simp [Q₁, hab.symm]
  have hQ₂_b : Q₂ ⟨b, hb⟩ = V b := by simp [Q₂, hab.symm]
  have hVa_eq : V a = (V a \ V b) ∪ B := by
    ext x; simp only [B, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hVb_eq : V b = (V b \ V a) ∪ B := by
    ext x; simp only [B, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  have hdisj_aB : Disjoint (V a \ V b) B :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hdisj_bB : Disjoint (V b \ V a) B :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
  have hB_meas : MeasurableSet B := (hV_meas a).inter (hV_meas b)
  have hint_id : Integrable (fun x : E ↦ x) P := hP2.integrable one_le_two
  have h1a : ∫ x in Q₁ ⟨a, ha⟩, x ∂P = P.real (Q₁ ⟨a, ha⟩) • a :=
    centroid_eq_of_partition hP2 hopt hQ₁_meas hQ₁_sub hQ₁_univ ⟨a, ha⟩
      (lt_of_lt_of_le hPB_pos (measure_mono (hQ₁_a ▸ Set.inter_subset_left)))
  have h2b : ∫ x in Q₂ ⟨b, hb⟩, x ∂P = P.real (Q₂ ⟨b, hb⟩) • b :=
    centroid_eq_of_partition hP2 hopt hQ₂_meas hQ₂_sub hQ₂_univ ⟨b, hb⟩
      (lt_of_lt_of_le hPB_pos (measure_mono (hQ₂_b ▸ Set.inter_subset_right)))
  have hBa : ∫ x in B, x ∂P = P.real B • a := by
    by_cases hpos : 0 < P (Q₂ ⟨a, ha⟩)
    · have h2a := centroid_eq_of_partition hP2 hopt hQ₂_meas hQ₂_sub hQ₂_univ ⟨a, ha⟩ hpos
      have hm_add : P.real (V a) = P.real (V a \ V b) + P.real B := by
        have h := measure_union (μ := P) hdisj_aB hB_meas
        rw [← hVa_eq] at h
        simp only [Measure.real, h]
        exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      have hi_add : ∫ x in V a, x ∂P = (∫ x in V a \ V b, x ∂P) + ∫ x in B, x ∂P := by
        rw [← setIntegral_union hdisj_aB hB_meas hint_id.integrableOn hint_id.integrableOn,
          ← hVa_eq]
      rw [hQ₁_a] at h1a
      rw [hQ₂_a] at h2a
      rw [h1a, h2a, hm_add, add_smul] at hi_add
      exact (add_left_cancel hi_add).symm
    · have hnull : P (V a \ V b) = 0 := by
        rw [← hQ₂_a]
        exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      have hm_eq : P.real (V a) = P.real B := by
        have h := measure_union (μ := P) hdisj_aB hB_meas
        rw [← hVa_eq, hnull, zero_add] at h
        simp [Measure.real, h]
      have hi_eq : ∫ x in V a, x ∂P = ∫ x in B, x ∂P := by
        have hi := setIntegral_union hdisj_aB hB_meas hint_id.integrableOn hint_id.integrableOn
        rw [← hVa_eq, setIntegral_measure_zero (fun x : E ↦ x) hnull, zero_add] at hi
        exact hi
      rw [hQ₁_a, hm_eq] at h1a
      exact hi_eq.symm.trans h1a
  have hBb : ∫ x in B, x ∂P = P.real B • b := by
    by_cases hpos : 0 < P (Q₁ ⟨b, hb⟩)
    · have h1b := centroid_eq_of_partition hP2 hopt hQ₁_meas hQ₁_sub hQ₁_univ ⟨b, hb⟩ hpos
      have hm_add : P.real (V b) = P.real (V b \ V a) + P.real B := by
        have h := measure_union (μ := P) hdisj_bB hB_meas
        rw [← hVb_eq] at h
        simp only [Measure.real, h]
        exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
      have hi_add : ∫ x in V b, x ∂P = (∫ x in V b \ V a, x ∂P) + ∫ x in B, x ∂P := by
        rw [← setIntegral_union hdisj_bB hB_meas hint_id.integrableOn hint_id.integrableOn,
          ← hVb_eq]
      rw [hQ₂_b] at h2b
      rw [hQ₁_b] at h1b
      rw [h2b, h1b, hm_add, add_smul] at hi_add
      exact (add_left_cancel hi_add).symm
    · have hnull : P (V b \ V a) = 0 := by
        rw [← hQ₁_b]
        exact nonpos_iff_eq_zero.mp (not_lt.mp hpos)
      have hm_eq : P.real (V b) = P.real B := by
        have h := measure_union (μ := P) hdisj_bB hB_meas
        rw [← hVb_eq, hnull, zero_add] at h
        simp [Measure.real, h]
      have hi_eq : ∫ x in V b, x ∂P = ∫ x in B, x ∂P := by
        have hi := setIntegral_union hdisj_bB hB_meas hint_id.integrableOn hint_id.integrableOn
        rw [← hVb_eq, setIntegral_measure_zero (fun x : E ↦ x) hnull, zero_add] at hi
        exact hi
      rw [hQ₂_b, hm_eq] at h2b
      exact hi_eq.symm.trans h2b
  exact hab ((smul_right_inj hPB_real_pos.ne').mp (hBa.symm.trans hBb))

/-- The boundary (frontier) of any Voronoi cell of an optimal $n$-means for a Borel probability
measure with finite second moment has zero measure (`\label{prop0}(ii)`,
inner-product space form). -/
theorem voronoi_frontier_measure_zero_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {a : E} (ha : a ∈ α) :
    P (frontier (Metric.voronoiCell (α : Set E) a)) = 0 := by
  classical
  have hfront_sub : frontier (Metric.voronoiCell (α : Set E) a) ⊆
      ⋃ b ∈ α.erase a,
        (Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) := by
    intro x hx
    rw [(Metric.isClosed_voronoiCell (α : Set E) a).frontier_eq] at hx
    have hx_not_open : x ∉ Metric.openVoronoiCell (α : Set E) a := fun hxo ↦
      hx.2 (interior_maximal (Metric.openVoronoiCell_subset_voronoiCell (α : Set E) a)
        (Metric.isOpen_openVoronoiCell_of_finite α.finite_toSet a) hxo)
    rw [Metric.mem_openVoronoiCell_iff] at hx_not_open
    push Not at hx_not_open
    obtain ⟨b, hbα, hba, hle⟩ := hx_not_open
    have hx_a : dist x a ≤ dist x b := (Metric.mem_voronoiCell_iff.mp hx.1) b hbα
    have heq : dist x b = dist x a := le_antisymm hle hx_a
    have hx_b : x ∈ Metric.voronoiCell (α : Set E) b := by
      rw [Metric.mem_voronoiCell_iff]
      intro z hz
      rw [heq]
      exact (Metric.mem_voronoiCell_iff.mp hx.1) z hz
    exact Set.mem_biUnion (Finset.mem_erase.mpr ⟨hba, hbα⟩) ⟨hx.1, hx_b⟩
  refine measure_mono_null hfront_sub ?_
  change P (⋃ b ∈ ((α.erase a : Finset E) : Set E),
    Metric.voronoiCell (α : Set E) a ∩ Metric.voronoiCell (α : Set E) b) = 0
  rw [measure_biUnion_null_iff (α.erase a).countable_toSet]
  intro b hb
  have hb_er := Finset.mem_erase.mp hb
  exact voronoi_inter_measure_zero hP2 hopt ha hb_er.2 hb_er.1.symm

/-- The boundary (frontier) of every Voronoi cell of an optimal $n$-means on $\mathbb{R}^d$
has zero measure (`\label{prop0}(ii)`). -/
theorem voronoi_frontier_measure_zero {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))} (hopt : IsOptimalQuantizer P n α)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    P (frontier (Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a)) = 0 :=
  voronoi_frontier_measure_zero_of_inner hP2 hopt ha

/-- Centroid condition (`\label{prop0}(iii)`): each point $a \in \alpha$ of an optimal set of
$n$-means equals the conditional expectation $\mathbb{E}[X \mid X \in M(a \mid \alpha)]$
(inner-product space form). -/
theorem optimal_quantizer_centroid_of_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure E} [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset E} (hopt : IsOptimalQuantizer P n α)
    {a : E} (ha : a ∈ α) :
    a = ∫ x, x ∂(P[|Metric.voronoiCell (α : Set E) a]) := by
  classical
  let V : E → Set E := fun x ↦ Metric.voronoiCell (α : Set E) x
  have hPV_pos : 0 < P (V a) := voronoi_measure_pos_of_inner hP2 hsupp hopt ha
  have hm_pos : 0 < P.real (V a) := ENNReal.toReal_pos hPV_pos.ne' (measure_ne_top _ _)
  let S : Finset E := α.erase a
  let e := Fintype.equivFin S
  let Q₀ : Fin (Fintype.card S) → Set E := fun i ↦
    (V (e.symm i).1 \ V a) \
      ⋃ j : {j : Fin (Fintype.card S) // j < i}, V (e.symm j.1).1
  let Q : ↥α → Set E := fun c ↦
    if c.1 = a then V a
    else if hc : c.1 ∈ S then Q₀ (e ⟨c.1, hc⟩)
    else ∅
  have hV_meas : ∀ x, MeasurableSet (V x) := fun x ↦
    (Metric.isClosed_voronoiCell (α : Set E) x).measurableSet
  have hQ₀_meas : ∀ i, MeasurableSet (Q₀ i) := fun i ↦
    ((hV_meas _).diff (hV_meas a)).diff (MeasurableSet.iUnion fun j ↦ hV_meas _)
  have hQ_meas : ∀ c, MeasurableSet (Q c) := fun c ↦ by
    dsimp only [Q]
    split_ifs
    exacts [hV_meas a, hQ₀_meas _, MeasurableSet.empty]
  have hQ_sub : ∀ c, Q c ⊆ V c.1 := fun c ↦ by
    dsimp only [Q]
    split_ifs with h1 hc
    · rw [h1]
    · intro x hx
      simpa using hx.1.1
    · exact Set.empty_subset _
  have hQ_univ : (⋃ c : ↥α, Q c) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hxa : x ∈ V a
    · exact ⟨⟨a, ha⟩, by simp [Q, hxa]⟩
    · have hx_cov : x ∈ ⋃ z ∈ (α : Set E), V z := by
        rw [Metric.iUnion_voronoiCell_of_finite α.finite_toSet ⟨a, ha⟩]
        trivial
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hx_cov
      obtain ⟨z, hzα, hxz⟩ := hx_cov
      have hza : z ≠ a := fun h ↦ hxa (h ▸ hxz)
      have hzS : z ∈ S := Finset.mem_erase.mpr ⟨hza, hzα⟩
      let T : Finset (Fin (Fintype.card S)) := Finset.univ.filter fun i ↦ x ∈ V (e.symm i).1
      have hT_ne : T.Nonempty := ⟨e ⟨z, hzS⟩, by
        simp only [T, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
        exact hxz⟩
      let i₀ := T.min' hT_ne
      have hi₀ := Finset.min'_mem T hT_ne
      let w := (e.symm i₀).1
      have hwS : w ∈ S := (e.symm i₀).2
      have hwa : w ≠ a := (Finset.mem_erase.mp hwS).1
      have hwα : w ∈ α := (Finset.mem_erase.mp hwS).2
      have hw_eq : e ⟨w, hwS⟩ = i₀ := by simp [w]
      refine ⟨⟨w, hwα⟩, ?_⟩
      dsimp only [Q]
      rw [ite_eq_right hwa, dite_eq_left hwS, hw_eq]
      refine ⟨⟨(Finset.mem_filter.mp hi₀).2, hxa⟩, ?_⟩
      simp only [Set.mem_iUnion, not_exists]
      intro j hxj
      exact not_lt.mpr (Finset.min'_le T j.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩)) j.2
  have hQa : Q ⟨a, ha⟩ = V a := by simp [Q]
  have hcent := centroid_eq_of_partition hP2 hopt hQ_meas hQ_sub hQ_univ ⟨a, ha⟩
    (hQa ▸ hPV_pos)
  rw [hQa] at hcent
  dsimp only [V] at hcent hm_pos
  rw [ProbabilityTheory.cond, integral_smul_measure, hcent, smul_smul,
    ENNReal.toReal_inv]
  change a = ((P (Metric.voronoiCell (↑α) a)).toReal⁻¹ * P.real (Metric.voronoiCell (↑α) a)) • a
  rw [← Measure.real, inv_mul_cancel₀ hm_pos.ne', one_smul]

/-- Centroid condition (`\label{prop0}(iii)`): each point $a \in \alpha$ of an optimal set of
$n$-means on $\mathbb{R}^d$ equals the conditional expectation
$\mathbb{E}[X \mid X \in M(a \mid \alpha)]$. -/
theorem optimal_quantizer_centroid {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))] [BorelSpace (EuclideanSpace ℝ (Fin d))]
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 P)
    (hsupp : P.support.Infinite) {n : ℕ} {α : Finset (EuclideanSpace ℝ (Fin d))}
    (hopt : IsOptimalQuantizer P n α) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ α) :
    a = ∫ x, x ∂(P[|Metric.voronoiCell (α : Set (EuclideanSpace ℝ (Fin d))) a]) :=
  optimal_quantizer_centroid_of_inner hP2 hsupp hopt ha

/-- Existence of an optimal set of $n$-means contained in $[u, v]$ for any probability measure
supported on a compact interval $[u, v]$ ($u \le v$, $n \ge 1$). -/
theorem exists_isOptimalQuantizer_of_support_Icc {P : Measure ℝ} [IsProbabilityMeasure P]
    {u v : ℝ} (huv : u ≤ v) (hsupp : P (Icc u v)ᶜ = 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α : Finset ℝ, IsOptimalQuantizer P n α ∧ ∀ a ∈ α, a ∈ Icc u v := by
  classical
  have hP2 : MemLp (id : ℝ → ℝ) 2 P := by
    refine MemLp.of_bound aestronglyMeasurable_id (max |u| |v|) ?_
    have hae : ∀ᵐ x ∂P, x ∈ Icc u v := ae_iff.mpr hsupp
    filter_upwards [hae] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_abs u, le_max_left |u| |v|, hx.1],
      by linarith [le_abs_self v, le_max_right |u| |v|, hx.2]⟩
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc u v
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ ↦ u, fun _ _ ↦ left_mem_Icc.mpr huv⟩
  let Φ : (Fin n → ℝ) → ℝ := fun f ↦ distortionError P (Finset.univ.image f)
  have hΦ_cont : ContinuousOn Φ K := by
    rw [Metric.continuousOn_iff]
    intro f hf ε hε
    let M := 4 * (max |u| |v| + 1)
    have hM_pos : 0 < M := by positivity
    refine ⟨ε / M, div_pos hε hM_pos, fun g hg hdist ↦ ?_⟩
    have hpoint : ∀ x ∈ Icc u v,
        |minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x| ≤
          M * dist g f := by
      intro x hx
      have hn0 : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have hbd : ∀ i : Fin n, |(x - g i) ^ 2 - (x - f i) ^ 2| ≤ M * dist g f := by
        intro i
        have hgi : g i ∈ Icc u v := hg i (Set.mem_univ _)
        have hfi : f i ∈ Icc u v := hf i (Set.mem_univ _)
        have hx_abs : |x| ≤ max |u| |v| := abs_le.mpr
          ⟨by linarith [neg_abs_le u, le_max_left |u| |v|, hx.1],
            by linarith [le_abs_self v, le_max_right |u| |v|, hx.2]⟩
        have hg_abs : |g i| ≤ max |u| |v| := abs_le.mpr
          ⟨by linarith [neg_abs_le u, le_max_left |u| |v|, hgi.1],
            by linarith [le_abs_self v, le_max_right |u| |v|, hgi.2]⟩
        have hf_abs : |f i| ≤ max |u| |v| := abs_le.mpr
          ⟨by linarith [neg_abs_le u, le_max_left |u| |v|, hfi.1],
            by linarith [le_abs_self v, le_max_right |u| |v|, hfi.2]⟩
        have hfac : (x - g i) ^ 2 - (x - f i) ^ 2 = (2 * x - g i - f i) * (f i - g i) := by
          ring
        rw [hfac, abs_mul]
        have h1 : |2 * x - g i - f i| ≤ M := by
          have ha : |2 * x - g i - f i| ≤ |2 * x - g i| + |f i| := abs_sub _ _
          have hb : |2 * x - g i| ≤ |2 * x| + |g i| := abs_sub _ _
          have hc : |2 * x| = 2 * |x| := by
            rw [abs_mul, abs_of_pos two_pos]
          linarith
        have h2 : |f i - g i| ≤ dist g f := by
          rw [abs_sub_comm]
          simpa [Real.dist_eq] using dist_le_pi_dist g f i
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      have h1 : minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x ≤
          M * dist g f := by
        obtain ⟨y, hy, hmin⟩ := exists_mem_minSqDist_eq (hn0.image f) x
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        rw [hmin, Real.norm_eq_abs, sq_abs]
        have hle := minSqDist_le (Finset.mem_image_of_mem g (Finset.mem_univ i)) x
        rw [Real.norm_eq_abs, sq_abs] at hle
        linarith [(abs_le.mp (hbd i)).2]
      have h2 : minSqDist (Finset.univ.image f) x - minSqDist (Finset.univ.image g) x ≤
          M * dist g f := by
        obtain ⟨y, hy, hmin⟩ := exists_mem_minSqDist_eq (hn0.image g) x
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
        rw [hmin, Real.norm_eq_abs, sq_abs]
        have hle := minSqDist_le (Finset.mem_image_of_mem f (Finset.mem_univ i)) x
        rw [Real.norm_eq_abs, sq_abs] at hle
        linarith [(abs_le.mp (hbd i)).1]
      exact abs_le.mpr ⟨by linarith, h1⟩
    have hae_bound : ∀ᵐ x ∂P,
        ‖minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x‖ ≤
          M * dist g f := by
      filter_upwards [ae_iff.mpr hsupp] with x hx
      rw [Real.norm_eq_abs]
      exact hpoint x hx
    have hint_diff : Integrable
        (fun x ↦ minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x) P :=
      (integrable_minSqDist hP2 _).sub (integrable_minSqDist hP2 _)
    calc
      dist (Φ g) (Φ f) = |Φ g - Φ f| := Real.dist_eq _ _
      _ = |∫ x, (minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x) ∂P| := by
        simp only [Φ, distortionError_def,
          ← integral_sub (integrable_minSqDist hP2 _) (integrable_minSqDist hP2 _)]
      _ ≤ ∫ x, ‖minSqDist (Finset.univ.image g) x - minSqDist (Finset.univ.image f) x‖ ∂P := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, M * dist g f ∂P :=
        integral_mono_ae hint_diff.norm (integrable_const _) hae_bound
      _ = M * dist g f := by simp [Measure.real]
      _ < M * (ε / M) := mul_lt_mul_of_pos_left hdist hM_pos
      _ = ε := mul_div_cancel₀ ε hM_pos.ne'
  obtain ⟨f₀, hf₀K, hf₀_min⟩ := hK_compact.exists_isMinOn hK_ne hΦ_cont
  let α₀ := Finset.univ.image f₀
  have hn0 : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hα₀_1 : 1 ≤ α₀.card := Finset.one_le_card.mpr (hn0.image f₀)
  have hα₀_n : α₀.card ≤ n := by
    calc
      α₀.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have hα₀_sub : ∀ a ∈ α₀, a ∈ Icc u v := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact hf₀K i (Set.mem_univ _)
  have hclamp_le : ∀ β : Finset ℝ, 1 ≤ β.card → β.card ≤ n →
      distortionError P α₀ ≤ distortionError P β := by
    intro β hβ1 hβn
    let clamp : ℝ → ℝ := fun a ↦ max u (min v a)
    let β' := β.image clamp
    have hβ_ne : β.Nonempty := Finset.card_pos.mp hβ1
    have hle_clamp : distortionError P β' ≤ distortionError P β := by
      refine integral_mono_ae (integrable_minSqDist hP2 β')
        (integrable_minSqDist hP2 β) ?_
      filter_upwards [ae_iff.mpr hsupp] with x hx
      obtain ⟨a, haβ, hmin⟩ := exists_mem_minSqDist_eq hβ_ne x
      rw [hmin]
      have hle_a : minSqDist β' x ≤ ‖x - clamp a‖ ^ 2 :=
        minSqDist_le (Finset.mem_image_of_mem clamp haβ) x
      have hdist_clamp : |x - clamp a| ≤ |x - a| := by
        dsimp only [clamp]
        rw [abs_le]
        by_cases ha_hi : a ≤ v
        · rw [min_eq_right ha_hi]
          by_cases ha_lo : u ≤ a
          · rw [max_eq_right ha_lo]
            exact ⟨neg_abs_le _, le_abs_self _⟩
          · rw [max_eq_left (not_le.mp ha_lo).le]
            exact ⟨by linarith [le_abs_self (x - a), hx.1],
              by linarith [le_abs_self (x - a), not_le.mp ha_lo]⟩
        · rw [min_eq_left (not_le.mp ha_hi).le, max_eq_right huv]
          exact ⟨by linarith [neg_le_abs (x - a), not_le.mp ha_hi],
            by linarith [neg_le_abs (x - a), hx.2]⟩
      calc
        minSqDist β' x ≤ ‖x - clamp a‖ ^ 2 := hle_a
        _ = |x - clamp a| ^ 2 := by rw [Real.norm_eq_abs]
        _ ≤ |x - a| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdist_clamp 2
        _ = ‖x - a‖ ^ 2 := by rw [Real.norm_eq_abs]
    have hβ'1 : 1 ≤ β'.card := Finset.one_le_card.mpr (hβ_ne.image clamp)
    have hβ'n : β'.card ≤ n := Finset.card_image_le.trans hβn
    let e : ↥β' ≃ Fin β'.card :=
      (Fintype.equivFin β').trans (finCongr (Fintype.card_coe β'))
    have hclamp_mem : ∀ z ∈ β', z ∈ Icc u v := by
      intro z hz
      obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hz
      rw [← ha_eq]
      exact ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
    let g : Fin n → ℝ := fun i ↦
      if hi : i.1 < β'.card then (e.symm ⟨i.1, hi⟩).1 else (e.symm ⟨0, hβ'1⟩).1
    have hgK : g ∈ K := by
      intro i _
      dsimp only [g]
      split_ifs with hi
      · exact hclamp_mem _ (e.symm ⟨i.1, hi⟩).2
      · exact hclamp_mem _ (e.symm ⟨0, hβ'1⟩).2
    have himg : Finset.univ.image g = β' := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [g]
        split_ifs
        · exact Subtype.coe_prop _
        · exact Subtype.coe_prop _
      · intro hy
        let j := e ⟨y, hy⟩
        refine ⟨⟨j.1, j.2.trans_le hβ'n⟩, ?_⟩
        dsimp only [g]
        simp only [j.2, ↓reduceDIte]
        simp [j]
    have hmin_le : Φ f₀ ≤ Φ g := hf₀_min hgK
    dsimp only [Φ] at hmin_le
    rw [himg] at hmin_le
    exact hmin_le.trans hle_clamp
  have hq_eq : distortionError P α₀ = quantizationError P n := by
    refine le_antisymm ?_ (quantizationError_le_distortionError P hα₀_1 hα₀_n)
    have hne :
        {v : ℝ | ∃ β : Finset ℝ, 1 ≤ β.card ∧ β.card ≤ n ∧ distortionError P β = v}.Nonempty :=
      ⟨distortionError P α₀, α₀, hα₀_1, hα₀_n, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨β, hβ1, hβn, rfl⟩
    exact hclamp_le β hβ1 hβn
  exact ⟨α₀, ⟨hα₀_1, hα₀_n, hq_eq⟩, hα₀_sub⟩

end Papers.arxiv_2207_14152
