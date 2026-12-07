module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.Quantization.VoronoiCVT
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Foundations of Quantization and PaperLib Quantization Bridge

This module connects Section 1 of Asha Barua, Angelina Chavera, Ivan Djordjevic, Valerie Manzano,
Sergio Soto Quintero, Mrinal Kanti Roychowdhury, and Hilda Tejeda, *Quantization for the mixtures
of overlap probability distributions* (`arXiv:2207.14152v2`) to the canonical upstream carriers in
`PaperLib`:

- `ProbabilityTheory.binaryMixtureMeasure` (`PaperLib.Probability.Kernel.Mixture`) for two-component
  mixtures $p P_1 + (1 - p) P_2$;
- `ProbabilityTheory.distortionError`, `ProbabilityTheory.quantizationError`,
  `ProbabilityTheory.IsOptimalNMeans`, and
  `ProbabilityTheory.quantizationError_eq_wassersteinQuantizationError_sq`
  (`PaperLib.Probability.Quantization.Basic`) for quadratic distortion error $V(P; \alpha)$,
  $n$-th quantization error $V_n(P)$, optimal $n$-means, and the $2$-Wasserstein bridge;
- `ProbabilityTheory.voronoiRegion` (`PaperLib.Probability.Quantization.Basic`) and
  `Metric.voronoiCell` (`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`).

It provides the integrand helper `minSqDist` used in one-dimensional interval-integral calculations
and equates it to `ProbabilityTheory.distortionError`.

## Main declarations

- `minSqDist`: minimum squared Euclidean distance $\min_{a \in \alpha} \|x - a\|^2$ (defaulting
  to $0$ on `∅`), with continuity, nonnegativity, and Voronoi-cell evaluations.
- `distortionError_eq_integral_minSqDist`: bridges `ProbabilityTheory.distortionError P α` to
  `∫ x, minSqDist α x ∂P`.
- `voronoiRegion_eq_voronoiCell`: bridges `ProbabilityTheory.voronoiRegion α a` to
  `Metric.voronoiCell (α : Set X) a`.
- `Papers.arxiv_2207_14152.distortionError`, `Papers.arxiv_2207_14152.quantizationError`,
  `IsOptimalQuantizer`, `IsOptimalQuantizer.le_distortionError`,
  `integral_quantizationCoupling_dist_sq`,
  `Papers.arxiv_2207_14152.quantizationError_eq_wassersteinQuantizationError_sq`:
  PaperLib-backed compatibility aliases and coupling/Wasserstein bridges.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 1 (lines 226–240): `ProbabilityTheory.binaryMixtureMeasure`,
    `ProbabilityTheory.distortionError`, `ProbabilityTheory.quantizationError`,
    `ProbabilityTheory.IsOptimalNMeans`,
    `ProbabilityTheory.quantizationError_eq_wassersteinQuantizationError_sq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_14152

/-! ### Minimum Squared Distance Integrand and Upstream Bridges -/

/-- Minimum squared Euclidean distance $\min_{a \in \alpha} \|x - a\|^2$ from $x$ to a finite
codebook $\alpha$ (defaulting to $0$ when $\alpha = \emptyset$). -/
@[expose] noncomputable def minSqDist {E : Type*} [NormedAddCommGroup E]
    (α : Finset E) (x : E) : ℝ :=
  if h : α.Nonempty then (α.image (fun a ↦ ‖x - a‖ ^ 2)).min' (h.image _) else 0

/-- Definitional equation for `minSqDist`. -/
theorem minSqDist_def {E : Type*} [NormedAddCommGroup E] (α : Finset E) (x : E) :
    minSqDist α x =
      if h : α.Nonempty then (α.image (fun a ↦ ‖x - a‖ ^ 2)).min' (h.image _) else 0 :=
  rfl

/-- Evaluation of `minSqDist` on the empty codebook. -/
@[simp]
theorem minSqDist_empty {E : Type*} [NormedAddCommGroup E] (x : E) :
    minSqDist (∅ : Finset E) x = 0 := by
  simp [minSqDist]

/-- Evaluation of `minSqDist` on a nonempty codebook. -/
theorem minSqDist_of_nonempty {E : Type*} [NormedAddCommGroup E]
    {α : Finset E} (hα : α.Nonempty) (x : E) :
    minSqDist α x = (α.image (fun a ↦ ‖x - a‖ ^ 2)).min' (hα.image _) := by
  simp [minSqDist, hα]

/-- Evaluation of `minSqDist` on a singleton codebook. -/
@[simp]
theorem minSqDist_singleton {E : Type*} [NormedAddCommGroup E] (a x : E) :
    minSqDist ({a} : Finset E) x = ‖x - a‖ ^ 2 := by
  simp [minSqDist]

/-- `minSqDist` is always nonnegative. -/
theorem minSqDist_nonneg {E : Type*} [NormedAddCommGroup E] (α : Finset E) (x : E) :
    0 ≤ minSqDist α x := by
  by_cases hα : α.Nonempty
  · rw [minSqDist_of_nonempty hα, Finset.le_min'_iff]
    intro v hv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hv
    exact sq_nonneg _
  · simp [minSqDist, hα]

/-- Every site $a \in \alpha$ bounds `minSqDist α x` from above by $\|x - a\|^2$. -/
theorem minSqDist_le {E : Type*} [NormedAddCommGroup E]
    {α : Finset E} {a : E} (ha : a ∈ α) (x : E) :
    minSqDist α x ≤ ‖x - a‖ ^ 2 := by
  rw [minSqDist_of_nonempty ⟨a, ha⟩]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)

/-- For a nonempty codebook $\alpha$, `minSqDist α x` is attained at some site $a \in \alpha$. -/
theorem exists_mem_minSqDist_eq {E : Type*} [NormedAddCommGroup E]
    {α : Finset E} (hα : α.Nonempty) (x : E) :
    ∃ a ∈ α, minSqDist α x = ‖x - a‖ ^ 2 := by
  rw [minSqDist_of_nonempty hα]
  obtain ⟨a, ha, hmin⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hα.image (fun b ↦ ‖x - b‖ ^ 2)))
  exact ⟨a, ha, hmin.symm⟩

/-- On a closed Voronoi cell `Metric.voronoiCell (α : Set E) a` with $a \in \alpha$,
`minSqDist α x` equals $\|x - a\|^2$. -/
theorem minSqDist_eq_of_mem_voronoiCell {E : Type*} [NormedAddCommGroup E]
    {α : Finset E} {a : E} (ha : a ∈ α) {x : E}
    (hx : x ∈ Metric.voronoiCell (α : Set E) a) :
    minSqDist α x = ‖x - a‖ ^ 2 := by
  rw [Metric.mem_voronoiCell_iff] at hx
  refine le_antisymm (minSqDist_le ha x) ?_
  rw [minSqDist_of_nonempty ⟨a, ha⟩, Finset.le_min'_iff]
  intro v hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
  have hd : ‖x - a‖ ≤ ‖x - c‖ := by
    simpa [dist_eq_norm] using hx c hc
  exact pow_le_pow_left₀ (norm_nonneg _) hd 2

/-- Continuity of `minSqDist α` for any finite codebook $\alpha$. -/
theorem continuous_minSqDist {E : Type*} [NormedAddCommGroup E] (α : Finset E) :
    Continuous (minSqDist α) := by
  classical
  change Continuous (fun x : E ↦ minSqDist α x)
  by_cases hα : α.Nonempty
  · have hcont : ∀ (s : Finset E) (hs : s.Nonempty),
        Continuous fun x : E ↦ (s.image (fun a ↦ ‖x - a‖ ^ 2)).min' (hs.image _) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a =>
          simp only [Finset.image_singleton, Finset.min'_singleton]
          fun_prop
      | cons a s ha hs ih =>
          have heq2 : (fun x : E ↦ ((Finset.cons a s ha).image (fun b ↦ ‖x - b‖ ^ 2)).min'
                ((Finset.cons_nonempty _).image _)) =
              fun x : E ↦ min (‖x - a‖ ^ 2)
                ((s.image (fun b ↦ ‖x - b‖ ^ 2)).min' (hs.image _)) := by
            ext x
            simp only [Finset.cons_eq_insert, Finset.image_insert]
            exact Finset.min'_insert _ _ (hs.image _)
          rw [heq2]
          exact (by fun_prop : Continuous fun x : E ↦ ‖x - a‖ ^ 2).min ih
    have heq : (fun x : E ↦ minSqDist α x) =
        fun x : E ↦ (α.image (fun a ↦ ‖x - a‖ ^ 2)).min' (hα.image _) := by
      ext x
      exact minSqDist_of_nonempty hα x
    rw [heq]
    exact hcont α hα
  · have heq : (fun x : E ↦ minSqDist α x) = fun _ ↦ 0 := by
      ext x
      simp [minSqDist, hα]
    rw [heq]
    exact continuous_const

/-- Pointwise bridge between `minSqDist α x` and `(α.inf' hα fun a ↦ dist x a) ^ 2`. -/
theorem minSqDist_eq_inf'_dist_sq {E : Type*} [NormedAddCommGroup E]
    {α : Finset E} (hα : α.Nonempty) (x : E) :
    minSqDist α x = (α.inf' hα fun a ↦ dist x a) ^ 2 := by
  rw [minSqDist_of_nonempty hα]
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_mem_eq_inf' hα fun a ↦ dist x a
    rw [hmin, dist_eq_norm]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ ha)
  · rw [Finset.le_min'_iff]
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ (Finset.le_inf' hα _ fun _ _ ↦ dist_nonneg) (Finset.inf'_le _ ha) 2

/-- Integral formula equating `ProbabilityTheory.distortionError P α` with
`∫ x, minSqDist α x ∂P`. -/
theorem distortionError_eq_integral_minSqDist {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) (α : Finset E) :
    ProbabilityTheory.distortionError P α = ∫ x, minSqDist α x ∂P := by
  by_cases hα : α.Nonempty
  · rw [ProbabilityTheory.distortionError_of_nonempty P hα]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    exact (minSqDist_eq_inf'_dist_sq hα x).symm
  · rw [Finset.not_nonempty_iff_eq_empty] at hα
    subst hα
    simp [ProbabilityTheory.distortionError_empty, minSqDist_empty]

/-- Integrability of `minSqDist α` under finite second moment. -/
theorem integrable_minSqDist_of_integrable_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {P : Measure E} [IsFiniteMeasure P]
    (hP : Integrable (fun x : E ↦ ‖x‖ ^ 2) P) (α : Finset E) :
    Integrable (fun x : E ↦ minSqDist α x) P := by
  by_cases hα : α.Nonempty
  · have hcongr : (fun x : E ↦ minSqDist α x) =
        fun x : E ↦ (α.inf' hα fun a ↦ dist x a) ^ 2 :=
      funext fun x ↦ minSqDist_eq_inf'_dist_sq hα x
    rw [hcongr]
    exact ProbabilityTheory.integrable_inf'_dist_sq hP hα
  · rw [Finset.not_nonempty_iff_eq_empty] at hα
    subst hα
    simp [minSqDist_empty]

/-- Equivalence between `ProbabilityTheory.voronoiRegion α a` (`PaperLib`) and
`Metric.voronoiCell (α : Set X) a`. -/
theorem voronoiRegion_eq_voronoiCell {X : Type*} [PseudoMetricSpace X]
    (α : Finset X) (a : X) :
    ProbabilityTheory.voronoiRegion α a = Metric.voronoiCell (α : Set X) a := by
  ext x
  simp [ProbabilityTheory.mem_voronoiRegion_iff, Metric.mem_voronoiCell_iff]

/-! ### Quadratic Distortion Error, $n$-th Quantization Error, and Coupling Bridges -/

/-- The quadratic distortion error $V(P; \alpha) = \int \min_{a \in \alpha} \|x - a\|^2 \, dP(x)$
of a finite codebook $\alpha$ with respect to a measure $P$ on a normed space $E$, backed by
`ProbabilityTheory.distortionError`. -/
protected noncomputable abbrev distortionError {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) (α : Finset E) : ℝ :=
  ProbabilityTheory.distortionError P α

/-- Definitional equation equating `Papers.arxiv_2207_14152.distortionError P α` with
`∫ x, minSqDist α x ∂P`. -/
protected theorem distortionError_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (α : Finset E) :
    Papers.arxiv_2207_14152.distortionError P α = ∫ x, minSqDist α x ∂P :=
  distortionError_eq_integral_minSqDist P α

/-- Distortion error is always nonnegative. -/
protected theorem distortionError_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (α : Finset E) :
    0 ≤ Papers.arxiv_2207_14152.distortionError P α :=
  ProbabilityTheory.distortionError_nonneg P α

/-- The $n$-th quantization error
$V_n(P) = \inf \{ V(P; \alpha) : 1 \le \mathrm{card}(\alpha) \le n \}$ for $n \ge 1$, backed by
`ProbabilityTheory.quantizationError`. -/
protected noncomputable abbrev quantizationError {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) (n : ℕ) : ℝ :=
  ProbabilityTheory.quantizationError n P

/-- Predicate asserting that $\alpha$ is an optimal set of $n$-means for $P$, backed by
`ProbabilityTheory.IsOptimalNMeans`. -/
abbrev IsOptimalQuantizer {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (n : ℕ) (α : Finset E) : Prop :=
  ProbabilityTheory.IsOptimalNMeans n P α

/-- The $n$-th quantization error is nonnegative. -/
protected theorem quantizationError_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (n : ℕ) :
    0 ≤ Papers.arxiv_2207_14152.quantizationError P n :=
  ProbabilityTheory.quantizationError_nonneg n P

/-- Any admissible codebook $\alpha$ with $1 \le \mathrm{card}(\alpha) \le n$ bounds $V_n(P)$ from
above. -/
protected theorem quantizationError_le_distortionError {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) {n : ℕ} {α : Finset E} (h1 : 1 ≤ α.card)
    (hn : α.card ≤ n) :
    Papers.arxiv_2207_14152.quantizationError P n ≤
      Papers.arxiv_2207_14152.distortionError P α :=
  ProbabilityTheory.quantizationError_le_distortionError (Finset.card_pos.mp h1) hn

/-- An optimal set of $n$-means achieves distortion at most that of every admissible codebook. -/
theorem IsOptimalQuantizer.le_distortionError {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure E} {n : ℕ} {α β : Finset E}
    (hα : IsOptimalQuantizer P n α) (h1 : 1 ≤ β.card) (hn : β.card ≤ n) :
    Papers.arxiv_2207_14152.distortionError P α ≤ Papers.arxiv_2207_14152.distortionError P β :=
  hα.distortionError_le (Finset.card_pos.mp h1) hn

/-- Quantization error is antitone in the codebook size $n \ge 1$. -/
protected theorem quantizationError_antitone {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (P : Measure E) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Papers.arxiv_2207_14152.quantizationError P n ≤
      Papers.arxiv_2207_14152.quantizationError P m :=
  ProbabilityTheory.quantizationError_anti hm hmn P

/-- Any measurable Voronoi partition `Q : α → Set E` covering $P$-almost all points induces a
quantization coupling `MeasureTheory.quantizationCoupling P Q (fun a ↦ a)` whose expected
squared transport distance equals `distortionError P α`. -/
theorem integral_quantizationCoupling_dist_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure E) {α : Finset E}
    (hP2 : Integrable (fun x : E ↦ minSqDist α x) P)
    {Q : α → Set E} (hQ_meas : ∀ a : α, MeasurableSet (Q a))
    (hQ_disj : Pairwise fun a b ↦ Disjoint (Q a) (Q b))
    (hQ_sub : ∀ a : α, Q a ⊆ Metric.voronoiCell (α : Set E) a.1)
    (hQ_ae : ∀ᵐ x ∂P, x ∈ ⋃ a : α, Q a) :
    ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂(MeasureTheory.quantizationCoupling P Q (fun a ↦ a.1)) =
      Papers.arxiv_2207_14152.distortionError P α := by
  rw [MeasureTheory.quantizationCoupling_def, integral_finsetSum_measure]
  · have hterm : ∀ a : α,
        ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂((P.restrict (Q a)).map (fun x ↦ (x, a.1))) =
          ∫ x in Q a, minSqDist α x ∂P := by
      intro a
      have hmeas_map : Measurable (fun x : E ↦ (x, a.1)) :=
        measurable_id.prodMk measurable_const
      rw [integral_map hmeas_map.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
      refine setIntegral_congr_fun (hQ_meas a) fun x hx ↦ ?_
      exact (minSqDist_eq_of_mem_voronoiCell a.2 (hQ_sub a hx)).symm
    simp_rw [hterm]
    have hbi := integral_biUnion_finset (f := minSqDist α) Finset.univ (fun a _ ↦ hQ_meas a)
      (fun a _ b _ hab ↦ hQ_disj hab) (fun a _ ↦ hP2.integrableOn)
    have hres : P.restrict (⋃ a ∈ (Finset.univ : Finset α), Q a) = P := by
      refine Measure.restrict_eq_self_of_ae_mem ?_
      filter_upwards [hQ_ae] with x hx
      simpa using hx
    rw [← hbi, hres, Papers.arxiv_2207_14152.distortionError_def]
  · intro a _
    have hmeas_map : Measurable (fun x : E ↦ (x, a.1)) :=
      measurable_id.prodMk measurable_const
    rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hmeas_map.aemeasurable]
    refine hP2.integrableOn.congr_fun (fun x hx ↦ ?_) (hQ_meas a)
    exact minSqDist_eq_of_mem_voronoiCell a.2 (hQ_sub a hx)

/-- Equivalence between the quadratic $n$-th quantization error `quantizationError P n` and the
squared $2$-Wasserstein quantization error `(TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2`
from `TauCeti`. -/
protected theorem quantizationError_eq_wassersteinQuantizationError_sq {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure E) [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    {n : ℕ} (hn : 1 ≤ n) :
    Papers.arxiv_2207_14152.quantizationError P n =
      (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2 :=
  ProbabilityTheory.quantizationError_eq_wassersteinQuantizationError_sq hn
    (ProbabilityTheory.hasFiniteMoment_two_iff_integrable_norm_sq.mpr hP2.norm.integrable_sq)

end Papers.arxiv_2207_14152
