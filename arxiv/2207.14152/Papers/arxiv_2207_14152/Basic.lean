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

public import PaperLib.MeasureTheory.OptimalTransport.QuantizationCoupling
public import PaperLib.Probability.Kernel.Mixture
public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.FiniteSupport

/-!
# Foundations of Quantization and Wasserstein Bridge

This module formalizes the foundational definitions and Wasserstein quantization bridge from
Section 1 of Asha Barua, Angelina Chavera, Ivan Djordjevic, Valerie Manzano, Sergio Soto
Quintero, Mrinal Kanti Roychowdhury, and Hilda Tejeda, *Quantization for the mixtures of overlap
probability distributions* (`arXiv:2207.14152`). Two-component mixtures $p P_1 + (1 - p) P_2$ use
the canonical `ProbabilityTheory.binaryMixtureMeasure` carrier from `PaperLib`.

## Main declarations

- `minSqDist`, `distortionError`, `quantizationError`, `IsOptimalQuantizer`: minimum squared
  Euclidean distance to a finite codebook, quadratic distortion
  $V(P; \alpha) = \int \min_{a \in \alpha} \|x - a\|^2 \, dP(x)$, $n$-th quantization error
  $V_n(P)$, and optimal sets of $n$-means, linked to `Metric.voronoiCell`,
  `MeasureTheory.quantizationCoupling`, and `TauCeti.wassersteinQuantizationError`.

## Source correspondence

- `07.28.2022.Overlap_mixed_distribution.tex` (`arXiv:2207.14152`):
  - Section 1 (`\label{eq1}` distortion): `ProbabilityTheory.binaryMixtureMeasure`, `minSqDist`,
    `distortionError`, `quantizationError`, `IsOptimalQuantizer`,
    `quantizationError_eq_wassersteinQuantizationError_sq`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2207_14152

/-! ### Quadratic Distortion Error, $n$-th Quantization Error, and Optimal Quantizers -/

/-- Minimum squared Euclidean distance $\min_{a \in \alpha} \|x - a\|^2$ from $x$ to a finite
codebook $\alpha$ (defaulting to $0$ when $\alpha = \emptyset$). -/
noncomputable def minSqDist {E : Type*} [NormedAddCommGroup E] (α : Finset E) (x : E) : ℝ :=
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

/-- The quadratic distortion error $V(P; \alpha) = \int \min_{a \in \alpha} \|x - a\|^2 \, dP(x)$
of a finite codebook $\alpha$ with respect to a measure $P$ on a normed space $E$. -/
noncomputable def distortionError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (α : Finset E) : ℝ :=
  ∫ x, minSqDist α x ∂P

/-- Definitional equation for `distortionError`. -/
theorem distortionError_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (α : Finset E) :
    distortionError P α = ∫ x, minSqDist α x ∂P :=
  rfl

/-- Distortion error is always nonnegative. -/
theorem distortionError_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (α : Finset E) :
    0 ≤ distortionError P α :=
  integral_nonneg fun x ↦ minSqDist_nonneg α x

/-- The $n$-th quantization error
$V_n(P) = \inf \{ V(P; \alpha) : 1 \le \mathrm{card}(\alpha) \le n \}$ for $n \ge 1$. -/
noncomputable def quantizationError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (n : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ α : Finset E, 1 ≤ α.card ∧ α.card ≤ n ∧ distortionError P α = v}

/-- Predicate asserting that $\alpha$ is an optimal set of $n$-means for $P$. -/
def IsOptimalQuantizer {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (n : ℕ) (α : Finset E) : Prop :=
  1 ≤ α.card ∧ α.card ≤ n ∧ distortionError P α = quantizationError P n

/-- The $n$-th quantization error is nonnegative. -/
theorem quantizationError_nonneg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) (n : ℕ) :
    0 ≤ quantizationError P n := by
  refine Real.sInf_nonneg ?_
  rintro v ⟨α, -, -, rfl⟩
  exact distortionError_nonneg P α

/-- Any admissible codebook $\alpha$ with $1 \le \mathrm{card}(\alpha) \le n$ bounds $V_n(P)$ from
above. -/
theorem quantizationError_le_distortionError {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) {n : ℕ} {α : Finset E} (h1 : 1 ≤ α.card) (hn : α.card ≤ n) :
    quantizationError P n ≤ distortionError P α := by
  refine csInf_le ⟨0, ?_⟩ ⟨α, h1, hn, rfl⟩
  rintro v ⟨β, -, -, rfl⟩
  exact distortionError_nonneg P β

/-- An optimal set of $n$-means achieves distortion at most that of every admissible codebook. -/
theorem IsOptimalQuantizer.le_distortionError {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {P : Measure E} {n : ℕ} {α β : Finset E}
    (hα : IsOptimalQuantizer P n α) (h1 : 1 ≤ β.card) (hn : β.card ≤ n) :
    distortionError P α ≤ distortionError P β := by
  rw [hα.2.2]
  exact quantizationError_le_distortionError P h1 hn

/-- Quantization error is antitone in the codebook size $n \ge 1$. -/
theorem quantizationError_antitone {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (P : Measure E) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    quantizationError P n ≤ quantizationError P m := by
  have hne :
      {v : ℝ | ∃ α : Finset E, 1 ≤ α.card ∧ α.card ≤ m ∧ distortionError P α = v}.Nonempty :=
    ⟨distortionError P {0}, {0}, by simp, hm, rfl⟩
  refine le_csInf hne ?_
  rintro v ⟨α, h1, hle, rfl⟩
  exact quantizationError_le_distortionError P h1 (hle.trans hmn)

/-! ### Canonical Voronoi, Coupling, and Wasserstein Bridges -/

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
      distortionError P α := by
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
    rw [← hbi, hres, distortionError_def]
  · intro a _
    have hmeas_map : Measurable (fun x : E ↦ (x, a.1)) :=
      measurable_id.prodMk measurable_const
    rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      hmeas_map.aemeasurable]
    refine hP2.integrableOn.congr_fun (fun x hx ↦ ?_) (hQ_meas a)
    exact minSqDist_eq_of_mem_voronoiCell a.2 (hQ_sub a hx)

private lemma integrable_minSqDist_of_memLp {E : Type*} [NormedAddCommGroup E]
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
  · have heq : (fun x : E ↦ minSqDist α x) = fun _ ↦ 0 := by
      ext x; simp [minSqDist, hα]
    rw [heq]
    exact integrable_zero _ _ _

/-- Equivalence between the quadratic $n$-th quantization error `quantizationError P n` and the
squared $2$-Wasserstein quantization error `(TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2`
from `TauCeti`. -/
theorem quantizationError_eq_wassersteinQuantizationError_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : Measure E) [IsProbabilityMeasure P] (hP2 : MemLp (id : E → E) 2 P)
    {n : ℕ} (hn : 1 ≤ n) :
    quantizationError P n = (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2 := by
  have hPmom : TauCeti.HasFiniteMoment 2 P := by
    rw [TauCeti.hasFiniteMoment_def]
    refine ⟨0, ?_⟩
    simpa [edist_dist, dist_zero_left] using hP2.eNorm
  have h_w_lt_top : TauCeti.wassersteinQuantizationError 2 n P ≠ ∞ := by
    have h0 : TauCeti.wassersteinQuantizationError 2 n P ≤
        TauCeti.wassersteinEDist 2 P (Measure.dirac 0) :=
      TauCeti.wassersteinQuantizationError_le inferInstance
        ⟨{0}, by simpa using hn, by simp⟩
    have hdir : TauCeti.wassersteinEDist 2 P (Measure.dirac 0) ≠ ∞ := by
      rw [TauCeti.wassersteinEDist_dirac_right measurable_edist 2 P 0]
      simpa [edist_dist, dist_zero_right] using hP2.eNorm.eLpNorm_ne_top
    exact ne_top_of_le_ne_top hdir h0
  refine le_antisymm ?_ ?_
  · have h_le_all : ∀ ν : Measure E, IsProbabilityMeasure ν →
        (∃ s : Finset E, s.card ≤ n ∧ ν ((s : Set E)ᶜ) = 0) →
        ENNReal.ofReal (Real.sqrt (quantizationError P n)) ≤ TauCeti.wassersteinEDist 2 P ν := by
      intro ν hν ⟨s, hs_card, hs_null⟩
      have hs_ne : s.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        subst h
        simp at hs_null
      have hs1 : 1 ≤ s.card := Finset.one_le_card.mpr hs_ne
      have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
        TauCeti.hasFiniteMoment_of_ae_mem_finset 0 (ae_iff.mpr hs_null)
      have hW_ne_top : TauCeti.wassersteinEDist 2 P ν ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hPmom).mp hν_mom
      rw [ENNReal.ofReal_le_iff_le_toReal hW_ne_top]
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hW_lt : TauCeti.wassersteinEDist 2 P ν <
          ENNReal.ofReal ((TauCeti.wassersteinEDist 2 P ν).toReal + ε) := by
        calc
          TauCeti.wassersteinEDist 2 P ν =
              ENNReal.ofReal (TauCeti.wassersteinEDist 2 P ν).toReal :=
            (ENNReal.ofReal_toReal hW_ne_top).symm
          _ < ENNReal.ofReal ((TauCeti.wassersteinEDist 2 P ν).toReal + ε) :=
            (ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)).mpr
              (lt_add_of_pos_right _ hε)
      obtain ⟨π, hπ_coup, hπ_lt⟩ := TauCeti.wassersteinEDist_lt_iff.mp hW_lt
      have hπ_prob : IsProbabilityMeasure π := hπ_coup.isProbabilityMeasure
      have hπ_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) π :=
        TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
          (by simpa [hπ_coup.1] using hPmom) (by simpa [hπ_coup.2] using hν_mom)
      have hae_s : ∀ᵐ z : E × E ∂π, z.2 ∈ (s : Set E) := by
        rw [ae_iff]
        have hpre : {z : E × E | z.2 ∉ (s : Set E)} = Prod.snd ⁻¹' (s : Set E)ᶜ := rfl
        rw [hpre, ← Measure.snd_apply s.finite_toSet.measurableSet.compl,
          hπ_coup.2, hs_null]
      have hmin_le : ∀ᵐ z : E × E ∂π, minSqDist s z.1 ≤ ‖z.1 - z.2‖ ^ 2 :=
        hae_s.mono fun z hz ↦ minSqDist_le hz z.1
      have hint_fst : Integrable (fun z : E × E ↦ minSqDist s z.1) π := by
        have hg := integrable_minSqDist_of_memLp hP2 s
        rwa [← hπ_coup.1, Measure.fst,
          integrable_map_measure (continuous_minSqDist s).aestronglyMeasurable
            measurable_fst.aemeasurable] at hg
      have hdist_le : distortionError P s ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π := by
        have hfst_int : distortionError P s = ∫ z : E × E, minSqDist s z.1 ∂π := by
          rw [distortionError_def, ← hπ_coup.1, Measure.fst,
            integral_map measurable_fst.aemeasurable
              (continuous_minSqDist s).aestronglyMeasurable]
        rw [hfst_int]
        exact integral_mono_ae hint_fst hπ_int hmin_le
      have hq_le : quantizationError P n ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π :=
        (quantizationError_le_distortionError P hs1 hs_card).trans hdist_le
      have heLp_rpow : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) =
          ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π) := by
        have hr := TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable (μ := π)
        simp only [ENNReal.toReal_ofNat] at hr
        rw [hr]
        simp_rw [ENNReal.rpow_two]
        exact TauCeti.lintegral_edist_sq_eq_ofReal_integral hπ_int
      have heLp_lt : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π ^ (2 : ℝ) <
          ENNReal.ofReal ((TauCeti.wassersteinEDist 2 P ν).toReal + ε) ^ (2 : ℝ) :=
        ENNReal.rpow_lt_rpow hπ_lt (by norm_num)
      rw [heLp_rpow] at heLp_lt
      have heLp_lt' : ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂π) <
          ENNReal.ofReal (((TauCeti.wassersteinEDist 2 P ν).toReal + ε) ^ 2) := by
        simpa [ENNReal.ofReal_pow (add_nonneg ENNReal.toReal_nonneg hε.le), Real.rpow_two]
          using heLp_lt
      rw [ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos
        (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε))] at heLp_lt'
      rw [Real.sqrt_lt' (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε)]
      exact hq_le.trans_lt heLp_lt'
    have hinf := TauCeti.le_wassersteinQuantizationError h_le_all
    rw [ENNReal.ofReal_le_iff_le_toReal h_w_lt_top] at hinf
    calc
      quantizationError P n = Real.sqrt (quantizationError P n) ^ 2 :=
        (Real.sq_sqrt (quantizationError_nonneg P n)).symm
      _ ≤ (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hinf 2
  · have h_le_dist : ∀ α : Finset E, 1 ≤ α.card → α.card ≤ n →
        (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2 ≤ distortionError P α := by
      intro α h1 hle
      classical
      let e := Fintype.equivFin α
      let Q : Fin (Fintype.card α) → Set E := fun i ↦
        Metric.voronoiCell (α : Set E) (e.symm i).1 \
          ⋃ j : {j : Fin (Fintype.card α) // j < i},
            Metric.voronoiCell (α : Set E) (e.symm j.1).1
      have hQ_meas : ∀ i, MeasurableSet (Q i) := fun i ↦
        (Metric.isClosed_voronoiCell (α : Set E) (e.symm i).1).measurableSet.diff
          (MeasurableSet.iUnion fun j ↦
            (Metric.isClosed_voronoiCell (α : Set E) (e.symm j.1).1).measurableSet)
      have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [Function.onFun, Set.disjoint_left]
          intro x hxi hxj
          exact hxj.2 (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hxi.1⟩)
        · exact (hij rfl).elim
        · rw [Function.onFun, Set.disjoint_left]
          intro x hxi hxj
          exact hxi.2 (Set.mem_iUnion.mpr ⟨⟨j, hgt⟩, hxj.1⟩)
      have huniv : (⋃ i, Q i) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        have hx_cov : x ∈ ⋃ a ∈ (α : Set E), Metric.voronoiCell (α : Set E) a := by
          rw [Metric.iUnion_voronoiCell_of_finite α.finite_toSet (Finset.card_pos.mp h1)]
          trivial
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop] at hx_cov
        obtain ⟨a, ha, hxa⟩ := hx_cov
        let S : Finset (Fin (Fintype.card α)) :=
          Finset.univ.filter fun i ↦ x ∈ Metric.voronoiCell (α : Set E) (e.symm i).1
        have hS_ne : S.Nonempty := ⟨e ⟨a, ha⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, true_and]
          exact hxa⟩
        let i₀ := S.min' hS_ne
        have hi₀_mem : i₀ ∈ S := Finset.min'_mem S hS_ne
        refine ⟨i₀, (Finset.mem_filter.mp hi₀_mem).2, ?_⟩
        simp only [Set.mem_iUnion, not_exists]
        intro j hxj
        have hjS : j.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
        exact not_lt.mpr (Finset.min'_le S j.1 hjS) j.2
      have hQ_cover : P (⋃ i, Q i)ᶜ = 0 := by
        rw [huniv, compl_univ, measure_empty]
      let c : Fin (Fintype.card α) → E := fun i ↦ (e.symm i).1
      let ν := MeasureTheory.quantizedMeasure P Q c
      have hν_prob : IsProbabilityMeasure ν :=
        MeasureTheory.isProbabilityMeasure_quantizedMeasure hQ_meas hQ_disj hQ_cover c
      have hν_supp : ν ((α : Set E)ᶜ) = 0 := by
        dsimp only [ν]
        rw [MeasureTheory.quantizedMeasure_apply P Q c α.finite_toSet.measurableSet.compl]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hc_mem : c i ∉ (α : Set E)ᶜ := notMem_compl_iff.mpr (e.symm i).2
        simp [hc_mem]
      have hw_le : TauCeti.wassersteinQuantizationError 2 n P ≤ TauCeti.wassersteinEDist 2 P ν :=
        TauCeti.wassersteinQuantizationError_le hν_prob ⟨α, hle, hν_supp⟩
      have hw_sq_le := MeasureTheory.wassersteinEDist_two_quantizedMeasure_toReal_sq_le
        hPmom hQ_meas hQ_disj hQ_cover c
      have hsum_eq : ∑ i, ∫ x in Q i, dist x (c i) ^ 2 ∂P = distortionError P α := by
        have hterm : ∀ i, ∫ x in Q i, dist x (c i) ^ 2 ∂P = ∫ x in Q i, minSqDist α x ∂P := by
          intro i
          refine setIntegral_congr_fun (hQ_meas i) fun x hx ↦ ?_
          rw [dist_eq_norm, minSqDist_eq_of_mem_voronoiCell (e.symm i).2 hx.1]
        simp_rw [hterm]
        have hint_min : Integrable (minSqDist α) P := integrable_minSqDist_of_memLp hP2 α
        rw [← integral_iUnion_fintype hQ_meas hQ_disj fun _ ↦ hint_min.integrableOn,
          huniv, setIntegral_univ, distortionError_def]
      have hν_mom : TauCeti.HasFiniteMoment 2 ν :=
        MeasureTheory.hasFiniteMoment_quantizedMeasure P 2 Q c
      have hW_ν_ne_top : TauCeti.wassersteinEDist 2 P ν ≠ ∞ :=
        (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
          measurable_edist hPmom).mp hν_mom
      have htoReal : (TauCeti.wassersteinQuantizationError 2 n P).toReal ≤
          (TauCeti.wassersteinEDist 2 P ν).toReal :=
        ENNReal.toReal_mono hW_ν_ne_top hw_le
      calc
        (TauCeti.wassersteinQuantizationError 2 n P).toReal ^ 2
            ≤ (TauCeti.wassersteinEDist 2 P ν).toReal ^ 2 :=
              pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
        _ ≤ ∑ i, ∫ x in Q i, dist x (c i) ^ 2 ∂P := hw_sq_le
        _ = distortionError P α := hsum_eq
    have hne :
        {v : ℝ | ∃ α : Finset E, 1 ≤ α.card ∧ α.card ≤ n ∧ distortionError P α = v}.Nonempty :=
      ⟨distortionError P {0}, {0}, by simp, hn, rfl⟩
    refine le_csInf hne ?_
    rintro v ⟨α, h1, hle, rfl⟩
    exact h_le_dist α h1 hle

end Papers.arxiv_2207_14152
