module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Krinsman, "Statistics of
   High-Throughput Characterization of Microbial Interactions", arXiv:2210.09080 (v1),
   https://arxiv.org/abs/2210.09080. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2210_09080.Defs
public import Papers.arxiv_2210_09080.DoublePenalization
public import Papers.arxiv_2210_09080.NetworkDissimilarities

import Mathlib.Tactic.Tauto

/-!
# Metric and Jordan Conic Decompositions and Continuous Quadrant Double Penalization

This module completes the discrete and continuous double-penalization theory of Chapter 8
(`network_comparison/technical_details.tex:546–670`) of `arXiv:2210.09080v1` under standard Lean
axioms:

1. Matrix metrics, magnitude-skeleton projections, and Jordan conic decompositions:
   counterexamples to unrestricted metric monotonicity/double penalization (`shearedL1MetricSpace`,
   `magBiasedMetricSpace`), the sharp orthant-monotonicity criterion
   (`orthantMonotone_satisfiesStrongDPP`) establishing `SatisfiesStrongDPP` for entrywise `L_1`,
   Frobenius, and signed Matusita distances, universal failure of weak/strong DPP under
   `magnitudeSkeleton` projection, constant-weight vs. network-dependent-weight Jordan conic
   combinations, and direct proofs of `SatisfiesStrongDPPSim` and `IsSparsitySavvy` (or its failure
   on `Fin 2`) for `mixedSignJaccard`, `weightedMixedSignJaccard`, and first-argument
   `relativeL1Error`.
2. Single-edge plane trajectories and continuous quadrant double penalization:
   single-edge perturbations `updateSingleEdge`, path continuity along continuous `ℝ²` curves,
   `ContinuousAxisMonotone` and `ContinuousQuadrantDPP`, opposite-orthant coordinate monotonicity
   (`orthantMonotone_continuousQuadrantDPP`), verification for entrywise `L_1`, signed Matusita,
   and `-weightedMixedSignJaccard`, and recovery of single-edge discrete monotonicity and strong
   double penalization.

## Main declarations

* `Papers.«arxiv-2210.09080».shearedL1MetricSpace`,
  `Papers.«arxiv-2210.09080».magBiasedMetricSpace`,
  `Papers.«arxiv-2210.09080».claim5_metric_counterexamples`,
  `Papers.«arxiv-2210.09080».orthantMonotone_satisfiesStrongDPP`,
  `Papers.«arxiv-2210.09080».entrywiseL1_frobenius_matusita_satisfiesStrongDPP`.
* `Papers.«arxiv-2210.09080».UnsignedNetwork`,
  `Papers.«arxiv-2210.09080».magnitudeProjection_not_satisfiesWeakDPP`,
  `Papers.«arxiv-2210.09080».constWeighted_jordan_claims7_8_9`,
  `Papers.«arxiv-2210.09080».variable_weights_claims7_8_9_counterexamples`,
  `Papers.«arxiv-2210.09080».mixedSignJaccard_strongDPPSim_and_sparsitySavvy`,
  `Papers.«arxiv-2210.09080».weightedMixedSignJaccard_strongDPPSim_and_not_sparsitySavvy`.
* `Papers.«arxiv-2210.09080».updateSingleEdge`,
  `Papers.«arxiv-2210.09080».continuousOn_updateSingleEdge_path`,
  `Papers.«arxiv-2210.09080».ContinuousAxisMonotone`,
  `Papers.«arxiv-2210.09080».ContinuousQuadrantDPP`,
  `Papers.«arxiv-2210.09080».orthantMonotone_continuousQuadrantDPP`,
  `Papers.«arxiv-2210.09080».standard_measures_continuousQuadrantDPP`,
  `Papers.«arxiv-2210.09080».ContinuousQuadrantDPP.singleEdge_strongDPP`.

## Source correspondence

* `network_comparison/technical_details.tex:546–580` & `dissimilarity.tex:31–48, 452, 486, 669`:
  `shearedL1MetricSpace` through `weightedMixedSignJaccard_strongDPPSim_and_not_sparsitySavvy`.
* `network_comparison/technical_details.tex:582–670`: `updateSingleEdge` through
  `ContinuousQuadrantDPP.singleEdge_strongDPP`.

## Formalization notes

* `network_comparison/technical_details.tex:548–550` (`arXiv:2210.09080v1`): an arbitrary metric on
  `Matrix ι ι ℝ` need not satisfy monotonicity or strong double penalization on `Fin 2`
  (`shearedL1MetricSpace`, `magBiasedMetricSpace`, `claim5_metric_counterexamples`); both properties
  hold for monotone aggregations of orthant-monotone single-edge penalties
  (`orthantMonotone_satisfiesStrongDPP`).
* `network_comparison/technical_details.tex:566–580` (`arXiv:2210.09080v1`): Jordan conic
  combinations `c₁(G₁, G₂) · f(G₁⁺, G₂⁺) + c₂(G₁, G₂) · f(G₁⁻, G₂⁻)` fail monotonicity, double
  penalization, and sparsity-savviness when `c₁, c₂ ≥ 0` are allowed to vary arbitrarily with
  `(G₁, G₂)` (`variable_weights_claims7_8_9_counterexamples`). All three hold for constant
  `0 ≤ c₁, c₂` (`constWeighted_jordan_claims7_8_9`), and the specific normalized objectives in the
  paper (`mixedSignJaccard`, `weightedMixedSignJaccard`, and first-argument `relativeL1Error`)
  satisfy their claimed properties directly.
-/

public section

namespace Papers.arxiv_2210_09080

open scoped Matrix

noncomputable section

/-! ### Section 1: Matrix Metrics, Magnitude Projections, and Jordan Conic Combinations -/

section MetricAndConicClaims

variable {ι : Type*}

private def fin2Row0 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
private def fin2E00 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def shearFin2Map (s : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 × Fin 2 → ℝ :=
  fun p ↦ if p = (0, 0) then M 0 0 + s * M 0 1 else M p.1 p.2

private lemma shearFin2Map_injective (s : ℝ) : Function.Injective (shearFin2Map s) := by
  intro M₁ M₂ h; ext i j
  have h01 : M₁ 0 1 = M₂ 0 1 := by simpa [shearFin2Map] using congr_fun h (0, 1)
  have h00 : M₁ 0 0 + s * M₁ 0 1 = M₂ 0 0 + s * M₂ 0 1 := by
    simpa [shearFin2Map] using congr_fun h (0, 0)
  fin_cases i <;> fin_cases j
  · change M₁ 0 0 = M₂ 0 0; rw [h01] at h00; linarith
  · exact h01
  · simpa [shearFin2Map] using congr_fun h (1, 0)
  · simpa [shearFin2Map] using congr_fun h (1, 1)

/-- Sheared `L^∞` metric on `Matrix (Fin 2) (Fin 2) ℝ` refuting monotonicity of arbitrary matrix
metrics. -/
@[instance_reducible]
def shearedL1MetricSpace : MetricSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  MetricSpace.induced (shearFin2Map 2) (shearFin2Map_injective 2) inferInstance

private def magBiasFin2Map (M : Matrix (Fin 2) (Fin 2) ℝ) : (Fin 2 × Fin 2) × Bool → ℝ :=
  fun q ↦ if q.2 then |M q.1.1 q.1.2| else (1 / 3 : ℝ) * M q.1.1 q.1.2

private lemma magBiasFin2Map_injective : Function.Injective magBiasFin2Map := by
  intro M₁ M₂ h; ext i j
  have hij := congr_fun h ((i, j), false)
  simp only [magBiasFin2Map, Bool.false_eq_true, ↓reduceIte] at hij; linarith

/-- Magnitude-biased metric on `Matrix (Fin 2) (Fin 2) ℝ` that satisfies monotonicity yet fails
both weak and strong double penalization. -/
@[instance_reducible]
def magBiasedMetricSpace : MetricSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  MetricSpace.induced magBiasFin2Map magBiasFin2Map_injective inferInstance

/-- Genuine `MetricSpace` counterexamples on `Matrix (Fin 2) (Fin 2) ℝ`: `shearedL1MetricSpace`
fails monotonicity (and hence strong DPP), while `magBiasedMetricSpace` satisfies monotonicity yet
fails weak and strong double penalization. -/
theorem claim5_metric_counterexamples :
    (let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
        fun A₁ A₂ ↦ @dist (Matrix (Fin 2) (Fin 2) ℝ) shearedL1MetricSpace.toDist A₁ A₂;
      ¬ IsMonotonicDissimilarity D ∧ ¬ SatisfiesStrongDPP D) ∧
    (let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
        fun A₁ A₂ ↦ @dist (Matrix (Fin 2) (Fin 2) ℝ) magBiasedMetricSpace.toDist A₁ A₂;
      IsMonotonicDissimilarity D ∧ ¬ SatisfiesWeakDPP D ∧ ¬ SatisfiesStrongDPP D) := by
  dsimp only
  let E₁ : Finset (Fin 2 × Fin 2) := {(0, 0)}
  refine ⟨?_, ?_⟩
  · let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun A₁ A₂ ↦ @dist (Matrix (Fin 2) (Fin 2) ℝ) shearedL1MetricSpace.toDist A₁ A₂
    have hnm : ¬ IsMonotonicDissimilarity D := fun hmono ↦ by
      let A₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
        if i = 0 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
      have hle := isMonotonicDissimilarity_iff.mp hmono A₁ 0 E₁ ∅
        (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [A₁])
        (Finset.empty_subset _)
      have hd1 : D A₁ 0 ≤ 1 := by
        change dist (shearFin2Map 2 A₁) (shearFin2Map 2 0) ≤ 1
        rw [dist_pi_le_iff zero_le_one]; rintro ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [shearFin2Map, A₁]; norm_num
      have hd2 : 2 ≤ D (eraseEdges (E₁ : Set _) A₁) 0 := by
        change 2 ≤ dist (shearFin2Map 2 (eraseEdges (E₁ : Set _) A₁)) (shearFin2Map 2 0)
        have hpt := dist_le_pi_dist
          (shearFin2Map 2 (eraseEdges (E₁ : Set _) A₁)) (shearFin2Map 2 0) (0, 0)
        have hv : dist (shearFin2Map 2 (eraseEdges (E₁ : Set _) A₁) (0, 0))
            (shearFin2Map 2 0 (0, 0)) = 2 := by simp [shearFin2Map, A₁, E₁]
        linarith
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty] at hle; linarith
    exact ⟨hnm, fun hs ↦ hnm (satisfiesStrongDPP_def.mp hs).1⟩
  · let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun A₁ A₂ ↦ @dist (Matrix (Fin 2) (Fin 2) ℝ) magBiasedMetricSpace.toDist A₁ A₂
    have hm : IsMonotonicDissimilarity D :=
      isMonotonicDissimilarity_iff.mpr fun A₁ A₂ F₁ F₂ hF₁ hF₂ ↦ by
        change dist (magBiasFin2Map (eraseEdges (F₁ : Set _) A₁))
            (magBiasFin2Map (eraseEdges (F₂ : Set _) A₂)) ≤
          dist (magBiasFin2Map A₁) (magBiasFin2Map A₂)
        rw [dist_pi_le_iff dist_nonneg]; rintro ⟨e, b⟩
        refine le_trans ?_ (dist_le_pi_dist (magBiasFin2Map A₁) (magBiasFin2Map A₂) (e, b))
        simp only [magBiasFin2Map, Real.dist_eq, eraseEdges_apply]
        by_cases he₁ : e ∈ F₁
        · have h0 : A₂ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp (hF₁ he₁)).2
          cases b <;> simp [he₁, h0, abs_mul]
        · by_cases he₂ : e ∈ F₂
          · have h0 : A₁ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp (hF₂ he₂)).2
            cases b <;> simp [he₁, he₂, h0, abs_mul]
          · simp [he₁, he₂]
    have hnw : ¬ SatisfiesWeakDPP D := fun hweak ↦ by
      have hsub : E₁ ⊆ nontrivialSignDisagreements fin2E00 (-fin2E00) := fun e he ↦ by
        rcases Finset.mem_singleton.mp he with rfl
        simp [fin2E00, realSign_of_pos zero_lt_one, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]
        norm_num
      have hle := satisfiesWeakDPP_iff.mp hweak fin2E00 (-fin2E00) E₁ ∅ hsub
        (Finset.empty_subset _) (Finset.disjoint_empty_right E₁)
      have hd1 : D fin2E00 (-fin2E00) ≤ 2 / 3 := by
        change dist (magBiasFin2Map fin2E00) (magBiasFin2Map (-fin2E00)) ≤ 2 / 3
        rw [dist_pi_le_iff (by norm_num)]; rintro ⟨⟨i, j⟩, b⟩
        fin_cases i <;> fin_cases j <;> cases b <;>
          simp [magBiasFin2Map, fin2E00, Real.dist_eq] <;> norm_num
      have hd2 : 1 ≤ D (eraseEdges (E₁ : Set _) fin2E00) (-fin2E00) := by
        change 1 ≤ dist (magBiasFin2Map (eraseEdges (E₁ : Set _) fin2E00))
          (magBiasFin2Map (-fin2E00))
        have hpt := dist_le_pi_dist (magBiasFin2Map (eraseEdges (E₁ : Set _) fin2E00))
          (magBiasFin2Map (-fin2E00)) ((0, 0), true)
        have hv : dist (magBiasFin2Map (eraseEdges (E₁ : Set _) fin2E00) ((0, 0), true))
            (magBiasFin2Map (-fin2E00) ((0, 0), true)) = 1 := by
          simp [magBiasFin2Map, fin2E00, E₁]
        linarith
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty] at hle; linarith
    exact ⟨hm, hnw, fun hs ↦ hnw ((satisfiesStrongDPP_iff_monotonic_and_weakDPP D).mp hs).2⟩

/-- Any coordinatewise-monotone aggregation `φ` of single-edge penalties `g e` satisfying
`g e 0 0 ≤ g e x 0`, `g e 0 0 ≤ g e 0 y`, and `max (g e x 0) (g e 0 y) ≤ g e x y` whenever
`x * y < 0` satisfies `SatisfiesStrongDPP`. -/
theorem orthantMonotone_satisfiesStrongDPP [Fintype ι] [DecidableEq ι]
    (g : ι × ι → ℝ → ℝ → ℝ)
    (hg_zero_left : ∀ e x, g e 0 0 ≤ g e x 0) (hg_zero_right : ∀ e y, g e 0 0 ≤ g e 0 y)
    (hg_opp : ∀ e x y, x * y < 0 → max (g e x 0) (g e 0 y) ≤ g e x y)
    (φ : (ι × ι → ℝ) → ℝ) (hφ : ∀ u v : ι × ι → ℝ, (∀ e, u e ≤ v e) → φ u ≤ φ v) :
    SatisfiesStrongDPP fun A₁ A₂ ↦ φ fun e ↦ g e (A₁ e.1 e.2) (A₂ e.1 e.2) := by
  rw [satisfiesStrongDPP_iff_union_erasure]; intro A₁ A₂ F₁ F₂ hF₁ hF₂
  refine hφ _ _ fun e ↦ ?_
  simp only [eraseEdges_apply, Prod.mk.eta, Finset.mem_coe]
  by_cases h₁ : e ∈ F₁ <;> by_cases h₂ : e ∈ F₂
  · have hmul : A₁ e.1 e.2 * A₂ e.1 e.2 < 0 := mem_nontrivialSignDisagreements_iff_mul_neg.mp <| by
      rcases Finset.mem_union.mp (hF₁ h₁) with hsd | hnt
      · rcases Finset.mem_union.mp (hF₂ h₂) with hsd₂ | hnt₂
        · exact absurd (Finset.mem_sdiff.mp hsd).1 (Finset.mem_sdiff.mp hsd₂).2
        · exact hnt₂
      · exact hnt
    simp only [h₁, h₂, ↓reduceIte]
    exact (hg_zero_left e _).trans ((le_max_left _ _).trans (hg_opp e _ _ hmul))
  · simp only [h₁, h₂, ↓reduceIte]
    rcases Finset.mem_union.mp (hF₁ h₁) with hsd | hnt
    · have h0 : A₂ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp hsd).2
      rw [h0]; exact hg_zero_left e _
    · exact (le_max_right _ _).trans
        (hg_opp e _ _ (mem_nontrivialSignDisagreements_iff_mul_neg.mp hnt))
  · simp only [h₁, h₂, ↓reduceIte]
    rcases Finset.mem_union.mp (hF₂ h₂) with hsd | hnt
    · have h0 : A₁ e.1 e.2 = 0 := by simpa using (Finset.mem_sdiff.mp hsd).2
      rw [h0]; exact hg_zero_right e _
    · exact (le_max_left _ _).trans
        (hg_opp e _ _ (mem_nontrivialSignDisagreements_iff_mul_neg.mp hnt))
  · simp [h₁, h₂]

private lemma signedSqrt_zero : signedSqrt 0 = 0 := by simp [signedSqrt_def]

private lemma signedSqrt_mono : Monotone signedSqrt := fun x y hxy ↦ by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp only [signedSqrt_def, realSign_of_neg hx, realSign_of_neg hy, neg_one_mul, neg_le_neg_iff]
    exact Real.sqrt_le_sqrt (by rw [abs_of_neg hx, abs_of_neg hy]; linarith)
  · simp [signedSqrt_def, realSign_of_neg hx, Real.sqrt_nonneg]
  · have h1 : signedSqrt x ≤ 0 := by
      have := Real.sqrt_nonneg |x|; simp [signedSqrt_def, realSign_of_neg hx]
    exact h1.trans (by simp [signedSqrt_def, realSign_of_pos hy, Real.sqrt_nonneg])
  · linarith
  · simp
  · simp [signedSqrt_def, realSign_of_pos hy, Real.sqrt_nonneg]
  · linarith
  · linarith
  · simp only [signedSqrt_def, realSign_of_pos hx, realSign_of_pos hy, one_mul]
    exact Real.sqrt_le_sqrt (by rw [abs_of_pos hx, abs_of_pos hy]; linarith)

/-- Entrywise `L_1` distance, Frobenius matrix distance, and signed Matusita distance all satisfy
`SatisfiesStrongDPP`. -/
theorem entrywiseL1_frobenius_matusita_satisfiesStrongDPP [Fintype ι] [DecidableEq ι] :
    SatisfiesStrongDPP (fun A₁ A₂ : Matrix ι ι ℝ ↦ entrywiseL1Norm (A₁ - A₂)) ∧
    SatisfiesStrongDPP (fun A₁ A₂ : Matrix ι ι ℝ ↦ frobeniusMatrixNorm (A₁ - A₂)) ∧
    SatisfiesStrongDPP (signedMatusitaDist (ι := ι)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := orthantMonotone_satisfiesStrongDPP (fun _ x y ↦ |x - y|)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
      (fun _ x y hxy ↦ by
        rw [mul_neg_iff] at hxy; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have h' : 0 < x - y := by linarith
          rw [sub_zero, zero_sub, abs_neg, abs_of_pos hx, abs_of_neg hy, abs_of_pos h', max_le_iff]
          exact ⟨by linarith, by linarith⟩
        · have h' : x - y < 0 := by linarith
          rw [sub_zero, zero_sub, abs_neg, abs_of_neg hx, abs_of_pos hy, abs_of_neg h', max_le_iff]
          exact ⟨by linarith, by linarith⟩)
      (fun u : ι × ι → ℝ ↦ ∑ i, ∑ j, u (i, j))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ huv (i, j))
    simpa [entrywiseL1Norm_def] using h
  · have h := orthantMonotone_satisfiesStrongDPP (fun _ x y ↦ (x - y) ^ 2)
      (fun _ _ ↦ by simp [sq_nonneg]) (fun _ _ ↦ by simp [sq_nonneg])
      (fun _ x y hxy ↦ by
        rw [mul_neg_iff] at hxy; rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
          simp only [sub_zero, zero_sub, even_two, Even.neg_pow, max_le_iff] <;>
          exact ⟨by nlinarith, by nlinarith⟩)
      (fun u : ι × ι → ℝ ↦ Real.sqrt (∑ i, ∑ j, u (i, j)))
      (fun _ _ huv ↦ Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ huv (i, j)))
    exact h
  · have h := orthantMonotone_satisfiesStrongDPP (fun _ x y ↦ (signedSqrt x - signedSqrt y) ^ 2)
      (fun _ _ ↦ by simp [sq_nonneg]) (fun _ _ ↦ by simp [sq_nonneg])
      (fun _ x y hxy ↦ by
        rw [mul_neg_iff] at hxy
        simp only [signedSqrt_zero, sub_zero, zero_sub, even_two, Even.neg_pow, max_le_iff]
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · have := signedSqrt_zero ▸ signedSqrt_mono hx.le
          have := signedSqrt_zero ▸ signedSqrt_mono hy.le; exact ⟨by nlinarith, by nlinarith⟩
        · have := signedSqrt_zero ▸ signedSqrt_mono hx.le
          have := signedSqrt_zero ▸ signedSqrt_mono hy.le; exact ⟨by nlinarith, by nlinarith⟩)
      (fun u : ι × ι → ℝ ↦ Real.sqrt (∑ i, ∑ j, u (i, j)))
      (fun _ _ huv ↦ Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ huv (i, j)))
    have heq : (fun A₁ A₂ : Matrix ι ι ℝ ↦
        Real.sqrt (∑ i, ∑ j, (signedSqrt (A₁ i j) - signedSqrt (A₂ i j)) ^ 2)) =
        signedMatusitaDist := by ext A₁ A₂; exact (signedMatusitaDist_def A₁ A₂).symm
    rwa [heq] at h

/-- Space `{U : Matrix ι ι ℝ // ∀ i j, 0 ≤ U i j}` of entrywise nonnegative (unsigned) weighted
networks with known node correspondence. -/
abbrev UnsignedNetwork (ι : Type*) : Type _ := {U : Matrix ι ι ℝ // ∀ i j, 0 ≤ U i j}

/-- Projection of a signed network `A` onto its entrywise nonnegative `magnitudeSkeleton`. -/
def magnitudeSkeletonUnsigned (A : Matrix ι ι ℝ) : UnsignedNetwork ι :=
  ⟨magnitudeSkeleton A, fun i j ↦ by rw [magnitudeSkeleton_apply]; exact abs_nonneg _⟩

/-- Positive Jordan part `A⁺` bundled as an `UnsignedNetwork`. -/
def posPartUnsigned (A : Matrix ι ι ℝ) : UnsignedNetwork ι :=
  ⟨posPartMatrix A, posPartMatrix_nonneg A⟩

/-- Negative Jordan part `A⁻` bundled as an `UnsignedNetwork`. -/
def negPartUnsigned (A : Matrix ι ι ℝ) : UnsignedNetwork ι :=
  ⟨negPartMatrix A, negPartMatrix_nonneg A⟩

/-- Edge-erasure operator restricted to `UnsignedNetwork ι`. -/
def eraseUnsignedEdges [DecidableEq ι] (E : Finset (ι × ι)) (U : UnsignedNetwork ι) :
    UnsignedNetwork ι :=
  ⟨eraseEdges (E : Set (ι × ι)) U.1, fun i j ↦ by
    simp only [eraseEdges_apply]; split_ifs
    · exact le_rfl
    · exact U.2 i j⟩

/-- Pulling back any genuine `MetricSpace` on `UnsignedNetwork ι` (`[Nonempty ι]`) along
`magnitudeSkeletonUnsigned` violates both `SatisfiesWeakDPP` and `SatisfiesStrongDPP`. -/
theorem magnitudeProjection_not_satisfiesWeakDPP [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (m : MetricSpace (UnsignedNetwork ι)) :
    let D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ := fun A₁ A₂ ↦ @dist (UnsignedNetwork ι) m.toDist
      (magnitudeSkeletonUnsigned A₁) (magnitudeSkeletonUnsigned A₂);
    ¬ SatisfiesWeakDPP D ∧ ¬ SatisfiesStrongDPP D := by
  dsimp only
  let D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ := fun A₁ A₂ ↦ @dist (UnsignedNetwork ι) m.toDist
    (magnitudeSkeletonUnsigned A₁) (magnitudeSkeletonUnsigned A₂)
  have hnw : ¬ SatisfiesWeakDPP D := fun hweak ↦ by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let A₁ : Matrix ι ι ℝ := Matrix.of fun i j ↦ if i = i₀ ∧ j = i₀ then 1 else 0
    let E₁ : Finset (ι × ι) := {(i₀, i₀)}
    have hsub : E₁ ⊆ nontrivialSignDisagreements A₁ (-A₁) := fun e he ↦ by
      rcases Finset.mem_singleton.mp he with rfl
      simp [A₁, realSign_of_pos zero_lt_one, realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
    have hle := satisfiesWeakDPP_iff.mp hweak A₁ (-A₁) E₁ ∅ hsub (Finset.empty_subset _)
      (Finset.disjoint_empty_right E₁)
    have hd0 : D A₁ (-A₁) = 0 := by
      have heq : magnitudeSkeletonUnsigned A₁ = magnitudeSkeletonUnsigned (-A₁) := by
        ext i j; simp [magnitudeSkeletonUnsigned, magnitudeSkeleton_apply]
      simp [D, heq]
    have hpos : 0 < D (eraseEdges (E₁ : Set _) A₁) (-A₁) := by
      have hne : magnitudeSkeletonUnsigned (eraseEdges (E₁ : Set _) A₁) ≠
          magnitudeSkeletonUnsigned (-A₁) := fun h ↦ by
        have h00 := congr_arg (fun U : UnsignedNetwork ι ↦ U.1 i₀ i₀) h
        simp [magnitudeSkeletonUnsigned, magnitudeSkeleton_apply, A₁, E₁] at h00
      let _ : MetricSpace (UnsignedNetwork ι) := m
      exact dist_pos.mpr hne
    rw [eraseEdges_of_eq_empty _ Finset.coe_empty, hd0] at hle; linarith
  exact ⟨hnw, fun hs ↦ hnw ((satisfiesStrongDPP_iff_monotonic_and_weakDPP D).mp hs).2⟩

/-- Existence of a `MetricSpace` on `UnsignedNetwork (Fin 2)` whose pullback along
`magnitudeSkeletonUnsigned` also fails `IsMonotonicDissimilarity`. -/
theorem exists_unsignedMetric_projection_not_monotonic :
    ∃ m : MetricSpace (UnsignedNetwork (Fin 2)),
      ¬ IsMonotonicDissimilarity fun A₁ A₂ ↦
        @dist (UnsignedNetwork (Fin 2)) m.toDist (magnitudeSkeletonUnsigned A₁)
          (magnitudeSkeletonUnsigned A₂) := by
  let m : MetricSpace (UnsignedNetwork (Fin 2)) :=
    MetricSpace.induced (fun U : UnsignedNetwork (Fin 2) ↦ shearFin2Map (-2) U.1)
      ((shearFin2Map_injective (-2)).comp Subtype.val_injective) inferInstance
  refine ⟨m, fun hmono ↦ ?_⟩
  let E₁ : Finset (Fin 2 × Fin 2) := {(0, 0)}
  have hle := isMonotonicDissimilarity_iff.mp hmono fin2Row0 0 E₁ ∅
    (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [fin2Row0])
    (Finset.empty_subset _)
  have hd2 : 2 ≤ @dist _ m.toDist
      (magnitudeSkeletonUnsigned (eraseEdges (E₁ : Set _) fin2Row0))
      (magnitudeSkeletonUnsigned 0) := by
    change 2 ≤ dist (shearFin2Map (-2) (magnitudeSkeleton (eraseEdges (E₁ : Set _) fin2Row0)))
      (shearFin2Map (-2) (magnitudeSkeleton 0))
    have hpt := dist_le_pi_dist
      (shearFin2Map (-2) (magnitudeSkeleton (eraseEdges (E₁ : Set _) fin2Row0)))
      (shearFin2Map (-2) (magnitudeSkeleton 0)) (0, 0)
    have hv : dist (shearFin2Map (-2) (magnitudeSkeleton (eraseEdges (E₁ : Set _) fin2Row0)) (0, 0))
        (shearFin2Map (-2) (magnitudeSkeleton 0) (0, 0)) = 2 := by
      simp [shearFin2Map, magnitudeSkeleton_apply, fin2Row0, E₁]
    linarith
  have hd1 : @dist _ m.toDist
      (magnitudeSkeletonUnsigned fin2Row0) (magnitudeSkeletonUnsigned 0) ≤ 1 := by
    change dist (shearFin2Map (-2) (magnitudeSkeleton fin2Row0))
      (shearFin2Map (-2) (magnitudeSkeleton 0)) ≤ 1
    rw [dist_pi_le_iff zero_le_one]; rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [shearFin2Map, magnitudeSkeleton_apply, fin2Row0]; norm_num
  simp only [eraseEdges_of_eq_empty _ Finset.coe_empty] at hle; linarith

/-- Monotonicity for dissimilarities on `UnsignedNetwork ι`. -/
def IsMonotonicUnsignedDissimilarity [Fintype ι] [DecidableEq ι]
    (d : UnsignedNetwork ι → UnsignedNetwork ι → ℝ) : Prop :=
  ∀ (U₁ U₂ : UnsignedNetwork ι) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ edgeSupport U₁.1 \ edgeSupport U₂.1 → E₂ ⊆ edgeSupport U₂.1 \ edgeSupport U₁.1 →
    d (eraseUnsignedEdges E₁ U₁) (eraseUnsignedEdges E₂ U₂) ≤ d U₁ U₂

/-- Monotonicity for similarities on `UnsignedNetwork ι`. -/
def IsMonotonicUnsignedSimilarity [Fintype ι] [DecidableEq ι]
    (S : UnsignedNetwork ι → UnsignedNetwork ι → ℝ) : Prop :=
  ∀ (U₁ U₂ : UnsignedNetwork ι) (E₁ E₂ : Finset (ι × ι)),
    E₁ ⊆ edgeSupport U₁.1 \ edgeSupport U₂.1 → E₂ ⊆ edgeSupport U₂.1 \ edgeSupport U₁.1 →
    S U₁ U₂ ≤ S (eraseUnsignedEdges E₁ U₁) (eraseUnsignedEdges E₂ U₂)

/-- Sparsity-savviness for similarities on `UnsignedNetwork ι`. -/
def IsSparsitySavvyUnsigned [Fintype ι] [DecidableEq ι]
    (S : UnsignedNetwork ι → UnsignedNetwork ι → ℝ) : Prop :=
  ∀ (U₁ U₂ : UnsignedNetwork ι) (E : Finset (ι × ι)),
    E ⊆ edgeSupport U₁.1 ∩ edgeSupport U₂.1 →
    S (eraseUnsignedEdges E U₁) (eraseUnsignedEdges E U₂) ≤ S U₁ U₂

private lemma agreement_jordan_split [Fintype ι] [DecidableEq ι]
    {A₁ A₂ : Matrix ι ι ℝ} {E : Finset (ι × ι)} (hE : E ⊆ nontrivialSignAgreements A₁ A₂) :
    let Ep := E ∩ edgeSupport (posPartMatrix A₁)
    let En := E ∩ edgeSupport (negPartMatrix A₁)
    Ep ⊆ edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂) ∧
    En ⊆ edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂) ∧
    posPartMatrix (eraseEdges (E : Set _) A₁) = eraseEdges (Ep : Set _) (posPartMatrix A₁) ∧
    posPartMatrix (eraseEdges (E : Set _) A₂) = eraseEdges (Ep : Set _) (posPartMatrix A₂) ∧
    negPartMatrix (eraseEdges (E : Set _) A₁) = eraseEdges (En : Set _) (negPartMatrix A₁) ∧
    negPartMatrix (eraseEdges (E : Set _) A₂) = eraseEdges (En : Set _) (negPartMatrix A₂) := by
  intro Ep En
  have hEp : Ep ⊆ edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂) := by
    intro e he; rcases Finset.mem_inter.mp he with ⟨heE, hep⟩
    have hnt := mem_nontrivialSignAgreements.mp (hE heE)
    have hp₁ : 0 < A₁ e.1 e.2 := mem_edgeSupport_posPartMatrix.mp hep
    have hp₂ : 0 < A₂ e.1 e.2 := by
      rcases lt_trichotomy (A₂ e.1 e.2) 0 with h | h | h
      · have hs := hnt.2.2; rw [realSign_of_pos hp₁, realSign_of_neg h] at hs; norm_num at hs
      · exact (hnt.2.1 h).elim
      · exact h
    exact Finset.mem_inter.mpr ⟨hep, mem_edgeSupport_posPartMatrix.mpr hp₂⟩
  have hEn : En ⊆ edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂) := by
    intro e he; rcases Finset.mem_inter.mp he with ⟨heE, hen⟩
    have hnt := mem_nontrivialSignAgreements.mp (hE heE)
    have hn₁ : A₁ e.1 e.2 < 0 := mem_edgeSupport_negPartMatrix.mp hen
    have hn₂ : A₂ e.1 e.2 < 0 := by
      rcases lt_trichotomy (A₂ e.1 e.2) 0 with h | h | h
      · exact h
      · exact (hnt.2.1 h).elim
      · have hs := hnt.2.2; rw [realSign_of_neg hn₁, realSign_of_pos h] at hs; norm_num at hs
    exact Finset.mem_inter.mpr ⟨hen, mem_edgeSupport_negPartMatrix.mpr hn₂⟩
  have hEp₂ : Ep = E ∩ edgeSupport (posPartMatrix A₂) := by
    ext e; simp only [Ep, Finset.mem_inter, mem_edgeSupport_posPartMatrix]
    refine ⟨fun ⟨heE, hp₁⟩ ↦ ⟨heE, mem_edgeSupport_posPartMatrix.mp
        (Finset.mem_inter.mp (hEp (Finset.mem_inter.mpr
          ⟨heE, mem_edgeSupport_posPartMatrix.mpr hp₁⟩))).2⟩,
      fun ⟨heE, hp₂⟩ ↦ ⟨heE, ?_⟩⟩
    have hnt := mem_nontrivialSignAgreements.mp (hE heE)
    rcases lt_trichotomy (A₁ e.1 e.2) 0 with h | h | h
    · have hs := hnt.2.2; rw [realSign_of_neg h, realSign_of_pos hp₂] at hs; norm_num at hs
    · exact (hnt.1 h).elim
    · exact h
  have hEn₂ : En = E ∩ edgeSupport (negPartMatrix A₂) := by
    ext e; simp only [En, Finset.mem_inter, mem_edgeSupport_negPartMatrix]
    refine ⟨fun ⟨heE, hn₁⟩ ↦ ⟨heE, mem_edgeSupport_negPartMatrix.mp
        (Finset.mem_inter.mp (hEn (Finset.mem_inter.mpr
          ⟨heE, mem_edgeSupport_negPartMatrix.mpr hn₁⟩))).2⟩,
      fun ⟨heE, hn₂⟩ ↦ ⟨heE, ?_⟩⟩
    have hnt := mem_nontrivialSignAgreements.mp (hE heE)
    rcases lt_trichotomy (A₁ e.1 e.2) 0 with h | h | h
    · exact h
    · exact (hnt.1 h).elim
    · have hs := hnt.2.2; rw [realSign_of_pos h, realSign_of_neg hn₂] at hs; norm_num at hs
  have hpe : ∀ (A : Matrix ι ι ℝ) (F : Finset (ι × ι)), F = E ∩ edgeSupport (posPartMatrix A) →
      posPartMatrix (eraseEdges (E : Set _) A) = eraseEdges (F : Set _) (posPartMatrix A) := by
    intro A F hF; rw [hF]; ext i j; simp only [posPartMatrix_apply, eraseEdges_apply]
    by_cases he : (i, j) ∈ E <;> rcases lt_trichotomy (A i j) 0 with h | h | h
    · simp [he, max_eq_right h.le]
    · simp [he, h]
    · simp [he, h]
    · simp [he]
    · simp [he]
    · simp [he]
  have hne : ∀ (A : Matrix ι ι ℝ) (F : Finset (ι × ι)), F = E ∩ edgeSupport (negPartMatrix A) →
      negPartMatrix (eraseEdges (E : Set _) A) = eraseEdges (F : Set _) (negPartMatrix A) := by
    intro A F hF; rw [hF]; ext i j; simp only [negPartMatrix_apply, eraseEdges_apply]
    by_cases he : (i, j) ∈ E <;> rcases lt_trichotomy (A i j) 0 with h | h | h
    · simp [he, h]
    · simp [he, h]
    · simp [he, max_eq_right (neg_nonpos.mpr h.le)]
    · simp [he]
    · simp [he]
    · simp [he]
  exact ⟨hEp, hEn, hpe A₁ Ep rfl, hpe A₂ Ep hEp₂, hne A₁ En rfl, hne A₂ En hEn₂⟩

/-- Constant nonnegative conic combinations `c₁ · f(A₁⁺, A₂⁺) + c₂ · f(A₁⁻, A₂⁻)` (`0 ≤ c₁, c₂`)
lift unsigned dissimilarity monotonicity to `SatisfiesStrongDPP`, unsigned similarity monotonicity
to `SatisfiesStrongDPPSim`, and unsigned sparsity-savviness to `IsSparsitySavvy`. -/
theorem constWeighted_jordan_claims7_8_9 [Fintype ι] [DecidableEq ι] {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (∀ d : UnsignedNetwork ι → UnsignedNetwork ι → ℝ, IsMonotonicUnsignedDissimilarity d →
      SatisfiesStrongDPP fun A₁ A₂ ↦
        c₁ * d (posPartUnsigned A₁) (posPartUnsigned A₂) +
          c₂ * d (negPartUnsigned A₁) (negPartUnsigned A₂)) ∧
    (∀ S : UnsignedNetwork ι → UnsignedNetwork ι → ℝ, IsMonotonicUnsignedSimilarity S →
      SatisfiesStrongDPPSim fun A₁ A₂ ↦
        c₁ * S (posPartUnsigned A₁) (posPartUnsigned A₂) +
          c₂ * S (negPartUnsigned A₁) (negPartUnsigned A₂)) ∧
    (∀ S : UnsignedNetwork ι → UnsignedNetwork ι → ℝ, IsSparsitySavvyUnsigned S →
      IsSparsitySavvy fun A₁ A₂ ↦
        c₁ * S (posPartUnsigned A₁) (posPartUnsigned A₂) +
          c₂ * S (negPartUnsigned A₁) (negPartUnsigned A₂)) := by
  have h7 : ∀ d : UnsignedNetwork ι → UnsignedNetwork ι → ℝ, IsMonotonicUnsignedDissimilarity d →
      SatisfiesStrongDPP fun A₁ A₂ ↦
        c₁ * d (posPartUnsigned A₁) (posPartUnsigned A₂) +
          c₂ * d (negPartUnsigned A₁) (negPartUnsigned A₂) := by
    intro d hd; rw [satisfiesStrongDPP_iff_simultaneousJordanMonotonicity,
      satisfiesSimultaneousJordanMonotonicity_iff]
    intro A₁ A₂ E₁p E₂p E₁n E₂n h₁p h₂p h₁n h₂n
    have hp1 : posPartUnsigned (eraseEdges (E₁p : Set _) (posPartMatrix A₁) -
        eraseEdges (E₁n : Set _) (negPartMatrix A₁)) =
        eraseUnsignedEdges E₁p (posPartUnsigned A₁) :=
      Subtype.ext (posPartMatrix_eraseEdges_jordan
        (h₁p.trans Finset.sdiff_subset) (h₁n.trans Finset.sdiff_subset))
    have hp2 : posPartUnsigned (eraseEdges (E₂p : Set _) (posPartMatrix A₂) -
        eraseEdges (E₂n : Set _) (negPartMatrix A₂)) =
        eraseUnsignedEdges E₂p (posPartUnsigned A₂) :=
      Subtype.ext (posPartMatrix_eraseEdges_jordan
        (h₂p.trans Finset.sdiff_subset) (h₂n.trans Finset.sdiff_subset))
    have hn1 : negPartUnsigned (eraseEdges (E₁p : Set _) (posPartMatrix A₁) -
        eraseEdges (E₁n : Set _) (negPartMatrix A₁)) =
        eraseUnsignedEdges E₁n (negPartUnsigned A₁) :=
      Subtype.ext (negPartMatrix_eraseEdges_jordan
        (h₁p.trans Finset.sdiff_subset) (h₁n.trans Finset.sdiff_subset))
    have hn2 : negPartUnsigned (eraseEdges (E₂p : Set _) (posPartMatrix A₂) -
        eraseEdges (E₂n : Set _) (negPartMatrix A₂)) =
        eraseUnsignedEdges E₂n (negPartUnsigned A₂) :=
      Subtype.ext (negPartMatrix_eraseEdges_jordan
        (h₂p.trans Finset.sdiff_subset) (h₂n.trans Finset.sdiff_subset))
    rw [hp1, hp2, hn1, hn2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd _ _ E₁p E₂p h₁p h₂p) hc₁)
      (mul_le_mul_of_nonneg_left (hd _ _ E₁n E₂n h₁n h₂n) hc₂)
  refine ⟨h7, fun S hS ↦ ?_, fun S hS ↦ isSparsitySavvy_iff.mpr fun A₁ A₂ E hE ↦ ?_⟩
  · have hd := h7 (fun U₁ U₂ ↦ -S U₁ U₂) (fun U₁ U₂ E₁ E₂ h₁ h₂ ↦ neg_le_neg (hS U₁ U₂ E₁ E₂ h₁ h₂))
    have hsim := (dpp_strictAnti_duality _ (fun _ _ h ↦ neg_lt_neg h)).2.2.mp hd
    have heq : (fun A₁ A₂ ↦ -(c₁ * -S (posPartUnsigned A₁) (posPartUnsigned A₂) +
        c₂ * -S (negPartUnsigned A₁) (negPartUnsigned A₂))) =
        (fun A₁ A₂ ↦ c₁ * S (posPartUnsigned A₁) (posPartUnsigned A₂) +
          c₂ * S (negPartUnsigned A₁) (negPartUnsigned A₂)) := by ext; ring
    rwa [heq] at hsim
  · obtain ⟨hEp, hEn, hp1, hp2, hn1, hn2⟩ := agreement_jordan_split hE
    have up1 : posPartUnsigned (eraseEdges (E : Set _) A₁) =
        eraseUnsignedEdges (E ∩ edgeSupport (posPartMatrix A₁)) (posPartUnsigned A₁) :=
      Subtype.ext hp1
    have up2 : posPartUnsigned (eraseEdges (E : Set _) A₂) =
        eraseUnsignedEdges (E ∩ edgeSupport (posPartMatrix A₁)) (posPartUnsigned A₂) :=
      Subtype.ext hp2
    have un1 : negPartUnsigned (eraseEdges (E : Set _) A₁) =
        eraseUnsignedEdges (E ∩ edgeSupport (negPartMatrix A₁)) (negPartUnsigned A₁) :=
      Subtype.ext hn1
    have un2 : negPartUnsigned (eraseEdges (E : Set _) A₂) =
        eraseUnsignedEdges (E ∩ edgeSupport (negPartMatrix A₁)) (negPartUnsigned A₂) :=
      Subtype.ext hn2
    rw [up1, up2, un1, un2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hS _ _ _ hEp) hc₁)
      (mul_le_mul_of_nonneg_left (hS _ _ _ hEn) hc₂)

/-- `unsignedJaccard` on `UnsignedNetwork ι` satisfies both `IsMonotonicUnsignedSimilarity` and
`IsSparsitySavvyUnsigned`. -/
theorem unsignedJaccard_unsigned_monotonic_and_sparsitySavvy [Fintype ι] [DecidableEq ι] :
    IsMonotonicUnsignedSimilarity (fun U₁ U₂ : UnsignedNetwork ι ↦ unsignedJaccard U₁.1 U₂.1) ∧
    IsSparsitySavvyUnsigned (fun U₁ U₂ : UnsignedNetwork ι ↦ unsignedJaccard U₁.1 U₂.1) := by
  refine ⟨fun U₁ U₂ E₁ E₂ hE₁ hE₂ ↦ ?_, fun U₁ U₂ E hE ↦ ?_⟩
  · change unsignedJaccard U₁.1 U₂.1 ≤
      unsignedJaccard (eraseEdges (E₁ : Set _) U₁.1) (eraseEdges (E₂ : Set _) U₂.1)
    rw [unsignedJaccard_eq_inter_div_union, unsignedJaccard_eq_inter_div_union,
      edgeSupport_eraseEdges, edgeSupport_eraseEdges]
    have hinter : (edgeSupport U₁.1 \ E₁) ∩ (edgeSupport U₂.1 \ E₂) =
        edgeSupport U₁.1 ∩ edgeSupport U₂.1 := by
      ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, fun he ↦ (Finset.mem_sdiff.mp (hE₁ he)).2 h.2⟩,
        ⟨h.2, fun he ↦ (Finset.mem_sdiff.mp (hE₂ he)).2 h.1⟩⟩⟩
    have hunion : (edgeSupport U₁.1 \ E₁) ∪ (edgeSupport U₂.1 \ E₂) ⊆
        edgeSupport U₁.1 ∪ edgeSupport U₂.1 :=
      Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset
    rw [hinter]
    by_cases hemp : (edgeSupport U₁.1 ∩ edgeSupport U₂.1).Nonempty
    · have hne' : ((edgeSupport U₁.1 \ E₁) ∪ (edgeSupport U₂.1 \ E₂)).Nonempty :=
        Finset.Nonempty.mono Finset.inter_subset_union (hinter ▸ hemp)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
        (Nat.cast_pos.mpr (Finset.card_pos.mpr hne'))
        (Nat.cast_le.mpr (Finset.card_le_card hunion))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hemp]; simp
  · change unsignedJaccard (eraseEdges (E : Set _) U₁.1) (eraseEdges (E : Set _) U₂.1) ≤
      unsignedJaccard U₁.1 U₂.1
    rw [unsignedJaccard_eq_inter_div_union, unsignedJaccard_eq_inter_div_union,
      edgeSupport_eraseEdges, edgeSupport_eraseEdges]
    have hinter : (edgeSupport U₁.1 \ E) ∩ (edgeSupport U₂.1 \ E) =
        (edgeSupport U₁.1 ∩ edgeSupport U₂.1) \ E := by ext; simp; tauto
    have hunion : (edgeSupport U₁.1 \ E) ∪ (edgeSupport U₂.1 \ E) =
        (edgeSupport U₁.1 ∪ edgeSupport U₂.1) \ E := by ext; simp; tauto
    rw [hinter, hunion, Finset.card_sdiff, Finset.inter_eq_left.mpr hE,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (hE.trans Finset.inter_subset_union)]
    set a := (edgeSupport U₁.1 ∩ edgeSupport U₂.1).card
    set b := (edgeSupport U₁.1 ∪ edgeSupport U₂.1).card
    have hab : a ≤ b := Finset.card_le_card Finset.inter_subset_union
    have hEb : E.card ≤ b := Finset.card_le_card (hE.trans Finset.inter_subset_union)
    have hEa : E.card ≤ a := Finset.card_le_card hE
    rw [Nat.cast_sub hEa, Nat.cast_sub hEb]
    by_cases hbE : b = E.card
    · have haE : a = E.card := le_antisymm (hbE ▸ hab) hEa
      simp only [hbE, haE, sub_self, zero_div]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hd1 : (0 : ℝ) < (b : ℝ) - (E.card : ℝ) :=
        sub_pos.mpr (Nat.cast_lt.mpr (lt_of_le_of_ne hEb (Ne.symm hbE)))
      have hd2 : (0 : ℝ) < (b : ℝ) := by linarith [(Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card)]
      rw [div_le_div_iff₀ hd1 hd2]
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      have : (0 : ℝ) ≤ (E.card : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Network-dependent nonnegative weights `c₁(A₁, A₂), c₂(A₁, A₂) ≥ 0` on `Matrix (Fin 2) (Fin 2) ℝ`
can break monotonicity, weak/strong double penalization, and sparsity-savviness even when the base
unsigned dissimilarity (`entrywiseL1Norm`) and unsigned similarity (`unsignedJaccard`) satisfy all
corresponding unsigned axioms. -/
theorem variable_weights_claims7_8_9_counterexamples :
    (∃ (c₁ c₂ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      (∀ A₁ A₂, 0 ≤ c₁ A₁ A₂ ∧ 0 ≤ c₂ A₁ A₂) ∧
      let D := fun A₁ A₂ ↦ c₁ A₁ A₂ * entrywiseL1Norm (posPartMatrix A₁ - posPartMatrix A₂) +
          c₂ A₁ A₂ * entrywiseL1Norm (negPartMatrix A₁ - negPartMatrix A₂);
      ¬ IsMonotonicDissimilarity D ∧ ¬ SatisfiesWeakDPP D ∧ ¬ SatisfiesStrongDPP D) ∧
    (∃ (c₁ c₂ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      (∀ A₁ A₂, 0 ≤ c₁ A₁ A₂ ∧ 0 ≤ c₂ A₁ A₂) ∧
      let S := fun A₁ A₂ ↦ c₁ A₁ A₂ * unsignedJaccard (posPartMatrix A₁) (posPartMatrix A₂) +
          c₂ A₁ A₂ * unsignedJaccard (negPartMatrix A₁) (negPartMatrix A₂);
      ¬ IsMonotonicSimilarity S ∧ ¬ SatisfiesWeakDPPSim S ∧ ¬ SatisfiesStrongDPPSim S) ∧
    (∃ (c₁ c₂ : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ),
      (∀ A₁ A₂, 0 ≤ c₁ A₁ A₂ ∧ 0 ≤ c₂ A₁ A₂) ∧
      ¬ IsSparsitySavvy fun A₁ A₂ ↦
        c₁ A₁ A₂ * unsignedJaccard (posPartMatrix A₁) (posPartMatrix A₂) +
          c₂ A₁ A₂ * unsignedJaccard (negPartMatrix A₁) (negPartMatrix A₂)) := by
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1 else 0
  let E00 : Finset (Fin 2 × Fin 2) := {(0, 0)}
  have hc1_2 : (edgeSupport (posPartMatrix fin2Row0)).card = 2 := by
    have h : edgeSupport (posPartMatrix fin2Row0) = {(0, 0), (0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2Row0]
    rw [h]; decide
  have hc1_1 : (edgeSupport (posPartMatrix (eraseEdges (E00 : Set _) fin2Row0))).card = 1 := by
    have h : edgeSupport (posPartMatrix (eraseEdges (E00 : Set _) fin2Row0)) = {(0, 1)} := by
      ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [fin2Row0, E00]
    rw [h]; decide
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun _ B₂ ↦ if posPartMatrix B₂ = 0 ∨ negPartMatrix B₂ = 0 then 10 else 0,
      fun _ _ ↦ 1, fun _ _ ↦ ⟨by dsimp only; split_ifs <;> norm_num, zero_le_one⟩, ?_⟩
    dsimp only
    let D : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun B₁ B₂ ↦
      (if posPartMatrix B₂ = 0 ∨ negPartMatrix B₂ = 0 then 10 else 0) *
        entrywiseL1Norm (posPartMatrix B₁ - posPartMatrix B₂) +
        1 * entrywiseL1Norm (negPartMatrix B₁ - negPartMatrix B₂)
    have hp2 : posPartMatrix A₂ ≠ 0 := fun h ↦ by
      have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h; simp [A₂] at this
    have hn2 : negPartMatrix A₂ ≠ 0 := fun h ↦ by
      have := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h; simp [A₂] at this
    have hnm : ¬ IsMonotonicDissimilarity D := fun hmono ↦ by
      let E01 : Finset (Fin 2 × Fin 2) := {(0, 1)}
      have hle := isMonotonicDissimilarity_iff.mp hmono fin2E00 A₂ ∅ E01 (Finset.empty_subset _)
        (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [fin2E00, A₂])
      have hp0 : posPartMatrix (eraseEdges (E01 : Set _) A₂) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, E01]
      have hns : negPartMatrix (eraseEdges (E01 : Set _) A₂) = negPartMatrix A₂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, E01]
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, D, hp2, hn2, hp0, hns,
        or_self, true_or, ↓reduceIte] at hle
      have h1 : entrywiseL1Norm (negPartMatrix fin2E00 - negPartMatrix A₂) = 1 := by
        simp [entrywiseL1Norm_def, Fin.sum_univ_two, fin2E00, A₂]
      have h2 : entrywiseL1Norm (posPartMatrix fin2E00 - 0) = 1 := by
        simp [entrywiseL1Norm_def, Fin.sum_univ_two, fin2E00]
      linarith
    have hnw : ¬ SatisfiesWeakDPP D := fun hweak ↦ by
      have hsub : E00 ⊆ nontrivialSignDisagreements fin2E00 A₂ := fun e he ↦ by
        rcases Finset.mem_singleton.mp he with rfl
        simp [fin2E00, A₂, realSign_of_pos zero_lt_one,
          realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
      have hle := satisfiesWeakDPP_iff.mp hweak fin2E00 A₂ ∅ E00 (Finset.empty_subset _) hsub
        (Finset.disjoint_empty_left _)
      have hn0 : negPartMatrix (eraseEdges (E00 : Set _) A₂) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, E00]
      have hps : posPartMatrix (eraseEdges (E00 : Set _) A₂) = posPartMatrix A₂ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, E00]
      simp only [eraseEdges_of_eq_empty _ Finset.coe_empty, D, hp2, hn2, hps, hn0,
        or_self, or_true, ↓reduceIte] at hle
      have h1 : entrywiseL1Norm (negPartMatrix fin2E00 - negPartMatrix A₂) = 1 := by
        simp [entrywiseL1Norm_def, Fin.sum_univ_two, fin2E00, A₂]
      have h2 : entrywiseL1Norm (posPartMatrix fin2E00 - posPartMatrix A₂) = 2 := by
        simp [entrywiseL1Norm_def, Fin.sum_univ_two, fin2E00, A₂]; norm_num
      have h3 : entrywiseL1Norm (negPartMatrix fin2E00 - 0) = 0 := by
        simp [entrywiseL1Norm_def, Fin.sum_univ_two, fin2E00]
      linarith
    exact ⟨hnm, hnw, fun hs ↦ hnw ((satisfiesStrongDPP_iff_monotonic_and_weakDPP D).mp hs).2⟩
  · refine ⟨fun B₁ _ ↦ if (edgeSupport (posPartMatrix B₁)).card = 1 then 0 else 1, fun _ _ ↦ 0,
      fun _ _ ↦ ⟨by dsimp only; split_ifs <;> norm_num, le_rfl⟩, ?_⟩
    dsimp only
    let S : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ → ℝ := fun B₁ B₂ ↦
      (if (edgeSupport (posPartMatrix B₁)).card = 1 then 0 else 1) *
        unsignedJaccard (posPartMatrix B₁) (posPartMatrix B₂) +
        0 * unsignedJaccard (negPartMatrix B₁) (negPartMatrix B₂)
    have hnm : ¬ IsMonotonicSimilarity S := fun hmono ↦ by
      let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      have hle := isMonotonicSimilarity_iff.mp hmono fin2Row0 B₂ E00 ∅
        (fun e he ↦ by rcases Finset.mem_singleton.mp he with rfl; simp [fin2Row0, B₂])
        (Finset.empty_subset _)
      have hj : 0 < unsignedJaccard (posPartMatrix fin2Row0) (posPartMatrix B₂) := by
        rw [unsignedJaccard_eq_inter_div_union]
        have hi : (0, 1) ∈ edgeSupport (posPartMatrix fin2Row0) ∩ edgeSupport (posPartMatrix B₂) :=
          by simp [fin2Row0, B₂]
        exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 1), hi⟩))
          (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 1), Finset.inter_subset_union hi⟩))
      rw [eraseEdges_of_eq_empty _ Finset.coe_empty] at hle
      dsimp only [S] at hle; rw [hc1_2, hc1_1] at hle; norm_num at hle; linarith
    have hnw : ¬ SatisfiesWeakDPPSim S := fun hweak ↦ by
      have hsub : E00 ⊆ nontrivialSignDisagreements fin2Row0 A₂ := fun e he ↦ by
        rcases Finset.mem_singleton.mp he with rfl
        simp [fin2Row0, A₂, realSign_of_pos zero_lt_one,
          realSign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
      have hle := satisfiesWeakDPPSim_iff.mp hweak fin2Row0 A₂ E00 ∅ hsub (Finset.empty_subset _)
        (Finset.disjoint_empty_right E00)
      have hj : 0 < unsignedJaccard (posPartMatrix fin2Row0) (posPartMatrix A₂) := by
        rw [unsignedJaccard_eq_inter_div_union]
        have hi : (0, 1) ∈ edgeSupport (posPartMatrix fin2Row0) ∩ edgeSupport (posPartMatrix A₂) :=
          by simp [fin2Row0, A₂]
        exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 1), hi⟩))
          (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨(0, 1), Finset.inter_subset_union hi⟩))
      rw [eraseEdges_of_eq_empty _ Finset.coe_empty] at hle
      dsimp only [S] at hle; rw [hc1_2, hc1_1] at hle; norm_num at hle; linarith
    exact ⟨hnm, hnw, fun hs ↦ hnw <| satisfiesWeakDPPSim_iff.mpr
      fun B₁ B₂ F₁ F₂ h₁ h₂ _ ↦ (satisfiesStrongDPPSim_def.mp hs).2 B₁ B₂ F₁ F₂ h₁ h₂⟩
  · refine ⟨fun B₁ _ ↦ if (edgeSupport (posPartMatrix B₁)).card = 1 then 1 else 0, fun _ _ ↦ 0,
      fun _ _ ↦ ⟨by dsimp only; split_ifs <;> norm_num, le_rfl⟩, fun hsavvy ↦ ?_⟩
    have hle := isSparsitySavvy_iff.mp hsavvy fin2Row0 fin2Row0 E00 fun e he ↦ by
      rcases Finset.mem_singleton.mp he with rfl; simp [fin2Row0]
    have hj : unsignedJaccard (posPartMatrix (eraseEdges (E00 : Set _) fin2Row0))
        (posPartMatrix (eraseEdges (E00 : Set _) fin2Row0)) = 1 := by
      rw [unsignedJaccard_eq_inter_div_union, Finset.inter_self, Finset.union_self, hc1_1]; norm_num
    dsimp only at hle; rw [hc1_2, hc1_1, hj] at hle; norm_num at hle

/-- First-argument strong double penalization for `relativeL1Error` against a fixed ground-truth
matrix `Astar`. -/
theorem relativeL1Error_first_arg_dpp [Fintype ι] [DecidableEq ι]
    (Ahat Astar : Matrix ι ι ℝ) (E₁ : Finset (ι × ι))
    (hE₁ : E₁ ⊆ (edgeSupport Ahat \ edgeSupport Astar) ∪ nontrivialSignDisagreements Ahat Astar) :
    relativeL1Error (eraseEdges (E₁ : Set (ι × ι)) Ahat) Astar ≤ relativeL1Error Ahat Astar := by
  rw [relativeL1Error_def, relativeL1Error_def]
  refine div_le_div_of_nonneg_right ?_ (entrywiseL1Norm_nonneg Astar)
  have hstrong := (satisfiesStrongDPP_iff_union_erasure
    (fun B₁ B₂ : Matrix ι ι ℝ ↦ entrywiseL1Norm (B₁ - B₂))).mp
    entrywiseL1_frobenius_matusita_satisfiesStrongDPP.1
  simpa only [eraseEdges_of_eq_empty _ Finset.coe_empty] using
    hstrong Ahat Astar E₁ ∅ hE₁ (Finset.empty_subset _)

/-- Unweighted `mixedSignJaccard` satisfies both `SatisfiesStrongDPPSim` and `IsSparsitySavvy`
unconditionally, despite its network-dependent convex combination weights. -/
theorem mixedSignJaccard_strongDPPSim_and_sparsitySavvy [Fintype ι] [DecidableEq ι] :
    SatisfiesStrongDPPSim (mixedSignJaccard (ι := ι)) ∧
    IsSparsitySavvy (mixedSignJaccard (ι := ι)) := by
  refine ⟨?_, isSparsitySavvy_iff.mpr fun A₁ A₂ E hE ↦ ?_⟩
  · have hneg : SatisfiesStrongDPP fun A₁ A₂ : Matrix ι ι ℝ ↦ -mixedSignJaccard A₁ A₂ := by
      rw [satisfiesStrongDPP_iff_simultaneousJordanMonotonicity,
        satisfiesSimultaneousJordanMonotonicity_iff]
      intro A₁ A₂ E₁p E₂p E₁n E₂n h₁p h₂p h₁n h₂n; rw [neg_le_neg_iff]
      rw [mixedSignJaccard_eq_inter_union, mixedSignJaccard_eq_inter_union,
        posPartMatrix_eraseEdges_jordan (h₁p.trans Finset.sdiff_subset)
          (h₁n.trans Finset.sdiff_subset),
        posPartMatrix_eraseEdges_jordan (h₂p.trans Finset.sdiff_subset)
          (h₂n.trans Finset.sdiff_subset),
        negPartMatrix_eraseEdges_jordan (h₁p.trans Finset.sdiff_subset)
          (h₁n.trans Finset.sdiff_subset),
        negPartMatrix_eraseEdges_jordan (h₂p.trans Finset.sdiff_subset)
          (h₂n.trans Finset.sdiff_subset),
        edgeSupport_eraseEdges, edgeSupport_eraseEdges,
        edgeSupport_eraseEdges, edgeSupport_eraseEdges]
      have hi : ∀ (B₁ B₂ : Matrix ι ι ℝ) (F₁ F₂ : Finset (ι × ι)),
          F₁ ⊆ edgeSupport B₁ \ edgeSupport B₂ → F₂ ⊆ edgeSupport B₂ \ edgeSupport B₁ →
          (edgeSupport B₁ \ F₁) ∩ (edgeSupport B₂ \ F₂) = edgeSupport B₁ ∩ edgeSupport B₂ := by
        intro B₁ B₂ F₁ F₂ h₁ h₂; ext e; simp only [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun h ↦ ⟨h.1.1, h.2.1⟩, fun h ↦ ⟨⟨h.1, fun hf ↦ (Finset.mem_sdiff.mp (h₁ hf)).2 h.2⟩,
          ⟨h.2, fun hf ↦ (Finset.mem_sdiff.mp (h₂ hf)).2 h.1⟩⟩⟩
      rw [hi _ _ E₁p E₂p h₁p h₂p, hi _ _ E₁n E₂n h₁n h₂n]
      have hup : (edgeSupport (posPartMatrix A₁) \ E₁p) ∪ (edgeSupport (posPartMatrix A₂) \ E₂p) ⊆
          edgeSupport (posPartMatrix A₁) ∪ edgeSupport (posPartMatrix A₂) :=
        Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset
      have hun : (edgeSupport (negPartMatrix A₁) \ E₁n) ∪ (edgeSupport (negPartMatrix A₂) \ E₂n) ⊆
          edgeSupport (negPartMatrix A₁) ∪ edgeSupport (negPartMatrix A₂) :=
        Finset.union_subset_union Finset.sdiff_subset Finset.sdiff_subset
      by_cases hnum : (edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂)).card +
          (edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂)).card = 0
      · obtain ⟨hp0, hn0⟩ := Nat.add_eq_zero_iff.mp hnum; simp [hp0, hn0]
      · have hnp : (0 : ℝ) <
            ((edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂)).card : ℝ) +
              ((edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂)).card : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero hnum
        have hlp : (edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂)).card ≤
            ((edgeSupport (posPartMatrix A₁) \ E₁p) ∪
              (edgeSupport (posPartMatrix A₂) \ E₂p)).card := by
          rw [← hi _ _ E₁p E₂p h₁p h₂p]; exact Finset.card_le_card Finset.inter_subset_union
        have hln : (edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂)).card ≤
            ((edgeSupport (negPartMatrix A₁) \ E₁n) ∪
              (edgeSupport (negPartMatrix A₂) \ E₂n)).card := by
          rw [← hi _ _ E₁n E₂n h₁n h₂n]; exact Finset.card_le_card Finset.inter_subset_union
        have hdp : (0 : ℝ) < (((edgeSupport (posPartMatrix A₁) \ E₁p) ∪
              (edgeSupport (posPartMatrix A₂) \ E₂p)).card : ℝ) +
            (((edgeSupport (negPartMatrix A₁) \ E₁n) ∪
              (edgeSupport (negPartMatrix A₂) \ E₂n)).card : ℝ) := by
          have : 0 < ((edgeSupport (posPartMatrix A₁) \ E₁p) ∪
                (edgeSupport (posPartMatrix A₂) \ E₂p)).card +
              ((edgeSupport (negPartMatrix A₁) \ E₁n) ∪
                (edgeSupport (negPartMatrix A₂) \ E₂n)).card := by
            linarith [Nat.pos_of_ne_zero hnum]
          exact_mod_cast this
        exact div_le_div_of_nonneg_left hnp.le hdp
          (add_le_add (Nat.cast_le.mpr (Finset.card_le_card hup))
            (Nat.cast_le.mpr (Finset.card_le_card hun)))
    simpa [neg_neg] using (dpp_strictAnti_duality _ (fun _ _ h ↦ neg_lt_neg h)).2.2.mp hneg
  · obtain ⟨hEp, hEn, hp1, hp2, hn1, hn2⟩ := agreement_jordan_split hE
    rw [mixedSignJaccard_eq_inter_union, mixedSignJaccard_eq_inter_union, hp1, hp2, hn1, hn2,
      edgeSupport_eraseEdges, edgeSupport_eraseEdges,
      edgeSupport_eraseEdges, edgeSupport_eraseEdges]
    have hsi : ∀ (B₁ B₂ : Matrix ι ι ℝ) (F : Finset (ι × ι)),
        (edgeSupport B₁ \ F) ∩ (edgeSupport B₂ \ F) = (edgeSupport B₁ ∩ edgeSupport B₂) \ F := by
      intro _ _ _; ext; simp; tauto
    have hsu : ∀ (B₁ B₂ : Matrix ι ι ℝ) (F : Finset (ι × ι)),
        (edgeSupport B₁ \ F) ∪ (edgeSupport B₂ \ F) = (edgeSupport B₁ ∪ edgeSupport B₂) \ F := by
      intro _ _ _; ext; simp; tauto
    rw [hsi, hsi, hsu, hsu, Finset.card_sdiff, Finset.inter_eq_left.mpr hEp,
      Finset.card_sdiff, Finset.inter_eq_left.mpr hEn,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (hEp.trans Finset.inter_subset_union),
      Finset.card_sdiff, Finset.inter_eq_left.mpr (hEn.trans Finset.inter_subset_union)]
    set Ep := E ∩ edgeSupport (posPartMatrix A₁); set En := E ∩ edgeSupport (negPartMatrix A₁)
    set a := (edgeSupport (posPartMatrix A₁) ∩ edgeSupport (posPartMatrix A₂)).card
    set b := (edgeSupport (posPartMatrix A₁) ∪ edgeSupport (posPartMatrix A₂)).card
    set c := (edgeSupport (negPartMatrix A₁) ∩ edgeSupport (negPartMatrix A₂)).card
    set d := (edgeSupport (negPartMatrix A₁) ∪ edgeSupport (negPartMatrix A₂)).card
    have hab : a ≤ b := Finset.card_le_card Finset.inter_subset_union
    have hcd : c ≤ d := Finset.card_le_card Finset.inter_subset_union
    have hEpa : Ep.card ≤ a := Finset.card_le_card hEp
    have hEnc : En.card ≤ c := Finset.card_le_card hEn
    rw [Nat.cast_sub hEpa, Nat.cast_sub hEnc,
      Nat.cast_sub (hEpa.trans hab), Nat.cast_sub (hEnc.trans hcd)]
    by_cases hbd : b + d = Ep.card + En.card
    · have hb : b = Ep.card := by linarith [hEpa.trans hab, hEnc.trans hcd]
      have hd : d = En.card := by linarith [hEpa.trans hab, hEnc.trans hcd]
      have ha : a = Ep.card := le_antisymm (hb ▸ hab) hEpa
      have hc : c = En.card := le_antisymm (hd ▸ hcd) hEnc
      simp only [ha, hb, hc, hd, sub_self, add_zero, zero_div]
      exact div_nonneg (by positivity) (by positivity)
    · have hlt : Ep.card + En.card < b + d :=
        lt_of_le_of_ne (Nat.add_le_add (hEpa.trans hab) (hEnc.trans hcd)) (Ne.symm hbd)
      have hd1 : (0 : ℝ) < ((b : ℝ) - (Ep.card : ℝ)) + ((d : ℝ) - (En.card : ℝ)) := by
        have h : ((Ep.card + En.card : ℕ) : ℝ) < ((b + d : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
        push_cast at h; linarith
      have hd2 : (0 : ℝ) < (b : ℝ) + (d : ℝ) := by
        have h : (0 : ℝ) < ((b + d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        push_cast at h; exact h
      rw [div_le_div_iff₀ hd1 hd2]
      have : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
      have : (c : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hcd
      have : (0 : ℝ) ≤ (Ep.card : ℝ) := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ (En.card : ℝ) := Nat.cast_nonneg _
      nlinarith

/-- Weighted `weightedMixedSignJaccard` satisfies `SatisfiesStrongDPPSim` unconditionally, yet
violates `IsSparsitySavvy` on `Matrix (Fin 2) (Fin 2) ℝ` when a poorly matched shared edge is
erased. -/
theorem weightedMixedSignJaccard_strongDPPSim_and_not_sparsitySavvy :
    (∀ {κ : Type*} [Fintype κ] [DecidableEq κ],
      SatisfiesStrongDPPSim (weightedMixedSignJaccard (ι := κ))) ∧
    ¬ IsSparsitySavvy (weightedMixedSignJaccard (ι := Fin 2)) := by
  refine ⟨fun {κ} _ _ ↦ ?_, fun hsavvy ↦ ?_⟩
  · have hneg : SatisfiesStrongDPP fun A₁ A₂ : Matrix κ κ ℝ ↦ -weightedMixedSignJaccard A₁ A₂ := by
      rw [satisfiesStrongDPP_iff_simultaneousJordanMonotonicity,
        satisfiesSimultaneousJordanMonotonicity_iff]
      intro A₁ A₂ E₁p E₂p E₁n E₂n h₁p h₂p h₁n h₂n; rw [neg_le_neg_iff]
      rw [weightedMixedSignJaccard_def, weightedMixedSignJaccard_def,
        posPartMatrix_eraseEdges_jordan (h₁p.trans Finset.sdiff_subset)
          (h₁n.trans Finset.sdiff_subset),
        posPartMatrix_eraseEdges_jordan (h₂p.trans Finset.sdiff_subset)
          (h₂n.trans Finset.sdiff_subset),
        negPartMatrix_eraseEdges_jordan (h₁p.trans Finset.sdiff_subset)
          (h₁n.trans Finset.sdiff_subset),
        negPartMatrix_eraseEdges_jordan (h₂p.trans Finset.sdiff_subset)
          (h₂n.trans Finset.sdiff_subset)]
      have hmin : ∀ (B₁ B₂ : Matrix κ κ ℝ) (F₁ F₂ : Finset (κ × κ)),
          (∀ i j, 0 ≤ B₁ i j) → (∀ i j, 0 ≤ B₂ i j) →
          F₁ ⊆ edgeSupport B₁ \ edgeSupport B₂ → F₂ ⊆ edgeSupport B₂ \ edgeSupport B₁ →
          (∑ i, ∑ j, min (eraseEdges (F₁ : Set _) B₁ i j) (eraseEdges (F₂ : Set _) B₂ i j)) =
            ∑ i, ∑ j, min (B₁ i j) (B₂ i j) := by
        intro B₁ B₂ F₁ F₂ hB₁ hB₂ h₁ h₂
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [eraseEdges_apply]
        by_cases hf₁ : (i, j) ∈ F₁
        · have h0 : B₂ i j = 0 := by simpa using (Finset.mem_sdiff.mp (h₁ hf₁)).2
          simp [hf₁, h0, min_eq_right (hB₁ i j)]
        · by_cases hf₂ : (i, j) ∈ F₂
          · have h0 : B₁ i j = 0 := by simpa using (Finset.mem_sdiff.mp (h₂ hf₂)).2
            simp [hf₁, hf₂, h0, min_eq_left (hB₂ i j)]
          · simp [hf₁, hf₂]
      have hmax : ∀ (B₁ B₂ : Matrix κ κ ℝ) (F₁ F₂ : Finset (κ × κ)),
          (∀ i j, 0 ≤ B₁ i j) → (∀ i j, 0 ≤ B₂ i j) →
          (∑ i, ∑ j, max (eraseEdges (F₁ : Set _) B₁ i j) (eraseEdges (F₂ : Set _) B₂ i j)) ≤
            ∑ i, ∑ j, max (B₁ i j) (B₂ i j) := fun B₁ B₂ F₁ F₂ hB₁ hB₂ ↦
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simp only [eraseEdges_apply]
          by_cases hf₁ : (i, j) ∈ F₁ <;> by_cases hf₂ : (i, j) ∈ F₂ <;>
            simp [hf₁, hf₂, hB₁ i j, hB₂ i j, le_max_of_le_left]
      have hp_eq := hmin _ _ E₁p E₂p (posPartMatrix_nonneg A₁) (posPartMatrix_nonneg A₂) h₁p h₂p
      have hn_eq := hmin _ _ E₁n E₂n (negPartMatrix_nonneg A₁) (negPartMatrix_nonneg A₂) h₁n h₂n
      rw [hp_eq, hn_eq]
      set num := (∑ i, ∑ j, min (posPartMatrix A₁ i j) (posPartMatrix A₂ i j)) +
        (∑ i, ∑ j, min (negPartMatrix A₁ i j) (negPartMatrix A₂ i j))
      set den' := (∑ i, ∑ j, max (eraseEdges (E₁p : Set _) (posPartMatrix A₁) i j)
          (eraseEdges (E₂p : Set _) (posPartMatrix A₂) i j)) +
        (∑ i, ∑ j, max (eraseEdges (E₁n : Set _) (negPartMatrix A₁) i j)
          (eraseEdges (E₂n : Set _) (negPartMatrix A₂) i j))
      have hnn : 0 ≤ num := add_nonneg
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          le_min (posPartMatrix_nonneg A₁ i j) (posPartMatrix_nonneg A₂ i j))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          le_min (negPartMatrix_nonneg A₁ i j) (negPartMatrix_nonneg A₂ i j))
      have hle' : num ≤ den' := by
        rw [show num = (∑ i, ∑ j, min (eraseEdges (E₁p : Set _) (posPartMatrix A₁) i j)
              (eraseEdges (E₂p : Set _) (posPartMatrix A₂) i j)) +
            (∑ i, ∑ j, min (eraseEdges (E₁n : Set _) (negPartMatrix A₁) i j)
              (eraseEdges (E₂n : Set _) (negPartMatrix A₂) i j)) by rw [hp_eq, hn_eq]]
        exact add_le_add
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_max)
          (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_max)
      rcases hnn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact div_le_div_of_nonneg_left hpos.le (hpos.trans_le hle')
          (add_le_add (hmax _ _ E₁p E₂p (posPartMatrix_nonneg A₁) (posPartMatrix_nonneg A₂))
            (hmax _ _ E₁n E₂n (negPartMatrix_nonneg A₁) (negPartMatrix_nonneg A₂)))
    simpa [neg_neg] using (dpp_strictAnti_duality _ (fun _ _ h ↦ neg_lt_neg h)).2.2.mp hneg
  · let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 10 else if i = 0 ∧ j = 1 then 1 else 0
    let E : Finset (Fin 2 × Fin 2) := {(0, 0)}
    have hle := isSparsitySavvy_iff.mp hsavvy fin2Row0 A₂ E fun e he ↦ by
      rcases Finset.mem_singleton.mp he with rfl
      simp [fin2Row0, A₂, realSign_of_pos zero_lt_one, realSign_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hv0 : weightedMixedSignJaccard fin2Row0 A₂ = 2 / 11 := by
      simp [weightedMixedSignJaccard_def, Fin.sum_univ_two, fin2Row0, A₂, posPartMatrix_apply,
        negPartMatrix_apply]; norm_num
    have hv1 : weightedMixedSignJaccard (eraseEdges (E : Set _) fin2Row0)
        (eraseEdges (E : Set _) A₂) = 1 := by
      simp [weightedMixedSignJaccard_def, Fin.sum_univ_two, fin2Row0, A₂, E, posPartMatrix_apply,
        negPartMatrix_apply]
    rw [hv0, hv1] at hle; norm_num at hle

end MetricAndConicClaims

/-! ### Section 2: Single-Edge Comparison Plane and Continuous Quadrant Double Penalization -/

section ContinuousQuadrantDPP

variable {ι : Type*} [DecidableEq ι]

/-- Single-edge perturbation `A[e ↦ x]` replacing entry `e` of `A` with `x` and leaving all other
entries unchanged. -/
def updateSingleEdge (A : Matrix ι ι ℝ) (e : ι × ι) (x : ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if (i, j) = e then x else A i j

@[simp] theorem updateSingleEdge_apply (A : Matrix ι ι ℝ) (e : ι × ι) (x : ℝ) (i j : ι) :
    updateSingleEdge A e x i j = if (i, j) = e then x else A i j := (rfl)

@[simp] theorem updateSingleEdge_self (A : Matrix ι ι ℝ) (e : ι × ι) :
    updateSingleEdge A e (A e.1 e.2) = A := by
  ext i j; simp only [updateSingleEdge_apply]; split_ifs with h
  · rw [Prod.mk.injEq] at h; rw [h.1, h.2]
  · rfl

@[simp] theorem updateSingleEdge_zero_eq_eraseEdges (A : Matrix ι ι ℝ) (e : ι × ι) :
    updateSingleEdge A e 0 = eraseEdges ({e} : Set (ι × ι)) A := by ext; simp

/-- Every continuous objective `D` on `Matrix ι ι ℝ × Matrix ι ι ℝ` restricts to a continuous
real-valued function along any continuous single-edge plane trajectory `γ : [0, 1] → ℝ × ℝ`. -/
theorem continuousOn_updateSingleEdge_path (D : Matrix ι ι ℝ × Matrix ι ι ℝ → ℝ)
    (hD : Continuous D) (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) {γ : ℝ → ℝ × ℝ}
    (hγ : ContinuousOn γ (Set.Icc 0 1)) :
    ContinuousOn (fun t ↦ D (updateSingleEdge A₁ e (γ t).1, updateSingleEdge A₂ e (γ t).2))
      (Set.Icc 0 1) := by
  have hc : ∀ A : Matrix ι ι ℝ, Continuous fun x : ℝ ↦ updateSingleEdge A e x := fun A ↦
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      by_cases h : (i, j) = e
      · simpa [updateSingleEdge_apply, h] using continuous_id'
      · simpa [updateSingleEdge_apply, h] using continuous_const
  exact hD.comp_continuousOn
    ((((hc A₁).comp continuous_fst).prodMk ((hc A₂).comp continuous_snd)).comp_continuousOn hγ)

/-- Continuous axis monotonicity: `D` is nondecreasing along single-edge trajectories moving
outward from `(0, 0)` along any of the four coordinate half-axes of `ℝ²`. -/
def ContinuousAxisMonotone (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ∀ (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) (γ : ℝ → ℝ × ℝ), γ 0 = (0, 0) →
    (((∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).2 = 0 ∧ 0 ≤ (γ t).1) ∧
        MonotoneOn (fun t ↦ (γ t).1) (Set.Icc 0 1)) ∨
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).2 = 0 ∧ (γ t).1 ≤ 0) ∧
        AntitoneOn (fun t ↦ (γ t).1) (Set.Icc 0 1)) ∨
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = 0 ∧ 0 ≤ (γ t).2) ∧
        MonotoneOn (fun t ↦ (γ t).2) (Set.Icc 0 1)) ∨
      ((∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 = 0 ∧ (γ t).2 ≤ 0) ∧
        AntitoneOn (fun t ↦ (γ t).2) (Set.Icc 0 1))) →
    MonotoneOn (fun t ↦ D (updateSingleEdge A₁ e (γ t).1) (updateSingleEdge A₂ e (γ t).2))
      (Set.Icc 0 1)

/-- Continuous quadrant double penalization: `ContinuousAxisMonotone` together with monotonicity
along trajectories moving deeper into the opposite-sign quadrants `[0, ∞) × (-∞, 0]` and
`(-∞, 0] × [0, ∞)`. -/
def ContinuousQuadrantDPP (D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ) : Prop :=
  ContinuousAxisMonotone D ∧
    (∀ (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) (γ : ℝ → ℝ × ℝ),
      0 ≤ (γ 0).1 → (γ 0).2 ≤ 0 →
      MonotoneOn (fun t ↦ (γ t).1) (Set.Icc 0 1) → AntitoneOn (fun t ↦ (γ t).2) (Set.Icc 0 1) →
      MonotoneOn (fun t ↦ D (updateSingleEdge A₁ e (γ t).1) (updateSingleEdge A₂ e (γ t).2))
        (Set.Icc 0 1)) ∧
    (∀ (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) (γ : ℝ → ℝ × ℝ),
      (γ 0).1 ≤ 0 → 0 ≤ (γ 0).2 →
      AntitoneOn (fun t ↦ (γ t).1) (Set.Icc 0 1) → MonotoneOn (fun t ↦ (γ t).2) (Set.Icc 0 1) →
      MonotoneOn (fun t ↦ D (updateSingleEdge A₁ e (γ t).1) (updateSingleEdge A₂ e (γ t).2))
        (Set.Icc 0 1))

/-- Any coordinatewise-monotone aggregation `φ` of single-edge penalties `g e` that increase away
from `0` on the two opposite-sign quadrants `[0, ∞) × (-∞, 0]` and `(-∞, 0] × [0, ∞)` satisfies
`ContinuousQuadrantDPP`. -/
theorem orthantMonotone_continuousQuadrantDPP (g : ι × ι → ℝ → ℝ → ℝ)
    (hg_x_neg : ∀ e y, 0 ≤ y → AntitoneOn (fun x ↦ g e x y) (Set.Iic 0))
    (hg_x_pos : ∀ e y, y ≤ 0 → MonotoneOn (fun x ↦ g e x y) (Set.Ici 0))
    (hg_y_neg : ∀ e x, 0 ≤ x → AntitoneOn (fun y ↦ g e x y) (Set.Iic 0))
    (hg_y_pos : ∀ e x, x ≤ 0 → MonotoneOn (fun y ↦ g e x y) (Set.Ici 0))
    (φ : (ι × ι → ℝ) → ℝ) (hφ : ∀ u v : ι × ι → ℝ, (∀ e, u e ≤ v e) → φ u ≤ φ v) :
    ContinuousQuadrantDPP fun A₁ A₂ ↦ φ fun e ↦ g e (A₁ e.1 e.2) (A₂ e.1 e.2) := by
  have hstep : ∀ (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) {x₁ x₂ y₁ y₂ : ℝ}, g e x₁ y₁ ≤ g e x₂ y₂ →
      φ (fun e' ↦ g e' (updateSingleEdge A₁ e x₁ e'.1 e'.2)
          (updateSingleEdge A₂ e y₁ e'.1 e'.2)) ≤
        φ (fun e' ↦ g e' (updateSingleEdge A₁ e x₂ e'.1 e'.2)
          (updateSingleEdge A₂ e y₂ e'.1 e'.2)) := fun A₁ A₂ e {_ _ _ _} hxy ↦
    hφ _ _ fun e' ↦ by
      simp only [updateSingleEdge_apply]; split_ifs with he
      · cases he; exact hxy
      · exact le_rfl
  refine ⟨fun A₁ A₂ e γ _ haxis t₁ ht₁ t₂ ht₂ ht ↦ hstep A₁ A₂ e ?_,
    fun A₁ A₂ e γ hx0 hy0 hmx hay t₁ ht₁ t₂ ht₂ ht ↦ hstep A₁ A₂ e ?_,
    fun A₁ A₂ e γ hx0 hy0 hax hmy t₁ ht₁ t₂ ht₂ ht ↦ hstep A₁ A₂ e ?_⟩
  · rcases haxis with ⟨h1, hm⟩ | ⟨h2, ha⟩ | ⟨h3, hm⟩ | ⟨h4, ha⟩
    · rw [(h1 t₁ ht₁).1, (h1 t₂ ht₂).1]
      exact hg_x_pos e 0 le_rfl (h1 t₁ ht₁).2 (h1 t₂ ht₂).2 (hm ht₁ ht₂ ht)
    · rw [(h2 t₁ ht₁).1, (h2 t₂ ht₂).1]
      exact hg_x_neg e 0 le_rfl (h2 t₂ ht₂).2 (h2 t₁ ht₁).2 (ha ht₁ ht₂ ht)
    · rw [(h3 t₁ ht₁).1, (h3 t₂ ht₂).1]
      exact hg_y_pos e 0 le_rfl (h3 t₁ ht₁).2 (h3 t₂ ht₂).2 (hm ht₁ ht₂ ht)
    · rw [(h4 t₁ ht₁).1, (h4 t₂ ht₂).1]
      exact hg_y_neg e 0 le_rfl (h4 t₂ ht₂).2 (h4 t₁ ht₁).2 (ha ht₁ ht₂ ht)
  · have hx₁ : 0 ≤ (γ t₁).1 := hx0.trans (hmx ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1)
    have hx₂ : 0 ≤ (γ t₂).1 := hx₁.trans (hmx ht₁ ht₂ ht)
    have hy₁ : (γ t₁).2 ≤ 0 := (hay ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1).trans hy0
    have hy₂ : (γ t₂).2 ≤ 0 := (hay ht₁ ht₂ ht).trans hy₁
    exact (hg_x_pos e (γ t₁).2 hy₁ hx₁ hx₂ (hmx ht₁ ht₂ ht)).trans
      (hg_y_neg e (γ t₂).1 hx₂ hy₂ hy₁ (hay ht₁ ht₂ ht))
  · have hx₁ : (γ t₁).1 ≤ 0 := (hax ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1).trans hx0
    have hx₂ : (γ t₂).1 ≤ 0 := (hax ht₁ ht₂ ht).trans hx₁
    have hy₁ : 0 ≤ (γ t₁).2 := hy0.trans (hmy ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1)
    have hy₂ : 0 ≤ (γ t₂).2 := hy₁.trans (hmy ht₁ ht₂ ht)
    exact (hg_x_neg e (γ t₁).2 hy₁ hx₂ hx₁ (hax ht₁ ht₂ ht)).trans
      (hg_y_pos e (γ t₂).1 hx₂ hy₁ hy₂ (hmy ht₁ ht₂ ht))

/-- Entrywise `L_1` distance, signed Matusita distance, and negated `weightedMixedSignJaccard` all
satisfy `ContinuousQuadrantDPP`. -/
theorem standard_measures_continuousQuadrantDPP [Fintype ι] :
    ContinuousQuadrantDPP (fun A₁ A₂ : Matrix ι ι ℝ ↦ entrywiseL1Norm (A₁ - A₂)) ∧
    ContinuousQuadrantDPP (signedMatusitaDist (ι := ι)) ∧
    ContinuousQuadrantDPP (fun A₁ A₂ : Matrix ι ι ℝ ↦ -weightedMixedSignJaccard A₁ A₂) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := orthantMonotone_continuousQuadrantDPP (fun _ x y ↦ |x - y|)
      (fun _ y _ x₁ hx₁ x₂ hx₂ hx ↦ by
        simp only [Set.mem_Iic] at hx₁ hx₂; dsimp only
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      (fun _ y _ x₁ hx₁ x₂ hx₂ hx ↦ by
        simp only [Set.mem_Ici] at hx₁ hx₂; dsimp only
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
      (fun _ x _ y₁ hy₁ y₂ hy₂ hy ↦ by
        simp only [Set.mem_Iic] at hy₁ hy₂; dsimp only
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
      (fun _ x _ y₁ hy₁ y₂ hy₂ hy ↦ by
        simp only [Set.mem_Ici] at hy₁ hy₂; dsimp only
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
      (fun u : ι × ι → ℝ ↦ ∑ i, ∑ j, u (i, j))
      (fun _ _ huv ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ huv (i, j))
    simpa [entrywiseL1Norm_def] using h
  · have h := orthantMonotone_continuousQuadrantDPP (fun _ x y ↦ (signedSqrt x - signedSqrt y) ^ 2)
      (fun _ y hy x₁ hx₁ x₂ hx₂ hx ↦ by
        simp only [Set.mem_Iic] at hx₁ hx₂; dsimp only
        have := signedSqrt_mono hx; have := signedSqrt_zero ▸ signedSqrt_mono hx₂
        have := signedSqrt_zero ▸ signedSqrt_mono hy; nlinarith)
      (fun _ y hy x₁ hx₁ x₂ hx₂ hx ↦ by
        simp only [Set.mem_Ici] at hx₁ hx₂; dsimp only
        have := signedSqrt_mono hx; have := signedSqrt_zero ▸ signedSqrt_mono hx₁
        have := signedSqrt_zero ▸ signedSqrt_mono hy; nlinarith)
      (fun _ x hx y₁ hy₁ y₂ hy₂ hy ↦ by
        simp only [Set.mem_Iic] at hy₁ hy₂; dsimp only
        have := signedSqrt_mono hy; have := signedSqrt_zero ▸ signedSqrt_mono hy₂
        have := signedSqrt_zero ▸ signedSqrt_mono hx; nlinarith)
      (fun _ x hx y₁ hy₁ y₂ hy₂ hy ↦ by
        simp only [Set.mem_Ici] at hy₁ hy₂; dsimp only
        have := signedSqrt_mono hy; have := signedSqrt_zero ▸ signedSqrt_mono hy₁
        have := signedSqrt_zero ▸ signedSqrt_mono hx; nlinarith)
      (fun u : ι × ι → ℝ ↦ Real.sqrt (∑ i, ∑ j, u (i, j)))
      (fun _ _ huv ↦ Real.sqrt_le_sqrt
        (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ huv (i, j)))
    have heq : (fun A₁ A₂ : Matrix ι ι ℝ ↦
        Real.sqrt (∑ i, ∑ j, (signedSqrt (A₁ i j) - signedSqrt (A₂ i j)) ^ 2)) =
        signedMatusitaDist := by ext A₁ A₂; exact (signedMatusitaDist_def A₁ A₂).symm
    rwa [heq] at h
  · have hstep : ∀ (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) {x₁ x₂ y₁ y₂ : ℝ},
        ((0 ≤ x₁ ∧ x₁ ≤ x₂ ∧ y₂ ≤ y₁ ∧ y₁ ≤ 0) ∨ (x₂ ≤ x₁ ∧ x₁ ≤ 0 ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂)) →
        weightedMixedSignJaccard (updateSingleEdge A₁ e x₂) (updateSingleEdge A₂ e y₂) ≤
          weightedMixedSignJaccard (updateSingleEdge A₁ e x₁) (updateSingleEdge A₂ e y₁) := by
      intro A₁ A₂ e x₁ x₂ y₁ y₂ hxy; simp only [weightedMixedSignJaccard_def]
      have hsp : ∀ f : ι × ι → ℝ, (∑ i, ∑ j, f (i, j)) = f e + ∑ p ∈ Finset.univ.erase e, f p :=
        fun f ↦ by rw [← Fintype.sum_prod_type', ← Finset.add_sum_erase _ _ (Finset.mem_univ e)]
      have hmin_e : ∀ x y : ℝ, (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y) →
          min (max x 0) (max y 0) + min (max (-x) 0) (max (-y) 0) = 0 := by
        rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [max_eq_right hy, max_eq_right (neg_nonpos.mpr hx), min_eq_right (le_max_right x 0),
            min_eq_left (le_max_right (-y) 0), add_zero]
        · rw [max_eq_right hx, max_eq_right (neg_nonpos.mpr hy), min_eq_left (le_max_right y 0),
            min_eq_right (le_max_right (-x) 0), add_zero]
      have hmax_e : ∀ x y : ℝ, (0 ≤ x ∧ y ≤ 0) ∨ (x ≤ 0 ∧ 0 ≤ y) →
          max (max x 0) (max y 0) + max (max (-x) 0) (max (-y) 0) = |x| + |y| := by
        rintro x y (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [max_eq_left hx, max_eq_right hy, max_eq_right (neg_nonpos.mpr hx),
            max_eq_left (neg_nonneg.mpr hy), max_eq_left hx, max_eq_right (neg_nonneg.mpr hy),
            abs_of_nonneg hx, abs_of_nonpos hy]
        · rw [max_eq_right hx, max_eq_left hy, max_eq_left (neg_nonneg.mpr hx),
            max_eq_right (neg_nonpos.mpr hy), max_eq_right hy, max_eq_left (neg_nonneg.mpr hx),
            abs_of_nonpos hx, abs_of_nonneg hy]; ring
      have hxy1 : (0 ≤ x₁ ∧ y₁ ≤ 0) ∨ (x₁ ≤ 0 ∧ 0 ≤ y₁) :=
        hxy.imp (fun h ↦ ⟨h.1, h.2.2.2⟩) (fun h ↦ ⟨h.2.1, h.2.2.1⟩)
      have hxy2 : (0 ≤ x₂ ∧ y₂ ≤ 0) ∨ (x₂ ≤ 0 ∧ 0 ≤ y₂) :=
        hxy.imp (fun h ↦ ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩)
          (fun h ↦ ⟨h.1.trans h.2.1, h.2.2.1.trans h.2.2.2⟩)
      have hnum_eq :
          ((∑ i, ∑ j, min (posPartMatrix (updateSingleEdge A₁ e x₂) i j)
              (posPartMatrix (updateSingleEdge A₂ e y₂) i j)) +
            (∑ i, ∑ j, min (negPartMatrix (updateSingleEdge A₁ e x₂) i j)
              (negPartMatrix (updateSingleEdge A₂ e y₂) i j))) =
          ((∑ i, ∑ j, min (posPartMatrix (updateSingleEdge A₁ e x₁) i j)
              (posPartMatrix (updateSingleEdge A₂ e y₁) i j)) +
            (∑ i, ∑ j, min (negPartMatrix (updateSingleEdge A₁ e x₁) i j)
              (negPartMatrix (updateSingleEdge A₂ e y₁) i j))) := by
        rw [hsp (fun p ↦ min (posPartMatrix (updateSingleEdge A₁ e x₂) p.1 p.2)
              (posPartMatrix (updateSingleEdge A₂ e y₂) p.1 p.2)),
          hsp (fun p ↦ min (negPartMatrix (updateSingleEdge A₁ e x₂) p.1 p.2)
              (negPartMatrix (updateSingleEdge A₂ e y₂) p.1 p.2)),
          hsp (fun p ↦ min (posPartMatrix (updateSingleEdge A₁ e x₁) p.1 p.2)
              (posPartMatrix (updateSingleEdge A₂ e y₁) p.1 p.2)),
          hsp (fun p ↦ min (negPartMatrix (updateSingleEdge A₁ e x₁) p.1 p.2)
              (negPartMatrix (updateSingleEdge A₂ e y₁) p.1 p.2))]
        simp only [posPartMatrix_apply, negPartMatrix_apply, updateSingleEdge_apply]
        have hp : ∑ p ∈ Finset.univ.erase e,
            min (max (if p = e then x₂ else A₁ p.1 p.2) 0)
              (max (if p = e then y₂ else A₂ p.1 p.2) 0) =
            ∑ p ∈ Finset.univ.erase e,
              min (max (if p = e then x₁ else A₁ p.1 p.2) 0)
                (max (if p = e then y₁ else A₂ p.1 p.2) 0) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
        have hn : ∑ p ∈ Finset.univ.erase e,
            min (max (-(if p = e then x₂ else A₁ p.1 p.2)) 0)
              (max (-(if p = e then y₂ else A₂ p.1 p.2)) 0) =
            ∑ p ∈ Finset.univ.erase e,
              min (max (-(if p = e then x₁ else A₁ p.1 p.2)) 0)
                (max (-(if p = e then y₁ else A₂ p.1 p.2)) 0) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
        rw [hp, hn]; simp only [↓reduceIte]; linarith [hmin_e x₂ y₂ hxy2, hmin_e x₁ y₁ hxy1]
      have hden_le :
          ((∑ i, ∑ j, max (posPartMatrix (updateSingleEdge A₁ e x₁) i j)
              (posPartMatrix (updateSingleEdge A₂ e y₁) i j)) +
            (∑ i, ∑ j, max (negPartMatrix (updateSingleEdge A₁ e x₁) i j)
              (negPartMatrix (updateSingleEdge A₂ e y₁) i j))) ≤
          ((∑ i, ∑ j, max (posPartMatrix (updateSingleEdge A₁ e x₂) i j)
              (posPartMatrix (updateSingleEdge A₂ e y₂) i j)) +
            (∑ i, ∑ j, max (negPartMatrix (updateSingleEdge A₁ e x₂) i j)
              (negPartMatrix (updateSingleEdge A₂ e y₂) i j))) := by
        rw [hsp (fun p ↦ max (posPartMatrix (updateSingleEdge A₁ e x₁) p.1 p.2)
              (posPartMatrix (updateSingleEdge A₂ e y₁) p.1 p.2)),
          hsp (fun p ↦ max (negPartMatrix (updateSingleEdge A₁ e x₁) p.1 p.2)
              (negPartMatrix (updateSingleEdge A₂ e y₁) p.1 p.2)),
          hsp (fun p ↦ max (posPartMatrix (updateSingleEdge A₁ e x₂) p.1 p.2)
              (posPartMatrix (updateSingleEdge A₂ e y₂) p.1 p.2)),
          hsp (fun p ↦ max (negPartMatrix (updateSingleEdge A₁ e x₂) p.1 p.2)
              (negPartMatrix (updateSingleEdge A₂ e y₂) p.1 p.2))]
        simp only [posPartMatrix_apply, negPartMatrix_apply, updateSingleEdge_apply]
        have hp : ∑ p ∈ Finset.univ.erase e,
            max (max (if p = e then x₁ else A₁ p.1 p.2) 0)
              (max (if p = e then y₁ else A₂ p.1 p.2) 0) =
            ∑ p ∈ Finset.univ.erase e,
              max (max (if p = e then x₂ else A₁ p.1 p.2) 0)
                (max (if p = e then y₂ else A₂ p.1 p.2) 0) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
        have hn : ∑ p ∈ Finset.univ.erase e,
            max (max (-(if p = e then x₁ else A₁ p.1 p.2)) 0)
              (max (-(if p = e then y₁ else A₂ p.1 p.2)) 0) =
            ∑ p ∈ Finset.univ.erase e,
              max (max (-(if p = e then x₂ else A₁ p.1 p.2)) 0)
                (max (-(if p = e then y₂ else A₂ p.1 p.2)) 0) :=
          Finset.sum_congr rfl fun p hp ↦ by simp [(Finset.mem_erase.mp hp).1]
        rw [hp, hn]; simp only [↓reduceIte]
        have habs : |x₁| + |y₁| ≤ |x₂| + |y₂| := by
          rcases hxy with ⟨hx0, hx12, hy21, hy0⟩ | ⟨hx21, hx0, hy0, hy12⟩
          · rw [abs_of_nonneg hx0, abs_of_nonneg (hx0.trans hx12),
              abs_of_nonpos hy0, abs_of_nonpos (hy21.trans hy0)]; linarith
          · rw [abs_of_nonpos hx0, abs_of_nonpos (hx21.trans hx0),
              abs_of_nonneg hy0, abs_of_nonneg (hy0.trans hy12)]; linarith
        linarith [hmax_e x₁ y₁ hxy1, hmax_e x₂ y₂ hxy2]
      rw [hnum_eq]
      set num := (∑ i, ∑ j, min (posPartMatrix (updateSingleEdge A₁ e x₁) i j)
          (posPartMatrix (updateSingleEdge A₂ e y₁) i j)) +
        (∑ i, ∑ j, min (negPartMatrix (updateSingleEdge A₁ e x₁) i j)
          (negPartMatrix (updateSingleEdge A₂ e y₁) i j))
      set den₁ := (∑ i, ∑ j, max (posPartMatrix (updateSingleEdge A₁ e x₁) i j)
          (posPartMatrix (updateSingleEdge A₂ e y₁) i j)) +
        (∑ i, ∑ j, max (negPartMatrix (updateSingleEdge A₁ e x₁) i j)
          (negPartMatrix (updateSingleEdge A₂ e y₁) i j))
      have hnn : 0 ≤ num := add_nonneg
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          le_min (posPartMatrix_nonneg _ i j) (posPartMatrix_nonneg _ i j))
        (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
          le_min (negPartMatrix_nonneg _ i j) (negPartMatrix_nonneg _ i j))
      have hle' : num ≤ den₁ := add_le_add
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_max)
        (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ min_le_max)
      rcases hnn.eq_or_lt with h0 | hpos
      · simp [← h0]
      · exact div_le_div_of_nonneg_left hpos.le (hpos.trans_le hle') hden_le
    refine ⟨fun A₁ A₂ e γ _ haxis t₁ ht₁ t₂ ht₂ ht ↦ neg_le_neg (hstep A₁ A₂ e ?_),
      fun A₁ A₂ e γ hx0 hy0 hmx hay t₁ ht₁ t₂ ht₂ ht ↦ neg_le_neg (hstep A₁ A₂ e ?_),
      fun A₁ A₂ e γ hx0 hy0 hax hmy t₁ ht₁ t₂ ht₂ ht ↦ neg_le_neg (hstep A₁ A₂ e ?_)⟩
    · rcases haxis with ⟨h1, hm⟩ | ⟨h2, ha⟩ | ⟨h3, hm⟩ | ⟨h4, ha⟩
      · exact Or.inl ⟨(h1 t₁ ht₁).2, hm ht₁ ht₂ ht,
          by rw [(h1 t₂ ht₂).1, (h1 t₁ ht₁).1], le_of_eq (h1 t₁ ht₁).1⟩
      · exact Or.inr ⟨ha ht₁ ht₂ ht, (h2 t₁ ht₁).2,
          ge_of_eq (h2 t₁ ht₁).1, by rw [(h2 t₁ ht₁).1, (h2 t₂ ht₂).1]⟩
      · exact Or.inr ⟨by rw [(h3 t₂ ht₂).1, (h3 t₁ ht₁).1], le_of_eq (h3 t₁ ht₁).1,
          (h3 t₁ ht₁).2, hm ht₁ ht₂ ht⟩
      · exact Or.inl ⟨ge_of_eq (h4 t₁ ht₁).1, by rw [(h4 t₁ ht₁).1, (h4 t₂ ht₂).1],
          ha ht₁ ht₂ ht, (h4 t₁ ht₁).2⟩
    · exact Or.inl ⟨hx0.trans (hmx ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1), hmx ht₁ ht₂ ht,
        hay ht₁ ht₂ ht, (hay ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1).trans hy0⟩
    · exact Or.inr ⟨hax ht₁ ht₂ ht, (hax ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1).trans hx0,
        hy0.trans (hmy ⟨le_rfl, zero_le_one⟩ ht₁ ht₁.1), hmy ht₁ ht₂ ht⟩

/-- `ContinuousQuadrantDPP` implies single-edge discrete monotonicity along the coordinate axes and
single-edge strong double penalization on opposite-sign edge pairs. -/
theorem ContinuousQuadrantDPP.singleEdge_strongDPP {D : Matrix ι ι ℝ → Matrix ι ι ℝ → ℝ}
    (hcont : ContinuousQuadrantDPP D) (A₁ A₂ : Matrix ι ι ℝ) (e : ι × ι) :
    (A₂ e.1 e.2 = 0 → D (eraseEdges ({e} : Set (ι × ι)) A₁) A₂ ≤ D A₁ A₂) ∧
    (A₁ e.1 e.2 = 0 → D A₁ (eraseEdges ({e} : Set (ι × ι)) A₂) ≤ D A₁ A₂) ∧
    (A₁ e.1 e.2 * A₂ e.1 e.2 < 0 →
      D (eraseEdges ({e} : Set (ι × ι)) A₁) A₂ ≤ D A₁ A₂ ∧
      D A₁ (eraseEdges ({e} : Set (ι × ι)) A₂) ≤ D A₁ A₂ ∧
      D (eraseEdges ({e} : Set (ι × ι)) A₁) (eraseEdges ({e} : Set (ι × ι)) A₂) ≤ D A₁ A₂) := by
  have h01 : (0 : ℝ) ∈ Set.Icc 0 1 ∧ (1 : ℝ) ∈ Set.Icc 0 1 ∧ (0 : ℝ) ≤ 1 :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, zero_le_one⟩
  refine ⟨fun hA₂ ↦ ?_, fun hA₁ ↦ ?_, fun hmul ↦ ?_⟩
  · have hs := (hcont.1 A₁ A₂ e (fun t ↦ (t * A₁ e.1 e.2, 0)) (by simp) <| by
      rcases le_total 0 (A₁ e.1 e.2) with h | h
      · exact Or.inl ⟨fun t ht ↦ ⟨rfl, mul_nonneg ht.1 h⟩,
          fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h⟩
      · exact Or.inr (Or.inl ⟨fun t ht ↦ ⟨rfl, mul_nonpos_of_nonneg_of_nonpos ht.1 h⟩,
          fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h⟩)) h01.1 h01.2.1 h01.2.2
    have h2 : updateSingleEdge A₂ e 0 = A₂ := by rw [← hA₂]; exact updateSingleEdge_self A₂ e
    dsimp only at hs; rw [zero_mul, one_mul, h2, updateSingleEdge_self,
      updateSingleEdge_zero_eq_eraseEdges] at hs; exact hs
  · have hs := (hcont.1 A₁ A₂ e (fun t ↦ (0, t * A₂ e.1 e.2)) (by simp) <| by
      rcases le_total 0 (A₂ e.1 e.2) with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨fun t ht ↦ ⟨rfl, mul_nonneg ht.1 h⟩,
          fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨fun t ht ↦ ⟨rfl, mul_nonpos_of_nonneg_of_nonpos ht.1 h⟩,
          fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h⟩))) h01.1 h01.2.1 h01.2.2
    have h1 : updateSingleEdge A₁ e 0 = A₁ := by rw [← hA₁]; exact updateSingleEdge_self A₁ e
    dsimp only at hs; rw [zero_mul, one_mul, h1, updateSingleEdge_self,
      updateSingleEdge_zero_eq_eraseEdges] at hs; exact hs
  · rw [mul_neg_iff] at hmul; rcases hmul with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨?_, ?_, ?_⟩
      · have hs := hcont.2.1 A₁ A₂ e (fun t ↦ (t * A₁ e.1 e.2, A₂ e.1 e.2)) (by simp)
          (by simp [h₂.le]) (fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h₁.le)
          (fun _ _ _ _ _ ↦ le_rfl) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs
      · have hs := hcont.2.1 A₁ A₂ e (fun t ↦ (A₁ e.1 e.2, t * A₂ e.1 e.2)) (by simp [h₁.le])
          (by simp) (fun _ _ _ _ _ ↦ le_rfl)
          (fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h₂.le) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs
      · have hs := hcont.2.1 A₁ A₂ e (fun t ↦ (t * A₁ e.1 e.2, t * A₂ e.1 e.2)) (by simp)
          (by simp) (fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h₁.le)
          (fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h₂.le) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs
    · refine ⟨?_, ?_, ?_⟩
      · have hs := hcont.2.2 A₁ A₂ e (fun t ↦ (t * A₁ e.1 e.2, A₂ e.1 e.2)) (by simp)
          (by simp [h₂.le]) (fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h₁.le)
          (fun _ _ _ _ _ ↦ le_rfl) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs
      · have hs := hcont.2.2 A₁ A₂ e (fun t ↦ (A₁ e.1 e.2, t * A₂ e.1 e.2)) (by simp [h₁.le])
          (by simp) (fun _ _ _ _ _ ↦ le_rfl)
          (fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h₂.le) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs
      · have hs := hcont.2.2 A₁ A₂ e (fun t ↦ (t * A₁ e.1 e.2, t * A₂ e.1 e.2)) (by simp)
          (by simp) (fun _ _ _ _ ht ↦ mul_le_mul_of_nonpos_right ht h₁.le)
          (fun _ _ _ _ ht ↦ mul_le_mul_of_nonneg_right ht h₂.le) h01.1 h01.2.1 h01.2.2
        dsimp only at hs; rw [zero_mul, one_mul] at hs; simpa using hs

end ContinuousQuadrantDPP

end

end Papers.arxiv_2210_09080
