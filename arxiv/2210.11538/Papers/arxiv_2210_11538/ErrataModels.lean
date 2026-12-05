module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, Arya Mazumdar,
   "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.Errata

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Shared Scaled Linear-Quadratic, Paley–Zygmund, and True-Twin Counterexample Models

Provides reusable 1D clamped linear-quadratic loss models (`scaledLqLoss`, `scaledLqGrad`),
asymptotic sample-size selection, one-sided Rademacher Paley–Zygmund lower bounds, trimmed-mean
bounds, the true-twin equivalence lemma for optimal correlation clustering
(`optCorrCluster_true_twin_eq`), and the 16-client invariant (`srFcaResampled_sixteen_inv`)
used across `ErrataMultiStep.lean`, `ErrataRefine.lean`, and `ErrataConvergenceThm.lean`.

## Main declarations

* `Papers.arxiv_2210_11538.scaledLqLoss`,
  `Papers.arxiv_2210_11538.scaledLqGrad`,
  `Papers.arxiv_2210_11538.isRegularSampleLoss_scaledLqLoss`.
* `Papers.arxiv_2210_11538.rademacher_pi_sum_pos_paley_zygmund`,
  `Papers.arxiv_2210_11538.globalMeasure_posBigSum_ge`,
  `Papers.arxiv_2210_11538.globalMeasure_two_posBigSum_ge`.
* `Papers.arxiv_2210_11538.optCorrCluster_true_twin_eq`,
  `Papers.arxiv_2210_11538.exists_nat_asymptotic_M`,
  `Papers.arxiv_2210_11538.srFcaResampled_sixteen_inv`.

## Source correspondence

* Shared model infrastructure for counterexamples to `proof.tex`
  and `theoretical_results.tex`.

## Formalization Notes

See `Papers/arxiv_2210_11538/README.md`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Basic Exponential, Sample-Size, and Measure Bounds -/

section BasicHelpers

/-- Elementary exponential decay upper bound `exp (-x) ≤ 1 / x` for `x > 0`. -/
lemma real_exp_neg_le_inv_of_pos {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 1 / x := by
  have h1 : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hx h1

/-- Minimum sample size of a constant sample-count vector on a nonempty machine index set. -/
lemma minSampleSize_const {m : ℕ} [NeZero m] (N : ℕ) :
    minSampleSize (fun _ : Fin m ↦ N) = N := by
  rw [minSampleSize_def]
  rcases Finset.mem_image.mp
      (Finset.min'_mem _ (Finset.univ_nonempty.image (fun _ : Fin m ↦ N)))
    with ⟨_, _, h⟩
  exact h.symm

/-- In dimension `d = 1`, `euclidLipNorm` of a constant Lipschitz coordinate vector equals `c`. -/
lemma euclidLipNorm_one_const {c : ℝ} (hc : 0 ≤ c) :
    euclidLipNorm (fun _ : Fin 1 ↦ c) = c := by
  rw [euclidLipNorm_def, Fin.sum_univ_one]
  exact Real.sqrt_sq hc

/-- Intersecting a set `A` with an almost-sure event `G` does not decrease `μ.real`. -/
lemma measureReal_inter_ge_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A G : Set Ω}
    (hGc : μ Gᶜ = 0) :
    μ.real A ≤ μ.real (A ∩ G) := by
  have hGc_real : μ.real Gᶜ = 0 := by simp [Measure.real, hGc]
  have hsub : A ⊆ (A ∩ G) ∪ Gᶜ := fun x hx ↦ by
    by_cases hg : x ∈ G
    · exact Or.inl ⟨hx, hg⟩
    · exact Or.inr hg
  have hmono := measureReal_mono hsub (measure_ne_top μ _)
  have hunion := measureReal_union_le (μ := μ) (A ∩ G) Gᶜ
  linarith [hmono, hunion, hGc_real]

/-- Lifting an almost-sure predicate on one factor `r` into a finite product measure. -/
lemma measure_pi_eval_compl_null {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ r, MeasurableSpace (Ω r)] (μ : (r : ι) → Measure (Ω r))
    [∀ r, IsProbabilityMeasure (μ r)] (r : ι) {S : Set (Ω r)}
    (hS_meas : MeasurableSet S) (hS_null : μ r Sᶜ = 0) :
    (Measure.pi μ) (Function.eval r ⁻¹' S)ᶜ = 0 := by
  have hcompl : (Function.eval r ⁻¹' S)ᶜ = Function.eval r ⁻¹' Sᶜ := rfl
  rw [hcompl, (measurePreserving_eval μ r).measure_preimage hS_meas.compl.nullMeasurableSet,
    hS_null]

/-- Monotonicity of `exp (-y) ^ γ ≤ exp (-y)` when `0 ≤ y` and `1 ≤ γ`. -/
lemma exp_neg_rpow_le {y γ : ℝ} (hy : 0 ≤ y) (hγ : 1 ≤ γ) :
    Real.exp (-y) ^ γ ≤ Real.exp (-y) := by
  have h1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (Real.rpow_le_rpow_of_exponent_ge (Real.exp_pos (-y)) h1 hγ).trans_eq (Real.rpow_one _)

end BasicHelpers

/-! ### 2. Scaled 1D Linear-Quadratic Sample Loss Model -/

section ScaledLqModel

/-- Scaled 1D linear-quadratic sample loss `(1/2) * ‖w‖^2 - M * clamp1 z * coord w 0`. -/
@[expose] def scaledLqLoss (M : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) : ℝ :=
  (1 / 2) * ‖w‖ ^ 2 - M * clamp1 z * coord w 0

/-- Definitional unfolding of `scaledLqLoss`. -/
theorem scaledLqLoss_def (M : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    scaledLqLoss M w z = (1 / 2) * ‖w‖ ^ 2 - M * clamp1 z * coord w 0 := rfl

/-- Sample gradient `w - ofCoord ![M * clamp1 z]` of `scaledLqLoss M · z`. -/
@[expose] def scaledLqGrad (M : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  w - ofCoord ![M * clamp1 z]

/-- Definitional unfolding of `scaledLqGrad`. -/
theorem scaledLqGrad_def (M : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    scaledLqGrad M w z = w - ofCoord ![M * clamp1 z] := rfl

/-- Fréchet differentiability of `scaledLqLoss M · z` with gradient `scaledLqGrad M · z`. -/
lemma scaledLqLoss_hasFDerivAt (M : ℝ) (w : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    HasFDerivAt (fun u ↦ scaledLqLoss M u z) (innerSL ℝ (scaledLqGrad M w z)) w := by
  have hq : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ ((1 : ℝ) / 2) * ‖u‖ ^ 2)
      (((1 : ℝ) / 2) • (2 • innerSL ℝ w)) w := by
    convert ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_smul ((1 : ℝ) / 2) using 1
  let L0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (M * clamp1 z) • innerSL ℝ (ofCoord ![1])
  have hl : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) ↦ M * clamp1 z * coord u 0)
      L0 w := by
    have hEq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ M * clamp1 z * coord u 0) = L0 := by
      ext u
      simp [L0, innerSL_apply_apply, inner_eq_sum_coord, mul_assoc]
    rw [hEq]
    exact L0.hasFDerivAt
  refine (hq.sub hl).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, L0, innerSL_apply_apply, inner_eq_sum_coord,
    Fin.sum_univ_one, coord_sub, coord_ofCoord, Matrix.cons_val_zero,
    nsmul_eq_mul, smul_eq_mul, scaledLqGrad]
  ring

/-- `scaledLqLoss M` / `scaledLqGrad M` satisfies `IsRegularSampleLoss` on `closedBall 0 2`
with `μ = 1`, `L = 1`, and coordinate Lipschitz bound `2 + M` when `0 ≤ M`. -/
lemma isRegularSampleLoss_scaledLqLoss {M : ℝ} (hM : 0 ≤ M) :
    IsRegularSampleLoss (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      1 1 (fun _ ↦ 2 + M) (scaledLqLoss M) (scaledLqGrad M) := by
  refine ⟨one_pos, one_pos, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · refine strongConvexOn_iff_convex.mpr ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [scaledLqLoss, coord_add, coord_smul, smul_eq_mul]
    linarith
  · refine ⟨zero_le_one, fun w ↦ scaledLqLoss_hasFDerivAt M w z, fun x y ↦ ?_⟩
    have hsub : scaledLqGrad M x z - scaledLqGrad M y z = x - y := by
      dsimp only [scaledLqGrad]
      abel
    rw [hsub, one_mul]
  · refine ⟨fun _ ↦ by linarith, fun w ↦ scaledLqLoss_hasFDerivAt M w z, fun w hw k ↦ ?_⟩
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    dsimp only [scaledLqGrad]
    rw [coord_sub, coord_ofCoord, Matrix.cons_val_zero]
    have hc : |coord w 0| ≤ 2 := (abs_coord_one_eq_norm w).le.trans hw
    have hm : |M * clamp1 z| ≤ M := by
      rw [abs_mul, abs_of_nonneg hM]
      exact mul_le_of_le_one_right hM (abs_clamp1_le_one z)
    calc
      |coord w 0 - M * clamp1 z| ≤ |coord w 0| + |M * clamp1 z| := abs_sub _ _
      _ ≤ 2 + M := add_le_add hc hm

/-- Closed-form population risk for `scaledLqLoss M`. -/
lemma popLoss_scaledLqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popLoss (scaledLqLoss M) 𝒟 i w =
      (1 / 2) * ‖w‖ ^ 2 - (M * ∫ z, clamp1 z ∂(𝒟 i)) * coord w 0 := by
  rw [popLoss_def]
  simp only [scaledLqLoss]
  have hint1 : Integrable (fun _ : ℝ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (𝒟 i) := integrable_const _
  have hint2 : Integrable (fun z : ℝ ↦ M * clamp1 z * coord w 0) (𝒟 i) := by
    have h := ((integrable_clamp1 (𝒟 i)).const_mul M).mul_const (coord w 0)
    exact h.congr (Eventually.of_forall fun _ ↦ rfl)
  rw [integral_sub hint1 hint2, integral_const, probReal_univ, one_smul, integral_mul_const,
    integral_const_mul]

/-- Closed-form population gradient for `scaledLqGrad M`. -/
lemma popGrad_scaledLqGrad {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M : ℝ) (i : Fin m)
    (w : EuclideanSpace ℝ (Fin 1)) :
    popGrad (scaledLqGrad M) 𝒟 i w = w - ofCoord ![M * ∫ z, clamp1 z ∂(𝒟 i)] := by
  rw [popGrad_def]
  have hfun : (fun z : ℝ ↦ scaledLqGrad M w z) =
      fun z ↦ w - (M * clamp1 z) • ofCoord ![(1 : ℝ)] := by
    ext z k
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    simp [scaledLqGrad]
  have hint2 : Integrable (fun z : ℝ ↦ (M * clamp1 z) • ofCoord ![(1 : ℝ)]) (𝒟 i) :=
    ((integrable_clamp1 (𝒟 i)).const_mul M).smul_const (ofCoord ![(1 : ℝ)])
  rw [hfun, integral_sub (integrable_const w) hint2, integral_const, probReal_univ, one_smul,
    integral_smul_const, integral_const_mul]
  ext k
  fin_cases k
  simp

/-- Closed-form interior node minimizer for `scaledLqLoss M` on `closedBall 0 2`. -/
lemma nodeMinimizer_scaledLqLoss_of_bound {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M : ℝ) (i : Fin m)
    (hb : |M * ∫ z, clamp1 z ∂(𝒟 i)| ≤ 2) :
    nodeMinimizer (scaledLqLoss M) 𝒟 (Metric.closedBall 0 2) i =
      ofCoord ![M * ∫ z, clamp1 z ∂(𝒟 i)] := by
  rw [nodeMinimizer_def]
  have hF : popLoss (scaledLqLoss M) 𝒟 i =
      fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - (M * ∫ z, clamp1 z ∂(𝒟 i)) * coord w 0 := by
    ext w
    exact popLoss_scaledLqLoss 𝒟 M i w
  rw [hF, argminOn_quad_interior one_pos (by simpa using hb), div_one]

/-- Closed-form empirical gradient for `scaledLqGrad M`. -/
lemma empGrad_scaledLqGrad {m : ℕ} (M : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) {i : Fin m} (hni : 0 < n i)
    (w : EuclideanSpace ℝ (Fin 1)) :
    empGrad (scaledLqGrad M) n samp i w =
      w - ofCoord ![M * ((1 / (n i : ℝ)) * ∑ j : Fin (n i), clamp1 (samp i j))] := by
  have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr hni
  ext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  rw [empGrad_def, coord_smul, coord_sum, coord_sub, coord_ofCoord, Matrix.cons_val_zero]
  have hsum : ∑ j : Fin (n i), coord (scaledLqGrad M w (samp i j)) 0 =
      (n i : ℝ) * coord w 0 - M * ∑ j : Fin (n i), clamp1 (samp i j) := by
    calc
      ∑ j : Fin (n i), coord (scaledLqGrad M w (samp i j)) 0
        = ∑ j : Fin (n i), (coord w 0 - M * clamp1 (samp i j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [scaledLqGrad]
      _ = (∑ _j : Fin (n i), coord w 0) - ∑ j : Fin (n i), M * clamp1 (samp i j) :=
            Finset.sum_sub_distrib (f := fun _ ↦ coord w 0)
              (g := fun j ↦ M * clamp1 (samp i j))
      _ = (n i : ℝ) * coord w 0 - M * ∑ j : Fin (n i), clamp1 (samp i j) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [hsum]
  field_simp [hni_pos.ne']

/-- Exact `T`-step unit-step projected GD on `closedBall 0 2` for `w ↦ w - ofCoord ![a]` when
`1 ≤ T`. -/
lemma iterate_projGDStep_closedBall_two {a : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (w₀ : EuclideanSpace ℝ (Fin 1)) :
    (projGDStep (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) 1
      (fun w ↦ w - ofCoord ![a]))^[T] w₀ =
      Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
        (ofCoord ![a]) := by
  obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
  rw [Function.iterate_succ_apply', projGDStep_def, one_smul]
  congr 1
  ext k
  have hk : k = 0 := Fin.eq_zero k
  subst hk
  simp

/-- Metric projection onto `closedBall 0 2` fixes `ofCoord ![a]` whenever `|a| ≤ 2`. -/
lemma metricProj_closedBall_two_eq_self {a : ℝ} (ha : |a| ≤ 2) :
    Optimization.metricProj (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (ofCoord ![a]) = ofCoord ![a] := by
  refine Optimization.metricProj_eq_self ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_ofCoord_one]
  exact ha

/-- Exact node minimizer `0` of `scaledLqLoss M` on a Rademacher client. -/
lemma nodeMinimizer_scaledLqLoss_rademacher {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = TauCeti.Probability.rademacherMeasure) :
    nodeMinimizer (scaledLqLoss M) 𝒟 (Metric.closedBall 0 2) i = 0 := by
  rw [nodeMinimizer_def]
  have hint : ∫ z, clamp1 z ∂(𝒟 i) = 0 := by
    rw [h𝒟, TauCeti.Probability.integral_rademacherMeasure,
      clamp1_eq_self (by norm_num), clamp1_eq_self (by norm_num)]
    norm_num
  have hF : popLoss (scaledLqLoss M) 𝒟 i =
      fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - 0 * coord w 0 := by
    ext w
    rw [popLoss_scaledLqLoss, hint, mul_zero]
  rw [hF, argminOn_quad_interior one_pos (by simp)]
  ext k; fin_cases k; simp

/-- Exact node minimizer `ofCoord ![M * z]` of `scaledLqLoss M` on a Dirac client `δ_z` when
`|z| ≤ 1` and `|M * z| ≤ 2`. -/
lemma nodeMinimizer_scaledLqLoss_dirac {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M z : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = Measure.dirac z) (hz : |z| ≤ 1) (hMz : |M * z| ≤ 2) :
    nodeMinimizer (scaledLqLoss M) 𝒟 (Metric.closedBall 0 2) i = ofCoord ![M * z] := by
  rw [nodeMinimizer_def]
  have hF : popLoss (scaledLqLoss M) 𝒟 i =
      fun w ↦ ((1 : ℝ) / 2) * ‖w‖ ^ 2 - (M * z) * coord w 0 := by
    ext w
    rw [popLoss_scaledLqLoss, h𝒟, integral_dirac, clamp1_eq_self hz]
  rw [hF, argminOn_quad_interior one_pos (by simpa using hMz), div_one]

/-- Population gradient of `scaledLqGrad M` on a Rademacher client equals `w`. -/
lemma popGrad_scaledLqGrad_rademacher {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = TauCeti.Probability.rademacherMeasure) (w : EuclideanSpace ℝ (Fin 1)) :
    popGrad (scaledLqGrad M) 𝒟 i w = w := by
  have hint : ∫ z, clamp1 z ∂(𝒟 i) = 0 := by
    rw [h𝒟, TauCeti.Probability.integral_rademacherMeasure,
      clamp1_eq_self (by norm_num), clamp1_eq_self (by norm_num)]
    norm_num
  rw [popGrad_scaledLqGrad, hint, mul_zero]
  ext k; fin_cases k; simp

/-- Population gradient of `scaledLqGrad M` on a Dirac client `δ_z` (`|z| ≤ 1`). -/
lemma popGrad_scaledLqGrad_dirac {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (𝒟 i)] (M z : ℝ) {i : Fin m}
    (h𝒟 : 𝒟 i = Measure.dirac z) (hz : |z| ≤ 1) (w : EuclideanSpace ℝ (Fin 1)) :
    popGrad (scaledLqGrad M) 𝒟 i w = w - ofCoord ![M * z] := by
  rw [popGrad_scaledLqGrad, h𝒟, integral_dirac, clamp1_eq_self hz]

/-- Zero gradient heterogeneity whenever population gradients are constant within each true
cluster. -/
lemma het_zero_of_const_popGrad {d m C : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (CStar : Fin m → Fin C)
    (hconst : ∀ c : Fin C, (clusterNodes CStar c).Nonempty →
      ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ∀ i ∈ clusterNodes CStar c, ∀ w, popGrad gradF 𝒟 i w = g w) :
    ∀ w : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ 0 := by
  intro w i k
  let S := clusterNodes CStar (CStar i)
  have hiS : i ∈ S := mem_clusterNodes_iff.mpr rfl
  obtain ⟨g, hg⟩ := hconst (CStar i) ⟨i, hiS⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiS⟩)
  have havg : clusterPopGrad gradF 𝒟 CStar (CStar i) w = g w := by
    rw [clusterPopGrad_def, subsetPopGrad_def]
    calc (1 / (S.card : ℝ)) • ∑ j ∈ S, popGrad gradF 𝒟 j w
        = (1 / (S.card : ℝ)) • ∑ _j ∈ S, g w := by
            congr 1; exact Finset.sum_congr rfl fun j hj ↦ hg j hj w
      _ = (1 / (S.card : ℝ)) • ((S.card : ℝ) • g w) := by
            rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
      _ = g w := by rw [smul_smul, one_div, inv_mul_cancel₀ hS_pos.ne', one_smul]
  rw [havg, hg i hiS w, sub_self, coord_zero, abs_zero]

/-- Unit-step local GD output on `closedBall 0 2` for `scaledLqGrad M`. -/
lemma localTrainGD_scaledLqGrad_unit {m : ℕ} (M : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) {i : Fin m} (hni : 0 < n i) :
    localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad M)
      n samp 1 1 0 i =
      Optimization.metricProj (Metric.closedBall 0 2)
        (ofCoord ![M * ((1 / (n i : ℝ)) * ∑ j : Fin (n i), clamp1 (samp i j))]) := by
  let a : ℝ := M * ((1 / (n i : ℝ)) * ∑ j : Fin (n i), clamp1 (samp i j))
  have hfn : empGrad (scaledLqGrad M) n samp i = fun w ↦ w - ofCoord ![a] :=
    funext (empGrad_scaledLqGrad M n samp hni)
  rw [localTrainGD_def, hfn, iterate_projGDStep_closedBall_two le_rfl]

/-- On `scaledLqGrad (8 * √N)` with `±1` entries and `√N / 2 < ∑ j, samp i j`, the empirical
gradient coordinate at `0` is `< -4` and `localTrainGD` saturates at `ofCoord ![2]`. -/
lemma scaledLqGrad_posBigSum {m N : ℕ} (hN : 1 ≤ N)
    (samp : (i : Fin m) → Fin N → ℝ) {i : Fin m}
    (h01 : ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1)
    (hbig : Real.sqrt N / 2 < ∑ j : Fin N, samp i j) :
    coord (empGrad (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) samp i 0) 0 < -4 ∧
    localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) samp 1 1 0 i = ofCoord ![2] := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsum_eq : ∑ j : Fin N, clamp1 (samp i j) = ∑ j : Fin N, samp i j :=
    Finset.sum_congr rfl fun j _ ↦ clamp1_eq_self (by
      rcases h01 j with h | h <;> rw [h] <;> norm_num)
  let a : ℝ := (8 * Real.sqrt N) * ((1 / (N : ℝ)) * ∑ j : Fin N, clamp1 (samp i j))
  have ha_gt : 4 < a := by
    have h4 : (4 : ℝ) = (8 * Real.sqrt N) * ((1 / (N : ℝ)) * (Real.sqrt N / 2)) := by
      have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
      field_simp [hN_pos.ne']
      linarith
    dsimp only [a]
    rw [hsum_eq, h4]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hbig (by positivity))
      (by positivity : 0 < 8 * Real.sqrt N)
  constructor
  · rw [empGrad_scaledLqGrad (8 * Real.sqrt N) (fun _ ↦ N) samp (by omega) 0,
      zero_sub, coord_neg, coord_ofCoord, Matrix.cons_val_zero]
    linarith
  · rw [localTrainGD_scaledLqGrad_unit (8 * Real.sqrt N) (fun _ ↦ N) samp (by omega)]
    exact metricProj_closedBall_one_of_ge (by norm_num) (by linarith)

/-- Exact empirical gradient at `0` and unit-step local GD output on a constant sample
`samp i j = z` with `|z| ≤ 1` and `|M * z| ≤ 2`. -/
lemma scaledLqGrad_dirac_samp {m : ℕ} (M z : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) {i : Fin m} (hni : 0 < n i)
    (hsz : ∀ j : Fin (n i), samp i j = z) (hz : |z| ≤ 1) (hMz : |M * z| ≤ 2) :
    empGrad (scaledLqGrad M) n samp i 0 = ofCoord ![-(M * z)] ∧
    localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad M)
      n samp 1 1 0 i = ofCoord ![M * z] := by
  have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr hni
  have havg : (1 / (n i : ℝ)) * ∑ j : Fin (n i), clamp1 (samp i j) = z := by
    have hpt : ∀ j : Fin (n i), clamp1 (samp i j) = z := fun j ↦ by
      rw [hsz j, clamp1_eq_self hz]
    simp [hpt, hni_pos.ne']
  constructor
  · rw [empGrad_scaledLqGrad M n samp hni 0, havg, zero_sub]
    ext k; fin_cases k; simp
  · rw [localTrainGD_scaledLqGrad_unit M n samp hni, havg]
    exact metricProj_closedBall_two_eq_self hMz

end ScaledLqModel

/-! ### 3. One-Sided Rademacher Anti-Concentration and Product-Measure Bounds -/

section RademacherBounds

/-- One-sided Paley–Zygmund lower bound `3 / 32 ≤ P.real {v | √N / 2 < ∑ j, v j}` by symmetry
of `TauCeti.Probability.rademacherMeasure`. -/
lemma rademacher_pi_sum_pos_paley_zygmund {N : ℕ} (hN : 0 < N) :
    let P : Measure (Fin N → ℝ) :=
      Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
    (3 / 32 : ℝ) ≤ P.real {v : Fin N → ℝ | Real.sqrt N / 2 < ∑ j : Fin N, v j} := by
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure
  let PosSet : Set (Fin N → ℝ) := {v | Real.sqrt N / 2 < ∑ j : Fin N, v j}
  let NegSet : Set (Fin N → ℝ) := {v | ∑ j : Fin N, v j < -(Real.sqrt N / 2)}
  let BothSet : Set (Fin N → ℝ) := {v | ((N : ℝ) / 4) < (∑ j : Fin N, v j) ^ 2}
  have hmp_neg : MeasurePreserving (fun v : Fin N → ℝ ↦ -v) P P := by
    refine ⟨measurable_neg, ?_⟩
    have hmap := Measure.pi_map_pi (μ := fun _ : Fin N ↦ TauCeti.Probability.rademacherMeasure)
      (f := fun (_ : Fin N) (x : ℝ) ↦ -x)
      (fun _ ↦ measurable_neg.aemeasurable)
    have heq : (fun (v : Fin N → ℝ) (j : Fin N) ↦ -v j) = fun v ↦ -v := rfl
    rw [heq] at hmap
    rw [hmap]
    congr 1
    ext1 _
    exact TauCeti.Probability.rademacherMeasure_map_neg
  have hPos_meas : MeasurableSet PosSet := by
    have hfun : Measurable (fun v : Fin N → ℝ ↦ ∑ j : Fin N, v j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
    exact hfun measurableSet_Ioi
  have hNeg_eq : NegSet = (fun v : Fin N → ℝ ↦ -v) ⁻¹' PosSet := by
    ext v
    simp only [NegSet, PosSet, Set.mem_preimage, Set.mem_ofPred_eq, Pi.neg_apply,
      Finset.sum_neg_distrib, lt_neg]
  have hNeg_real : P.real NegSet = P.real PosSet := by
    rw [hNeg_eq, Measure.real, Measure.real, hmp_neg.measure_preimage hPos_meas.nullMeasurableSet]
  have hBoth_sub : BothSet ⊆ PosSet ∪ NegSet := by
    intro v hv
    simp only [BothSet, Set.mem_ofPred_eq] at hv
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hsq : (Real.sqrt N / 2) ^ 2 < (∑ j : Fin N, v j) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hN_nn, show (2 : ℝ) ^ 2 = 4 by norm_num]
      exact hv
    have habs : Real.sqrt N / 2 < |∑ j : Fin N, v j| := by
      nlinarith [Real.sqrt_nonneg N, abs_nonneg (∑ j : Fin N, v j),
        sq_abs (∑ j : Fin N, v j)]
    rcases lt_abs.mp habs with hpos | hneg
    · exact Or.inl hpos
    · refine Or.inr ?_
      simp only [NegSet, Set.mem_ofPred_eq]
      linarith
  have h316 : (3 / 16 : ℝ) ≤ P.real BothSet := rademacher_pi_sum_paley_zygmund hN
  have hmono : P.real BothSet ≤ P.real (PosSet ∪ NegSet) :=
    measureReal_mono hBoth_sub (measure_ne_top _ _)
  have hunion : P.real (PosSet ∪ NegSet) ≤ P.real PosSet + P.real NegSet :=
    measureReal_union_le PosSet NegSet
  linarith

/-- One-sided positive tail lower bound `3 / 32` for a single Rademacher client `i` under
`globalMeasure`. -/
lemma globalMeasure_posBigSum_ge {m N : ℕ} (hN : 0 < N)
    (𝒟 : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (𝒟 i)] (i : Fin m)
    (h𝒟 : 𝒟 i = TauCeti.Probability.rademacherMeasure) :
    (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 (fun _ ↦ N)).real
      {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp i j} := by
  let E : Set (Fin N → ℝ) := {u | Real.sqrt N / 2 < ∑ j : Fin N, u j}
  have hE_meas : MeasurableSet E :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j) measurableSet_Ioi
  have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 (fun _ ↦ N) i') i
  have heq : (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i ⁻¹' E) =
      (clientMeasure 𝒟 (fun _ ↦ N) i).real E := by
    rw [globalMeasure_def, Measure.real, Measure.real,
      hmp.measure_preimage hE_meas.nullMeasurableSet]
  change (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i ⁻¹' E)
  rw [heq, clientMeasure_def]
  simp_rw [h𝒟]
  exact rademacher_pi_sum_pos_paley_zygmund hN

/-- Joint one-sided positive tail lower bound `9 / 1024` for two independent Rademacher clients
`i₀ ≠ i₁` under `globalMeasure`. -/
lemma globalMeasure_two_posBigSum_ge {m N : ℕ} (hN : 0 < N)
    (𝒟 : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (𝒟 i)] {i₀ i₁ : Fin m} (hne : i₀ ≠ i₁)
    (h𝒟₀ : 𝒟 i₀ = TauCeti.Probability.rademacherMeasure)
    (h𝒟₁ : 𝒟 i₁ = TauCeti.Probability.rademacherMeasure) :
    (9 / 1024 : ℝ) ≤ (globalMeasure 𝒟 (fun _ ↦ N)).real
      ({samp | Real.sqrt N / 2 < ∑ j : Fin N, samp i₀ j} ∩
        {samp | Real.sqrt N / 2 < ∑ j : Fin N, samp i₁ j}) := by
  let E : Set (Fin N → ℝ) := {u | Real.sqrt N / 2 < ∑ j : Fin N, u j}
  have hE_meas : MeasurableSet E :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j) measurableSet_Ioi
  have hindep : ProbabilityTheory.IndepFun (Function.eval i₀) (Function.eval i₁)
      (globalMeasure 𝒟 (fun _ ↦ N)) := by
    rw [globalMeasure_def]
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun i' : Fin m ↦ clientMeasure 𝒟 (fun _ ↦ N) i')
      (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).indepFun hne
  have hinter : (globalMeasure 𝒟 (fun _ ↦ N)) (Function.eval i₀ ⁻¹' E ∩ Function.eval i₁ ⁻¹' E) =
      (globalMeasure 𝒟 (fun _ ↦ N)) (Function.eval i₀ ⁻¹' E) *
        (globalMeasure 𝒟 (fun _ ↦ N)) (Function.eval i₁ ⁻¹' E) :=
    hindep.measure_inter_preimage_eq_mul E E hE_meas hE_meas
  have hreal_eq : (globalMeasure 𝒟 (fun _ ↦ N)).real
        (Function.eval i₀ ⁻¹' E ∩ Function.eval i₁ ⁻¹' E) =
      (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i₀ ⁻¹' E) *
        (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i₁ ⁻¹' E) := by
    simp only [Measure.real, hinter, ENNReal.toReal_mul]
  have h0 : (3 / 32 : ℝ) ≤
      (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i₀ ⁻¹' E) :=
    globalMeasure_posBigSum_ge hN 𝒟 i₀ h𝒟₀
  have h1 : (3 / 32 : ℝ) ≤
      (globalMeasure 𝒟 (fun _ ↦ N)).real (Function.eval i₁ ⁻¹' E) :=
    globalMeasure_posBigSum_ge hN 𝒟 i₁ h𝒟₁
  change (9 / 1024 : ℝ) ≤ (globalMeasure 𝒟 (fun _ ↦ N)).real
    (Function.eval i₀ ⁻¹' E ∩ Function.eval i₁ ⁻¹' E)
  rw [hreal_eq]
  nlinarith

/-- Almost-sure `{±1}` and Dirac support event on `globalMeasure 𝒟 n` for mixed Rademacher
clients (`R`) and Dirac clients (`i ∉ R`). -/
lemma globalMeasure_posBigSum_compl_null {m : ℕ}
    (𝒟 : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (n : Fin m → ℕ) (R : Finset (Fin m)) (z : Fin m → ℝ)
    (hR : ∀ i ∈ R, 𝒟 i = TauCeti.Probability.rademacherMeasure)
    (hD : ∀ i : Fin m, i ∉ R → 𝒟 i = Measure.dirac (z i)) :
    globalMeasure 𝒟 n {samp |
      (∀ i ∈ R, ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1) ∧
      (∀ i : Fin m, i ∉ R → ∀ j : Fin (n i), samp i j = z i)}ᶜ = 0 := by
  have h1 : ∀ i : {i : Fin m // i ∈ R}, globalMeasure 𝒟 n
      {samp : (i' : Fin m) → Fin (n i') → ℝ | ∀ j, samp i.1 j = 1 ∨ samp i.1 j = -1}ᶜ = 0 :=
    fun i ↦ ae_iff.mp (globalMeasure_eval_rademacher_ae 𝒟 n i.1 (hR i.1 i.2))
  have h2 : ∀ i : Fin m, globalMeasure 𝒟 n
      {samp : (i' : Fin m) → Fin (n i') → ℝ | i ∉ R → ∀ j, samp i j = z i}ᶜ = 0 := fun i ↦ by
    by_cases hi : i ∈ R
    · simp [hi]
    · have hae := ae_iff.mp (globalMeasure_dirac_ae 𝒟 n i (hD i hi))
      convert hae using 2; ext samp; simp [hi]
  have hsub : {samp : (i' : Fin m) → Fin (n i') → ℝ |
      (∀ i ∈ R, ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1) ∧
      (∀ i : Fin m, i ∉ R → ∀ j : Fin (n i), samp i j = z i)}ᶜ ⊆
      (⋃ i : {i : Fin m // i ∈ R}, {samp | ∀ j, samp i.1 j = 1 ∨ samp i.1 j = -1}ᶜ) ∪
        (⋃ i : Fin m, {samp | i ∉ R → ∀ j, samp i j = z i}ᶜ) := by
    intro samp hs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall,
      Set.mem_union, Set.mem_iUnion, Subtype.exists] at hs ⊢
    by_cases hA : ∀ i ∈ R, ∀ j : Fin (n i), samp i j = 1 ∨ samp i j = -1
    · obtain ⟨i, hi, j, hj⟩ := hs hA
      exact Or.inr ⟨i, hi, j, hj⟩
    · push Not at hA
      obtain ⟨i, hi, j, hj⟩ := hA
      exact Or.inl ⟨i, hi, j, not_or.mpr hj⟩
  exact measure_mono_null hsub
    (measure_union_null (measure_iUnion_null h1) (measure_iUnion_null h2))

end RademacherBounds

/-! ### 4. Trimmed-Mean Helpers for `scaledLqGrad` -/

section TrimmedMeanHelpers

/-- Casting the length of `Fin J` leaves `trimmedMean1D` invariant. -/
lemma trimmedMean1D_cast {J₁ J₂ : ℕ} (h : J₁ = J₂) (β : ℝ) (v : Fin J₂ → ℝ) :
    trimmedMean1D β (fun i : Fin J₁ ↦ v (Fin.cast h i)) = trimmedMean1D β v := by
  subst h
  rfl

/-- Trimmed mean of a constant vector `fun _ ↦ c` equals `c` when `0 ≤ β < 1/2` and `0 < J`. -/
lemma trimmedMean1D_const {J : ℕ} (hJ : 0 < J) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2)
    (c : ℝ) :
    trimmedMean1D β (fun _ : Fin J ↦ c) = c := by
  rw [trimmedMean1D_def]
  dsimp only
  let q := Nat.floor (β * (J : ℝ))
  have hq_le : (q : ℝ) ≤ β * (J : ℝ) := Nat.floor_le (mul_nonneg hβ0 (Nat.cast_nonneg J))
  have h2q_real : (2 * q : ℝ) < (J : ℝ) := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
    nlinarith
  have h2q : 2 * q < J := by exact_mod_cast h2q_real
  have hdiff_pos : (0 : ℝ) < ((J - 2 * q : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2q)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (1 / ((J - 2 * q : ℕ) : ℝ)) * (((J - 2 * q : ℕ) : ℝ) * c) = c
  field_simp [hdiff_pos.ne']

/-- When `4 ≤ J`, `v r ≤ hi` for all `r`, and at most one index fails `lo ≤ v r`, the
`1 / 4`-trimmed mean lies in `[lo, hi]`. -/
lemma trimmedMean1D_quarter_mem_Icc {J : ℕ} (hJ : 4 ≤ J) (v : Fin J → ℝ)
    {lo hi : ℝ} (hhi : ∀ r : Fin J, v r ≤ hi)
    (hlo : ∃ r₀ : Fin J, ∀ r : Fin J, r ≠ r₀ → lo ≤ v r) :
    lo ≤ trimmedMean1D (1 / 4) v ∧ trimmedMean1D (1 / 4) v ≤ hi := by
  obtain ⟨r₀, hr₀⟩ := hlo
  rw [trimmedMean1D_def]
  dsimp only
  let q := Nat.floor ((1 / 4 : ℝ) * (J : ℝ))
  let σ := Tuple.sort v
  have hq_ge : 1 ≤ q := Nat.le_floor (by
    have hJ4 : (4 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    linarith)
  have hq_le : (q : ℝ) ≤ (1 / 4 : ℝ) * (J : ℝ) := Nat.floor_le (by positivity)
  have h2q_real : (2 * q : ℝ) < (J : ℝ) := by
    have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast (by omega : 0 < J)
    linarith
  have h2q : 2 * q < J := by exact_mod_cast h2q_real
  have hdiff_real_pos : (0 : ℝ) < ((J - 2 * q : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt h2q)
  have hmono : Monotone (v ∘ σ) := Tuple.monotone_sort v
  have hlow_q : lo ≤ v (σ ⟨q, by omega⟩) := by
    have h01 : (⟨0, by omega⟩ : Fin J) ≠ ⟨1, by omega⟩ :=
      Fin.ne_of_val_ne (by norm_num : (0 : ℕ) ≠ 1)
    have hne : σ ⟨0, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun h ↦ h01 (σ.injective h)
    by_cases h0 : σ ⟨0, by omega⟩ = r₀
    · have h1 : σ ⟨1, by omega⟩ ≠ r₀ := fun h1' ↦ hne (h0.trans h1'.symm)
      exact (hr₀ _ h1).trans (hmono (show (⟨1, by omega⟩ : Fin J) ≤ ⟨q, by omega⟩ by
        simp [Fin.le_def]; omega))
    · exact (hr₀ _ h0).trans (hmono (show (⟨0, by omega⟩ : Fin J) ≤ ⟨q, by omega⟩ by
        simp [Fin.le_def]))
  have hsum_lo : ((J - 2 * q : ℕ) : ℝ) * lo ≤
      ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) := by
    calc ((J - 2 * q : ℕ) : ℝ) * lo = ∑ _r : Fin (J - 2 * q), lo := by simp
      _ ≤ ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) :=
          Finset.sum_le_sum fun r _ ↦
            hlow_q.trans (hmono (show (⟨q, by omega⟩ : Fin J) ≤ ⟨q + r.1, by omega⟩ by
              simp [Fin.le_def]))
  have hsum_hi : ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) ≤
      ((J - 2 * q : ℕ) : ℝ) * hi := by
    calc ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩)
        ≤ ∑ _r : Fin (J - 2 * q), hi := Finset.sum_le_sum fun r _ ↦ hhi _
      _ = ((J - 2 * q : ℕ) : ℝ) * hi := by simp
  change lo ≤ (1 / ((J - 2 * q : ℕ) : ℝ)) *
      ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) ∧
    (1 / ((J - 2 * q : ℕ) : ℝ)) *
      ∑ r : Fin (J - 2 * q), v (σ ⟨q + r.1, by omega⟩) ≤ hi
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hsum_lo (one_div_nonneg.mpr hdiff_real_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hdiff_real_pos.ne', one_mul] at hmul
  · have hmul := mul_le_mul_of_nonneg_left hsum_hi (one_div_nonneg.mpr hdiff_real_pos.le)
    rwa [← mul_assoc, one_div_mul_cancel hdiff_real_pos.ne', one_mul] at hmul

/-- Unit-step `trimmedMeanGD` on a cluster `S` where all empirical gradients at `0` equal
`ofCoord ![-c]` (`|c| ≤ 2`). -/
lemma trimmedMeanGD_scaledLqGrad_const {m : ℕ} (M c β : ℝ)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → ℝ)
    {S : Finset (Fin m)} (hSne : S.Nonempty)
    (hconst : ∀ i ∈ S, empGrad (scaledLqGrad M) n samp i 0 = ofCoord ![-c]) (hc : |c| ≤ 2) :
    trimmedMeanGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad M)
      n samp β 1 1 0 S = ofCoord ![c] := by
  rw [trimmedMeanGD_def, Function.iterate_one, projGDStep_def]
  have htm : trimmedMeanFinset β S (fun i ↦ empGrad (scaledLqGrad M) n samp i 0) =
      ofCoord ![-c] := by
    rw [trimmedMeanFinset_def]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
    rw [coord_trimmedMean, coord_ofCoord, Matrix.cons_val_zero]
    have hfn : (fun j : Fin S.card ↦ coord (empGrad (scaledLqGrad M) n samp
        ((S.equivFin.symm j).1) 0) 0) = fun _ ↦ -c := by
      ext j
      rw [hconst _ (S.equivFin.symm j).2, coord_ofCoord, Matrix.cons_val_zero]
    rw [hfn]
    exact trimmedMean1D_const hSne.card_pos hβ0 hβ1 (-c)
  have hsub : (0 : EuclideanSpace ℝ (Fin 1)) - (1 : ℝ) • ofCoord ![-c] = ofCoord ![c] := by
    ext k; fin_cases k; simp
  rw [htm, hsub]
  exact metricProj_closedBall_two_eq_self hc

/-- Unit-step `trimmedMeanGD (1 / 4)` on a 2-element cluster `S` where both gradients at `0` have
coordinate `< -2` saturates at `ofCoord ![2]`. -/
lemma trimmedMeanGD_scaledLqGrad_pair_gt {m : ℕ} (M : ℝ) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) {S : Finset (Fin m)} (hSc : S.card = 2)
    (hlt : ∀ i ∈ S, coord (empGrad (scaledLqGrad M) n samp i 0) 0 < -2) :
    trimmedMeanGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad M)
      n samp (1 / 4) 1 1 0 S = ofCoord ![2] := by
  rw [trimmedMeanGD_def, Function.iterate_one, projGDStep_def]
  let v : Fin 2 → ℝ := fun r ↦
    coord (empGrad (scaledLqGrad M) n samp ((S.equivFin.symm (Fin.cast hSc.symm r)).1) 0) 0
  have htm : trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (scaledLqGrad M) n samp i 0) =
      ofCoord ![(v 0 + v 1) / 2] := by
    rw [trimmedMeanFinset_def]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
    rw [coord_trimmedMean, coord_ofCoord, Matrix.cons_val_zero]
    have hfun : (fun r : Fin S.card ↦
        coord (empGrad (scaledLqGrad M) n samp ((S.equivFin.symm r).1) 0) 0) =
        fun r : Fin S.card ↦ v (Fin.cast hSc r) := by
      ext r
      rfl
    rw [hfun, trimmedMean1D_cast hSc (1 / 4) v]
    exact trimmedMean1D_two (by norm_num) v
  have hv0 : v 0 < -2 := hlt _ (S.equivFin.symm (Fin.cast hSc.symm 0)).2
  have hv1 : v 1 < -2 := hlt _ (S.equivFin.symm (Fin.cast hSc.symm 1)).2
  have hsub : (0 : EuclideanSpace ℝ (Fin 1)) - (1 : ℝ) • ofCoord ![(v 0 + v 1) / 2] =
      ofCoord ![-((v 0 + v 1) / 2)] := by
    ext k; fin_cases k; simp
  rw [htm, hsub]
  exact metricProj_closedBall_one_of_ge (by norm_num) (by linarith)

/-- Unit-step `trimmedMeanGD (1 / 4)` on a cluster `S` of size `≥ 4` with at most one outlier
and remaining empirical gradient coordinates in `[-hi, -lo]` produces `ofCoord ![c]` with
`c ∈ [lo, hi]`. -/
lemma trimmedMeanGD_scaledLqGrad_quarter_mem_Icc {m : ℕ} (M lo hi : ℝ)
    (hlo2 : |lo| ≤ 2) (hhi2 : |hi| ≤ 2) (n : Fin m → ℕ)
    (samp : (i : Fin m) → Fin (n i) → ℝ) {S : Finset (Fin m)} (hSc : 4 ≤ S.card)
    (hhi : ∀ i ∈ S, coord (empGrad (scaledLqGrad M) n samp i 0) 0 ≤ -lo)
    (hlo : ∃ i₀ : Fin m, ∀ i ∈ S, i ≠ i₀ → -hi ≤ coord (empGrad (scaledLqGrad M) n samp i 0) 0) :
    ∃ c : ℝ, lo ≤ c ∧ c ≤ hi ∧
      trimmedMeanGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2) (scaledLqGrad M)
        n samp (1 / 4) 1 1 0 S = ofCoord ![c] := by
  classical
  obtain ⟨i₀, hi₀⟩ := hlo
  let v : Fin S.card → ℝ := fun r ↦
    coord (empGrad (scaledLqGrad M) n samp ((S.equivFin.symm r).1) 0) 0
  let r₀ : Fin S.card := if h : i₀ ∈ S then S.equivFin ⟨i₀, h⟩ else ⟨0, by omega⟩
  have hv_hi : ∀ r : Fin S.card, v r ≤ -lo := fun r ↦ hhi _ (S.equivFin.symm r).2
  have hv_lo : ∀ r : Fin S.card, r ≠ r₀ → -hi ≤ v r := fun r hr ↦ by
    refine hi₀ _ (S.equivFin.symm r).2 ?_
    intro heq
    apply hr
    by_cases hmem : i₀ ∈ S
    · have hr₀ : r₀ = S.equivFin ⟨i₀, hmem⟩ := dite_eq_left_of_eq_true (eq_true hmem)
      rw [hr₀]
      exact S.equivFin.symm_apply_eq.mp (Subtype.ext heq)
    · exact absurd (heq ▸ (S.equivFin.symm r).2) hmem
  obtain ⟨htm_lo, htm_hi⟩ := trimmedMean1D_quarter_mem_Icc hSc v hv_hi ⟨r₀, hv_lo⟩
  let c : ℝ := -trimmedMean1D (1 / 4) v
  have hc_lo : lo ≤ c := by dsimp only [c]; linarith
  have hc_hi : c ≤ hi := by dsimp only [c]; linarith
  have hc_abs : |c| ≤ 2 := by
    rw [abs_le]
    rcases abs_le.mp hlo2 with ⟨hl1, _⟩
    rcases abs_le.mp hhi2 with ⟨_, hh2⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨c, hc_lo, hc_hi, ?_⟩
  rw [trimmedMeanGD_def, Function.iterate_one, projGDStep_def]
  have htm_eq : trimmedMeanFinset (1 / 4) S (fun i ↦ empGrad (scaledLqGrad M) n samp i 0) =
      ofCoord ![trimmedMean1D (1 / 4) v] := by
    rw [trimmedMeanFinset_def]
    ext k; have hk : k = 0 := Fin.eq_zero k; subst hk
    rw [coord_trimmedMean, coord_ofCoord, Matrix.cons_val_zero]
  have hsub : (0 : EuclideanSpace ℝ (Fin 1)) - (1 : ℝ) • ofCoord ![trimmedMean1D (1 / 4) v] =
      ofCoord ![c] := by
    ext k; fin_cases k; simp [c]
  rw [htm_eq, hsub]
  exact metricProj_closedBall_two_eq_self hc_abs

end TrimmedMeanHelpers

/-! ### 5. True-Twin Lemma, Asymptotic Thresholds, and 16-Client Multi-Step Invariant -/

section TrueTwinAndInvariant

/-- True-twin lemma for optimal correlation clustering: if `u ≠ v` are adjacent (`adj u v`) and
have identical neighborhoods outside `{u, v}` in a symmetric relation `adj`, then
`optCorrCluster adj u = optCorrCluster adj v`. -/
lemma optCorrCluster_true_twin_eq {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (hsymm : ∀ x y : V, adj x y ↔ adj y x)
    {u v : V} (huv : u ≠ v) (hadj : adj u v)
    (htwin : ∀ w : V, w ≠ u → w ≠ v → (adj u w ↔ adj v w)) :
    optCorrCluster adj u = optCorrCluster adj v := by
  classical
  let P := optCorrCluster adj
  have hopt : IsOptimalCorrClustering adj P := optCorrCluster_spec adj
  by_contra hPne
  let Q₁ : V → V := Function.update P u (P v)
  let Q₂ : V → V := Function.update P v (P u)
  let f : (V → V) → V × V → ℕ := fun R p ↦
    if p.1 ≠ p.2 ∧ ((R p.1 = R p.2) ↔ ¬ adj p.1 p.2) then 1 else 0
  have hcost_eq : ∀ R : V → V, corrClusterCost adj R = ∑ p : V × V, f R p := fun R ↦ by
    rw [corrClusterCost_def, Finset.card_filter]
  let σ : Equiv.Perm V := Equiv.swap u v
  let swap : V × V ≃ V × V := Equiv.prodCongr σ σ
  have hswap_sum : ∑ p : V × V, f P (swap p) = ∑ p : V × V, f P p := Equiv.sum_comp swap (f P)
  have hadj_vu : adj v u := (hsymm u v).mp hadj
  have hQ₁u : Q₁ u = P v := Function.update_self u (P v) P
  have hQ₂v : Q₂ v = P u := Function.update_self v (P u) P
  have hQ₁_ne : ∀ z, z ≠ u → Q₁ z = P z := fun z hz ↦ Function.update_of_ne hz (P v) P
  have hQ₂_ne : ∀ z, z ≠ v → Q₂ z = P z := fun z hz ↦ Function.update_of_ne hz (P u) P
  have hQ₁_sw : ∀ z, z ≠ v → Q₁ z = P (σ z) := fun z hzv ↦ by
    by_cases hzu : z = u
    · rw [hzu, hQ₁u]; simp [σ]
    · rw [hQ₁_ne z hzu, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hQ₂_sw : ∀ z, z ≠ u → Q₂ z = P (σ z) := fun z hzu ↦ by
    by_cases hzv : z = v
    · rw [hzv, hQ₂v]; simp [σ]
    · rw [hQ₂_ne z hzv, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hadj_sw : ∀ a b : V, a ≠ b → ¬ ((a, b) = (u, v) ∨ (a, b) = (v, u)) →
      (adj a b ↔ adj (σ a) (σ b)) := by
    intro a b hab hnp
    by_cases hau : a = u
    · have hbu : b ≠ u := fun h ↦ hab (hau.trans h.symm)
      have hbv : b ≠ v := fun h ↦ hnp (Or.inl (Prod.ext hau h))
      rw [hau, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbu hbv]
      exact htwin b hbu hbv
    · by_cases hav : a = v
      · have hbu : b ≠ u := fun h ↦ hnp (Or.inr (Prod.ext hav h))
        have hbv : b ≠ v := fun h ↦ hab (hav.trans h.symm)
        rw [hav, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbu hbv]
        exact (htwin b hbu hbv).symm
      · by_cases hbu : b = u
        · have hbv : b ≠ v := fun h ↦ huv (hbu.symm.trans h)
          rw [hbu, Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_left]
          exact (hsymm a u).trans ((htwin a hau hav).trans (hsymm v a))
        · by_cases hbv : b = v
          · rw [hbv, Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_right]
            exact (hsymm a v).trans ((htwin a hau hav).symm.trans (hsymm u a))
          · rw [Equiv.swap_apply_of_ne_of_ne hau hav, Equiv.swap_apply_of_ne_of_ne hbu hbv]
  have hf_congr : ∀ {R₁ R₂ : V → V} {a₁ b₁ a₂ b₂ : V},
      (a₁ ≠ b₁ ↔ a₂ ≠ b₂) → (R₁ a₁ = R₁ b₁ ↔ R₂ a₂ = R₂ b₂) → (adj a₁ b₁ ↔ adj a₂ b₂) →
      f R₁ (a₁, b₁) = f R₂ (a₂, b₂) := fun h1 h2 h3 ↦ by
    dsimp only [f]; simp only [h1, h2, h3]
  have hpt : ∀ p : V × V, f Q₁ p + f Q₂ p +
      (if p = (u, v) ∨ p = (v, u) then 2 else 0) = f P p + f P (swap p) := by
    intro ⟨x, y⟩
    by_cases hxy : x = y
    · subst hxy
      have hnp : ¬ ((x, x) = (u, v) ∨ (x, x) = (v, u)) := by
        rintro (h | h) <;> cases h <;> exact huv rfl
      have hf0 : ∀ R : V → V, ∀ z : V, f R (z, z) = 0 := fun R z ↦
        ite_eq_right_iff.mpr fun h ↦ absurd rfl h.1
      rw [hf0 Q₁ x, hf0 Q₂ x, hf0 P x, show swap (x, x) = (σ x, σ x) from rfl, hf0 P _,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnp]
    · by_cases hpair : (x, y) = (u, v) ∨ (x, y) = (v, u)
      · have hsw_val : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
          rcases hpair with h | h <;> cases h <;> simp
        rcases hsw_val with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]
          have hf1 : f Q₁ (u, v) = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
            rw [hQ₁u, hQ₁_ne v huv.symm] at h; exact absurd hadj (h.mp rfl)
          have hf2 : f Q₂ (u, v) = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
            rw [hQ₂_ne u huv, hQ₂v] at h; exact absurd hadj (h.mp rfl)
          have hp1 : f P (u, v) = 1 := ite_eq_left_iff.mpr fun h ↦
            absurd ⟨huv, ⟨fun heq ↦ absurd heq hPne, fun hn ↦ absurd hadj hn⟩⟩ h
          have hp2 : f P (swap (u, v)) = 1 := by
            rw [show swap (u, v) = (v, u) by simp [swap, σ]]
            exact ite_eq_left_iff.mpr fun h ↦
              absurd ⟨huv.symm, ⟨fun heq ↦ absurd heq (Ne.symm hPne),
                fun hn ↦ absurd hadj_vu hn⟩⟩ h
          rw [hf1, hf2, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h), hp1, hp2]
        · rw [hx, hy]
          have hf1 : f Q₁ (v, u) = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
            rw [hQ₁_ne v huv.symm, hQ₁u] at h; exact absurd hadj_vu (h.mp rfl)
          have hf2 : f Q₂ (v, u) = 0 := ite_eq_right_iff.mpr fun ⟨_, h⟩ ↦ by
            rw [hQ₂v, hQ₂_ne u huv] at h; exact absurd hadj_vu (h.mp rfl)
          have hp1 : f P (v, u) = 1 := ite_eq_left_iff.mpr fun h ↦
            absurd ⟨huv.symm, ⟨fun heq ↦ absurd heq (Ne.symm hPne),
              fun hn ↦ absurd hadj_vu hn⟩⟩ h
          have hp2 : f P (swap (v, u)) = 1 := by
            rw [show swap (v, u) = (u, v) by simp [swap, σ]]
            exact ite_eq_left_iff.mpr fun h ↦
              absurd ⟨huv, ⟨fun heq ↦ absurd heq hPne, fun hn ↦ absurd hadj hn⟩⟩ h
          rw [hf1, hf2, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), hp1, hp2]
      · have hne_sw : x ≠ y ↔ σ x ≠ σ y := ⟨fun h ↦ σ.injective.ne h, fun _ ↦ hxy⟩
        have hsw_pair : swap (x, y) = (σ x, σ y) := rfl
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpair), add_zero]
        by_cases hxu : x = u ∨ y = u
        · have hxv : x ≠ v := fun h ↦ by
            rcases hxu with rfl | rfl
            · exact huv h
            · exact hpair (Or.inr (Prod.ext h rfl))
          have hyv : y ≠ v := fun h ↦ by
            rcases hxu with rfl | rfl
            · exact hpair (Or.inl (Prod.ext rfl h))
            · exact huv h
          have hf1 : f Q₁ (x, y) = f P (swap (x, y)) := by
            rw [hsw_pair]
            exact hf_congr hne_sw (by rw [hQ₁_sw x hxv, hQ₁_sw y hyv]) (hadj_sw x y hxy hpair)
          have hf2 : f Q₂ (x, y) = f P (x, y) :=
            hf_congr Iff.rfl (by rw [hQ₂_ne x hxv, hQ₂_ne y hyv]) Iff.rfl
          rw [hf1, hf2, add_comm]
        · push Not at hxu
          have hf1 : f Q₁ (x, y) = f P (x, y) :=
            hf_congr Iff.rfl (by rw [hQ₁_ne x hxu.1, hQ₁_ne y hxu.2]) Iff.rfl
          have hf2 : f Q₂ (x, y) = f P (swap (x, y)) := by
            rw [hsw_pair]
            exact hf_congr hne_sw (by rw [hQ₂_sw x hxu.1, hQ₂_sw y hxu.2]) (hadj_sw x y hxy hpair)
          rw [hf1, hf2]
  have hsum_all :
      (∑ p : V × V, f Q₁ p) + (∑ p : V × V, f Q₂ p) +
        ∑ p : V × V, (if p = (u, v) ∨ p = (v, u) then 2 else 0) =
      (∑ p : V × V, f P p) + (∑ p : V × V, f P (swap p)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hpt p
  have hpair_sum : ∑ p : V × V, (if p = (u, v) ∨ p = (v, u) then (2 : ℕ) else 0) = 4 := by
    have hfilt : (Finset.univ.filter fun p : V × V ↦ p = (u, v) ∨ p = (v, u)) =
        {(u, v), (v, u)} := by ext p; simp
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair (fun h ↦ huv (Prod.ext_iff.mp h).1)]
  rw [hswap_sum, hpair_sum, ← hcost_eq Q₁, ← hcost_eq Q₂, ← hcost_eq P] at hsum_all
  have h1 := hopt Q₁
  have h2 := hopt Q₂
  omega

/-- Existence of a large sample size `N ≥ 1` making the side conditions hold with `L̂ = 2 + 8 √N`
while making `exp (-c_exp * N / (2 + 8 √N)) < ε`. -/
lemma exists_nat_asymptotic_M {u Δ₀ c_min c_exp ε : ℝ}
    (hu : 0 < u) (hΔ : 0 < Δ₀) (hcmin : 2 ≤ c_min) (hc : 0 < c_exp) (hε : 0 < ε) :
    ∃ N : ℕ, 1 ≤ N ∧
      u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) /
        ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3)) ∧
      u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) / (4 : ℝ) ^ ((2 : ℝ) / 3) ∧
      u ≤ ((N : ℝ) ^ 2 * Δ₀ ^ 2) / ((2 + 8 * Real.sqrt N) ^ 2 * Real.log c_min) ∧
      Real.exp (-c_exp * (N : ℝ) / (2 + 8 * Real.sqrt N)) < ε := by
  have hlog_pos : 0 < Real.log c_min := Real.log_pos (by linarith)
  let K₁_raw : ℝ := u * (40 : ℝ) ^ ((2 : ℝ) / 3) / Δ₀ ^ ((4 : ℝ) / 3) + 1
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt K₁_raw
  let B₂ : ℝ := 100 * u * Real.log c_min / Δ₀ ^ 2
  let B₃ : ℝ := (10 / (c_exp * ε) + 1) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max ((K₁ : ℝ) ^ 3) B₂) (max B₃ 1))
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) :=
    (le_trans (le_max_right _ _) (le_max_right _ _)).trans hN.le
  have hN1 : 1 ≤ N := by exact_mod_cast hN1_real
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  have hL_le : 2 + 8 * Real.sqrt N ≤ 10 * Real.sqrt N := by
    have : 1 ≤ Real.sqrt N := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1_real
    linarith
  have hL_pos : 0 < 2 + 8 * Real.sqrt N := by positivity
  have hN_K₁ : (K₁ : ℝ) ^ 3 ≤ (N : ℝ) :=
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN.le)
  have hK₁_pos : 0 < (K₁ : ℝ) :=
    (by dsimp only [K₁_raw]; positivity : 0 < K₁_raw).trans hK₁
  have hN_13 : (K₁ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hpow := Real.rpow_le_rpow (by positivity) hN_K₁ (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.rpow_natCast (K₁ : ℝ) 3, ← Real.rpow_mul hK₁_pos.le,
      show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at hpow
    exact hpow
  have hcond1 : u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) /
      ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3)) := by
    have hsq_pow : Real.sqrt N ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]; norm_num
    have hL_pow : (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3) ≤
        (10 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3)
          ≤ (10 * Real.sqrt N) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow hL_pos.le hL_le (by norm_num)
        _ = (10 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [Real.mul_rpow (by norm_num) hsqrt_pos.le, hsq_pow]
    have hden_le : (4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3) ≤
        (40 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3)
          ≤ (4 : ℝ) ^ ((2 : ℝ) / 3) *
              ((10 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hL_pow (by positivity)
        _ = (40 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have hu_mul :
        u * (40 : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3) := by
      refine (div_le_iff₀ (by positivity)).mp ?_
      have : K₁_raw ≤ (K₁ : ℝ) := hK₁.le
      dsimp only [K₁_raw] at this
      linarith
    have hN13_pos : 0 < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hN_pos _
    have hN_split :
        (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hN_pos, show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by norm_num]
    calc u = (u * (40 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) /
          ((40 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp [hN13_pos.ne']
      _ ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) /
          ((40 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [hN_split]
            exact (mul_le_mul_of_nonneg_right hu_mul hN13_pos.le).trans_eq (by ring)
      _ ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) /
          ((4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3)) := by gcongr
  have hcond2 : u ≤ ((N : ℝ) ^ ((2 : ℝ) / 3) * Δ₀ ^ ((4 : ℝ) / 3)) / (4 : ℝ) ^ ((2 : ℝ) / 3) := by
    have hden : (4 : ℝ) ^ ((2 : ℝ) / 3) ≤
        (4 : ℝ) ^ ((2 : ℝ) / 3) * (2 + 8 * Real.sqrt N) ^ ((2 : ℝ) / 3) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by norm_num))
    exact hcond1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
  have hcond3 : u ≤ ((N : ℝ) ^ 2 * Δ₀ ^ 2) / ((2 + 8 * Real.sqrt N) ^ 2 * Real.log c_min) := by
    have hNB₂ : B₂ ≤ (N : ℝ) := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN.le
    have hL2 : (2 + 8 * Real.sqrt N) ^ 2 ≤ 100 * (N : ℝ) := by
      have hsq := pow_le_pow_left₀ hL_pos.le hL_le 2
      rw [mul_pow, Real.sq_sqrt hN_pos.le] at hsq
      linarith
    have hu_le : u ≤ (N : ℝ) * Δ₀ ^ 2 / (100 * Real.log c_min) := by
      dsimp only [B₂] at hNB₂
      rw [div_le_iff₀ (by positivity)] at hNB₂
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hfrac : (N : ℝ) * Δ₀ ^ 2 / (100 * Real.log c_min) =
        ((N : ℝ) ^ 2 * Δ₀ ^ 2) / (100 * (N : ℝ) * Real.log c_min) := by field_simp [hN_pos.ne']
    rw [hfrac] at hu_le
    exact hu_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hL2 hlog_pos.le))
  have hcond4 : Real.exp (-c_exp * (N : ℝ) / (2 + 8 * Real.sqrt N)) < ε := by
    have hNB₃ : B₃ < (N : ℝ) := (le_trans (le_max_left _ _) (le_max_right _ _)).trans_lt hN
    have hsqrt_gt : 10 / (c_exp * ε) + 1 < Real.sqrt N := by
      have h1 : (10 / (c_exp * ε) + 1) ^ 2 < Real.sqrt N ^ 2 := by
        rwa [Real.sq_sqrt hN_pos.le]
      nlinarith [show 0 < 10 / (c_exp * ε) + 1 by positivity]
    have hx_gt : 10 / (c_exp * ε) < Real.sqrt N := by linarith
    let x : ℝ := c_exp * (N : ℝ) / (2 + 8 * Real.sqrt N)
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_lower : 1 / ε < x := by
      have h1 : 1 / ε < (c_exp / 10) * Real.sqrt N := by
        rw [div_lt_iff₀ hε]; rw [div_lt_iff₀ (mul_pos hc hε)] at hx_gt; linarith
      have h2 : (c_exp / 10) * Real.sqrt N ≤ x := by
        dsimp only [x]
        have hlhs : (c_exp / 10) * Real.sqrt N = c_exp * (N : ℝ) / (10 * Real.sqrt N) := by
          nth_rw 2 [← Real.mul_self_sqrt hN_pos.le]
          field_simp [hsqrt_pos.ne']
        rw [hlhs]
        exact div_le_div_of_nonneg_left (by positivity) hL_pos hL_le
      linarith
    have harg : -c_exp * (N : ℝ) / (2 + 8 * Real.sqrt N) = -x := by dsimp only [x]; ring
    rw [harg]
    exact (real_exp_neg_le_inv_of_pos hx_pos).trans_lt ((one_div_lt hx_pos hε).mpr hx_lower)
  exact ⟨N, hN1, hcond1, hcond2, hcond3, hcond4⟩

/-- Exact `minClusterSize` equals `K` for a two-cluster split `i.1 < K` when `K < m` and
`K ≤ m - K`. -/
lemma minClusterSize_two_split {m K : ℕ} (hKm : K < m) (hmin : K ≤ m - K) :
    minClusterSize (fun i : Fin m ↦ if i.1 < K then (0 : Fin 2) else 1) = K := by
  let CStar : Fin m → Fin 2 := fun i ↦ if i.1 < K then 0 else 1
  have hc0 : (clusterNodes CStar 0).card = K := by
    have heq : clusterNodes CStar 0 =
        Finset.univ.image (fun r : Fin K ↦ (⟨r.1, by omega⟩ : Fin m)) := by
      ext i
      simp only [mem_clusterNodes_iff, Finset.mem_image, Finset.mem_univ, true_and, CStar]
      constructor
      · intro hi
        by_cases hK' : i.1 < K
        · exact ⟨⟨i.1, hK'⟩, Fin.ext rfl⟩
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hK')] at hi; exact absurd hi (by decide)
      · rintro ⟨r, rfl⟩; simp [r.2]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by simpa using congrArg Fin.val h)), Finset.card_fin]
  have hc1 : (clusterNodes CStar 1).card = m - K := by
    have heq : clusterNodes CStar 1 =
        Finset.univ.image (fun r : Fin (m - K) ↦ (⟨K + r.1, by omega⟩ : Fin m)) := by
      ext i
      simp only [mem_clusterNodes_iff, Finset.mem_image, Finset.mem_univ, true_and, CStar]
      constructor
      · intro hi
        by_cases hK' : i.1 < K
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hK' h)] at hi; exact absurd hi (by decide)
        · exact ⟨⟨i.1 - K, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨r, rfl⟩; simp [show ¬ (K + r.1 < K) by omega]
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), Finset.card_fin]
  apply le_antisymm
  · exact (minClusterSize_le CStar 0).trans_eq hc0
  · obtain ⟨c, hc⟩ := exists_card_eq_minClusterSize CStar
    fin_cases c <;> rw [← hc] <;> [exact hc0.ge; exact hmin.trans hc1.ge]

/-- Every active cluster surviving `mergeClusters` has at least `t` clients. -/
lemma mergeClusters_card_ge_of_mem_activeClusters {d m : ℕ}
    (𝒞' : Fin m → Option (Fin m)) (ω : Fin m → EuclideanSpace ℝ (Fin d))
    (thresh : ℝ) (t : ℕ) {r : Fin m}
    (hr : r ∈ activeClusters (mergeClusters 𝒞' ω thresh t).1) :
    t ≤ (clusterNodes (mergeClusters 𝒞' ω thresh t).1 (some r)).card := by
  classical
  let active := activeClusters 𝒞'
  let adj : active → active → Prop := fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
  let P := @optCorrCluster active _ _ adj (Classical.decRel _)
  let groupOf : active → Finset (Fin m) :=
    fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
  let mergedClients : active → Finset (Fin m) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active → Fin m :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  rcases mem_activeClusters_iff.mp hr with ⟨i, hi_eq⟩
  rw [mergeClusters_def] at hi_eq
  dsimp only at hi_eq
  cases h𝒞'i : 𝒞' i with
  | none => rw [h𝒞'i] at hi_eq; exact absurd hi_eq (by simp)
  | some c =>
    rw [h𝒞'i] at hi_eq
    dsimp only at hi_eq
    split_ifs at hi_eq with hc ht
    have hrep : repOf ⟨c, hc⟩ = r := Option.some.inj hi_eq
    have hsub : mergedClients ⟨c, hc⟩ ⊆ clusterNodes (mergeClusters 𝒞' ω thresh t).1 (some r) := by
      intro j hj
      rcases Finset.mem_biUnion.mp hj with ⟨c', hc', hjc'⟩
      rcases Finset.mem_image.mp hc' with ⟨v, hv, hvc'⟩
      have hPv : P v = P ⟨c, hc⟩ := (Finset.mem_filter.mp hv).2
      have hgv : groupOf v = groupOf ⟨c, hc⟩ := by dsimp only [groupOf]; simp_rw [hPv]
      have hmv : mergedClients v = mergedClients ⟨c, hc⟩ := by dsimp only [mergedClients]; rw [hgv]
      have hrv : repOf v = r := by dsimp only [repOf] at hrep ⊢; simp_rw [hgv]; exact hrep
      have hjv : 𝒞' j = some v.1 := by rw [hvc']; exact mem_clusterNodes_iff.mp hjc'
      rw [mem_clusterNodes_iff, mergeClusters_def]
      dsimp only
      rw [hjv]
      dsimp only
      have hv_act : v.1 ∈ active := v.2
      have htv : t ≤ (mergedClients ⟨v.1, hv_act⟩).card := by
        have hv_eq : (⟨v.1, hv_act⟩ : active) = v := rfl
        rw [hv_eq, hmv]; exact ht
      change (if h : v.1 ∈ active then
        if t ≤ (mergedClients ⟨v.1, h⟩).card then some (repOf ⟨v.1, h⟩) else none else none) =
        some r
      rw [dite_eq_left_of_eq_true (eq_true hv_act), ite_eq_left_iff.mpr (fun h ↦ absurd htv h)]
      exact congrArg some hrv
    exact ht.trans (Finset.card_le_card hsub)

/-- On 16 clients, if `activeClusters 𝒞` is nonempty and each active cluster has size `≥ 4`, then
`mergeClusters (recluster (activeClusters 𝒞) ω wLocal) ω thresh 4` retains at least one active
cluster. -/
lemma mergeClusters_active_nonempty_of_recluster_sixteen
    (𝒞 : Fin 16 → Option (Fin 16))
    (ω wLocal : Fin 16 → EuclideanSpace ℝ (Fin 1)) (thresh : ℝ)
    (hne : (activeClusters 𝒞).Nonempty)
    (hcard : ∀ a ∈ activeClusters 𝒞, 4 ≤ (clusterNodes 𝒞 (some a)).card) :
    (activeClusters
      (mergeClusters (recluster (activeClusters 𝒞) ω wLocal) ω thresh 4).1).Nonempty := by
  classical
  have hact_le : (activeClusters 𝒞).card ≤ 4 := by
    have hdisj : ((activeClusters 𝒞 : Set (Fin 16))).PairwiseDisjoint
        (fun a ↦ clusterNodes 𝒞 (some a)) := fun a _ b _ hab ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro j hja hjb
      rw [mem_clusterNodes_iff] at hja hjb
      exact hab (Option.some.inj (hja.symm.trans hjb))
    have hsum : ∑ a ∈ activeClusters 𝒞, (clusterNodes 𝒞 (some a)).card ≤ 16 :=
      (Finset.card_biUnion hdisj).symm ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin 16)
    have hmul : 4 * (activeClusters 𝒞).card ≤
        ∑ a ∈ activeClusters 𝒞, (clusterNodes 𝒞 (some a)).card :=
      calc 4 * (activeClusters 𝒞).card = ∑ _a ∈ activeClusters 𝒞, 4 := by simp [mul_comm]
        _ ≤ ∑ a ∈ activeClusters 𝒞, (clusterNodes 𝒞 (some a)).card := Finset.sum_le_sum hcard
    omega
  let 𝒞' := recluster (activeClusters 𝒞) ω wLocal
  have hact'_sub : activeClusters 𝒞' ⊆ activeClusters 𝒞 := fun a ha ↦ by
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    dsimp only [𝒞'] at hi
    rw [recluster_of_nonempty hne] at hi
    exact Option.some.inj hi ▸ nearestCluster_mem hne ω (wLocal i)
  have hact'_le : (activeClusters 𝒞').card ≤ 4 := (Finset.card_le_card hact'_sub).trans hact_le
  have hsum' : ∑ a ∈ activeClusters 𝒞', (clusterNodes 𝒞' (some a)).card = 16 := by
    have hdisj : ((activeClusters 𝒞' : Set (Fin 16))).PairwiseDisjoint
        (fun a ↦ clusterNodes 𝒞' (some a)) := fun a _ b _ hab ↦ by
      rw [Function.onFun, Finset.disjoint_left]
      intro j hja hjb
      rw [mem_clusterNodes_iff] at hja hjb
      exact hab (Option.some.inj (hja.symm.trans hjb))
    have hbi : (activeClusters 𝒞').biUnion (fun a ↦ clusterNodes 𝒞' (some a)) = Finset.univ := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, mem_clusterNodes_iff]
      exact ⟨nearestCluster (activeClusters 𝒞) ω (wLocal i),
        mem_activeClusters_iff.mpr ⟨i, recluster_of_nonempty hne ω wLocal i⟩,
        recluster_of_nonempty hne ω wLocal i⟩
    rw [← Finset.card_biUnion hdisj, hbi, Finset.card_univ, Fintype.card_fin]
  have hex_big : ∃ a₀ ∈ activeClusters 𝒞', 4 ≤ (clusterNodes 𝒞' (some a₀)).card := by
    by_contra hlt
    push Not at hlt
    have hle : ∑ a ∈ activeClusters 𝒞', (clusterNodes 𝒞' (some a)).card ≤
        3 * (activeClusters 𝒞').card := by
      calc ∑ a ∈ activeClusters 𝒞', (clusterNodes 𝒞' (some a)).card
          ≤ ∑ _a ∈ activeClusters 𝒞', 3 :=
            Finset.sum_le_sum fun a ha ↦ Nat.lt_succ_iff.mp (hlt a ha)
        _ = 3 * (activeClusters 𝒞').card := by simp [mul_comm]
    omega
  obtain ⟨a₀, ha₀_act, ha₀_card⟩ := hex_big
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (clusterNodes 𝒞' (some a₀)).card)
  have hj𝒞' : 𝒞' j = some a₀ := mem_clusterNodes_iff.mp hj
  rw [mergeClusters_def]
  dsimp only
  let active := activeClusters 𝒞'
  let adj : active → active → Prop := fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
  let P := @optCorrCluster active _ _ adj (Classical.decRel _)
  let groupOf : active → Finset (Fin 16) :=
    fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
  let mergedClients : active → Finset (Fin 16) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active → Fin 16 :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  have hsub_mc : clusterNodes 𝒞' (some a₀) ⊆ mergedClients ⟨a₀, ha₀_act⟩ :=
    Finset.subset_biUnion_of_mem (fun c ↦ clusterNodes 𝒞' (some c))
      (Finset.mem_image.mpr ⟨⟨a₀, ha₀_act⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hmc_card : 4 ≤ (mergedClients ⟨a₀, ha₀_act⟩).card :=
    ha₀_card.trans (Finset.card_le_card hsub_mc)
  have hj_out : (mergeClusters 𝒞' ω thresh 4).1 j = some (repOf ⟨a₀, ha₀_act⟩) := by
    rw [mergeClusters_def]
    dsimp only
    rw [hj𝒞']
    change (if h : a₀ ∈ active then
      if 4 ≤ (mergedClients ⟨a₀, h⟩).card then some (repOf ⟨a₀, h⟩) else none else none) =
      some (repOf ⟨a₀, ha₀_act⟩)
    rw [dite_eq_left_of_eq_true (eq_true ha₀_act), ite_eq_left_iff.mpr (fun h ↦ absurd hmc_card h)]
  exact ⟨repOf ⟨a₀, ha₀_act⟩, mem_activeClusters_iff.mpr ⟨j, hj_out⟩⟩

/-- Invariant for the 16-client `scaledLqGrad (8 * √N)` multi-step model: whenever clients
`8 ≤ i.1` in round `0` have constant samples `1 / (8 √N)`, every round `r` of `srFcaResampled`
retains at least one active cluster of size `≥ 4`. -/
lemma srFcaResampled_sixteen_inv {N : ℕ} (hN : 1 ≤ N)
    (r : ℕ) (samps : Fin (r + 1) → (i : Fin 16) → Fin N → ℝ)
    (hs0 : ∀ i : Fin 16, 8 ≤ i.1 → ∀ j : Fin N, samps 0 i j = 1 / (8 * Real.sqrt N)) :
    let 𝒞 := (srFcaResampled (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (scaledLqGrad (8 * Real.sqrt N)) (fun _ ↦ N) (1 / 4) 1 (1 / 2) 4 1 r 0 samps).1
    (activeClusters 𝒞).Nonempty ∧ ∀ a ∈ activeClusters 𝒞, 4 ≤ (clusterNodes 𝒞 (some a)).card := by
  classical
  let M : ℝ := 8 * Real.sqrt N
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt1 : 1 ≤ Real.sqrt N := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hN)
  have hM_ge : 8 ≤ M := by dsimp only [M]; linarith
  have hinv_abs : |1 / M| ≤ 1 := by
    rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ (by linarith) (by positivity)
  have hMz_abs : |M * (1 / M)| ≤ 2 := by
    rw [mul_one_div_cancel (by linarith), abs_one]; norm_num
  induction r with
  | zero =>
    rw [srFcaResampled_zero]
    dsimp only
    let wLocal := localTrainGD (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (scaledLqGrad M) (fun _ ↦ N) (samps 0) 1 1 0
    have hw_top : ∀ i : Fin 16, 8 ≤ i.1 → wLocal i = ofCoord ![1] := fun i hi ↦ by
      have hres := (scaledLqGrad_dirac_samp M (1 / M) (fun _ ↦ N) (samps 0) (by omega)
        (hs0 i hi) hinv_abs hMz_abs).2
      rwa [mul_one_div_cancel (by linarith)] at hres
    let adj := thresholdAdj (1 / 2) wLocal
    let P := @optCorrCluster (Fin 16) _ _ adj (Classical.decRel _)
    have hsymm : ∀ x y : Fin 16, adj x y ↔ adj y x := fun x y ↦ by
      dsimp only [adj]; rw [thresholdAdj_iff, thresholdAdj_iff, ne_comm, norm_sub_rev]
    have hP_eq : ∀ i : Fin 16, 8 ≤ i.1 → P 8 = P i := fun i hi ↦ by
      by_cases hi8 : (8 : Fin 16) = i
      · rw [hi8]
      · refine @optCorrCluster_true_twin_eq (Fin 16) _ _ adj (Classical.decRel _) hsymm
          8 i hi8 ?_ ?_
        · refine ⟨hi8, ?_⟩
          rw [hw_top 8 (by decide), hw_top i hi, sub_self, norm_zero]; norm_num
        · intro w hw8 hwi
          dsimp only [adj]
          rw [thresholdAdj_iff, thresholdAdj_iff, hw_top 8 (by decide), hw_top i hi]
          simp [hw8.symm, hwi.symm]
    have hsub4 : ({8, 9, 10, 11} : Finset (Fin 16)) ⊆ clusterNodes P (P 8) := fun i hi ↦ by
      rw [mem_clusterNodes_iff]
      have hi8 : 8 ≤ i.1 := by fin_cases i <;> first | (exfalso; revert hi; decide) | decide
      exact (hP_eq i hi8).symm
    have hcard4 : 4 ≤ (clusterNodes P (P 8)).card :=
      (by decide : ({8, 9, 10, 11} : Finset (Fin 16)).card = 4) ▸ Finset.card_le_card hsub4
    have h8_act : P 8 ∈ activeClusters (oneShotCluster (1 / 2) 4 wLocal) := by
      refine mem_activeClusters_iff.mpr ⟨8, ?_⟩
      rw [oneShotCluster_def]
      dsimp only
      exact ite_eq_left_iff.mpr (fun h ↦ absurd hcard4 h)
    exact ⟨⟨P 8, h8_act⟩, fun a ha ↦ oneShotCluster_card_ge_of_mem_activeClusters ha⟩
  | succ r ih =>
    rw [srFcaResampled_succ]
    dsimp only
    obtain ⟨ih_ne, ih_card⟩ := ih (fun k ↦ samps k.castSucc) (fun i hi j ↦ hs0 i hi j)
    refine ⟨?_, fun a ha ↦ ?_⟩
    · rw [refineStep_def]
      exact mergeClusters_active_nonempty_of_recluster_sixteen _ _ _ _ ih_ne ih_card
    · rw [refineStep_def] at ha ⊢
      exact mergeClusters_card_ge_of_mem_activeClusters _ _ _ _ ha

/-- Measurability of `{sqrt N / 2 < ∑ samp i0}` intersected with the canonical support event. -/
lemma measurableSet_bigSum_inter_goodAE (m N : ℕ) (i0 : Fin m) (zVal : Fin m → ℝ) :
    MeasurableSet ({samp : (i : Fin m) → Fin N → ℝ | Real.sqrt N / 2 < ∑ j : Fin N, samp i0 j} ∩
      {samp : (i : Fin m) → Fin N → ℝ |
        (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
        (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin N, samp i j = zVal i)}) := by
  have hsum_meas : Measurable (fun samp : (i : Fin m) → Fin N → ℝ ↦ ∑ j : Fin N, samp i0 j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).comp (measurable_pi_apply i0)
  have hmeas_sum : MeasurableSet
      {samp : (i : Fin m) → Fin N → ℝ | Real.sqrt N / 2 < ∑ j : Fin N, samp i0 j} :=
    hsum_meas measurableSet_Ioi
  have hmeas_good : MeasurableSet {samp : (i : Fin m) → Fin N → ℝ |
      (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
      (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin N, samp i j = zVal i)} := by
    have heq : {samp : (i : Fin m) → Fin N → ℝ |
        (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
        (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin N, samp i j = zVal i)} =
        (⋂ i : {i : Fin m // i ∈ ({i0} : Finset (Fin m))}, ⋂ j : Fin N,
          (fun samp : (i' : Fin m) → Fin N → ℝ ↦ samp i.1 j) ⁻¹' ({1} ∪ {-1})) ∩
        (⋂ i : {i : Fin m // i ∉ ({i0} : Finset (Fin m))}, ⋂ j : Fin N,
          (fun samp : (i' : Fin m) → Fin N → ℝ ↦ samp i.1 j) ⁻¹' {zVal i.1}) := by
      ext samp
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage,
        Set.mem_union, Set.mem_singleton_iff, Finset.mem_singleton, Subtype.forall]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      exact ((measurable_pi_apply j).comp (measurable_pi_apply i.1))
        ((measurableSet_singleton 1).union (measurableSet_singleton (-1)))
    · refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
      exact ((measurable_pi_apply j).comp (measurable_pi_apply i.1))
        (measurableSet_singleton (zVal i.1))
  exact hmeas_sum.inter hmeas_good

/-- Lower bound `3 / 32` for the intersection of `{sqrt N / 2 < ∑ samp i0}` and full-measure
support for one Rademacher client `i0` and Dirac clients `i ≠ i0`. -/
lemma globalMeasure_rademacher_dirac_bigSum_ge {m N : ℕ} (hN : 0 < N)
    (𝒟 : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (i0 : Fin m) (zVal : Fin m → ℝ)
    (h𝒟0 : 𝒟 i0 = TauCeti.Probability.rademacherMeasure)
    (h𝒟_rest : ∀ i : Fin m, i ≠ i0 → 𝒟 i = Measure.dirac (zVal i)) :
    (3 / 32 : ℝ) ≤ (globalMeasure 𝒟 (fun _ ↦ N)).real
      ({samp : (i : Fin m) → Fin N → ℝ | Real.sqrt N / 2 < ∑ j : Fin N, samp i0 j} ∩
       {samp : (i : Fin m) → Fin N → ℝ |
        (∀ i ∈ ({i0} : Finset (Fin m)), ∀ j : Fin N, samp i j = 1 ∨ samp i j = -1) ∧
        (∀ i : Fin m, i ∉ ({i0} : Finset (Fin m)) → ∀ j : Fin N, samp i j = zVal i)}) := by
  have hbig := globalMeasure_posBigSum_ge hN 𝒟 i0 h𝒟0
  have hGc := globalMeasure_posBigSum_compl_null 𝒟 (fun _ ↦ N) {i0} zVal
    (fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; exact h𝒟0)
    (fun i hi ↦ h𝒟_rest i (by simpa [Finset.mem_singleton] using hi))
  exact hbig.trans (measureReal_inter_ge_of_compl_null (globalMeasure 𝒟 (fun _ ↦ N)) hGc)

/-- `scaledLqLoss M w` is `AEStronglyMeasurable` under any measure `𝒟 i`. -/
lemma aestronglyMeasurable_scaledLqLoss {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    (M : ℝ) (i : Fin m) (w : EuclideanSpace ℝ (Fin 1)) :
    AEStronglyMeasurable (scaledLqLoss M w) (𝒟 i) := by
  have hcont : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - M * clamp1 z * coord w 0) :=
    continuous_const.sub ((continuous_const.mul continuous_clamp1).mul continuous_const)
  exact hcont.aestronglyMeasurable.congr (Eventually.of_forall fun z ↦ rfl)

/-- `scaledLqLoss M 0` is `0`, hence `Integrable` under any measure `𝒟 i`. -/
lemma integrable_scaledLqLoss_zero {m : ℕ} (𝒟 : Fin m → Measure ℝ)
    (M : ℝ) (i : Fin m) :
    Integrable (scaledLqLoss M 0) (𝒟 i) := by
  have h0 : scaledLqLoss M 0 = (0 : ℝ → ℝ) := by
    ext z
    simp [scaledLqLoss_def]
  rw [h0]
  exact integrable_zero _ _ _

/-- When `activeClusters 𝒞 = {rep}` is a singleton (and `t ≤ m`), one call to `refineStep`
collapses every client into a single nonempty cluster `rep'`. -/
lemma refineStep_of_activeClusters_singleton {d m : ℕ} [NeZero m] {𝒵 : Type*}
    (𝒲 : Set (EuclideanSpace ℝ (Fin d)))
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (n : Fin m → ℕ) (samp : (i : Fin m) → Fin (n i) → 𝒵)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d))
    (β η thresh : ℝ) {t : ℕ} (ht : t ≤ m) (T : ℕ)
    (w₀ : EuclideanSpace ℝ (Fin d)) {𝒞 : Fin m → Option (Fin m)} {rep : Fin m}
    (hact : activeClusters 𝒞 = {rep}) :
    ∃ rep' : Fin m,
      ∀ i : Fin m, (refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ 𝒞).1 i = some rep' := by
  let ω : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some c))
  have hact_ne : (activeClusters 𝒞).Nonempty :=
    ⟨rep, by rw [hact]; exact Finset.mem_singleton_self rep⟩
  let 𝒞' := recluster (activeClusters 𝒞) ω wLocal
  have h𝒞' : ∀ i : Fin m, 𝒞' i = some rep := fun i ↦ by
    dsimp only [𝒞']
    rw [recluster_of_nonempty hact_ne]
    have hmem : nearestCluster (activeClusters 𝒞) ω (wLocal i) ∈ ({rep} : Finset (Fin m)) :=
      hact ▸ nearestCluster_mem hact_ne ω (wLocal i)
    rw [Finset.mem_singleton.mp hmem]
  have hact' : activeClusters 𝒞' = {rep} := by
    ext c
    simp only [mem_activeClusters_iff, h𝒞', Option.some.injEq, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hrep_act : rep ∈ activeClusters 𝒞' := by rw [hact']; exact Finset.mem_singleton_self rep
  let active' := activeClusters 𝒞'
  let adj' : active' → active' → Prop :=
    fun u v ↦ thresholdAdj thresh (fun x : active' ↦ ω x.1) u v
  let P' := @optCorrCluster active' _ _ adj' (Classical.decRel _)
  let groupOf : active' → Finset (Fin m) :=
    fun u ↦ (Finset.univ.filter (fun v : active' ↦ P' v = P' u)).image Subtype.val
  let mergedClients : active' → Finset (Fin m) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active' → Fin m :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  have hgroup : groupOf ⟨rep, hrep_act⟩ = {rep} := by
    ext c
    simp only [groupOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨v, _, rfl⟩
      have hv : v.1 ∈ ({rep} : Finset (Fin m)) := hact' ▸ v.2
      exact Finset.mem_singleton.mp hv
    · intro hc; rw [hc]
      exact ⟨⟨rep, hrep_act⟩, rfl, rfl⟩
  have hmerged : mergedClients ⟨rep, hrep_act⟩ = Finset.univ := by
    dsimp only [mergedClients]
    rw [hgroup, Finset.singleton_biUnion]
    ext j
    simp [mem_clusterNodes_iff, h𝒞' j]
  have hcard_ge : t ≤ (mergedClients ⟨rep, hrep_act⟩).card := by
    rw [hmerged, Finset.card_univ, Fintype.card_fin]
    exact ht
  refine ⟨repOf ⟨rep, hrep_act⟩, fun i ↦ ?_⟩
  rw [refineStep_def]
  dsimp only
  change (mergeClusters 𝒞' ω thresh t).1 i = some (repOf ⟨rep, hrep_act⟩)
  rw [mergeClusters_def]
  dsimp only
  rw [h𝒞' i]
  change (if h : rep ∈ active' then
    if t ≤ (mergedClients ⟨rep, h⟩).card then some (repOf ⟨rep, h⟩) else none else none) =
    some (repOf ⟨rep, hrep_act⟩)
  rw [dite_eq_left_of_eq_true (eq_true hrep_act),
    ite_eq_left_iff.mpr (fun h ↦ absurd hcard_ge h)]

end TrueTwinAndInvariant

end Papers.arxiv_2210_11538

end
