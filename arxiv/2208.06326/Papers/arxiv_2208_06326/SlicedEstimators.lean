module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.NotAlgorithm
public import Papers.arxiv_2208_06326.SingleChangepoint
public import Papers.arxiv_2208_06326.SingleChangepointSampleSplit

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Probability.BorelCantelli
import Papers.arxiv_2208_06326.GaussianGramTail
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Sliced Single-Changepoint Estimators and Interval-Trimming Lemmas

This module defines the sliced single-changepoint test (`sliceSingleTest`) and sliced sample-split
estimator (`sliceSampleSplit`) used in Algorithm 3 and Corollary 7
(`\label{Cor:Multiple}`, `cpreg.tex:346-348, 531-537, 1170-1180`) of Gao and Wang
(`arXiv:2208.06326v2`), together with slice measurability, Gaussianity, regression restriction,
interval-trimming margin bounds, and Borel–Cantelli tail helpers.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Sliced Single-Changepoint Test and Sample-Split Estimator -/

/-- Primed single-changepoint test applied to the `ϖ`-trimmed slice `(⌊s + n ϖ⌋₊, ⌊e - n ϖ⌋₊]`
(`cpreg.tex:346, 533`). -/
def sliceSingleTest {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (α lam T ϖ : ℝ) (se : ℕ × ℕ) : ℕ :=
  let ab := trimmedEndpoints n ϖ se.1 se.2
  if h : ab.2 ≤ n then
    singleChangeTestPrime (sliceDesign X ab.1 ab.2 h) (sliceResponse Y ab.1 ab.2 h) α lam T
  else 0

theorem sliceSingleTest_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (Y : EuclideanSpace ℝ (Fin n))
    (α lam T ϖ : ℝ) (se : ℕ × ℕ) :
    sliceSingleTest X Y α lam T ϖ se =
      let ab := trimmedEndpoints n ϖ se.1 se.2
      if h : ab.2 ≤ n then
        singleChangeTestPrime (sliceDesign X ab.1 ab.2 h) (sliceResponse Y ab.1 ab.2 h) α lam T
      else 0 := by rfl

/-- Sample-split single-changepoint estimator applied to the slice `(s, e]`
(`cpreg.tex:348, 533`). -/
def sliceSampleSplit {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (α lam : ℝ) (se : ℕ × ℕ) : ℕ :=
  if h : se.2 ≤ n then
    sampleSplitEstimator (sliceDesign X se.1 se.2 h) (sliceDesign X_aux se.1 se.2 h)
      (sliceResponse Y se.1 se.2 h) (sliceResponse Y_aux se.1 se.2 h) lam α
  else 0

theorem sliceSampleSplit_def {n p : ℕ} (X X_aux : Matrix (Fin n) (Fin p) ℝ)
    (Y Y_aux : EuclideanSpace ℝ (Fin n)) (α lam : ℝ) (se : ℕ × ℕ) :
    sliceSampleSplit X X_aux Y Y_aux α lam se =
      if h : se.2 ≤ n then
        sampleSplitEstimator (sliceDesign X se.1 se.2 h) (sliceDesign X_aux se.1 se.2 h)
          (sliceResponse Y se.1 se.2 h) (sliceResponse Y_aux se.1 se.2 h) lam α
      else 0 := by rfl

/-! ### 2. Slice Measurability, Gaussianity, and Regression Identities -/

theorem measurable_sliceDesign {n p : ℕ} (a b : ℕ) (hb : b ≤ n) :
    Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ sliceDesign X a b hb) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simp_rw [sliceDesign_apply]; exact Matrix.measurable_apply

theorem measurable_sliceResponse {n : ℕ} (a b : ℕ) (hb : b ≤ n) :
    Measurable (fun Y : EuclideanSpace ℝ (Fin n) ↦ sliceResponse Y a b hb) := by
  have hfun : (fun Y : EuclideanSpace ℝ (Fin n) ↦ sliceResponse Y a b hb) =
      fun Y ↦ WithLp.toLp 2 fun i : Fin (b - a) ↦ Y ⟨a + i.val, by omega⟩ := by
    funext Y; ext i; rw [sliceResponse_apply]
  rw [hfun]
  exact (WithLp.measurable_toLp 2 (Fin (b - a) → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨a + i.val, by omega⟩).measurable)

theorem hasLaw_sliceDesign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p a b : ℕ} (hb : b ≤ n) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ sliceDesign (X ω) a b hb) (stdGaussianMatrix (b - a) p) μ := by
  let f : Fin (b - a) → Fin n := fun i ↦ ⟨a + i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    ext; have hv := congrArg Fin.val hij; dsimp [f] at hv; omega
  have heq : (fun ω ↦ sliceDesign (X ω) a b hb) = fun ω ↦ (X ω).submatrix f id := by
    funext ω; ext i j; rw [sliceDesign_apply]; rfl
  rw [heq]
  exact hasLaw_submatrix_rows_stdGaussianMatrix hf_inj hX

theorem hasLaw_sliceResponse {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n a b : ℕ} (hb : b ≤ n) {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) :
    HasLaw (fun ω ↦ sliceResponse (ε ω) a b hb)
      (stdGaussian (EuclideanSpace ℝ (Fin (b - a)))) μ := by
  let f : Fin (b - a) → Fin n := fun i ↦ ⟨a + i.val, by omega⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    ext; have hv := congrArg Fin.val hij; dsimp [f] at hv; omega
  let proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (b - a)) :=
    fun v ↦ WithLp.toLp 2 fun k ↦ v (f k)
  have hproj_eq : (fun ω ↦ sliceResponse (ε ω) a b hb) = proj ∘ ε := by
    funext ω; ext k; rw [sliceResponse_apply]; rfl
  have hproj_meas : Measurable proj :=
    (WithLp.measurable_toLp 2 (Fin (b - a) → ℝ)).comp
      (measurable_pi_iff.mpr fun k ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) (f k)).measurable)
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map proj =
      stdGaussian (EuclideanSpace ℝ (Fin (b - a))) := by
    rw [← multivariateGaussian_zero_one]
    have hcov : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix f f = 1 := by
      ext i j; simp [Matrix.one_apply, hf_inj.eq_iff]
    have h0 : (WithLp.toLp 2 fun k : Fin (b - a) ↦ (0 : EuclideanSpace ℝ (Fin n)) (f k)) = 0 := by
      ext k; rfl
    rw [show proj = fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 fun k ↦ x (f k) from rfl,
      map_comp_multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one f,
      hcov, h0, multivariateGaussian_zero_one]
  refine ⟨hproj_eq ▸ hproj_meas.comp_aemeasurable hε.aemeasurable, ?_⟩
  rw [hproj_eq, ← AEMeasurable.map_map_of_aemeasurable hproj_meas.aemeasurable hε.aemeasurable,
    hε.map_eq, hmap]

private theorem measurable_matrix_mul_real {Q m l k : Type*} [MeasurableSpace Q] [Fintype l]
    {A : Q → Matrix m l ℝ} {B : Q → Matrix l k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun q ↦ A q * B q) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ by
    simpa [Matrix.mul_apply] using Finset.measurable_sum _ fun s _ ↦
      ((Matrix.measurable_apply (i := i) (j := s)).comp hA).mul
        ((Matrix.measurable_apply (i := s) (j := j)).comp hB)

private theorem measurable_singleChangeTestPrime (n p : ℕ) (α lam T : ℝ) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      singleChangeTestPrime q.1 q.2 α lam T) := by
  let Q := Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)
  simp_rw [singleChangeTestPrime_def]
  by_cases hpn : p < n
  · simp only [hpn, ↓reduceIte]
    let S : Q → Matrix (Fin n) (Fin (n - p)) ℝ := fun q ↦ canonicalSketch q.1
    let W (t : ℕ) : Q → Matrix (Fin (n - p)) (Fin p) ℝ := fun q ↦ sketchedDesign (S q) q.1 t
    let Z : Q → EuclideanSpace ℝ (Fin (n - p)) := fun q ↦ sketchedResponse (S q) q.2
    have hsk : Measurable S := (measurable_canonicalSketch n p).comp measurable_fst
    have hW (t : ℕ) : Measurable (W t) := by
      simp_rw [W, sketchedDesign_def]
      exact measurable_matrix_mul_real
        (measurable_matrix_mul_real (continuous_id.matrix_transpose.measurable.comp hsk)
          measurable_const) measurable_fst
    have hZ : Measurable Z :=
      (WithLp.measurable_toLp 2 (Fin (n - p) → ℝ)).comp
        (measurable_pi_iff.mpr fun k ↦ by
          rw [show (fun q : Q ↦ (Z q) k) = fun q ↦ ∑ i : Fin n, S q i k * q.2 i from
            funext fun q ↦ by simp [Z, sketchedResponse_def, Matrix.mulVec, dotProduct]]
          exact Finset.measurable_sum _ fun i _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp hsk).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd))
    have hstat (t : ℕ) : Measurable (fun q : Q ↦ primedStat n (W t q) (Z q) t) := by
      simp_rw [primedStat_def]
      have hvec : Measurable (fun q : Q ↦ fun j : Fin p ↦ ((W t q)ᵀ.toEuclideanLin (Z q)) j) :=
        measurable_pi_iff.mpr fun j ↦ by
          rw [show (fun q : Q ↦ ((W t q)ᵀ.toEuclideanLin (Z q)) j) = fun q ↦
              ∑ k : Fin (n - p), W t q k j * Z q k from funext fun q ↦ by
            simp [Matrix.mulVec, dotProduct]]
          exact Finset.measurable_sum _ fun k _ ↦
            ((Matrix.measurable_apply (i := k) (j := j)).comp (hW t)).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin (n - p) ↦ ℝ) k).measurable.comp hZ)
      exact Measurable.const_smul (c := (√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) : ℝ))
        ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hvec)
    have hset : MeasurableSet {q : Q | ∃ t ∈ burnInGrid n α,
        T ≤ ‖EuclideanSpace.softThreshold lam (primedStat n (W t q) (Z q) t)‖} := by
      rw [show {q : Q | ∃ t ∈ burnInGrid n α,
          T ≤ ‖EuclideanSpace.softThreshold lam (primedStat n (W t q) (Z q) t)‖} =
          ⋃ t ∈ burnInGrid n α, {q : Q |
            T ≤ ‖EuclideanSpace.softThreshold lam (primedStat n (W t q) (Z q) t)‖} by
        ext q; simp]
      exact Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_le measurable_const
        (continuous_norm.measurable.comp
          ((EuclideanSpace.continuous_softThreshold (lam := lam)).measurable.comp (hstat t)))
    exact Measurable.ite hset measurable_const measurable_const
  · simp only [hpn, ↓reduceIte]; exact measurable_const

theorem measurable_sliceSingleTest (n p : ℕ) (α lam T ϖ : ℝ) (se : ℕ × ℕ) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      sliceSingleTest q.1 q.2 α lam T ϖ se) := by
  simp_rw [sliceSingleTest_def]
  let ab := trimmedEndpoints n ϖ se.1 se.2
  split_ifs with h
  · exact (measurable_singleChangeTestPrime (ab.2 - ab.1) p α lam T).comp
      (((measurable_sliceDesign ab.1 ab.2 h).comp measurable_fst).prodMk
        ((measurable_sliceResponse ab.1 ab.2 h).comp measurable_snd))
  · exact measurable_const

private theorem measurable_sampleSplitEstimator (n p : ℕ) (lam α : ℝ) :
    Measurable (fun q :
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      sampleSplitEstimator q.1.1 q.2.1 q.1.2 q.2.2 lam α) := by
  let Q := (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
    (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n))
  simp_rw [sampleSplitEstimator_def]
  by_cases h : p < n ∧ 1 < n
  · simp only [h]
    have hhalf : ∀ (R : Type) [MeasurableSpace R]
        (X : R → Matrix (Fin n) (Fin p) ℝ) (Y : R → EuclideanSpace ℝ (Fin n)),
        Measurable X → Measurable Y →
        (∀ t : ℕ, Measurable (fun r : R ↦
          primedStat n (sketchedDesign (canonicalSketch (X r)) (X r) t)
            (sketchedResponse (canonicalSketch (X r)) (Y r)) t)) := fun R _ X Y hX hY t ↦ by
      let S := fun r ↦ canonicalSketch (X r)
      have hsk : Measurable S := (measurable_canonicalSketch n p).comp hX
      have hW : Measurable (fun r ↦ sketchedDesign (S r) (X r) t) := by
        simp_rw [sketchedDesign_def]
        exact measurable_matrix_mul_real
          (measurable_matrix_mul_real (continuous_id.matrix_transpose.measurable.comp hsk)
            measurable_const) hX
      have hZ : Measurable (fun r ↦ sketchedResponse (S r) (Y r)) :=
        (WithLp.measurable_toLp 2 (Fin (n - p) → ℝ)).comp
          (measurable_pi_iff.mpr fun k ↦ by
            rw [show (fun r ↦ (sketchedResponse (S r) (Y r)) k) =
                fun r ↦ ∑ i : Fin n, S r i k * Y r i from funext fun r ↦ by
              simp [sketchedResponse_def, Matrix.mulVec, dotProduct]]
            exact Finset.measurable_sum _ fun i _ ↦
              ((Matrix.measurable_apply (i := i) (j := k)).comp hsk).mul
                ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hY))
      simp_rw [primedStat_def]
      have hvec : Measurable (fun r : R ↦ fun j : Fin p ↦
          ((sketchedDesign (S r) (X r) t)ᵀ.toEuclideanLin (sketchedResponse (S r) (Y r))) j) :=
        measurable_pi_iff.mpr fun j ↦ by
          rw [show (fun r ↦ ((sketchedDesign (S r) (X r) t)ᵀ.toEuclideanLin
              (sketchedResponse (S r) (Y r))) j) =
              fun r ↦ ∑ k : Fin (n - p), sketchedDesign (S r) (X r) t k j *
                sketchedResponse (S r) (Y r) k from funext fun r ↦ by
            simp [Matrix.mulVec, dotProduct]]
          exact Finset.measurable_sum _ fun k _ ↦
            ((Matrix.measurable_apply (i := k) (j := j)).comp hW).mul
              ((PiLp.continuous_apply 2 (fun _ : Fin (n - p) ↦ ℝ) k).measurable.comp hZ)
      exact Measurable.const_smul (c := (√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) : ℝ))
        ((WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hvec)
    have hstat_main := hhalf Q (fun q ↦ q.1.1) (fun q ↦ q.1.2)
      (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    have hstat_aux := hhalf Q (fun q ↦ q.2.1) (fun q ↦ q.2.2)
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    have hvHat : Measurable (fun q : Q ↦
        canonicalLeadingLeftSingularVec (softThresholdMatrix lam
          (primedMatrix (canonicalSketch q.2.1) q.2.1 q.2.2 α))) := by
      refine (measurable_canonicalLeadingLeftSingularVec p).comp
        (Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦ ?_)
      simp only [softThresholdMatrix_apply, primedMatrix_apply]
      exact (Real.continuous_softThreshold (lam := lam)).measurable.comp
        ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp (hstat_aux t.1))
    refine measurable_argmaxFinset (Finset.Icc 1 (n - 1)) fun t _ ↦ ?_
    exact continuous_abs.measurable.comp
      (continuous_inner.measurable.comp (hvHat.prodMk (hstat_main t)))
  · simp only [h]; exact measurable_const

theorem measurable_sliceSampleSplit (n p : ℕ) (α lam : ℝ) (se : ℕ × ℕ) :
    Measurable (fun q :
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      sliceSampleSplit q.1.1 q.2.1 q.1.2 q.2.2 α lam se) := by
  simp_rw [sliceSampleSplit_def]
  split_ifs with h
  · have hcomp : (fun q :
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        sampleSplitEstimator (sliceDesign q.1.1 se.1 se.2 h) (sliceDesign q.2.1 se.1 se.2 h)
          (sliceResponse q.1.2 se.1 se.2 h) (sliceResponse q.2.2 se.1 se.2 h) lam α) =
        (fun r ↦ sampleSplitEstimator r.1.1 r.2.1 r.1.2 r.2.2 lam α) ∘
          (fun q ↦ ((sliceDesign q.1.1 se.1 se.2 h, sliceResponse q.1.2 se.1 se.2 h),
            (sliceDesign q.2.1 se.1 se.2 h, sliceResponse q.2.2 se.1 se.2 h))) := rfl
    rw [hcomp]
    exact (measurable_sampleSplitEstimator (se.2 - se.1) p lam α).comp
      ((((measurable_sliceDesign se.1 se.2 h).comp measurable_fst).prodMk
        ((measurable_sliceResponse se.1 se.2 h).comp measurable_snd)).prodMap
      (((measurable_sliceDesign se.1 se.2 h).comp measurable_fst).prodMk
        ((measurable_sliceResponse se.1 se.2 h).comp measurable_snd)))
  · exact measurable_const

theorem sliceResponse_regressionResponse_null {n p ν a b : ℕ}
    {z : Fin (ν + 2) → ℕ} (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p))
    (hz : IsChangepointGrid n z) (hab_lt : a < b) (hb : b ≤ n)
    (hno : ∀ i : Fin ν, ¬ (a < z i.castSucc.succ ∧ z i.castSucc.succ ≤ b)) :
    ∃ r₀ : Fin (ν + 1), ∀ (X : Matrix (Fin n) (Fin p) ℝ) (ε : EuclideanSpace ℝ (Fin n)),
      sliceResponse (regressionResponse X z β ε) a b hb =
        singleRegressionResponse (sliceDesign X a b hb) 0 (β r₀) (β r₀)
          (sliceResponse ε a b hb) := by
  let S : Finset (Fin (ν + 1)) := Finset.univ.filter fun r ↦ z r.castSucc ≤ a
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [Fin.castSucc_zero, (isChangepointGrid_iff.mp hz).1]; exact Nat.zero_le a⟩⟩
  let r₀ := S.max' hS_ne
  have hr₀_mem : z r₀.castSucc ≤ a := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have ha_lt_succ : a < z r₀.succ := by
    by_cases hlast : r₀ = Fin.last ν
    · rw [hlast, show (Fin.last ν).succ = Fin.last (ν + 1) from by ext; simp,
        (isChangepointGrid_iff.mp hz).2.1]
      exact hab_lt.trans_le hb
    · have hr_lt : r₀.val < ν := lt_of_le_of_ne (Fin.is_le r₀) (fun h ↦ hlast (Fin.ext h))
      let r' : Fin (ν + 1) := ⟨r₀.val + 1, by omega⟩
      have hr'_gt : r₀ < r' := by simp [Fin.lt_def, r']
      have hr'_not : r' ∉ S := fun hm ↦ absurd (S.le_max' r' hm) (not_le_of_gt hr'_gt)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr'_not
      rw [show r'.castSucc = r₀.succ from by ext; simp [r']] at hr'_not
      exact lt_of_not_ge hr'_not
  have hb_le_succ : b ≤ z r₀.succ := by
    by_cases hlast : r₀ = Fin.last ν
    · rw [hlast, show (Fin.last ν).succ = Fin.last (ν + 1) from by ext; simp,
        (isChangepointGrid_iff.mp hz).2.1]
      exact hb
    · have hr_lt : r₀.val < ν := lt_of_le_of_ne (Fin.is_le r₀) (fun h ↦ hlast (Fin.ext h))
      let i : Fin ν := ⟨r₀.val, hr_lt⟩
      have hi_eq : i.castSucc.succ = r₀.succ := by ext; simp [i]
      have h1 : a < z i.castSucc.succ := by simpa [hi_eq] using ha_lt_succ
      have h2 := hno i
      have h3 : z i.castSucc.succ > b := lt_of_not_ge fun hle ↦ h2 ⟨h1, hle⟩
      exact (hi_eq ▸ h3).le
  refine ⟨r₀, fun X ε ↦ ?_⟩
  ext k
  rw [sliceResponse_apply, regressionResponse_apply, singleRegressionResponse_apply,
    sliceResponse_apply]
  have hseg : segmentCoeff z β (a + k.val) = β r₀ :=
    segmentCoeff_eq_of_mem hz β ⟨hr₀_mem.trans (Nat.le_add_right a k.val),
      (by omega : a + k.val < b).trans_le hb_le_succ⟩
  have hvec : WithLp.toLp 2 (X ⟨a + k.val, by omega⟩) =
      WithLp.toLp 2 (sliceDesign X a b hb k) := by
    ext j; simp [sliceDesign_apply]
  simp [hseg, hvec]

theorem isNullTrimmedInterval_no_interior {ν n s e : ℕ} {z : Fin (ν + 2) → ℕ}
    {ϖ : ℝ} (hnull : IsNullTrimmedInterval n z ϖ (s, e)) {a b : ℕ}
    (hab_eq : (a, b) = trimmedEndpoints n ϖ s e) (hab_lt : a < b) :
    ∀ i : Fin ν, ¬ (a < z i.castSucc.succ ∧ z i.castSucc.succ ≤ b) := by
  have hcond : (s : ℝ) + (n : ℝ) * ϖ ≤ (e : ℝ) - (n : ℝ) * ϖ ∧ 0 ≤ (s : ℝ) + (n : ℝ) * ϖ := by
    by_contra hnot
    rw [trimmedEndpoints_def] at hab_eq
    split_ifs at hab_eq
    rcases hab_eq with ⟨rfl, rfl⟩
    omega
  rw [trimmedEndpoints_def] at hab_eq
  split_ifs at hab_eq
  injection hab_eq with ha_eq hb_eq
  intro i ⟨hi_gt, hi_le⟩
  have ha_lt : (s : ℝ) + (n : ℝ) * ϖ < (z i.castSucc.succ : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((s : ℝ) + (n : ℝ) * ϖ)
    rw [← ha_eq] at hfl
    have hi1 : (a : ℝ) + 1 ≤ (z i.castSucc.succ : ℝ) := by exact_mod_cast hi_gt
    linarith
  have hb_le : (z i.castSucc.succ : ℝ) ≤ (e : ℝ) - (n : ℝ) * ϖ := by
    have hfl := Nat.floor_le (hcond.1.trans' hcond.2)
    rw [← hb_eq] at hfl
    exact (by exact_mod_cast hi_le : (z i.castSucc.succ : ℝ) ≤ (b : ℝ)).trans hfl
  exact isNullTrimmedInterval_iff.mp hnull i ⟨ha_lt, hb_le⟩

theorem sliceResponse_regressionResponse_single {n p ν a b : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {z : Fin (ν + 2) → ℕ}
    {β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)} {ε : EuclideanSpace ℝ (Fin n)}
    (hz : IsChangepointGrid n z) (hb : b ≤ n) (i : Fin ν)
    (ha_lo : z i.castSucc.castSucc ≤ a) (ha_hi : a < z i.castSucc.succ)
    (hb_lo : z i.castSucc.succ < b) (hb_hi : b ≤ z i.succ.succ) :
    sliceResponse (regressionResponse X z β ε) a b hb =
      singleRegressionResponse (sliceDesign X a b hb) (z i.castSucc.succ - a)
        (β i.castSucc) (β i.succ) (sliceResponse ε a b hb) := by
  ext k
  rw [sliceResponse_apply, regressionResponse_apply, singleRegressionResponse_apply,
    sliceResponse_apply]
  have hvec : WithLp.toLp 2 (X ⟨a + k.val, by omega⟩) =
      WithLp.toLp 2 (sliceDesign X a b hb k) := by
    ext j; simp [sliceDesign_apply]
  by_cases hk : k.val < z i.castSucc.succ - a
  · have hseg : segmentCoeff z β (a + k.val) = β i.castSucc :=
      segmentCoeff_eq_of_mem hz β ⟨ha_lo.trans (Nat.le_add_right a k.val), by omega⟩
    simp [hk, hseg, hvec]
  · have hseg' : segmentCoeff z β (a + k.val) = β i.succ := by
      refine segmentCoeff_eq_of_mem hz β ⟨?_, ?_⟩
      · change z i.castSucc.succ ≤ a + k.val; omega
      · exact (by omega : a + k.val < b).trans_le hb_hi
    simp [hk, hseg', hvec]

theorem singleChangeDiff_eq_neg_multiChangeDiff {ν p : ℕ}
    (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) (i : Fin ν) :
    singleChangeDiff (β i.castSucc) (β i.succ) = -multiChangeDiff β i := by
  rw [singleChangeDiff_def, multiChangeDiff_def, ← smul_neg, neg_sub]

theorem seeded_trimmed_bounds {ν n s e : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ ϖ τ₀ : ℝ}
    {i : Fin ν} (_hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ < (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (_hΔτ : 0 < Δτ) (h24 : 24 ≤ (n : ℝ) * Δτ) (hϖ : ϖ = Δτ / 6) (hτ₀ : τ₀ ≤ 1 / 6)
    (hseed : IsSeededInterval n z Δτ i (s, e)) (he : e ≤ n) :
    let ab := trimmedEndpoints n ϖ s e
    ab.1 < ab.2 ∧ ab.2 ≤ n ∧
      (n : ℝ) * Δτ / 3 - 1 ≤ ((ab.2 - ab.1 : ℕ) : ℝ) ∧
      (n : ℝ) * Δτ / 4 ≤ ((ab.2 - ab.1 : ℕ) : ℝ) ∧
      z i.castSucc.castSucc ≤ ab.1 ∧ ab.1 < z i.castSucc.succ ∧
      z i.castSucc.succ < ab.2 ∧ ab.2 ≤ z i.succ.succ ∧
      τ₀ * ((ab.2 - ab.1 : ℕ) : ℝ) ≤ ((z i.castSucc.succ - ab.1 : ℕ) : ℝ) ∧
      ((z i.castSucc.succ - ab.1 : ℕ) : ℝ) ≤ (1 - τ₀) * ((ab.2 - ab.1 : ℕ) : ℝ) := by
  obtain ⟨hs_lo, hs_hi, he_lo, he_hi⟩ := isSeededInterval_iff.mp hseed
  dsimp only at hs_lo hs_hi he_lo he_hi
  have hsp_L : (n : ℝ) * Δτ < (z i.castSucc.succ : ℝ) - (z i.castSucc.castSucc : ℝ) :=
    hspacing i.castSucc
  have hsp_R : (n : ℝ) * Δτ < (z i.succ.succ : ℝ) - (z i.castSucc.succ : ℝ) := by
    simpa [show i.succ.castSucc = i.castSucc.succ from by ext; simp] using hspacing i.succ
  have hnϖ : (n : ℝ) * ϖ = (n : ℝ) * Δτ / 6 := by rw [hϖ]; ring
  have hcond : (s : ℝ) + (n : ℝ) * ϖ ≤ (e : ℝ) - (n : ℝ) * ϖ ∧ 0 ≤ (s : ℝ) + (n : ℝ) * ϖ := by
    constructor <;> linarith [show (0 : ℝ) ≤ (z i.castSucc.castSucc : ℝ) from Nat.cast_nonneg _]
  dsimp only
  rw [trimmedEndpoints_def]
  split_ifs
  set a := Nat.floor ((s : ℝ) + (n : ℝ) * ϖ)
  set b := Nat.floor ((e : ℝ) - (n : ℝ) * ϖ)
  have ha_le : (a : ℝ) ≤ (s : ℝ) + (n : ℝ) * ϖ := Nat.floor_le hcond.2
  have ha_gt : (s : ℝ) + (n : ℝ) * ϖ - 1 < (a : ℝ) := Nat.sub_one_lt_floor _
  have hb_le : (b : ℝ) ≤ (e : ℝ) - (n : ℝ) * ϖ := Nat.floor_le (hcond.2.trans hcond.1)
  have hb_gt : (e : ℝ) - (n : ℝ) * ϖ - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
  have ha_lt_z : (a : ℝ) < (z i.castSucc.succ : ℝ) := by linarith
  have hz_lt_b : (z i.castSucc.succ : ℝ) < (b : ℝ) := by linarith
  have hab_lt : a < b := Nat.cast_lt.mp (ha_lt_z.trans hz_lt_b)
  have hb_le_n : b ≤ n := Nat.cast_le.mp (hb_le.trans (by
    linarith [show (e : ℝ) ≤ (n : ℝ) from by exact_mod_cast he, show 0 < (n : ℝ) * ϖ by linarith]))
  have hm_cast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab_lt.le
  have hza_cast : ((z i.castSucc.succ - a : ℕ) : ℝ) = (z i.castSucc.succ : ℝ) - (a : ℝ) :=
    Nat.cast_sub (Nat.cast_le.mp ha_lt_z.le)
  have hz_L_cast : (z i.castSucc.castSucc : ℝ) ≤ (z i.castSucc.succ : ℝ) :=
    Nat.cast_le.mpr ((isChangepointGrid_iff.mp _hz).2.2.monotone (Fin.castSucc_le_succ i.castSucc))
  have hz_R_cast : (z i.castSucc.succ : ℝ) ≤ (z i.succ.succ : ℝ) := by
    rw [show i.castSucc.succ = i.succ.castSucc from by ext; simp]
    exact Nat.cast_le.mpr
      ((isChangepointGrid_iff.mp _hz).2.2.monotone (Fin.castSucc_le_succ i.succ))
  have ha_lo_r : (z i.castSucc.castSucc : ℝ) ≤ (a : ℝ) := by linarith
  have hb_hi_r : (b : ℝ) ≤ (z i.succ.succ : ℝ) := by linarith
  have ha_lo : z i.castSucc.castSucc ≤ a := Nat.cast_le.mp ha_lo_r
  have hb_hi : b ≤ z i.succ.succ := Nat.cast_le.mp hb_hi_r
  have hm_ge3 : (n : ℝ) * Δτ / 3 - 1 ≤ ((b - a : ℕ) : ℝ) := by rw [hm_cast]; linarith
  have hm_ge4 : (n : ℝ) * Δτ / 4 ≤ ((b - a : ℕ) : ℝ) := by rw [hm_cast]; linarith [h24]
  have hm_le : ((b - a : ℕ) : ℝ) ≤ 2 * ((n : ℝ) * Δτ) / 3 + 1 := by rw [hm_cast]; linarith
  have hm_nn : 0 ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hτ_sixth : τ₀ * ((b - a : ℕ) : ℝ) ≤ (1 / 6) * ((b - a : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hτ₀ hm_nn
  have hτm : τ₀ * ((b - a : ℕ) : ℝ) ≤ (n : ℝ) * Δτ / 6 - 1 := by linarith
  have hleft : τ₀ * ((b - a : ℕ) : ℝ) ≤ ((z i.castSucc.succ - a : ℕ) : ℝ) := by
    rw [hza_cast]; linarith
  have hright : ((z i.castSucc.succ - a : ℕ) : ℝ) ≤ (1 - τ₀) * ((b - a : ℕ) : ℝ) := by
    rw [hza_cast, sub_mul, one_mul]; linarith [hm_cast]
  exact ⟨hab_lt, hb_le_n, hm_ge3, hm_ge4, ha_lo, Nat.cast_lt.mp ha_lt_z,
    Nat.cast_lt.mp hz_lt_b, hb_hi, hleft, hright⟩

theorem localizable_slice_bounds {ν n s e : ℕ} {z : Fin (ν + 2) → ℕ} {Δτ τ₀ : ℝ}
    {i : Fin ν} (_hz : IsChangepointGrid n z)
    (hspacing : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ < (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hΔτ : 0 < Δτ) (hn_pos : (0 : ℝ) < (n : ℝ)) (hτ₀ : τ₀ ≤ 1 / 6)
    (hloc : IsLocalizableInterval n z Δτ i (s, e)) :
    (n : ℝ) * Δτ / 3 ≤ ((e - s : ℕ) : ℝ) ∧
      ((e - s : ℕ) : ℝ) ≤ (n : ℝ) * Δτ ∧
      z i.castSucc.castSucc ≤ s ∧ s < z i.castSucc.succ ∧
      z i.castSucc.succ < e ∧ e ≤ z i.succ.succ ∧
      τ₀ * ((e - s : ℕ) : ℝ) ≤ ((z i.castSucc.succ - s : ℕ) : ℝ) ∧
      ((z i.castSucc.succ - s : ℕ) : ℝ) ≤ (1 - τ₀) * ((e - s : ℕ) : ℝ) := by
  obtain ⟨hmin, hwidth⟩ := isLocalizableInterval_iff.mp hloc
  dsimp only at hmin hwidth
  have hmin_l : (n : ℝ) * Δτ / 6 ≤ (z i.castSucc.succ : ℝ) - (s : ℝ) :=
    hmin.trans (min_le_left _ _)
  have hmin_r : (n : ℝ) * Δτ / 6 ≤ (e : ℝ) - (z i.castSucc.succ : ℝ) :=
    hmin.trans (min_le_right _ _)
  have hsp_L : (n : ℝ) * Δτ < (z i.castSucc.succ : ℝ) - (z i.castSucc.castSucc : ℝ) :=
    hspacing i.castSucc
  have hsp_R : (n : ℝ) * Δτ < (z i.succ.succ : ℝ) - (z i.castSucc.succ : ℝ) := by
    simpa [show i.succ.castSucc = i.castSucc.succ from by ext; simp] using hspacing i.succ
  have hnΔτ_pos : (0 : ℝ) < (n : ℝ) * Δτ := mul_pos hn_pos hΔτ
  have hs_lt_r : (s : ℝ) < (z i.castSucc.succ : ℝ) := by linarith
  have hz_lt_r : (z i.castSucc.succ : ℝ) < (e : ℝ) := by linarith
  have hs_lt : s < z i.castSucc.succ := Nat.cast_lt.mp hs_lt_r
  have hz_lt : z i.castSucc.succ < e := Nat.cast_lt.mp hz_lt_r
  have hm_cast : ((e - s : ℕ) : ℝ) = (e : ℝ) - (s : ℝ) :=
    Nat.cast_sub (hs_lt.trans hz_lt).le
  have hzs_cast : ((z i.castSucc.succ - s : ℕ) : ℝ) = (z i.castSucc.succ : ℝ) - (s : ℝ) :=
    Nat.cast_sub hs_lt.le
  have hz_L_cast : (z i.castSucc.castSucc : ℝ) ≤ (z i.castSucc.succ : ℝ) :=
    Nat.cast_le.mpr ((isChangepointGrid_iff.mp _hz).2.2.monotone (Fin.castSucc_le_succ i.castSucc))
  have hz_R_cast : (z i.castSucc.succ : ℝ) ≤ (z i.succ.succ : ℝ) := by
    rw [show i.castSucc.succ = i.succ.castSucc from by ext; simp]
    exact Nat.cast_le.mpr
      ((isChangepointGrid_iff.mp _hz).2.2.monotone (Fin.castSucc_le_succ i.succ))
  have hm_ge : (n : ℝ) * Δτ / 3 ≤ ((e - s : ℕ) : ℝ) := by rw [hm_cast]; linarith
  have hm_le : ((e - s : ℕ) : ℝ) ≤ (n : ℝ) * Δτ := by rw [hm_cast]; exact hwidth
  have hs_lo : z i.castSucc.castSucc ≤ s :=
    Nat.cast_le.mp (by linarith : (z i.castSucc.castSucc : ℝ) ≤ (s : ℝ))
  have he_hi : e ≤ z i.succ.succ :=
    Nat.cast_le.mp (by linarith : (e : ℝ) ≤ (z i.succ.succ : ℝ))
  have hm_nn : 0 ≤ ((e - s : ℕ) : ℝ) := Nat.cast_nonneg _
  have hτ_sixth : τ₀ * ((e - s : ℕ) : ℝ) ≤ (1 / 6) * ((e - s : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hτ₀ hm_nn
  have hleft : τ₀ * ((e - s : ℕ) : ℝ) ≤ ((z i.castSucc.succ - s : ℕ) : ℝ) := by
    rw [hzs_cast]; linarith
  have hright : ((z i.castSucc.succ - s : ℕ) : ℝ) ≤ (1 - τ₀) * ((e - s : ℕ) : ℝ) := by
    rw [hzs_cast, sub_mul, one_mul]; linarith [hm_cast]
  exact ⟨hm_ge, hm_le, hs_lo, hs_lt, hz_lt, he_hi, hleft, hright⟩

/-! ### 3. Asymptotic Bounds, Sharp Localization Factor, and Borel–Cantelli Helpers -/

private theorem one_lt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) : (1 : ℝ) < 2 * Real.log (p : ℝ) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hexp4 : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hlog4 : (1 : ℝ) < Real.log (2 ^ 2) := by
    simpa [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (by norm_num [hexp4] : Real.exp 1 < (2 : ℝ) ^ 2)
  rw [Real.log_pow, Nat.cast_ofNat] at hlog4
  exact hlog4.trans_le (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hp_real) zero_le_two)

theorem sqrt_log_le_sqrt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) :
    √(Real.log (p : ℝ)) ≤ √2 * Real.log (p : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  calc √(Real.log (p : ℝ))
      = √(1 * Real.log (p : ℝ)) := by rw [one_mul]
    _ ≤ √((2 * Real.log (p : ℝ)) * Real.log (p : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (one_lt_two_mul_log hp2).le hlog_nn)
    _ = √(2 * (Real.log (p : ℝ)) ^ 2) := by ring_nf
    _ = √2 * Real.log (p : ℝ) := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hlog_nn]

theorem eta_slice_margin {η Δτ η₀ : ℝ} (hη₀ : η₀ = (Δτ - 3 * (1 - η)) / (2 * Δτ))
    (hη₀_pos : 0 < η₀) (hη1 : η < 1) (hΔτ : 0 < Δτ) {n p m : ℕ} (hn_pos : (0 : ℝ) < (n : ℝ))
    (hp_le : (p : ℝ) / (n : ℝ) ≤ (1 - η) + min (Δτ / 6) (η₀ * Δτ / 6))
    (h1_le : (1 : ℝ) / (n : ℝ) ≤ min (Δτ / 6) (η₀ * Δτ / 6))
    (hm_ge : (n : ℝ) * Δτ / 3 - 1 ≤ (m : ℝ)) :
    p < m ∧ η₀ ≤ ((m : ℝ) - (p : ℝ)) / (m : ℝ) := by
  set δ : ℝ := min (Δτ / 6) (η₀ * Δτ / 6)
  have hδ_le1 : δ ≤ Δτ / 6 := min_le_left _ _
  have hδ_le2 : δ ≤ η₀ * Δτ / 6 := min_le_right _ _
  have hp_r : (p : ℝ) ≤ ((1 - η) + δ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hp_le
  have h1_r : 1 ≤ δ * (n : ℝ) := (div_le_iff₀ hn_pos).mp h1_le
  have hm_pos : 0 < (m : ℝ) := by nlinarith
  have h1_sub_nn : 0 ≤ 1 - η₀ := by
    have h1 : 1 - η₀ = (Δτ + 3 * (1 - η)) / (2 * Δτ) := by
      rw [hη₀]; field_simp [hΔτ.ne']; ring
    rw [h1]; positivity
  have h1_sub_le : 1 - η₀ ≤ 1 := by linarith
  have hid : (1 - η₀) * (Δτ / 3) = (1 - η) + η₀ * Δτ / 3 := by
    rw [hη₀]; field_simp [hΔτ.ne']; ring
  have hcoef : (1 - η) + δ ≤ (1 - η₀) * (Δτ / 3 - δ) := by
    have hδ_nonneg : 0 ≤ δ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h1_sub_le hδ_nonneg]
  have hpm : (p : ℝ) ≤ (1 - η₀) * (m : ℝ) := by
    calc (p : ℝ) ≤ ((1 - η) + δ) * (n : ℝ) := hp_r
      _ ≤ (1 - η₀) * (Δτ / 3 - δ) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoef hn_pos.le
      _ = (1 - η₀) * ((n : ℝ) * Δτ / 3 - δ * (n : ℝ)) := by ring
      _ ≤ (1 - η₀) * (m : ℝ) := mul_le_mul_of_nonneg_left (by linarith) h1_sub_nn
  have hp_lt : (p : ℝ) < (m : ℝ) := by
    calc (p : ℝ) ≤ (1 - η₀) * (m : ℝ) := hpm
      _ < 1 * (m : ℝ) := mul_lt_mul_of_pos_right (by linarith) hm_pos
      _ = (m : ℝ) := one_mul _
  exact ⟨Nat.cast_lt.mp hp_lt, (le_div_iff₀ hm_pos).mpr (by linarith)⟩

theorem phi_le_rate {p k n : ℕ} {c C_rate Δτ C' : ℝ} (hc : 0 < c) (hC_rate : 0 ≤ C_rate)
    (hC' : C' = 4 * √2 * C_rate * √Δτ / c) (hp2 : 2 ≤ p) (hk1 : 1 ≤ k) (hn_pos : 0 < (n : ℝ))
    {lam θ_norm : ℝ} (hlam : lam = c * Real.log (p : ℝ)) (hθ_pos : 0 < θ_norm)
    (hθ1 : θ_norm ≤ 1) :
    C_rate * √Δτ * (√((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
        √(Real.log (p : ℝ)) / (√(n : ℝ) * θ_norm)) ≤
      C' * (lam * √(k : ℝ) * Real.log (p : ℝ) / (√(n : ℝ) * θ_norm)) := by
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have h1_log : 1 ≤ 2 * Real.log (p : ℝ) := (one_lt_two_mul_log hp2).le
  have hsq_log := sqrt_log_le_sqrt_two_mul_log hp2
  have hk1_r : (1 : ℝ) ≤ √(k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk1)
  have hrn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have ht1 : √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg k)]
    have hnum : √(k : ℝ) * √(Real.log (p : ℝ)) ≤ 2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) := by
      calc √(k : ℝ) * √(Real.log (p : ℝ))
          ≤ √(k : ℝ) * (√2 * Real.log (p : ℝ)) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_left hsq_log (Real.sqrt_nonneg _)
        _ ≤ √(k : ℝ) * (√2 * Real.log (p : ℝ)) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_log (by positivity)
        _ = 2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) := by ring
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul_of_nonneg_left hθ1 hrn_pos.le |>.trans_eq (mul_one _))
  have ht2 : √(Real.log (p : ℝ)) / (√(n : ℝ) * θ_norm) ≤
      2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) := by
    have hnum : √(Real.log (p : ℝ)) ≤ 2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) := by
      calc √(Real.log (p : ℝ))
          ≤ 1 * (√2 * Real.log (p : ℝ)) * 1 := by simpa using hsq_log
        _ ≤ √(k : ℝ) * (√2 * Real.log (p : ℝ)) * (2 * Real.log (p : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hk1_r (by positivity)) h1_log
              zero_le_one (by positivity)
        _ = 2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have hsum : √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
      √(Real.log (p : ℝ)) / (√(n : ℝ) * θ_norm) ≤
      4 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) := by
    calc √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
          √(Real.log (p : ℝ)) / (√(n : ℝ) * θ_norm)
        ≤ 2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) +
          2 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) := add_le_add ht1 ht2
      _ = 4 * √2 * (√(k : ℝ) * Real.log (p : ℝ) ^ 2) / (√(n : ℝ) * θ_norm) := by ring
  have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hC_rate (Real.sqrt_nonneg Δτ))
  refine hmul.trans_eq ?_
  rw [hC', hlam]
  field_simp [hc.ne']

theorem ae_eventually_not_bad_of_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ → ℕ} {η c_exp : ℝ}
    (hη1 : η < 1) (hc_exp : 0 < c_exp) (A₁ A₂ A₃ A₄ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hA₃ : 0 ≤ A₃) (hA₄ : 0 ≤ A₄)
    (hn_le : ∀ᶠ p in atTop, 2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ)) {Bad : ℕ → Set Ω}
    (hBad : ∀ᶠ p in atTop, μ.real (Bad p) ≤
      A₁ * Real.exp (-c_exp * (p : ℝ)) + A₂ * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
        A₃ * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) + A₄ * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ω ∉ Bad p := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hn_le.and hBad)
  let B : ℕ → Set Ω := fun p ↦ if N₀ ≤ p then Bad p else ∅
  have hbound (p : ℕ) : μ.real (B p) ≤
      A₁ * Real.exp (-c_exp * (p : ℝ)) +
        (2 * A₂ / (1 - η)) * ((p : ℝ) * Real.exp (-c_exp * (p : ℝ))) +
        (2 * A₃ / (1 - η)) * (p : ℝ) ^ (-5 : ℝ) +
        (2 * A₄ / (1 - η)) * (p : ℝ) ^ (-3 : ℝ) := by
    by_cases hp : N₀ ≤ p
    · obtain ⟨⟨hp2, hn_p⟩, htail⟩ := hN₀ p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hr (a b : ℝ) (hab : 1 + a = b) : (p : ℝ) * (p : ℝ) ^ a = (p : ℝ) ^ b := by
        rw [← hab, Real.rpow_add hp_pos, Real.rpow_one]
      have hsc (A x : ℝ) (hA : 0 ≤ A) (hx : 0 ≤ x) :
          A * (n p : ℝ) * x ≤ (2 * A / (1 - η)) * ((p : ℝ) * x) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_p hA) hx).trans_eq (by ring)
      simp only [B, hp, ↓reduceIte]
      have h2 := hsc A₂ (Real.exp (-c_exp * (p : ℝ))) hA₂ (Real.exp_nonneg _)
      have h3 := (hsc A₃ ((p : ℝ) ^ (-6 : ℝ)) hA₃ (by positivity)).trans_eq
        (by rw [hr (-6) (-5) (by norm_num)])
      have h4 := (hsc A₄ ((p : ℝ) ^ (-4 : ℝ)) hA₄ (by positivity)).trans_eq
        (by rw [hr (-4) (-3) (by norm_num)])
      linarith [htail, h2, h3, h4]
    · simp only [B, hp, ↓reduceIte, measureReal_empty]; positivity
  have hsum_exp : Summable (fun p : ℕ ↦ Real.exp (-c_exp * (p : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-c_exp)) (Real.exp_lt_one_iff.mpr
      (by linarith))).congr fun p ↦ by rw [← Real.exp_nat_mul, mul_comm (p : ℝ)]
  have hsum_mul : Summable (fun p : ℕ ↦ (p : ℝ) * Real.exp (-c_exp * (p : ℝ))) :=
    .of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ by
      have h := mul_le_mul_of_nonneg_left (show (c_exp / 2) * (p : ℝ) ≤
        Real.exp ((c_exp / 2) * (p : ℝ)) by linarith [Real.add_one_le_exp ((c_exp / 2) * (p : ℝ))])
        (by positivity : 0 ≤ 2 / c_exp)
      rw [show 2 / c_exp * (c_exp / 2 * (p : ℝ)) = (p : ℝ) by field_simp [hc_exp.ne']] at h
      exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)).trans_eq (by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul,
          show (c_exp / 2) * (p : ℝ) + -c_exp * (p : ℝ) = (p : ℝ) * -(c_exp / 2) by ring]))
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-(c_exp / 2)))
        (Real.exp_lt_one_iff.mpr (by linarith))).mul_left (2 / c_exp))
  have hsum_rpow (r : ℝ) (hr : 1 < r) : Summable (fun p : ℕ ↦ (p : ℝ) ^ (-r)) :=
    (Real.summable_nat_rpow_inv.mpr hr).congr fun p ↦ by
      by_cases hp : p = 0 <;> simp [hp, (by linarith : r ≠ 0), Real.rpow_neg]
  have hsum : Summable (fun p : ℕ ↦ μ.real (B p)) := .of_nonneg_of_le
    (fun _ ↦ ENNReal.toReal_nonneg) hbound ((((hsum_exp.mul_left A₁).add
      (hsum_mul.mul_left _)).add ((hsum_rpow 5 (by norm_num)).mul_left _)).add
      ((hsum_rpow 3 (by norm_num)).mul_left _))
  exact (ae_eventually_notMem ((tsum_measure_ne_top_iff_summable_measureReal B).mpr hsum)).mono
    fun ω hω ↦ (hω.and (eventually_ge_atTop N₀)).mono fun p ⟨hpN, hge⟩ hpB ↦
      hpN (by simpa [B, hge] using hpB)

theorem measureReal_coupled_biUnion_inter_le {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ] {n M : ℕ}
    (S : Finset (ℕ × ℕ)) {u : Ω → Fin M → ℝ × ℝ} {Z : Ω → β}
    (hu_law : ∀ m : Fin M, HasLaw (fun ω ↦ u ω m) uniformUnitTriangle μ)
    (huZ : IndepFun u Z μ) (m : Fin M) {B : ℕ × ℕ → Set β}
    (hB_meas : ∀ se ∈ S, MeasurableSet (B se)) {tail : ℝ} (htail : 0 ≤ tail)
    (hB_tail : ∀ se ∈ S, μ.real (Z ⁻¹' B se) ≤ tail) :
    μ.real (⋃ se ∈ S,
      (u ⁻¹' {f | coupledInterval n (f m) = se} ∩ Z ⁻¹' B se)) ≤ tail := by
  have hcp_meas : Measurable (coupledInterval n) := by
    have hfun : coupledInterval n = fun se : ℝ × ℝ ↦
        (Nat.floor ((n : ℝ) * se.1), Nat.ceil ((n : ℝ) * se.2)) := by
      funext se; rw [coupledInterval_def]
    rw [hfun]
    exact (Nat.floor_mono.measurable.comp (measurable_const.mul measurable_fst)).prodMk
      (Nat.ceil_mono.measurable.comp (measurable_const.mul measurable_snd))
  let A : ℕ × ℕ → Set Ω := fun se ↦ u ⁻¹' {f : Fin M → ℝ × ℝ | coupledInterval n (f m) = se}
  have hE_meas : ∀ se : ℕ × ℕ, MeasurableSet {f : Fin M → ℝ × ℝ | coupledInterval n (f m) = se} :=
    fun se ↦ (MeasurableSet.singleton se).preimage (hcp_meas.comp (measurable_pi_apply m))
  have hA_nullmeas : ∀ se : ℕ × ℕ, NullMeasurableSet (A se) μ := fun se ↦ by
    have hA_eq : A se = (fun ω ↦ u ω m) ⁻¹' (coupledInterval n ⁻¹' {se}) := rfl
    rw [hA_eq]
    exact (hu_law m).aemeasurable.nullMeasurable ((MeasurableSet.singleton se).preimage hcp_meas)
  have hA_disj : Set.Pairwise (↑S : Set (ℕ × ℕ)) fun s₁ s₂ ↦ AEDisjoint μ (A s₁) (A s₂) :=
    fun s₁ _ s₂ _ hne ↦
      Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.symm.trans h2))
  have hsum_le1 : ∑ se ∈ S, μ.real (A se) ≤ 1 := by
    rw [← measureReal_biUnion_finset₀ hA_disj (fun se _ ↦ hA_nullmeas se)
      (fun _ _ ↦ measure_ne_top μ _)]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq
      (by simp [Measure.real])
  refine (measureReal_biUnion_finset_le S _).trans ?_
  calc ∑ se ∈ S, μ.real (A se ∩ Z ⁻¹' B se)
      = ∑ se ∈ S, μ.real (A se) * μ.real (Z ⁻¹' B se) := by
        refine Finset.sum_congr rfl fun se hse ↦ ?_
        have hm := huZ.measure_inter_preimage_eq_mul _ _ (hE_meas se) (hB_meas se hse)
        rw [Measure.real, hm, ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    _ ≤ ∑ se ∈ S, μ.real (A se) * tail := Finset.sum_le_sum fun se hse ↦
        mul_le_mul_of_nonneg_left (hB_tail se hse) ENNReal.toReal_nonneg
    _ = (∑ se ∈ S, μ.real (A se)) * tail := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * tail := mul_le_mul_of_nonneg_right hsum_le1 htail
    _ = tail := one_mul tail

theorem measurable_regressionResponse {n p ν : ℕ}
    (z : Fin (ν + 2) → ℕ) (β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)) :
    Measurable (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      regressionResponse q.1 z β q.2) := by
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hinner : ∀ q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n),
      ⟪WithLp.toLp 2 (q.1 i), segmentCoeff z β i.val⟫_ℝ =
        ∑ j : Fin p, segmentCoeff z β i.val j * q.1 i j := fun q ↦ by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, conj_trivial]
  simp_rw [regressionResponse_apply, hinner]
  refine (Finset.measurable_sum _ fun j _ ↦ ?_).add
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp measurable_snd)
  exact measurable_const.mul ((Matrix.measurable_apply (i := i) (j := j)).comp measurable_fst)

theorem trimmedEndpoints_snd_le {n s e : ℕ} {ϖ : ℝ} (he : e ≤ n) (_hϖ : 0 ≤ ϖ) :
    (trimmedEndpoints n ϖ s e).2 ≤ n := by
  rw [trimmedEndpoints_def]
  split_ifs with h
  · refine Nat.cast_le.mp ((Nat.floor_le (h.2.trans h.1)).trans ?_)
    have he_r : (e : ℝ) ≤ (n : ℝ) := by exact_mod_cast he
    have hnϖ : 0 ≤ (n : ℝ) * ϖ := by positivity
    linarith
  · exact Nat.zero_le n

end Papers.arxiv_2208_06326

end
