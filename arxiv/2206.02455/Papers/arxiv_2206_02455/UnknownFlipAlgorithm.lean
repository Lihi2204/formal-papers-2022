module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.SampleSplitting

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Algorithm 1, Regularity of `gainSecondMoment`, and Mismatched Step-C Upper Bounds

Algorithm 1 (`unknownFlipEstimatorWith` and literal `unknownFlipEstimator`), regularity of
`gainSecondMoment`, and honest high-probability error bounds under standard Lean axioms for
`arXiv:2206.02455`:
1. Step-C block sizing (`stepCBlockLen`, `stepCBlockCount`), `continuous_gainSecondMoment`, and
   joint measurability (`measurable_pcaEstimator_prod`, `measurable_corrEstimator_prod`,
   `measurable_flipEstimator_prod`).
2. Algorithm 1 (`stepCEstimatorRaw`, `unknownFlipEstimatorWith`, `unknownFlipEstimator`) and
   measurability.
3. Upper Lipschitz bound `abs_gainSecondMoment_sub_le_two_mul` (the companion lower bound
   `abs_gainSecondMoment_sub_ge_of_le` is in `UnknownFlipDisproof.lean`).
4. Target rates `thm6LowDimRate`, `thm6HighDimRate`, `thm6TargetRate`, and
   `unknownFlipEstimatorWith_mismatch_highProb_le` (high-flip corollary and Case-2 disproofs of
   Theorem `\ref{thm: Estimation error for algorithm}` live in `UnknownFlipDisproof.lean`).

## Source correspondence

- `markov-estimation-arxiv.tex`: Section
  `\ref{sec:Mean-estimation-under}`, Algorithm `\ref{alg:Mean estimation with unknown delta}`,
  Theorem `\ref{thm: Estimation error for algorithm}`, Appendix
  `\ref{sec: proofs for joint estimation}`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_02455

/-! ### 1. Step-C Block Sizing, Continuity of `gainSecondMoment`, and Joint Measurability -/

section StepCAndMeasurability

/-- Block length `kC = max 1 (min n ⌊1 / (16 δ̂)⌋)` used in Step C of Algorithm 1. -/
noncomputable def stepCBlockLen (n : ℕ) (δhat : ℝ) : ℕ :=
  max 1 (min n (Nat.floor (1 / (16 * δhat))))

lemma stepCBlockLen_def (n : ℕ) (δhat : ℝ) :
    stepCBlockLen n δhat = max 1 (min n (Nat.floor (1 / (16 * δhat)))) := by rfl

/-- Number of complete Step-C blocks `ℓC = n / kC` within sample size `n`. -/
def stepCBlockCount (n k : ℕ) : ℕ := n / k

lemma stepCBlockCount_def (n k : ℕ) : stepCBlockCount n k = n / k := by rfl

lemma one_le_stepCBlockLen (n : ℕ) (δhat : ℝ) : 1 ≤ stepCBlockLen n δhat :=
  stepCBlockLen_def n δhat ▸ le_max_left _ _

lemma stepCBlockLen_le {n : ℕ} (hn : 1 ≤ n) (δhat : ℝ) : stepCBlockLen n δhat ≤ n :=
  stepCBlockLen_def n δhat ▸ max_le hn (min_le_left _ _)

lemma stepCBlockLen_lt_add_two (n : ℕ) (δhat : ℝ) : stepCBlockLen n δhat < n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn <;>
    [simp [stepCBlockLen_def]; exact Nat.lt_of_le_of_lt (stepCBlockLen_le hn δhat) (by omega)]

lemma stepCBlockLen_mul_stepCBlockCount_le (n : ℕ) (δhat : ℝ) :
    stepCBlockLen n δhat * stepCBlockCount n (stepCBlockLen n δhat) ≤ n :=
  stepCBlockCount_def n _ ▸ Nat.mul_div_le n _

lemma one_le_stepCBlockCount {n : ℕ} (hn : 1 ≤ n) (δhat : ℝ) :
    1 ≤ stepCBlockCount n (stepCBlockLen n δhat) :=
  stepCBlockCount_def n _ ▸ Nat.div_pos (stepCBlockLen_le hn δhat) (one_le_stepCBlockLen n δhat)

lemma lt_two_mul_stepCBlockLen_mul_stepCBlockCount {n : ℕ} (hn : 1 ≤ n) (δhat : ℝ) :
    n < 2 * (stepCBlockLen n δhat * stepCBlockCount n (stepCBlockLen n δhat)) := by
  set k := stepCBlockLen n δhat; set ℓ := stepCBlockCount n k
  have hk_pos : 0 < k := one_le_stepCBlockLen n δhat
  have hdiv : k * ℓ + n % k = n := by
    dsimp [ℓ]; rw [stepCBlockCount_def]; exact Nat.div_add_mod n k
  have hmod : n % k < k := Nat.mod_lt n hk_pos
  have hk_le : k ≤ k * ℓ := Nat.le_mul_of_pos_right k (one_le_stepCBlockCount hn δhat)
  omega

private lemma measurable_natFloor : Measurable (Nat.floor : ℝ → ℕ) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio (1 : ℝ) from by ext x; simp]
    exact measurableSet_Iio
  · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {k} = Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      refine ⟨fun h ↦ ?_, fun h ↦ (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) h.1)).mpr h⟩
      have hx0 : 0 ≤ x := by_contra fun hx ↦ by
        have := Nat.floor_of_nonpos (not_le.mp hx).le; omega
      exact ⟨h ▸ Nat.floor_le hx0, h ▸ Nat.lt_floor_add_one x⟩
    exact hpre ▸ measurableSet_Ico

@[fun_prop] lemma measurable_stepCBlockLen (n : ℕ) : Measurable (stepCBlockLen n) := by
  rw [show stepCBlockLen n = fun δhat ↦ max 1 (min n (Nat.floor (1 / (16 * δhat)))) from
    funext (stepCBlockLen_def n)]
  exact Measurable.max measurable_const (Measurable.min measurable_const
    (measurable_natFloor.comp (measurable_const.div (measurable_const.mul measurable_id))))

private lemma boolBernoulli_real_singleton (δ : ℝ) (b : Bool) :
    (boolBernoulli δ).real {b} = if b then min (max δ 0) 1 else 1 - min (max δ 0) 1 := by
  have hval : ((unitClamped δ : unitInterval) : ℝ) = min (max δ 0) 1 := rfl
  rw [Measure.real, show boolBernoulli δ = bernoulliMeasure true false (unitClamped δ) from rfl]
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by decide) rfl]
    simp [hval, unitInterval.coe_symm_eq]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by decide)]
    simp [hval]

private lemma continuous_boolBernoulli_real (b : Bool) :
    Continuous fun δ : ℝ ↦ (boolBernoulli δ).real {b} := by
  have hclamp : Continuous fun δ : ℝ ↦ min (max δ 0) 1 :=
    (continuous_id.max continuous_const).min continuous_const
  simp_rw [boolBernoulli_real_singleton]
  cases b <;> [exact continuous_const.sub hclamp; exact hclamp]

private lemma markovSignMeasure_real_singleton_all (k : ℕ) (δ : ℝ) (s : Fin (k + 1) → Bool) :
    (markovSignMeasure k δ).real {s} = (boolBernoulli (1 / 2)).real {s 0} *
      ∏ i : Fin k, (boolBernoulli δ).real {s i.castSucc ^^ s i.succ} := by
  have hxor : ∀ x y : Bool, (x ^^ (x ^^ y)) = y := by decide
  have hpre : markovPathFromInnovations ⁻¹' {s} =
      ({s 0} : Set Bool) ×ˢ Set.univ.pi (fun i : Fin k ↦ {s i.castSucc ^^ s i.succ}) := by
    ext ⟨b, f⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ_pi]
    refine ⟨fun hs ↦ ⟨by simpa using congrFun hs 0, fun i ↦ ?_⟩, ?_⟩
    · have hsi := congrFun hs i.succ; have hsc := congrFun hs i.castSucc
      rw [markovPathFromInnovations_succ] at hsi; rw [← hsc, ← hsi, hxor]
    · rintro ⟨rfl, hf⟩; ext j
      refine Fin.inductionOn j (markovPathFromInnovations_zero _) fun i ih ↦ ?_
      rw [markovPathFromInnovations_succ, ih]; dsimp only; rw [hf i, hxor]
  rw [Measure.real, markovSignMeasure_def, markovInnovationMeasure_def,
    Measure.map_apply (markovPathFromInnovations_measurable k) (measurableSet_singleton s), hpre,
    Measure.prod_prod, Measure.pi_pi, ENNReal.toReal_mul, ENNReal.toReal_prod]; rfl

/-- `gainSecondMoment k` is continuous on all of `ℝ` (even outside `[0, 1]`). -/
theorem continuous_gainSecondMoment (k : ℕ) : Continuous (gainSecondMoment k) := by
  have hfun : gainSecondMoment k = fun δ ↦ ∑ s : Fin (k + 1) → Bool,
      (markovSignMeasure k δ).real {s} * (((k : ℝ)⁻¹ * ∑ j : Fin k, signVal (s j.succ)) ^ 2) := by
    funext δ; rw [gainSecondMoment_def, integral_fintype Integrable.of_finite]; congr 1
  rw [hfun]; refine continuous_finsetSum _ fun s _ ↦ Continuous.mul ?_ continuous_const
  simp_rw [markovSignMeasure_real_singleton_all]
  exact continuous_const.mul (continuous_finsetProd _ fun i _ ↦ continuous_boolBernoulli_real _)

/-- Joint measurability of `pcaEstimator k ℓ` in `(δ, X)`. -/
lemma measurable_pcaEstimator_prod (k ℓ d : ℕ) :
    Measurable (fun p : ℝ × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      pcaEstimator k ℓ p.1 p.2) := by
  rw [show (fun p : ℝ × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦ pcaEstimator k ℓ p.1 p.2) =
    fun p ↦ Real.sqrt (max (maxEigenval (empBlockCov k ℓ p.2) - (k : ℝ)⁻¹) 0 /
      gainSecondMoment k p.1) • maxEigenvec (empBlockCov k ℓ p.2) from
    funext fun p ↦ pcaEstimator_def k ℓ p.1 p.2]
  have hcov : Measurable (fun p : ℝ × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      empBlockCov k ℓ p.2) := measurable_empBlockCov.comp measurable_snd
  exact ((((measurable_maxEigenval.comp hcov).sub measurable_const).max measurable_const).div
    ((continuous_gainSecondMoment k).measurable.comp measurable_fst)).sqrt.smul
    (measurable_maxEigenvec.comp hcov)

/-- Joint measurability of `corrEstimator m` in `(θsharp, X)`. -/
lemma measurable_corrEstimator_prod (m d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) ↦
      corrEstimator m p.1 p.2) := by
  simp_rw [corrEstimator_def]
  exact ((measurable_norm.comp (f := Prod.fst) measurable_fst).pow_const 2).inv.mul
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ continuous_inner.measurable.comp
      (((measurable_pi_apply (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m))).comp
        (f := Prod.snd) measurable_snd).prodMk
        ((measurable_pi_apply (⟨2 * i.val, by omega⟩ : Fin (2 * m))).comp
          (f := Prod.snd) measurable_snd))))

/-- Joint measurability of `flipEstimator m` in `(θsharp, X)`. -/
lemma measurable_flipEstimator_prod (m d : ℕ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) ↦
      flipEstimator m p.1 p.2) := by
  simp_rw [flipEstimator_def]
  exact (measurable_const.sub (measurable_corrEstimator_prod m d)).div_const 2

end StepCAndMeasurability

/-! ### 2. Algorithm 1 (`unknownFlipEstimatorWith` and `unknownFlipEstimator`) -/

section Algorithm1

/-- Step-C PCA estimator acting on the raw third block `Fin n → E` via finite sum over `k`. -/
noncomputable def stepCEstimatorRaw {n d : ℕ} (δB : ℝ)
    (xC : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ k ∈ Finset.range (n + 2), if hlen : k * stepCBlockCount n k ≤ n then
    if stepCBlockLen n δB = k then pcaEstimator k (stepCBlockCount n k) δB
      (fun j ↦ xC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩) else 0 else 0

lemma stepCEstimatorRaw_def {n d : ℕ} (δB : ℝ) (xC : Fin n → EuclideanSpace ℝ (Fin d)) :
    stepCEstimatorRaw δB xC = ∑ k ∈ Finset.range (n + 2),
      if hlen : k * stepCBlockCount n k ≤ n then
        if stepCBlockLen n δB = k then pcaEstimator k (stepCBlockCount n k) δB
          (fun j ↦ xC ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩) else 0 else 0 := by rfl

lemma stepCEstimatorRaw_eq_pcaEstimator {n d : ℕ} (δB : ℝ)
    (xC : Fin n → EuclideanSpace ℝ (Fin d)) :
    stepCEstimatorRaw δB xC = pcaEstimator (stepCBlockLen n δB)
      (stepCBlockCount n (stepCBlockLen n δB)) δB
      (fun j ↦ xC ⟨j.val, Nat.lt_of_lt_of_le j.isLt
        (stepCBlockLen_mul_stepCBlockCount_le n δB)⟩) := by
  rw [stepCEstimatorRaw_def, Finset.sum_eq_single_of_mem (stepCBlockLen n δB)
    (Finset.mem_range.mpr (stepCBlockLen_lt_add_two n δB))]
  · simp [stepCBlockLen_mul_stepCBlockCount_le n δB]
  · intro k _ hk; split_ifs with hklen hk_eq <;> [exact absurd hk_eq.symm hk; rfl; rfl]

lemma stepCEstimatorRaw_neg {n d : ℕ} (δB : ℝ) (xC : Fin n → EuclideanSpace ℝ (Fin d)) :
    stepCEstimatorRaw δB (-xC) = stepCEstimatorRaw δB xC := by
  rw [stepCEstimatorRaw_eq_pcaEstimator, stepCEstimatorRaw_eq_pcaEstimator]
  exact pcaEstimator_neg δB _

lemma stepCEstimatorRaw_sampleBlockCRaw_eq {n d : ℕ} (δB : ℝ)
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    stepCEstimatorRaw δB (sampleBlockCRaw X) = pcaEstimator (stepCBlockLen n δB)
      (stepCBlockCount n (stepCBlockLen n δB)) δB
      (sampleBlockC (stepCBlockLen_mul_stepCBlockCount_le n δB) X) := by
  rw [stepCEstimatorRaw_eq_pcaEstimator]; congr 1; ext j i; simp

private lemma measurable_stepCEstimatorRaw_comp {α : Type*} [MeasurableSpace α] (n d : ℕ)
    {g : α → ℝ} (hg : Measurable g) {h : α → Fin n → EuclideanSpace ℝ (Fin d)}
    (hh : Measurable h) : Measurable (fun x ↦ stepCEstimatorRaw (g x) (h x)) := by
  simp_rw [stepCEstimatorRaw_def]; refine Finset.measurable_sum _ fun k _ ↦ ?_
  by_cases hlen : k * stepCBlockCount n k ≤ n
  · simp only [hlen, ↓reduceDIte]
    have hpca : Measurable (fun x ↦ pcaEstimator k (stepCBlockCount n k) (g x)
        (fun j ↦ h x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩)) :=
      Measurable.comp (g := fun p : ℝ × (Fin (k * stepCBlockCount n k) → _) ↦
          pcaEstimator k (stepCBlockCount n k) p.1 p.2)
        (f := fun x ↦ (g x, fun j ↦ h x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hlen⟩))
        (measurable_pcaEstimator_prod k (stepCBlockCount n k) d)
        (hg.prodMk (Measurable.of_eval fun j ↦ (measurable_pi_apply _).comp hh))
    exact Measurable.ite ((measurableSet_singleton k).preimage ((measurable_stepCBlockLen n).comp
      hg)) hpca measurable_const
  · simp only [hlen, ↓reduceDIte]; exact measurable_const

lemma measurable_stepCEstimatorRaw (n d : ℕ) :
    Measurable (fun p : ℝ × (Fin n → EuclideanSpace ℝ (Fin d)) ↦ stepCEstimatorRaw p.1 p.2) :=
  measurable_stepCEstimatorRaw_comp n d measurable_fst measurable_snd

/-- Parameterized three-stage Algorithm 1 estimator with Step-B stopping multiplier `cB` and
tuning parameters `lamθ, lamδ`. Setting `cB = 64` recovers Algorithm 1 verbatim. -/
noncomputable def unknownFlipEstimatorWith (cB lamθ lamδ : ℝ) {n d : ℕ}
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let θA := pcaEstimator 1 n (1 / 2) (sampleBlockA X)
  if ‖θA‖ ≤ 2 * lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then 0
  else if (1 / 2 : ℝ) ≤ ‖θA‖ then θA
  else
    let δB := flipEstimator (n / 2) θA (sampleBlockB X)
    if δB ≤ cB * lamδ * lamθ * (Real.log n / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / n) then θA
    else pcaEstimator (stepCBlockLen n δB) (stepCBlockCount n (stepCBlockLen n δB)) δB
      (sampleBlockC (stepCBlockLen_mul_stepCBlockCount_le n δB) X)

lemma unknownFlipEstimatorWith_def (cB lamθ lamδ : ℝ) {n d : ℕ}
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    unknownFlipEstimatorWith cB lamθ lamδ X =
      let θA := pcaEstimator 1 n (1 / 2) (sampleBlockA X)
      if ‖θA‖ ≤ 2 * lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then 0
      else if (1 / 2 : ℝ) ≤ ‖θA‖ then θA
      else
        let δB := flipEstimator (n / 2) θA (sampleBlockB X)
        if δB ≤ cB * lamδ * lamθ * (Real.log n / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / n) then θA
        else pcaEstimator (stepCBlockLen n δB) (stepCBlockCount n (stepCBlockLen n δB)) δB
          (sampleBlockC (stepCBlockLen_mul_stepCBlockCount_le n δB) X) := by rfl

/-- Verbatim Algorithm 1 estimator (`cB = 64`). -/
noncomputable def unknownFlipEstimator (lamθ lamδ : ℝ) {n d : ℕ}
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  unknownFlipEstimatorWith 64 lamθ lamδ X

lemma unknownFlipEstimator_def (lamθ lamδ : ℝ) {n d : ℕ}
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    unknownFlipEstimator lamθ lamδ X = unknownFlipEstimatorWith 64 lamθ lamδ X := by rfl

lemma unknownFlipEstimatorWith_eq_stepCEstimatorRaw (cB lamθ lamδ : ℝ) {n d : ℕ}
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    unknownFlipEstimatorWith cB lamθ lamδ X =
      let θA := pcaEstimator 1 n (1 / 2) (sampleBlockA X)
      if ‖θA‖ ≤ 2 * lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then 0
      else if (1 / 2 : ℝ) ≤ ‖θA‖ then θA
      else
        let δB := flipEstimator (n / 2) θA (sampleBlockB X)
        if δB ≤ cB * lamδ * lamθ * (Real.log n / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / n) then θA
        else stepCEstimatorRaw δB (sampleBlockCRaw X) := by
  rw [unknownFlipEstimatorWith_def]; dsimp only; split_ifs <;> try rfl
  exact (stepCEstimatorRaw_sampleBlockCRaw_eq _ X).symm

private lemma measurable_stageB_pair (n d : ℕ) :
    Measurable (fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) ↦
      flipEstimator (n / 2) (pcaEstimator 1 n (1 / 2) p.1) p.2) := by
  have hA : Measurable (fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) ↦ pcaEstimator 1 n (1 / 2) p.1) :=
    (measurable_pcaEstimator (d := d) (k := 1) (ℓ := n) (1 / 2)).comp measurable_fst
  simp_rw [flipEstimator_def, corrEstimator_def]
  exact (measurable_const.sub (((hA.norm.pow_const 2).inv).mul (measurable_const.mul
    (Finset.measurable_sum _ fun (i : Fin (n / 2)) _ ↦ continuous_inner.measurable.comp
      (((measurable_pi_apply (⟨2 * i.val + 1, by omega⟩ : Fin (2 * (n / 2)))).comp
        (f := Prod.snd) measurable_snd).prodMk
        ((measurable_pi_apply (⟨2 * i.val, by omega⟩ : Fin (2 * (n / 2)))).comp
          (f := Prod.snd) measurable_snd)))))).div_const 2

private lemma measurable_threeStage_ite {α E : Type*} [MeasurableSpace α] [MeasurableSpace E]
    [NormedAddCommGroup E] [BorelSpace E] {θA : α → E} {δB thresh : α → ℝ}
    {stepC : α → E} (u : ℝ) (hθA : Measurable θA) (hδB : Measurable δB)
    (hthresh : Measurable thresh) (hstepC : Measurable stepC) :
    Measurable (fun x ↦ if ‖θA x‖ ≤ u then (0 : E) else if (1 / 2 : ℝ) ≤ ‖θA x‖ then θA x
      else if δB x ≤ thresh x then θA x else stepC x) :=
  Measurable.ite (measurableSet_le hθA.norm measurable_const) measurable_const
    (Measurable.ite (measurableSet_le measurable_const hθA.norm) hθA
      (Measurable.ite (measurableSet_le hδB hthresh) hθA hstepC))

lemma measurable_unknownFlipEstimatorWith (cB lamθ lamδ : ℝ) (n d : ℕ) :
    Measurable (unknownFlipEstimatorWith cB lamθ lamδ (n := n) (d := d)) := by
  rw [show unknownFlipEstimatorWith cB lamθ lamδ (n := n) (d := d) = _ from
    funext (unknownFlipEstimatorWith_eq_stepCEstimatorRaw cB lamθ lamδ)]
  have hθA : Measurable (fun X ↦ pcaEstimator (d := d) 1 n (1 / 2) (sampleBlockA X)) :=
    (measurable_pcaEstimator (1 / 2)).comp measurable_sampleBlockA
  have hδB : Measurable (fun X : Fin (3 * n) → EuclideanSpace ℝ (Fin d) ↦
      flipEstimator (n / 2) (pcaEstimator 1 n (1 / 2) (sampleBlockA X)) (sampleBlockB X)) :=
    Measurable.comp (g := fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) ↦
      flipEstimator (n / 2) (pcaEstimator 1 n (1 / 2) p.1) p.2)
      (f := fun X ↦ (sampleBlockA X, sampleBlockB X))
      (measurable_stageB_pair n d) (measurable_sampleBlockA.prodMk measurable_sampleBlockB)
  exact measurable_threeStage_ite (E := EuclideanSpace ℝ (Fin d))
    (2 * lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) hθA hδB
    ((measurable_const.mul (measurable_const.div (hθA.norm.pow_const 2))).mul measurable_const)
    (measurable_stepCEstimatorRaw_comp n d hδB measurable_sampleBlockCRaw)

lemma measurable_unknownFlipEstimator (lamθ lamδ : ℝ) (n d : ℕ) :
    Measurable (unknownFlipEstimator lamθ lamδ (n := n) (d := d)) :=
  measurable_unknownFlipEstimatorWith 64 lamθ lamδ n d

end Algorithm1

/-! ### 3. Lipschitz Regularity of `gainSecondMoment` -/

section GainSecondMomentRegularity

/-- Expansion of `gainSecondMoment k δ` as the normalized sum of pairwise correlations
`(1 - 2 δ)^|j₁ - j₂|`. -/
lemma gainSecondMoment_eq_sum (k : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    gainSecondMoment k δ = (k : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k,
      markovCorr δ ^ (max j₁.val j₂.val - min j₁.val j₂.val) := by
  rw [gainSecondMoment_def]
  have hsq : (fun s : Fin (k + 1) → Bool ↦
      ((k : ℝ)⁻¹ * ∑ j : Fin k, signVal (s j.succ)) ^ 2) = fun s ↦
      (k : ℝ)⁻¹ ^ 2 * ∑ j₁ : Fin k, ∑ j₂ : Fin k, signVal (s j₁.succ) * signVal (s j₂.succ) := by
    funext s; rw [mul_pow]; congr 1
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.mul_sum ..
  rw [hsq, integral_const_mul, integral_finsetSum _ fun j₁ _ ↦ Integrable.of_finite]
  congr 1; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [integral_finsetSum _ fun j₂ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rcases le_total j₁.succ j₂.succ with hij | hij
  · have h : j₁.val ≤ j₂.val := Fin.succ_le_succ_iff.mp hij
    rw [integral_signVal_mul_markovSignMeasure hδ0 hδ1 hij, show j₂.succ.val - j₁.succ.val =
      max j₁.val j₂.val - min j₁.val j₂.val by simp [max_eq_right h, min_eq_left h]]
  · have hcomm : (∫ s : Fin (k + 1) → Bool,
        signVal (s j₁.succ) * signVal (s j₂.succ) ∂markovSignMeasure k δ) =
        ∫ s : Fin (k + 1) → Bool,
          signVal (s j₂.succ) * signVal (s j₁.succ) ∂markovSignMeasure k δ :=
      integral_congr_ae (Filter.Eventually.of_forall fun s ↦ mul_comm _ _)
    have h : j₂.val ≤ j₁.val := Fin.succ_le_succ_iff.mp hij
    rw [hcomm, integral_signVal_mul_markovSignMeasure hδ0 hδ1 hij,
      show j₁.succ.val - j₂.succ.val = max j₁.val j₂.val - min j₁.val j₂.val by
        simp [max_eq_left h, min_eq_right h]]

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hbm : |b ^ m| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg b) hb
    rw [show a ^ (m + 1) - b ^ (m + 1) = a * (a ^ m - b ^ m) + (a - b) * b ^ m by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul ha ih (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left hbm (abs_nonneg (a - b)))).trans_eq (by push_cast; ring)

/-- Lipschitz regularity of `gainSecondMoment k`:
`|ξ_k(δ) - ξ_k(δ')| ≤ 2 * k * |δ - δ'|` for `δ, δ' ∈ [0, 1]`. -/
theorem abs_gainSecondMoment_sub_le_two_mul {k : ℕ} (hk : 0 < k) {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ'0 : 0 ≤ δ') (hδ'1 : δ' ≤ 1) :
    |gainSecondMoment k δ - gainSecondMoment k δ'| ≤ 2 * (k : ℝ) * |δ - δ'| := by
  rw [gainSecondMoment_eq_sum k hδ0 hδ1, gainSecondMoment_eq_sum k hδ'0 hδ'1,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hcorr : |markovCorr δ - markovCorr δ'| = 2 * |δ - δ'| := by
    rw [markovCorr_def, markovCorr_def,
      show (1 - 2 * δ) - (1 - 2 * δ') = -2 * (δ - δ') by ring, abs_mul]; norm_num
  have hsum : |∑ j₁ : Fin k, ∑ j₂ : Fin k,
      (markovCorr δ ^ (max j₁.val j₂.val - min j₁.val j₂.val) -
        markovCorr δ' ^ (max j₁.val j₂.val - min j₁.val j₂.val))| ≤
      (k : ℝ) ^ 3 * (2 * |δ - δ'|) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _)).trans ?_
    have hpt (j₁ j₂ : Fin k) : |markovCorr δ ^ (max j₁.val j₂.val - min j₁.val j₂.val) -
        markovCorr δ' ^ (max j₁.val j₂.val - min j₁.val j₂.val)| ≤ (k : ℝ) * (2 * |δ - δ'|) :=
      ((abs_pow_sub_pow_le (abs_markovCorr_le_one hδ0 hδ1) (abs_markovCorr_le_one hδ'0 hδ'1)
        (max j₁.val j₂.val - min j₁.val j₂.val)).trans_eq (by rw [hcorr])).trans
        (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (by omega : max j₁.val j₂.val - min j₁.val j₂.val ≤ k))
          (by positivity))
    exact (Finset.sum_le_sum fun j₁ _ ↦ Finset.sum_le_sum fun j₂ _ ↦ hpt j₁ j₂).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq
    (by field_simp [Nat.cast_ne_zero.mpr hk.ne'])

end GainSecondMomentRegularity

/-! ### 4. Theorem 6 Target Rates and Honest Positive Bounds -/

section PositiveBounds

/-- Low-dimensional piecewise target rate from Eq. (12) of Theorem 6. -/
noncomputable def thm6LowDimRate (n d : ℕ) (δ lamθ lamδ r : ℝ) : ℝ :=
  if r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then r
  else if r ≤ Real.sqrt (8 * lamδ * lamθ * Real.log n) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then (1 / r) * Real.sqrt ((d : ℝ) / n)
  else if r ≤ Real.sqrt δ then (1 / r) * Real.sqrt (δ * d / n)
  else Real.sqrt ((d : ℝ) / n)

lemma thm6LowDimRate_def (n d : ℕ) (δ lamθ lamδ r : ℝ) :
    thm6LowDimRate n d δ lamθ lamδ r =
      if r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then r
      else if r ≤ Real.sqrt (8 * lamδ * lamθ * Real.log n) *
          ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then (1 / r) * Real.sqrt ((d : ℝ) / n)
      else if r ≤ Real.sqrt δ then (1 / r) * Real.sqrt (δ * d / n)
      else Real.sqrt ((d : ℝ) / n) := by rfl

lemma thm6LowDimRate_nonneg {n d : ℕ} {δ lamθ lamδ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ thm6LowDimRate n d δ lamθ lamδ r := by rw [thm6LowDimRate_def]; split_ifs <;> positivity

/-- High-dimensional piecewise target rate from Eq. (13) of Theorem 6. -/
noncomputable def thm6HighDimRate (n d : ℕ) (δ lamθ lamδ r : ℝ) : ℝ :=
  if r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then r
  else if r ≤ Real.sqrt (8 * lamδ * lamθ * Real.log n) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then (1 / r) * Real.sqrt ((d : ℝ) / n)
  else Real.sqrt ((d : ℝ) / n)

lemma thm6HighDimRate_def (n d : ℕ) (δ lamθ lamδ r : ℝ) :
    thm6HighDimRate n d δ lamθ lamδ r =
      if r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) then r
      else if r ≤ Real.sqrt (8 * lamδ * lamθ * Real.log n) *
          ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then (1 / r) * Real.sqrt ((d : ℝ) / n)
      else Real.sqrt ((d : ℝ) / n) := by rfl

lemma thm6HighDimRate_nonneg {n d : ℕ} {δ lamθ lamδ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ thm6HighDimRate n d δ lamθ lamδ r := by rw [thm6HighDimRate_def]; split_ifs <;> positivity

/-- Unified Theorem 6 piecewise target rate combining Eqs. (12) and (13). -/
noncomputable def thm6TargetRate (n d : ℕ) (δ lamθ lamδ r : ℝ) : ℝ :=
  if (d : ℝ) ≤ (1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2)) * δ ^ 4 * n then
    thm6LowDimRate n d δ lamθ lamδ r else thm6HighDimRate n d δ lamθ lamδ r

lemma thm6TargetRate_def (n d : ℕ) (δ lamθ lamδ r : ℝ) :
    thm6TargetRate n d δ lamθ lamδ r =
      if (d : ℝ) ≤ (1 / (64 * lamδ ^ 2 * lamθ ^ 2 * Real.log n ^ 2)) * δ ^ 4 * n then
        thm6LowDimRate n d δ lamθ lamδ r else thm6HighDimRate n d δ lamθ lamδ r := by rfl

lemma thm6TargetRate_nonneg {n d : ℕ} {δ lamθ lamδ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ thm6TargetRate n d δ lamθ lamδ r := by
  rw [thm6TargetRate_def]; split_ifs
  · exact thm6LowDimRate_nonneg hr
  · exact thm6HighDimRate_nonneg hr

lemma thm6TargetRate_eq_self {n d : ℕ} {δ lamθ lamδ r : ℝ}
    (hr : r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) :
    thm6TargetRate n d δ lamθ lamδ r = r := by
  rw [thm6TargetRate_def]; split_ifs <;>
    [rw [thm6LowDimRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h];
      rw [thm6HighDimRate_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]]

lemma thm6TargetRate_eq_inv {n d : ℕ} {δ lamθ lamδ r : ℝ}
    (h1 : ¬ r ≤ lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4))
    (h2 : r ≤ Real.sqrt (8 * lamδ * lamθ * Real.log n) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4)) :
    thm6TargetRate n d δ lamθ lamδ r = (1 / r) * Real.sqrt ((d : ℝ) / n) := by
  rw [thm6TargetRate_def]; split_ifs <;>
    [rw [thm6LowDimRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h];
      rw [thm6HighDimRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h]]

lemma thm6_dim_regime_bounds {n d : ℕ} {lamθ : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hlamθ : 35 ≤ lamθ)
    (hdim : (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16) :
    let L := Real.log n; let r := Real.sqrt ((d : ℝ) / n)
    let U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
    d ≤ n ∧ 1 ≤ L ∧ (d : ℝ) / n ≤ 1 / (4 * lamθ ^ 2 * L ^ 2) ∧ r ≤ 1 / 70 ∧
      r ≤ ((d : ℝ) / n) ^ ((1 : ℝ) / 4) ∧ 56 * r ≤ (8 / 5 : ℝ) * U ∧
      L * r ≤ (1 / 1225 : ℝ) * U ^ 2 ∧ ((d : ℝ) / n) ^ ((1 : ℝ) / 4) < 1 / 8 := by
  intro L r U
  have hL : 1 ≤ L := one_le_log_of_three_le (by omega)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlam2 : (1225 : ℝ) ≤ lamθ ^ 2 := by nlinarith only [hlamθ]
  have hprod : 4900 ≤ 4 * lamθ ^ 2 * L ^ 2 := by nlinarith only [hlam2, hL]
  have hden_pos : 0 < 4 * lamθ ^ 2 * L ^ 2 := by positivity
  have hdim' : (d : ℝ) ≤ (n : ℝ) / (4 * lamθ ^ 2 * L ^ 2) := by
    simpa [L, max_eq_left (by linarith only [hprod] : 16 ≤ 4 * lamθ ^ 2 * L ^ 2)] using hdim
  have hdn_le : (d : ℝ) / n ≤ 1 / (4 * lamθ ^ 2 * L ^ 2) :=
    (div_le_div_iff₀ hn_pos hden_pos).mpr (by linarith only [(le_div_iff₀ hden_pos).mp hdim'])
  have hdn_le1 : (d : ℝ) / n ≤ 1 :=
    hdn_le.trans ((div_le_one hden_pos).mpr (by linarith only [hprod]))
  have hr_70 : r ≤ 1 / 70 := Real.sqrt_le_iff.mpr ⟨by norm_num, hdn_le.trans
    ((div_le_div_of_nonneg_left zero_le_one (by norm_num) hprod).trans_eq (by norm_num))⟩
  set q : ℝ := ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
  have hq_sq : q ^ 2 = r := rpow_quarter_sq (by positivity)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (div_pos hd_pos hn_pos) _
  have hr_le_q : r ≤ q := le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hq_pos.le (by
    rw [hq_sq, Real.sq_sqrt (by positivity)]
    exact Real.le_sqrt_of_sq_le (by
      nlinarith [hdn_le1, show (0 : ℝ) ≤ (d : ℝ) / n by positivity]))
  have h56 : 56 * r ≤ (8 / 5 : ℝ) * U := by
    have h35 := mul_le_mul_of_nonneg_right
      (by nlinarith only [hlamθ, hL] : 35 ≤ lamθ * L) hq_pos.le
    change 56 * r ≤ (8 / 5 : ℝ) * (lamθ * L * q); linarith only [hr_le_q, h35]
  have hLr_U2 : L * r ≤ (1 / 1225 : ℝ) * U ^ 2 := by
    rw [show U ^ 2 = lamθ ^ 2 * L ^ 2 * r from by
      change (lamθ * L * q) ^ 2 = _; rw [mul_pow, mul_pow, hq_sq]]
    linarith only [mul_le_mul_of_nonneg_right
      (by nlinarith only [hlam2, hL] : 1225 * L ≤ lamθ ^ 2 * L ^ 2)
      (Real.sqrt_nonneg ((d : ℝ) / n))]
  exact ⟨by exact_mod_cast ((div_le_one hn_pos).mp hdn_le1), hL, hdn_le, hr_70, hr_le_q, h56,
    hLr_U2, lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hq_sq]; linarith only [hr_70])⟩

private lemma tmid_lt_of_highDim {n d : ℕ} {δ lamθ lamδ : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hlamθ : 0 < lamθ) (hlamδ : 0 < lamδ) (hL : 0 < Real.log n)
    (hhigh : ¬ (d : ℝ) ≤
      (1 / (64 * lamδ ^ 2 * (3 * lamθ) ^ 2 * Real.log n ^ 2)) * δ ^ 4 * n) :
    Real.sqrt δ < Real.sqrt (8 * lamδ * (3 * lamθ) * Real.log n) *
        ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set K : ℝ := 24 * lamδ * lamθ * Real.log n; have hK : 0 < K := by positivity
  have hd_gt := lt_of_not_ge hhigh
  rw [show 64 * lamδ ^ 2 * (3 * lamθ) ^ 2 * Real.log n ^ 2 = K ^ 2 by simp only [K]; ring,
    one_div_mul_eq_div, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hK)] at hd_gt
  have hlt1 : δ ^ 2 / K ^ 2 < (d : ℝ) / (δ ^ 2 * n) := by
    rw [div_lt_div_iff₀ (sq_pos_of_pos hK) (by positivity)]; nlinarith [sq_nonneg δ]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [Real.sq_sqrt hδ.le, show 8 * lamδ * (3 * lamθ) * Real.log n = K by simp only [K]; ring,
    mul_pow, Real.sq_sqrt hK.le, rpow_quarter_sq (by positivity)]
  exact (div_lt_iff₀' hK).mp (Real.lt_sqrt_of_sq_lt (by simpa [div_pow] using hlt1))

private lemma r_le_thm6TargetRate_of_tmid_lt {n d : ℕ} {δ lamθ lamδ r : ℝ}
    (hn : 0 < n) (hdn : d ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hL : 1 ≤ Real.log n)
    (htmid : Real.sqrt (8 * lamδ * (3 * lamθ) * Real.log n) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < r) :
    Real.sqrt ((d : ℝ) / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_le : (d : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hdn)
  have hqrt_ge : Real.sqrt ((d : ℝ) / n) ≤ ((d : ℝ) / n) ^ ((1 : ℝ) / 4) :=
    le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by
      rw [Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [show (0 : ℝ) ≤ (d : ℝ) / n by positivity]))
  have hqrt_mono : ((d : ℝ) / n) ^ ((1 : ℝ) / 4) ≤ ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1; nlinarith)) (by norm_num)
  have hK1 : 1 ≤ 8 * lamδ * (3 * lamθ) * Real.log n := by
    have h1 : 1 ≤ lamδ * lamθ := by nlinarith only [hlamδ, hlamθ]
    nlinarith only [h1, hL]
  have hr_le : Real.sqrt ((d : ℝ) / n) ≤ r := (hqrt_ge.trans (hqrt_mono.trans
    (le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.mpr hK1)))).trans htmid.le
  rw [thm6TargetRate_def]; split_ifs
  · rw [thm6LowDimRate_def]; split_ifs with _ h2 h3
    · exact hr_le
    · exact False.elim (htmid.not_ge h2)
    · have hmul : Real.sqrt ((d : ℝ) / n) * r ≤ Real.sqrt (δ * d / n) :=
        (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq
          (by rw [← Real.sqrt_mul (by positivity)]; congr 1; ring)
      exact ((le_div_iff₀ (lt_of_le_of_lt (by positivity) htmid)).mpr hmul).trans_eq (by ring)
    · exact le_rfl
  · rw [thm6HighDimRate_def]; split_ifs with _ h2 <;>
      [exact hr_le; exact False.elim (htmid.not_ge h2); exact le_rfl]

lemma inv_mul_sqrt_delta_le_thm6TargetRate_of_tmid_lt {n d : ℕ} {δ lamθ lamδ r : ℝ}
    (hn : 0 < n) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hlamθ : 1 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hL : 1 ≤ Real.log n)
    (htmid : Real.sqrt (8 * lamδ * (3 * lamθ) * Real.log n) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < r) :
    (1 / r) * Real.sqrt (δ * d / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr_pos : 0 < r := lt_of_le_of_lt (by positivity) htmid
  have hsq : Real.sqrt (δ * d / n) ≤ r ^ 2 := by
    have htm2 := pow_lt_pow_left₀ htmid (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)] at htm2
    have h1 : Real.sqrt (δ * d / n) ≤ Real.sqrt ((d : ℝ) / (δ ^ 2 * n)) := Real.sqrt_le_sqrt (by
      rw [show δ * d / n = δ ^ 3 * (d / (δ ^ 2 * n)) by field_simp [hδ.ne']]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hδ.le hδ1))
    have hK1 : 1 ≤ 8 * lamδ * (3 * lamθ) * Real.log n := by
      have h1' : 1 ≤ lamδ * lamθ := by nlinarith only [hlamδ, hlamθ]
      nlinarith only [h1', hL]
    exact (h1.trans (le_mul_of_one_le_left (by positivity) hK1)).trans htm2.le
  have hle_r : (1 / r) * Real.sqrt (δ * d / n) ≤ r := by
    rw [one_div_mul_eq_div, div_le_iff₀ hr_pos]; simpa [sq] using hsq
  have hle_of_sd : Real.sqrt δ ≤ r →
      (1 / r) * Real.sqrt (δ * d / n) ≤ Real.sqrt ((d : ℝ) / n) := fun hsr ↦ by
    rw [show Real.sqrt (δ * d / n) = Real.sqrt δ * Real.sqrt ((d : ℝ) / n) by
      rw [← Real.sqrt_mul hδ.le]; congr 1; ring, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((one_div_mul_eq_div r _).symm ▸
      (div_le_one hr_pos).mpr hsr) (Real.sqrt_nonneg _)).trans_eq (one_mul _)
  rw [thm6TargetRate_def]; split_ifs with hdim
  · rw [thm6LowDimRate_def]; split_ifs with _ h2 h3 <;>
      [exact hle_r; exact False.elim (htmid.not_ge h2); exact le_rfl;
        exact hle_of_sd (not_le.mp h3).le]
  · rw [thm6HighDimRate_def]; split_ifs with _ h2 <;>
      [exact hle_r; exact False.elim (htmid.not_ge h2);
        exact hle_of_sd ((tmid_lt_of_highDim hn hδ (by linarith) (by linarith) (by linarith)
          hdim).trans htmid).le]

private lemma eight_Lr_add_13_le {d n : ℕ} {L r : ℝ} (hL : 0 ≤ L)
    (hr_eq : r = Real.sqrt ((d : ℝ) / n)) (hr : r ≤ 1 / 56) :
    8 * L * r + 13 * L * d / n ≤ 9 * L * r := by
  have hsq : r * r = (d : ℝ) / n := by rw [← sq, hr_eq, Real.sq_sqrt (by positivity)]
  have hdn : (d : ℝ) / n ≤ r / 56 := by
    nlinarith [hsq, hr, hr_eq ▸ Real.sqrt_nonneg ((d : ℝ) / n)]
  have h1 := mul_le_mul_of_nonneg_left hdn (by linarith only [hL] : 0 ≤ 13 * L)
  have hLr0 : 0 ≤ L * r := mul_nonneg hL (hr_eq ▸ Real.sqrt_nonneg _)
  linarith [h1, hLr0, show (13 * L * d / n : ℝ) = 13 * L * ((d : ℝ) / n) by ring]

private lemma pcaEstimator_one_err_of_opNorm {n d : ℕ} (hd : 1 ≤ d) {δ δhat : ℝ}
    {θ : EuclideanSpace ℝ (Fin d)} (x : Fin (1 * n) → EuclideanSpace ℝ (Fin d))
    {E : ℝ} (hE : ‖empBlockCov 1 n x - popBlockCov 1 δ θ‖ ≤ E) :
    |‖pcaEstimator 1 n δhat x‖ ^ 2 - ‖θ‖ ^ 2| ≤ E ∧
      (θ ≠ 0 → signLoss (pcaEstimator 1 n δhat x) θ ≤ 5 * E / ‖θ‖) := by
  set θhat := pcaEstimator 1 n δhat x
  have hθhat2 : ‖θhat‖ ^ 2 = max (maxEigenval (empBlockCov 1 n x) - 1) 0 := by
    simpa [θhat, gainSecondMoment_one] using norm_pcaEstimator_sq_eq (k := 1) (ℓ := n) hd
      (by rw [gainSecondMoment_one]; norm_num) x
  have hpop : maxEigenval (popBlockCov 1 δ θ) = ‖θ‖ ^ 2 + 1 := by
    rw [maxEigenval_popBlockCov (by omega) 1 δ θ, gainSecondMoment_one]; norm_num
  have heig := (hpop ▸ abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n x)
    (isHermitian_popBlockCov 1 δ θ)).trans hE
  have hsq_err : |‖θhat‖ ^ 2 - ‖θ‖ ^ 2| ≤ E := by
    rw [hθhat2]; have h1 := abs_le.mp heig; rw [abs_le]
    rcases le_total 0 (maxEigenval (empBlockCov 1 n x) - 1) with hp | hn'
    · rw [max_eq_left hp]; exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    · rw [max_eq_right hn']; constructor <;> linarith only [h1.1, h1.2, hn', sq_nonneg ‖θ‖]
  refine ⟨hsq_err, fun hθ_ne ↦ ?_⟩
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
  have hnorm_diff : |‖θhat‖ - ‖θ‖| ≤ E / ‖θ‖ := by
    have hprod : |‖θhat‖ - ‖θ‖| * (‖θhat‖ + ‖θ‖) = |‖θhat‖ ^ 2 - ‖θ‖ ^ 2| := by
      rw [← abs_of_pos (by positivity : 0 < ‖θhat‖ + ‖θ‖), ← abs_mul]; congr 1; ring
    exact ((le_div_iff₀ hθ_pos).mpr ((mul_le_mul_of_nonneg_left
      (by linarith only [norm_nonneg θhat]) (abs_nonneg _)).trans_eq hprod)).trans
      (div_le_div_of_nonneg_right hsq_err hθ_pos.le)
  have hdk := signLoss_maxEigenvec_popBlockCov_le (d := d) (k := 1) (by omega) δ hθ_ne
    (by rw [gainSecondMoment_one]; norm_num) (isHermitian_empBlockCov 1 n x)
  rw [gainSecondMoment_one, one_mul] at hdk
  have hvec_err : ‖θ‖ * signLoss (maxEigenvec (empBlockCov 1 n x)) (‖θ‖⁻¹ • θ) ≤ 4 * E / ‖θ‖ :=
    ((mul_le_mul_of_nonneg_left hdk hθ_pos.le).trans_eq (by field_simp [hθ_pos.ne'])).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE zero_le_four) hθ_pos.le)
  linarith only [signLoss_pcaEstimator_le (k := 1) (ℓ := n) hd δhat θ x, hnorm_diff, hvec_err,
    show E / ‖θ‖ + 4 * E / ‖θ‖ = 5 * E / ‖θ‖ by ring]

private lemma stageA_bounds {n d : ℕ} {δ lamθ : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hlamθ : 35 ≤ lamθ)
    (hdim : (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16)
    (θ : EuclideanSpace ℝ (Fin d)) (x₁ : Fin (1 * n) → EuclideanSpace ℝ (Fin d))
    (hS1 : ‖empBlockCov 1 n x₁ - popBlockCov 1 δ θ‖ ≤
      14 * Real.log n * Real.sqrt ((d : ℝ) / n) * ‖θ‖ +
        8 * Real.log n * Real.sqrt ((d : ℝ) / n) + 13 * Real.log n * d / n) :
    let L := Real.log n; let r := Real.sqrt ((d : ℝ) / n)
    let U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4); let θA := pcaEstimator 1 n (1 / 2) x₁
    (d ≤ n ∧ 1 ≤ L ∧ 56 * r ≤ (8 / 5 : ℝ) * U ∧ L * r ≤ (1 / 1225 : ℝ) * U ^ 2) ∧
    (‖θA‖ ≤ 2 * U → ‖θ‖ ≤ 3 * U) ∧ (2 * U < ‖θA‖ →
      (8 / 5 : ℝ) * U < ‖θ‖ ∧ (4 / 5 : ℝ) * ‖θ‖ ^ 2 ≤ ‖θA‖ ^ 2 ∧
      ‖θA‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖θ‖ ^ 2 ∧ |‖θA‖ ^ 2 - ‖θ‖ ^ 2| ≤ 14 * L * r * ‖θ‖ + 9 * L * r ∧
      signLoss θA θ ≤ 70 * L * r + 45 * (1 / ‖θ‖) * L * r) := by
  intro L r U θA
  have ⟨hdn_nat, hL, _, hr70, _, h56, hLr_U2, hq_lt8⟩ := thm6_dim_regime_bounds hn hd hlamθ hdim
  set q : ℝ := ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
  have hS1' : ‖empBlockCov 1 n x₁ - popBlockCov 1 δ θ‖ ≤ 14 * L * r * ‖θ‖ + 9 * L * r := by
    linarith only [hS1, eight_Lr_add_13_le (d := d) (n := n) (L := L) (r := r)
      (by linarith only [hL]) rfl (by linarith only [hr70])]
  have hA := pcaEstimator_one_err_of_opNorm hd (δhat := 1 / 2) x₁ hS1'
  have h14U : 14 * L * r ≤ (1 / 20 : ℝ) * U := by
    have hLr_eq : L * r = (U * q) / lamθ := by
      change L * r = (lamθ * L * q * q) / lamθ
      field_simp [(by linarith only [hlamθ] : 0 < lamθ).ne']; rw [rpow_quarter_sq (by positivity)]
    linarith only [hLr_eq, div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hq_lt8.le (by positivity : 0 ≤ U)) (by norm_num) hlamθ]
  have hΔA_U : |‖θA‖ ^ 2 - ‖θ‖ ^ 2| ≤ (1 / 20 : ℝ) * U * ‖θ‖ + (1 / 100 : ℝ) * U ^ 2 :=
    hA.1.trans (add_le_add (mul_le_mul_of_nonneg_right h14U (norm_nonneg θ))
      (by linarith only [hLr_U2, sq_nonneg U, show 9 * L * r = 9 * (L * r) by ring]))
  refine ⟨⟨hdn_nat, hL, h56, hLr_U2⟩, fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hgt; push Not at hgt
    have hsq1 : ‖θA‖ ^ 2 ≤ 4 * U ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg θA) hle 2).trans_eq (by ring)
    have hU2 : 9 * U ^ 2 < ‖θ‖ ^ 2 :=
      (by ring : 9 * U ^ 2 = (3 * U) ^ 2) ▸ pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    linarith only [hsq1, hU2, mul_le_mul_of_nonneg_right hgt.le (norm_nonneg θ),
      (abs_le.mp hΔA_U).1, sq_nonneg U]
  · have hU0 : 0 < U := by positivity
    have hθ_gt : (8 / 5 : ℝ) * U < ‖θ‖ := by
      by_contra hle; push Not at hle
      have hsq1 : 4 * U ^ 2 < ‖θA‖ ^ 2 :=
        (by ring : 4 * U ^ 2 = (2 * U) ^ 2) ▸ pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      have h1 : ‖θ‖ ^ 2 ≤ (64 / 25 : ℝ) * U ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg θ) hle 2).trans_eq (by ring)
      linarith only [hsq1, h1, (abs_le.mp hΔA_U).2, sq_nonneg U,
        mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (1 / 20 : ℝ) * U)]
    have hU_le : U ≤ (5 / 8 : ℝ) * ‖θ‖ := by linarith only [hθ_gt]
    have hΔA_θ : |‖θA‖ ^ 2 - ‖θ‖ ^ 2| ≤ (1 / 5 : ℝ) * ‖θ‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hU_le (by norm_num : (0 : ℝ) ≤ 1 / 20)) (norm_nonneg θ)
      have h2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hU0.le hU_le 2) (by norm_num : (0 : ℝ) ≤ 1 / 100)
      linarith only [hΔA_U, h1, h2, sq_nonneg ‖θ‖]
    have hθ_pos : 0 < ‖θ‖ := lt_of_lt_of_le (by positivity) hθ_gt.le
    exact ⟨hθ_gt, by linarith only [(abs_le.mp hΔA_θ).1], by linarith only [(abs_le.mp hΔA_θ).2],
      hA.1, (hA.2 (norm_ne_zero_iff.mp hθ_pos.ne')).trans_eq (by field_simp [hθ_pos.ne']; ring)⟩

private lemma stageB_delta_err_le {n d : ℕ} {δ δB : ℝ} {θ θA : EuclideanSpace ℝ (Fin d)}
    (hn : 32 ≤ n) (hθA_lt : ‖θA‖ < 1 / 2) (hθ_pos : 0 < ‖θ‖)
    (hlo : (4 / 5 : ℝ) * ‖θ‖ ^ 2 ≤ ‖θA‖ ^ 2)
    (hΔ : |‖θA‖ ^ 2 - ‖θ‖ ^ 2| ≤ 14 * Real.log n * Real.sqrt ((d : ℝ) / n) * ‖θ‖ +
      9 * Real.log n * Real.sqrt ((d : ℝ) / n))
    (hS2 : |δB - δ| ≤ |‖θ‖ ^ 2 - ‖θA‖ ^ 2| / ‖θA‖ ^ 2 +
      112 * (Real.log (2 * ↑(n / 2)) / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * ↑(n / 2)))) :
    ‖θ‖ < 1 ∧ |δB - δ| ≤ 187 * (Real.log n / ‖θ‖ ^ 2) * Real.sqrt ((d : ℝ) / n) := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  have hθ_lt1 : ‖θ‖ < 1 := by
    have hA2 : ‖θA‖ ^ 2 < 1 / 4 := by nlinarith only [hθA_lt, norm_nonneg θA]
    nlinarith only [hlo, hA2, norm_nonneg θ]
  have h2m_pos : (0 : ℝ) < 2 * ↑(n / 2) := by exact_mod_cast (by omega : 0 < 2 * (n / 2))
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_le : Real.log (2 * ↑(n / 2)) ≤ L :=
    Real.log_le_log h2m_pos (by exact_mod_cast (by omega : 2 * (n / 2) ≤ n))
  have hterm1 : |‖θ‖ ^ 2 - ‖θA‖ ^ 2| / ‖θA‖ ^ 2 ≤ (115 / 4 : ℝ) * (L / ‖θ‖ ^ 2) * r := by
    rw [abs_sub_comm]
    have hm := mul_le_mul_of_nonneg_left hθ_lt1.le (show (0 : ℝ) ≤ 14 * L * r by positivity)
    have h23 : |‖θA‖ ^ 2 - ‖θ‖ ^ 2| ≤ 23 * L * r := by
      linarith only [hΔ, hm, mul_nonneg hL0 (Real.sqrt_nonneg ((d : ℝ) / n))]
    exact (div_le_div₀ (by positivity) h23 (by positivity) hlo).trans_eq (by ring)
  have hsqrt_le : Real.sqrt ((d : ℝ) / (2 * ↑(n / 2))) ≤ (11 / 10 : ℝ) * r := by
    have h31 : (31 : ℝ) * n ≤ 32 * (2 * ↑(n / 2)) := by
      exact_mod_cast (by omega : 31 * n ≤ 32 * (2 * (n / 2)))
    have hfrac : (d : ℝ) / (2 * ↑(n / 2)) ≤ (32 / 31 : ℝ) * ((d : ℝ) / n) := by
      rw [show (32 / 31 : ℝ) * ((d : ℝ) / n) = (32 * (d : ℝ)) / (31 * n) by ring,
        div_le_div_iff₀ h2m_pos (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h31 (Nat.cast_nonneg d)]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (by
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      exact hfrac.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)))
  have hterm2 : 112 * (Real.log (2 * ↑(n / 2)) / ‖θA‖ ^ 2) *
      Real.sqrt ((d : ℝ) / (2 * ↑(n / 2))) ≤ 154 * (L / ‖θ‖ ^ 2) * r :=
    (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hlog_le (by positivity)
      hlo) (by norm_num)) hsqrt_le (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨hθ_lt1, by linarith only [hS2, hterm1, hterm2, show 0 ≤ (L / ‖θ‖ ^ 2) * r by positivity]⟩

private lemma stageAB_earlyExit_le {n d : ℕ} {cB lamθ lamδ δ : ℝ}
    (hn : 32 ≤ n) (hdn : d ≤ n) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hcB : 64 ≤ cB) (hlamθ : 35 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hL : 1 ≤ Real.log n)
    {θ θA : EuclideanSpace ℝ (Fin d)}
    (h56 : 56 * Real.sqrt ((d : ℝ) / n) ≤
      (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)))
    (hLrU : Real.log n * Real.sqrt ((d : ℝ) / n) ≤
      (1 / 1225 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) ^ 2)
    (hgtU : (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) < ‖θ‖)
    (hlo : (4 / 5 : ℝ) * ‖θ‖ ^ 2 ≤ ‖θA‖ ^ 2) (hhi : ‖θA‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖θ‖ ^ 2)
    (hloss : signLoss θA θ ≤ 70 * Real.log n * Real.sqrt ((d : ℝ) / n) +
      45 * (1 / ‖θ‖) * Real.log n * Real.sqrt ((d : ℝ) / n))
    (hbranch : (1 / 2 : ℝ) ≤ ‖θA‖ ∨ (‖θA‖ < 1 / 2 ∧
      ∃ δB, δB ≤ cB * lamδ * lamθ * (Real.log n / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / n) ∧
        ‖θ‖ < 1 ∧ |δB - δ| ≤ 187 * (Real.log n / ‖θ‖ ^ 2) * Real.sqrt ((d : ℝ) / n))) :
    signLoss θA θ ≤ 9100 * Real.log n * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ +
      234 * (if 1 < ‖θ‖ ∧ ‖θ‖ ≤ Real.sqrt (24 * lamδ * lamθ * Real.log n) *
          ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then
        Real.log n * Real.sqrt ((d : ℝ) / n) else 0) +
      134 * (if Real.sqrt (24 * lamδ * lamθ * Real.log n) *
            ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < ‖θ‖ ∧
          ‖θ‖ ≤ Real.sqrt ((3 / 2 : ℝ) * cB * lamδ * lamθ * Real.log n) *
            ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then
        Real.log n * (1 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) else 0) := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
  set tmid := Real.sqrt (24 * lamδ * lamθ * L) * ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4)
  set tB := Real.sqrt ((3 / 2 : ℝ) * cB * lamδ * lamθ * L) *
    ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4)
  have htmid_eq : tmid = Real.sqrt (8 * lamδ * (3 * lamθ) * L) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) := by simp only [tmid]; ring_nf
  have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (by positivity) hgtU
  have hr_le_θ : r ≤ ‖θ‖ := by linarith [h56.trans_lt hgtU, Real.sqrt_nonneg ((d : ℝ) / n)]
  have hrate_nn : 0 ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ :=
    thm6TargetRate_nonneg (norm_nonneg θ)
  have hL0 : 0 ≤ L := by linarith only [hL]
  have ht1_nn : 0 ≤ (if 1 < ‖θ‖ ∧ ‖θ‖ ≤ tmid then L * r else 0) := by split_ifs <;> positivity
  have ht2_nn : 0 ≤ (if tmid < ‖θ‖ ∧ ‖θ‖ ≤ tB then L * (1 / ‖θ‖) * r else 0) := by
    split_ifs <;> positivity
  rcases hbranch with hA_big | ⟨_, δB, hδB_le, hθ_lt1, hδB_err⟩
  · have hinv3 : 1 / ‖θ‖ ≤ 3 := (div_le_iff₀ hθ_pos).mpr (by
      have h1 : 1 / 4 ≤ (6 / 5 : ℝ) * ‖θ‖ ^ 2 := by
        linarith only [pow_le_pow_left₀ (by norm_num) hA_big 2, hhi]
      nlinarith only [h1, hθ_pos])
    have hloss_r : signLoss θA θ ≤ 234 * L * r := by
      have h1 : 45 * (1 / ‖θ‖) * L * r ≤ 45 * 3 * L * r := by gcongr
      linarith only [hloss, h1, show 0 ≤ L * r by positivity]
    by_cases h1t : 1 < ‖θ‖ ∧ ‖θ‖ ≤ tmid
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1t h]
      linarith only [hloss_r, mul_nonneg hL0 hrate_nn, ht2_nn]
    · have hr_le_T : r ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ := by
        by_cases htm : tmid < ‖θ‖
        · exact r_le_thm6TargetRate_of_tmid_lt (by omega) hdn hδ (by linarith) (by linarith) hlamδ
            hL (htmid_eq ▸ htm)
        · have hle : ‖θ‖ ≤ tmid := not_lt.mp htm
          by_cases h3U : ‖θ‖ ≤ (3 * lamθ) * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
          · rw [thm6TargetRate_eq_self h3U]; exact hr_le_θ
          · rw [thm6TargetRate_eq_inv h3U (htmid_eq ▸ hle)]
            exact ((le_div_iff₀ hθ_pos).mpr (mul_le_of_le_one_right (Real.sqrt_nonneg _)
              (not_lt.mp fun h ↦ h1t ⟨h, hle⟩))).trans_eq (one_div_mul_eq_div _ _).symm
      linarith only [hloss_r, mul_le_mul_of_nonneg_left hr_le_T hL0, mul_nonneg hL0 hrate_nn,
        ht1_nn, ht2_nn]
  · have hloss_inv : signLoss θA θ ≤ 134 * L * (1 / ‖θ‖) * r := by
      have h2 := mul_le_mul_of_nonneg_left ((one_le_div hθ_pos).mpr hθ_lt1.le)
        (by positivity : 0 ≤ L * r)
      linarith only [hloss, h2, show 0 ≤ L * (1 / ‖θ‖) * r by positivity,
        show 45 * (1 / ‖θ‖) * L * r = 45 * L * (1 / ‖θ‖) * r by ring,
        show L * r * (1 / ‖θ‖) = L * (1 / ‖θ‖) * r by ring]
    have hδ_le_B : δ ≤ (3 / 2 : ℝ) * cB * lamδ * lamθ * (L / ‖θ‖ ^ 2) * r := by
      have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hlo : L / ‖θA‖ ^ 2 ≤ L / ((4 / 5 : ℝ) * ‖θ‖ ^ 2))
        (by positivity : 0 ≤ cB * lamδ * lamθ)
      have hδB_le' : δB ≤ (5 / 4 : ℝ) * cB * lamδ * lamθ * (L / ‖θ‖ ^ 2) * r :=
        hδB_le.trans ((mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq (by ring))
      have h2 := mul_le_mul_of_nonneg_right (by
        have hlp : 35 ≤ lamδ * lamθ := by nlinarith only [hlamθ, hlamδ]
        nlinarith only [hcB, hlp] : 187 ≤ (1 / 4 : ℝ) * cB * (lamδ * lamθ))
        (by positivity : 0 ≤ (L / ‖θ‖ ^ 2) * r)
      linarith only [(abs_le.mp hδB_err).1, hδB_le', h2, show (1 / 4 : ℝ) * cB * (lamδ * lamθ) *
        (L / ‖θ‖ ^ 2 * r) = (1 / 4 : ℝ) * cB * lamδ * lamθ * (L / ‖θ‖ ^ 2) * r by ring]
    have hθ_le_tB : ‖θ‖ ≤ tB := by
      have hmul : δ * ‖θ‖ ^ 2 ≤ (3 / 2 : ℝ) * cB * lamδ * lamθ * L * r :=
        (mul_le_mul_of_nonneg_right hδ_le_B (sq_nonneg ‖θ‖)).trans_eq
          (by field_simp [hθ_pos.ne'])
      have hdiv : ‖θ‖ ^ 2 ≤ (3 / 2 : ℝ) * cB * lamδ * lamθ * L * (r / δ) :=
        ((le_div_iff₀' hδ).mpr hmul).trans_eq (by ring)
      have hr_δ : r / δ = Real.sqrt ((d : ℝ) / (δ ^ 2 * n)) := by
        rw [show r = Real.sqrt ((d : ℝ) / n) from rfl, div_eq_mul_inv,
          show δ⁻¹ = Real.sqrt (δ ^ 2)⁻¹ from by rw [Real.sqrt_inv, Real.sqrt_sq hδ.le],
          ← Real.sqrt_mul (by positivity)]; congr 1; ring
      have hrhs_sq : tB ^ 2 =
          ((3 / 2 : ℝ) * cB * lamδ * lamθ * L) * Real.sqrt ((d : ℝ) / (δ ^ 2 * n)) := by
        dsimp only [tB]
        rw [mul_pow, Real.sq_sqrt (by positivity), rpow_quarter_sq (by positivity)]
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) (hrhs_sq ▸ hr_δ ▸ hdiv)
    by_cases htm : tmid < ‖θ‖
    · have ht2_eq : (if tmid < ‖θ‖ ∧ ‖θ‖ ≤ tB then L * (1 / ‖θ‖) * r else 0) =
          L * (1 / ‖θ‖) * r := ite_eq_left_iff.mpr fun h ↦ absurd ⟨htm, hθ_le_tB⟩ h
      linarith only [hloss_inv, mul_nonneg hL0 hrate_nn, ht1_nn, ht2_eq]
    · have hle : ‖θ‖ ≤ tmid := not_lt.mp htm
      have hinv_le : (1 / ‖θ‖) * r ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ := by
        by_cases h3U : ‖θ‖ ≤ (3 * lamθ) * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
        · rw [thm6TargetRate_eq_self h3U]
          have h2' : r ≤ U ^ 2 := (le_mul_of_one_le_left (Real.sqrt_nonneg _) hL).trans
            (hLrU.trans (by nlinarith only [sq_nonneg U]))
          rw [one_div_mul_eq_div, div_le_iff₀ hθ_pos]
          simpa [sq] using h2'.trans (pow_le_pow_left₀ (by positivity)
            (by linarith only [hgtU, show 0 ≤ U by positivity] : U ≤ ‖θ‖) 2)
        · rw [thm6TargetRate_eq_inv h3U (htmid_eq ▸ hle)]
      linarith only [hloss_inv, mul_le_mul_of_nonneg_left hinv_le hL0, mul_nonneg hL0 hrate_nn,
        ht1_nn, ht2_nn]

private lemma stepCEstimatorRaw_eq_one {n d : ℕ} (hn : 1 ≤ n) {δB : ℝ}
    (hk : stepCBlockLen n δB = 1) (xC : Fin n → EuclideanSpace ℝ (Fin d)) :
    stepCEstimatorRaw δB xC = pcaEstimator 1 (stepCBlockCount n 1) δB (fun j ↦ xC ⟨j.val,
      Nat.lt_of_lt_of_le j.isLt (by rw [stepCBlockCount_def, Nat.div_one, one_mul])⟩) := by
  rw [stepCEstimatorRaw_def, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [stepCBlockCount_def, Nat.div_one, hk]
  · intro k _ hk1
    split_ifs with hlen hkeq <;> [exact absurd (hk.symm.trans hkeq).symm hk1; rfl; rfl]

private lemma prob_prefix_goodEvent_le {n d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d)
    (hn : 32 ≤ n) (hkl : k * ℓ ≤ n) (hlt2 : n < 2 * (k * ℓ)) {δ : ℝ}
    (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (θ : EuclideanSpace ℝ (Fin d))
    (f : (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ) (hf : Measurable f) (B : ℝ)
    (hsub : ∀ sz ∈ empiricalGoodEvent d k ℓ δ, f (gaussianMarkovSample θ sz) ≤ B) :
    1 - 10 / (n : ℝ) ≤ (gaussianMarkovMeasure n d δ θ).real
      {x | f (fun j ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) ≤ B} := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have h2kl : (n : ℝ) ≤ 2 * (k : ℝ) * ℓ := by
    have : (n : ℝ) < 2 * ((k : ℝ) * ℓ) := by exact_mod_cast hlt2
    linarith only [this]
  have hgood := one_sub_div_le_measureReal_empiricalGoodEvent_half hk hℓ hd (by omega)
    ((div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < n) h2kl).trans hδ_low)
    (by linarith only [hδ1])
  have h10 : 5 / ((k : ℝ) * ℓ) ≤ 10 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h2kl]
  have hproj : Measurable (fun (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin (k * ℓ)) ↦
      x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hT : MeasurableSet {y | f y ≤ B} := measurableSet_le hf measurable_const
  change 1 - 10 / (n : ℝ) ≤ (gaussianMarkovMeasure n d δ θ).real
    ((fun x j ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) ⁻¹' {y | f y ≤ B})
  rw [Measure.real_def, ← Measure.map_apply hproj hT,
    gaussianMarkovMeasure_map_prefix hkl hδ0 (by linarith only [hδ1]) θ,
    gaussianMarkovMeasure_def, Measure.map_apply (measurable_gaussianMarkovSample θ) hT,
    ← Measure.real_def]
  exact (by linarith only [hgood, h10] : 1 - 10 / (n : ℝ) ≤
    (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGoodEvent d k ℓ δ)).trans
    (measureReal_mono hsub (measure_ne_top _ _))

lemma r_and_inv_le_thm6TargetRate {n d : ℕ} {δ lamθ lamδ : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hlamθ : 35 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hL : 1 ≤ Real.log n)
    (hdim : (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ1 : ‖θ‖ < 1)
    (hU_lt : lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θ‖) :
    Real.sqrt ((d : ℝ) / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ ∧
      (1 / ‖θ‖) * Real.sqrt (δ * d / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
  set tmid := Real.sqrt (8 * lamδ * (3 * lamθ) * L) * ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4)
  have ⟨hdn, _, _, _, _, h56, hLr_U, _⟩ := thm6_dim_regime_bounds hn hd hlamθ hdim
  have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (by positivity) hU_lt
  have hU_pos : 0 < U := by positivity
  by_cases htm : tmid < ‖θ‖
  · exact ⟨r_le_thm6TargetRate_of_tmid_lt (by omega) hdn hδ (by linarith) (by linarith) hlamδ hL
      htm, inv_mul_sqrt_delta_le_thm6TargetRate_of_tmid_lt (by omega) hδ (by linarith)
        (by linarith) hlamδ hL htm⟩
  · have hle : ‖θ‖ ≤ tmid := not_lt.mp htm
    have hsd_r : Real.sqrt (δ * d / n) ≤ r := Real.sqrt_le_sqrt (by
      rw [show δ * d / n = δ * ((d : ℝ) / n) by ring]
      exact mul_le_of_le_one_left (by positivity) (by linarith))
    have hinv_U : (1 / ‖θ‖) * r ≤ ‖θ‖ := by
      have h2 : r ≤ U ^ 2 := ((le_mul_of_one_le_left (Real.sqrt_nonneg _) hL).trans hLr_U).trans
        (by nlinarith only [sq_nonneg U])
      exact ((mul_le_mul (one_div_le_one_div_of_le hU_pos hU_lt.le) h2 (Real.sqrt_nonneg _)
        (by positivity)).trans_eq (show (1 / U) * U ^ 2 = U by field_simp [hU_pos.ne'])).trans
        hU_lt.le
    have hr_inv : r ≤ (1 / ‖θ‖) * r := ((le_div_iff₀ hθ_pos).mpr
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hθ1.le)).trans_eq (one_div_mul_eq_div _ _).symm
    suffices h : r ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ ∧
        (1 / ‖θ‖) * r ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ from
      ⟨h.1, (mul_le_mul_of_nonneg_left hsd_r (by positivity)).trans h.2⟩
    by_cases h1 : ‖θ‖ ≤ (3 * lamθ) * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)
    · rw [thm6TargetRate_eq_self h1]
      exact ⟨by linarith only [h56, hU_lt, Real.sqrt_nonneg ((d : ℝ) / n)], hinv_U⟩
    · rw [thm6TargetRate_eq_inv h1 hle]; exact ⟨hr_inv, le_rfl⟩

private lemma stageC_deltaB_bounds {n d : ℕ} {cB lamθ lamδ δ δB : ℝ}
    (hn : 32 ≤ n) (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcB : 64 ≤ cB) (hlamθ : 35 ≤ lamθ) (hlamδ : 1 ≤ lamδ) (hL : 1 ≤ Real.log n)
    {θ θA : EuclideanSpace ℝ (Fin d)} (hθA_pos : 0 < ‖θA‖)
    (hhi : ‖θA‖ ^ 2 ≤ (6 / 5 : ℝ) * ‖θ‖ ^ 2)
    (hδB_err : |δB - δ| ≤ 187 * (Real.log n / ‖θ‖ ^ 2) * Real.sqrt ((d : ℝ) / n))
    (hstepC : cB * lamδ * lamθ * (Real.log n / ‖θA‖ ^ 2) * Real.sqrt ((d : ℝ) / n) < δB) :
    0 < δB ∧ δB ≤ 1 ∧ (8 / 9 : ℝ) * δB ≤ δ ∧ δ ≤ (10 / 9 : ℝ) * δB ∧
      (stepCBlockLen n δB = 1 → 1 / 36 < δ) ∧
      (2 ≤ stepCBlockLen n δB →
        1 / (36 * δ) ≤ (stepCBlockLen n δB : ℝ) ∧ (stepCBlockLen n δB : ℝ) ≤ 5 / (72 * δ) ∧
        8 * δ * (stepCBlockLen n δB : ℝ) ≤ 1 ∧ 8 * δB * (stepCBlockLen n δB : ℝ) ≤ 1) := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  have hθ_pos : 0 < ‖θ‖ := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle (norm_nonneg θ)] at hhi; nlinarith only [sq_pos_of_pos hθA_pos, hhi]
  have h1 : (5 / 6 : ℝ) * (L / ‖θ‖ ^ 2) ≤ L / ‖θA‖ ^ 2 :=
    (div_le_div_of_nonneg_left (by linarith only [hL]) (sq_pos_of_pos hθA_pos) hhi).trans_eq'
      (by ring)
  have hlo_δB : (5 / 6 : ℝ) * cB * lamδ * lamθ * (L / ‖θ‖ ^ 2) * r < δB :=
    lt_of_le_of_lt ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (Real.sqrt_nonneg _)).trans_eq' (by ring)) hstepC
  have hEB : 187 * (L / ‖θ‖ ^ 2) * r ≤ (1 / 9 : ℝ) * δB := by
    have hlp : 35 ≤ lamδ * lamθ := by nlinarith only [hlamθ, hlamδ]
    have h2 := mul_le_mul_of_nonneg_right (by nlinarith only [hcB, hlp] :
      9 * 187 ≤ (5 / 6 : ℝ) * cB * lamδ * lamθ) (by positivity : 0 ≤ (L / ‖θ‖ ^ 2) * r)
    linarith only [h2, hlo_δB, show (5 / 6 : ℝ) * cB * lamδ * lamθ * (L / ‖θ‖ ^ 2) * r =
      ((5 / 6 : ℝ) * cB * lamδ * lamθ) * ((L / ‖θ‖ ^ 2) * r) by ring,
      show 9 * 187 * ((L / ‖θ‖ ^ 2) * r) = 9 * (187 * (L / ‖θ‖ ^ 2) * r) by ring]
  have h89 : (8 / 9 : ℝ) * δB ≤ δ := by linarith only [(abs_le.mp hδB_err).2, hEB]
  have h109 : δ ≤ (10 / 9 : ℝ) * δB := by linarith only [(abs_le.mp hδB_err).1, hEB]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hδB_pos : 0 < δB := by linarith only [hδ_low, h109, show (0 : ℝ) < 1 / n by positivity]
  refine ⟨hδB_pos, by linarith only [h89, hδ1], h89, h109, fun hk1 ↦ ?_, fun hk2 ↦ ?_⟩
  · have hfl1 : Nat.floor (1 / (16 * δB)) ≤ 1 := by
      rcases min_le_iff.mp ((stepCBlockLen_def n δB ▸ hk1) ▸ le_max_right 1 _) with _ | hfl <;>
        [exact False.elim (by omega); exact hfl]
    have hflr : (Nat.floor (1 / (16 * δB)) : ℝ) ≤ 1 := by exact_mod_cast hfl1
    linarith only [h89, (div_lt_iff₀ (by positivity : 0 < 16 * δB)).mp
      (by linarith only [Nat.lt_floor_add_one (1 / (16 * δB)), hflr] : 1 / (16 * δB) < 2)]
  · have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
    have hlt_n : 1 / (16 * δB) < (n : ℝ) := by
      have h910 : 9 ≤ 10 * (n : ℝ) * δB := by
        nlinarith only [(div_le_iff₀ hn_pos).mp hδ_low, h109, hn_pos]
      exact lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [h910]) :
        1 / (16 * δB) ≤ (10 / 144 : ℝ) * n) (by linarith only [hn_pos])
    have hfl1 : 1 ≤ Nat.floor (1 / (16 * δB)) := by
      by_contra h0; have h2 := hk2
      rw [stepCBlockLen_def, show Nat.floor (1 / (16 * δB)) = 0 by omega,
        min_eq_right (Nat.zero_le n)] at h2; omega
    have hk_eq : stepCBlockLen n δB = Nat.floor (1 / (16 * δB)) := by
      rw [stepCBlockLen_def, min_eq_right ((Nat.floor_lt (by positivity)).mpr hlt_n).le,
        max_eq_right hfl1]
    have hk_le : (stepCBlockLen n δB : ℝ) ≤ 1 / (16 * δB) := hk_eq ▸ Nat.floor_le (by positivity)
    have hk_ge : 1 / (32 * δB) ≤ (stepCBlockLen n δB : ℝ) := by
      have h2r : (2 : ℝ) ≤ stepCBlockLen n δB := by exact_mod_cast hk2
      have hlt : 1 / (16 * δB) < (stepCBlockLen n δB : ℝ) + 1 := by
        simpa [hk_eq] using Nat.lt_floor_add_one (1 / (16 * δB))
      linarith only [hlt, h2r, show 1 / (32 * δB) = (1 / 2 : ℝ) * (1 / (16 * δB)) by ring]
    have hlo_k : 1 / (36 * δ) ≤ (stepCBlockLen n δB : ℝ) :=
      (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h89] :
        1 / (36 * δ) ≤ 1 / (32 * δB)).trans hk_ge
    have hhi_k : (stepCBlockLen n δB : ℝ) ≤ 5 / (72 * δ) :=
      hk_le.trans (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h109])
    refine ⟨hlo_k, hhi_k,
      (mul_le_mul_of_nonneg_left hhi_k (by positivity : 0 ≤ 8 * δ)).trans
        ((by field_simp [hδ_pos.ne']; norm_num : 8 * δ * (5 / (72 * δ)) ≤ 1)),
      (mul_le_mul_of_nonneg_left hk_le (by positivity : 0 ≤ 8 * δB)).trans
        ((by field_simp [hδB_pos.ne']; norm_num : 8 * δB * (1 / (16 * δB)) ≤ 1))⟩

private lemma stageC_error_one_le {n d : ℕ} {lamθ lamδ δ : ℝ} (δB : ℝ)
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hL : 1 ≤ Real.log n) (h36 : 1 / 36 < δ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ_lt1 : ‖θ‖ < 1)
    (h56 : 56 * Real.sqrt ((d : ℝ) / n) ≤
      (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)))
    (hgtU : (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) < ‖θ‖)
    (hrT : Real.sqrt ((d : ℝ) / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖)
    (hsdT : (1 / ‖θ‖) * Real.sqrt (δ * d / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖)
    {sz : (Fin (1 * stepCBlockCount n 1 + 1) → Bool) ×
      (Fin (1 * stepCBlockCount n 1) → EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d 1 (stepCBlockCount n 1) δ) :
    signLoss (pcaEstimator 1 (stepCBlockCount n 1) δB (gaussianMarkovSample θ sz)) θ ≤
      9100 * Real.log n * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set T := thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖
  have hℓ_eq : stepCBlockCount n 1 = n := by rw [stepCBlockCount_def, Nat.div_one]
  have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (by positivity) (h56.trans_lt hgtU)
  have hop := opNorm_empBlockCov_one_sub_le_of_empiricalGoodEvent
    (show 3 ≤ 1 * stepCBlockCount n 1 by rw [hℓ_eq]; omega) δ θ hsz
  rw [show ((stepCBlockCount n 1 : ℕ) : ℝ) = n by exact_mod_cast hℓ_eq] at hop
  have hS1' : ‖empBlockCov 1 (stepCBlockCount n 1) (gaussianMarkovSample θ sz) -
      popBlockCov 1 δ θ‖ ≤ 14 * L * r * ‖θ‖ + 9 * L * r := by
    linarith only [hop, eight_Lr_add_13_le (d := d) (n := n) (L := L) (r := r)
      (by linarith only [hL]) rfl (by linarith only [(h56.trans_lt hgtU).le, hθ_lt1])]
  have hloss : signLoss (pcaEstimator 1 (stepCBlockCount n 1) δB (gaussianMarkovSample θ sz)) θ ≤
      70 * L * r + 45 * L * ((1 / ‖θ‖) * r) :=
    ((pcaEstimator_one_err_of_opNorm hd (δhat := δB) (gaussianMarkovSample θ sz) hS1').2
      (norm_ne_zero_iff.mp hθ_pos.ne')).trans_eq (by field_simp [hθ_pos.ne']; ring)
  have hsd_r : r ≤ 6 * Real.sqrt (δ * d / n) :=
    (Real.sqrt_le_sqrt (by nlinarith [h36.le, show 0 ≤ (d : ℝ) / n by positivity,
      show δ * ((d : ℝ) / n) = δ * d / n by ring] : (d : ℝ) / n ≤ 36 * (δ * d / n))).trans_eq
      (by rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)])
  have hL0 : 0 ≤ L := by linarith only [hL]
  have h1 := mul_le_mul_of_nonneg_left hrT (by positivity : 0 ≤ 70 * L)
  have h2 := mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left hsd_r
    (by positivity : 0 ≤ 1 / ‖θ‖)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hsdT (by norm_num : (0 : ℝ) ≤ 6))) (by positivity : 0 ≤ 45 * L)
  linarith [hloss, h1, h2, mul_nonneg hL0 (thm6TargetRate_nonneg (norm_nonneg θ) : 0 ≤ T)]

private lemma stageC_error_gt_one_le {n d : ℕ} {lamθ lamδ δ δB : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hL : 1 ≤ Real.log n) {θ : EuclideanSpace ℝ (Fin d)}
    (h56 : 56 * Real.sqrt ((d : ℝ) / n) ≤
      (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)))
    (hgtU : (8 / 5 : ℝ) * (lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4)) < ‖θ‖)
    (hδB_err : |δB - δ| ≤ 187 * (Real.log n / ‖θ‖ ^ 2) * Real.sqrt ((d : ℝ) / n))
    (hk2 : 2 ≤ stepCBlockLen n δB) (hδB0 : 0 < δB) (hδB1 : δB ≤ 1)
    (hlo_k : 1 / (36 * δ) ≤ (stepCBlockLen n δB : ℝ))
    (hhi_k : (stepCBlockLen n δB : ℝ) ≤ 5 / (72 * δ))
    (h8δk : 8 * δ * (stepCBlockLen n δB : ℝ) ≤ 1)
    (h8δBk : 8 * δB * (stepCBlockLen n δB : ℝ) ≤ 1)
    (hrT : Real.sqrt ((d : ℝ) / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖)
    (hsdT : (1 / ‖θ‖) * Real.sqrt (δ * d / n) ≤ thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖)
    {sz : (Fin (stepCBlockLen n δB * stepCBlockCount n (stepCBlockLen n δB) + 1) → Bool) ×
      (Fin (stepCBlockLen n δB * stepCBlockCount n (stepCBlockLen n δB)) →
        EuclideanSpace ℝ (Fin d))}
    (hsz : sz ∈ empiricalGoodEvent d (stepCBlockLen n δB)
      (stepCBlockCount n (stepCBlockLen n δB)) δ) :
    signLoss (pcaEstimator (stepCBlockLen n δB) (stepCBlockCount n (stepCBlockLen n δB)) δB
        (gaussianMarkovSample θ sz)) θ ≤
      9100 * Real.log n * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ +
      52 * (Real.log n * (1 / (δ * ‖θ‖)) * Real.sqrt ((d : ℝ) / n)) +
      14 * (if Real.sqrt (δ * d) < ‖θ‖ then
        Real.log n * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0) := by
  set k := stepCBlockLen n δB; set ℓ := stepCBlockCount n k
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set T := thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖
  have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (by positivity) (h56.trans_lt hgtU)
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
  have hkl_le : (k : ℝ) * ℓ ≤ n := by exact_mod_cast stepCBlockLen_mul_stepCBlockCount_le n δB
  have hn_half : (n : ℝ) / 2 ≤ (k : ℝ) * ℓ := by
    have : (n : ℝ) < 2 * ((k : ℝ) * ℓ) := by
      exact_mod_cast lt_two_mul_stepCBlockLen_mul_stepCBlockCount (n := n) (by omega) δB
    linarith only [this]
  have hℓ_pos : 1 ≤ ℓ := one_le_stepCBlockCount (by omega) δB
  have hkl3 : 3 ≤ k * ℓ := by
    have h1 : (32 : ℝ) ≤ n := by exact_mod_cast hn
    exact_mod_cast (by push_cast; linarith only [hn_half, h1] : ((3 : ℕ) : ℝ) ≤ ((k * ℓ : ℕ) : ℝ))
  have hmain := signLoss_pcaEstimator_mismatched_le_of_empiricalGoodEvent (by omega) hd hkl3
    hδ_pos.le (by linarith only [hδ1]) hδB0.le hδB1 h8δk h8δBk
    (norm_ne_zero_iff.mp hθ_pos.ne') hsz
  have hlog_le : Real.log ((k : ℝ) * ℓ) ≤ L :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos (by omega) hℓ_pos) hkl_le
  have hT0 : 0 ≤ T := thm6TargetRate_nonneg (norm_nonneg θ)
  have hL0 : 0 ≤ L := by linarith only [hL]
  have hdn0 : 0 ≤ (d : ℝ) / n := by positivity
  have hterm1 : Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) ≤
      (1 / 10 : ℝ) * Real.sqrt (1 / (δ * n)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsq : δ * (k : ℝ) ^ 2 ≤ (25 / 5184 : ℝ) / δ :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hhi_k 2)
        hδ_pos.le).trans_eq (by field_simp [hδ_pos.ne']; norm_num)
    have hdiv : δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ) ≤ (1 / 100 : ℝ) * (1 / (δ * n)) :=
      (div_le_div₀ (by positivity) hsq (by positivity) hn_half).trans (by
        rw [div_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hδ_pos, hn_pos])
    exact (Real.sqrt_le_sqrt hdiv).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hterm2 : Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) ≤ (3 / 2 : ℝ) * r := by
    have hle : (d : ℝ) / ((k : ℝ) * ℓ) ≤ (9 / 4 : ℝ) * ((d : ℝ) / n) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hn_half).trans (by
        rw [div_div_eq_mul_div, show (d : ℝ) * 2 / n = 2 * ((d : ℝ) / n) by ring]
        linarith only [hdn0])
    exact (Real.sqrt_le_sqrt hle).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hterm3 : Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ * k)) ≤ 9 * Real.sqrt (δ * d / n) := by
    have hden : (n : ℝ) / (72 * δ) ≤ (k : ℝ) * ℓ * k :=
      (mul_le_mul hn_half hlo_k (by positivity) (by positivity)).trans_eq' (by ring)
    have hle : (d : ℝ) / ((k : ℝ) * ℓ * k) ≤ 81 * (δ * d / n) :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hden).trans (by
        rw [div_div_eq_mul_div, show (d : ℝ) * (72 * δ) / n = 72 * (δ * d / n) by ring]
        linarith only [show 0 ≤ δ * d / n by positivity])
    exact (Real.sqrt_le_sqrt hle).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show (81 : ℝ) = 9 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)])
  have hterm4 : 10 * (d : ℝ) / ((k : ℝ) * ℓ) / ‖θ‖ ≤ (1 / 2 : ℝ) * r := by
    refine (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      hn_half).trans_eq (by ring : 10 * (d : ℝ) / ((n : ℝ) / 2) = 20 * ((d : ℝ) / n)))
      hθ_pos.le).trans ?_
    rw [show (d : ℝ) / n = r ^ 2 from (Real.sq_sqrt hdn0).symm, div_le_iff₀ hθ_pos]
    nlinarith only [(h56.trans_lt hgtU).le, Real.sqrt_nonneg ((d : ℝ) / n)]
  have hpsi_bd : psiRate d k ℓ δ ‖θ‖ / ‖θ‖ ≤
      (1 / 5 : ℝ) * ‖θ‖ * Real.sqrt (1 / (δ * n)) + 121 * T := by
    rw [psiRate_def, add_div, add_div, add_div]
    have h1 : 2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) * ‖θ‖ ^ 2 / ‖θ‖ ≤
        (1 / 5 : ℝ) * ‖θ‖ * Real.sqrt (1 / (δ * n)) :=
      ((mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 2 * ‖θ‖)).trans_eq
        (by ring)).trans_eq' (by field_simp [hθ_pos.ne'])
    have h2 : 2 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) * ‖θ‖ / ‖θ‖ ≤ 3 * T := by
      rw [mul_div_cancel_right₀ _ hθ_pos.ne']; linarith only [hterm2, hrT]
    have hm := mul_le_mul_of_nonneg_left hterm3 (by positivity : 0 ≤ 13 / ‖θ‖)
    linarith only [h1, h2, hm, hsdT, hterm4, hrT, hT0,
      show (13 / ‖θ‖) * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ * k)) =
        13 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ * k)) / ‖θ‖ by ring,
      show (13 / ‖θ‖) * (9 * Real.sqrt (δ * d / n)) = 117 * ((1 / ‖θ‖) * Real.sqrt (δ * d / n))
        by ring]
  have h70 : 70 * Real.log ((k : ℝ) * ℓ) * (psiRate d k ℓ δ ‖θ‖ / ‖θ‖) ≤
      9100 * L * T + 14 * (if Real.sqrt (δ * d) < ‖θ‖ then
        L * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0) := by
    have h_mul := mul_le_mul (mul_le_mul_of_nonneg_left hlog_le (by norm_num : 0 ≤ (70 : ℝ)))
      hpsi_bd (div_nonneg (psiRate_nonneg (norm_nonneg θ)) hθ_pos.le) (by positivity)
    have h_ex : 14 * L * ‖θ‖ * Real.sqrt (1 / (δ * n)) ≤ 14 * L * T +
        14 * (if Real.sqrt (δ * d) < ‖θ‖ then L * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0) := by
      split_ifs with hsd
      · linarith only [mul_nonneg hL0 hT0]
      · have hsd_r : ‖θ‖ * Real.sqrt (1 / (δ * n)) ≤ r :=
          (mul_le_mul_of_nonneg_right (not_lt.mp hsd) (Real.sqrt_nonneg _)).trans_eq (by
            rw [← Real.sqrt_mul (by positivity : 0 ≤ δ * d)]; congr 1; field_simp [hδ_pos.ne'])
        nlinarith only [hL0, hsd_r, mul_le_mul_of_nonneg_left hrT hL0]
    linarith only [h_mul, h_ex, mul_nonneg hL0 hT0,
      show 70 * L * ((1 / 5 : ℝ) * ‖θ‖ * Real.sqrt (1 / (δ * n)) + 121 * T) =
        14 * L * ‖θ‖ * Real.sqrt (1 / (δ * n)) + 8470 * L * T by ring]
  have hmis : 2 * |gainSecondMoment k δ - gainSecondMoment k δB| * ‖θ‖ ≤
      52 * (L * (1 / (δ * ‖θ‖)) * r) := by
    have hlip := abs_gainSecondMoment_sub_le_two_mul (by omega : 0 < k) hδ_pos.le
      (by linarith only [hδ1]) hδB0.le hδB1
    have h1 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hhi_k zero_le_two) (abs_sub_comm δB δ ▸ hδB_err) (abs_nonneg _)
      (by positivity))) zero_le_two) hθ_pos.le).trans_eq
      (show 2 * (2 * (5 / (72 * δ)) * (187 * (L / ‖θ‖ ^ 2) * r)) * ‖θ‖ =
        (935 / 18 : ℝ) * (L * (1 / (δ * ‖θ‖)) * r) by
        field_simp [hδ_pos.ne', hθ_pos.ne']; ring)
    linarith only [h1, show 0 ≤ L * (1 / (δ * ‖θ‖)) * r by positivity]
  linarith only [hmain, h70, hmis, show 70 * Real.log (↑k * ↑ℓ) * psiRate d k ℓ δ ‖θ‖ / ‖θ‖ =
    70 * Real.log (↑k * ↑ℓ) * (psiRate d k ℓ δ ‖θ‖ / ‖θ‖) by ring]

private abbrev StageQ (n d : ℕ) :=
  ((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) × (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d))) ×
    (Fin n → EuclideanSpace ℝ (Fin d))

private noncomputable def stageCEstFn {n d : ℕ} (cB lamθ lamδ u r L : ℝ) (q : StageQ n d) :
    EuclideanSpace ℝ (Fin d) :=
  let θA := pcaEstimator 1 n (1 / 2) q.1.1; let δB := flipEstimator (n / 2) θA q.1.2
  if ‖θA‖ ≤ u then 0 else if (1 / 2 : ℝ) ≤ ‖θA‖ then θA
  else if δB ≤ cB * lamδ * lamθ * (L / ‖θA‖ ^ 2) * r then θA
  else stepCEstimatorRaw δB q.2

private lemma measurable_stageCEstFn (n d : ℕ) (cB lamθ lamδ u r L : ℝ) :
    Measurable (stageCEstFn (n := n) (d := d) cB lamθ lamδ u r L) := by
  have hθA : Measurable (fun q : StageQ n d ↦ pcaEstimator 1 n (1 / 2) q.1.1) :=
    Measurable.comp (g := pcaEstimator 1 n (1 / 2)) (f := fun q : StageQ n d ↦ q.1.1)
      (measurable_pcaEstimator (1 / 2))
      (Measurable.comp (g := Prod.fst) (f := (Prod.fst : StageQ n d → _))
        measurable_fst measurable_fst)
  have hδB : Measurable (fun q : StageQ n d ↦
      flipEstimator (n / 2) (pcaEstimator 1 n (1 / 2) q.1.1) q.1.2) :=
    Measurable.comp (g := fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) ↦
      flipEstimator (n / 2) (pcaEstimator 1 n (1 / 2) p.1) p.2)
      (f := (Prod.fst : StageQ n d → _)) (measurable_stageB_pair n d) measurable_fst
  exact measurable_threeStage_ite u hθA hδB
    ((measurable_const.mul (measurable_const.div (hθA.norm.pow_const 2))).mul measurable_const)
    (measurable_stepCEstimatorRaw_comp n d hδB measurable_snd)

private lemma prob_univ_ge_one_sub {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {S : Set E} {p : ℝ} (hp : 0 ≤ p) (hS : ∀ x, x ∈ S) :
    1 - p ≤ μ.real S := by rw [Set.eq_univ_iff_forall.mpr hS, probReal_univ]; linarith only [hp]

/-- Honest high-probability error bound for `unknownFlipEstimatorWith` making explicit the
Step-C gain-mismatch bias, Step-C `‖θ‖ > √(δ d)` variance, and literal Step-B threshold excess
terms. -/
theorem unknownFlipEstimatorWith_mismatch_highProb_le {n d : ℕ} {cB lamθ lamδ δ : ℝ}
    (hn : 32 ≤ n) (hd : 1 ≤ d) (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hcB : 64 ≤ cB) (hlamθ : 35 ≤ lamθ) (hlamδ : 1 ≤ lamδ)
    (hdim : (d : ℝ) ≤ (n : ℝ) / max (4 * lamθ ^ 2 * Real.log n ^ 2) 16)
    (θ : EuclideanSpace ℝ (Fin d)) :
    1 - 24 / (n : ℝ) ≤
      (gaussianMarkovMeasure (3 * n) d δ θ).real
        {X | signLoss (unknownFlipEstimatorWith cB lamθ lamδ X) θ ≤
          9100 * Real.log n * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ +
          52 * (if lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θ‖ ∧ ‖θ‖ < 1 then
            Real.log n * (1 / (δ * ‖θ‖)) * Real.sqrt ((d : ℝ) / n) else 0) +
          14 * (if Real.sqrt (δ * d) < ‖θ‖ ∧
              lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) < ‖θ‖ ∧ ‖θ‖ < 1 then
            Real.log n * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0) +
          234 * (if 1 < ‖θ‖ ∧ ‖θ‖ ≤ Real.sqrt (24 * lamδ * lamθ * Real.log n) *
              ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then
            Real.log n * Real.sqrt ((d : ℝ) / n) else 0) +
          134 * (if Real.sqrt (24 * lamδ * lamθ * Real.log n) *
                ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < ‖θ‖ ∧
              ‖θ‖ ≤ Real.sqrt ((3 / 2 : ℝ) * cB * lamδ * lamθ * Real.log n) *
                ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then
            Real.log n * (1 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) else 0)} := by
  set L := Real.log n; set r := Real.sqrt ((d : ℝ) / n)
  set U := lamθ * L * ((d : ℝ) / n) ^ ((1 : ℝ) / 4); set u2 := 2 * U
  have hu2 : u2 = 2 * lamθ * Real.log n * ((d : ℝ) / n) ^ ((1 : ℝ) / 4) := by
    simp only [u2, U, L]; ring
  set t1 : ℝ := if U < ‖θ‖ ∧ ‖θ‖ < 1 then L * (1 / (δ * ‖θ‖)) * r else 0
  set t2 : ℝ := if Real.sqrt (δ * d) < ‖θ‖ ∧ U < ‖θ‖ ∧ ‖θ‖ < 1 then
    L * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0
  set t3 : ℝ := if 1 < ‖θ‖ ∧ ‖θ‖ ≤ Real.sqrt (24 * lamδ * lamθ * L) *
    ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then L * r else 0
  set t4 : ℝ := if Real.sqrt (24 * lamδ * lamθ * L) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) < ‖θ‖ ∧
    ‖θ‖ ≤ Real.sqrt ((3 / 2 : ℝ) * cB * lamδ * lamθ * L) *
      ((d : ℝ) / (δ ^ 2 * n)) ^ ((1 : ℝ) / 4) then L * (1 / ‖θ‖) * r else 0
  set B_err : ℝ := 9100 * L * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ +
    52 * t1 + 14 * t2 + 234 * t3 + 134 * t4
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hδ_pos : 0 < δ := (by positivity : (0 : ℝ) < 1 / n).trans_le hδ_low
  have ⟨hb1, hb2, hb3, hb4⟩ : 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 := by
    dsimp [t1, t2, t3, t4]; refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs <;> positivity
  let θAfn := pcaEstimator (d := d) 1 n (1 / 2)
  let δBfn : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ flipEstimator (n / 2) (θAfn p.1) p.2
  let S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) :=
    {x₁ | ‖empBlockCov 1 n x₁ - popBlockCov 1 δ θ‖ ≤
      14 * L * r * ‖θ‖ + 8 * L * r + 13 * L * d / n}
  let S₂ : Set ((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d))) :=
    {p | ‖θAfn p.1‖ ≤ u2 ∨ (1 / 2 : ℝ) ≤ ‖θAfn p.1‖ ∨
      |δBfn p - δ| ≤ |‖θ‖ ^ 2 - ‖θAfn p.1‖ ^ 2| / ‖θAfn p.1‖ ^ 2 +
        112 * (Real.log (2 * ↑(n / 2)) / ‖θAfn p.1‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * ↑(n / 2)))}
  let S₃ : Set (StageQ n d) := {q | signLoss (stageCEstFn cB lamθ lamδ u2 r L q) θ ≤ B_err}
  have hS₁_meas : MeasurableSet S₁ :=
    measurableSet_le ((measurable_empBlockCov.sub measurable_const).norm) measurable_const
  have hS₂_meas : MeasurableSet S₂ := by
    have hnorm : Measurable (fun p : (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
        (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)) ↦ ‖θAfn p.1‖) :=
      (measurable_pcaEstimator (1 / 2)).norm.comp measurable_fst
    have hsq := hnorm.pow_const 2
    exact (measurableSet_le hnorm measurable_const).union ((measurableSet_le measurable_const
      hnorm).union (measurableSet_le (continuous_abs.measurable.comp
        ((measurable_stageB_pair n d).sub measurable_const))
        (((continuous_abs.measurable.comp (measurable_const.sub hsq)).div hsq).add
          ((measurable_const.mul (measurable_const.div hsq)).mul measurable_const))))
  have hS₃_meas : MeasurableSet S₃ := measurableSet_le
    (Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin d) × _ ↦ signLoss p.1 p.2)
      (f := fun q ↦ (stageCEstFn cB lamθ lamδ u2 r L q, θ)) (measurable_signLoss (d := d))
      ((measurable_stageCEstFn n d cB lamθ lamδ u2 r L).prodMk measurable_const)) measurable_const
  have h₁ : 1 - 5 / (n : ℝ) ≤ (gaussianMarkovMeasure (1 * n) d δ θ).real S₁ := by
    have hgood := one_sub_div_le_measureReal_empiricalGoodEvent (d := d) (k := 1) (ℓ := n)
      Nat.one_pos (by omega) hd (by omega) (by simpa using hδ_low) (by linarith only [hδ1])
    rw [Nat.cast_one, one_mul] at hgood
    rw [gaussianMarkovMeasure_def, Measure.real_def,
      Measure.map_apply (measurable_gaussianMarkovSample θ) hS₁_meas, ← Measure.real_def]
    exact hgood.trans (measureReal_mono (fun sz hsz ↦
      opNorm_empBlockCov_one_sub_le_of_empiricalGoodEvent (show 3 ≤ 1 * n by omega) δ θ hsz)
      (measure_ne_top _ _))
  have h₂_neg : ∀ x₁ ∈ S₁, ∀ x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d),
      (x₁, -x₂) ∈ S₂ ↔ (x₁, x₂) ∈ S₂ := fun _ _ _ ↦ by
    simp only [S₂, Set.mem_ofPred_eq, δBfn, flipEstimator_neg]
  have h₂ : ∀ x₁ ∈ S₁, 1 - 9 / (n : ℝ) ≤
      (gaussianMarkovMeasure (2 * (n / 2)) d δ θ).real {x₂ | (x₁, x₂) ∈ S₂} := by
    intro x₁ _; by_cases hlow : ‖θAfn x₁‖ ≤ u2 ∨ (1 / 2 : ℝ) ≤ ‖θAfn x₁‖
    · exact prob_univ_ge_one_sub _ (by positivity) fun x₂ ↦ by
        simp only [S₂, Set.mem_ofPred_eq]; rcases hlow with h | h <;> tauto
    · push Not at hlow
      have hthm3 := thm3_flip_estimation_error_simplified (d := d) (m := n / 2) (by omega) θ
        (norm_ne_zero_iff.mp (lt_of_le_of_lt (by positivity) hlow.1).ne')
        (by linarith only [hlow.2]) hδ0 (by linarith only [hδ1])
      have h89 : 8 / (2 * ↑(n / 2) : ℝ) ≤ 9 / (n : ℝ) := by
        have h1 : (n : ℝ) ≤ 2 * ↑(n / 2) + 1 := by exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
        have h2 : (32 : ℝ) ≤ 2 * ↑(n / 2) := by exact_mod_cast (by omega : 32 ≤ 2 * (n / 2))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h1, h2]
      exact (by linarith only [hthm3, h89] : 1 - 9 / (n : ℝ) ≤ _).trans
        (measureReal_mono (fun _ hx₂ ↦ Or.inr (Or.inr hx₂)) (measure_ne_top _ _))
  have h₃_neg : ∀ x₁ ∈ S₁, ∀ x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d), (x₁, x₂) ∈ S₂ →
      ∀ x₃ : Fin n → EuclideanSpace ℝ (Fin d), ((x₁, x₂), -x₃) ∈ S₃ ↔ ((x₁, x₂), x₃) ∈ S₃ :=
    fun _ _ _ _ _ ↦ by simp only [S₃, Set.mem_ofPred_eq, stageCEstFn, stepCEstimatorRaw_neg]
  have h₃ : ∀ x₁ ∈ S₁, ∀ x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d), (x₁, x₂) ∈ S₂ →
      1 - 10 / (n : ℝ) ≤ (gaussianMarkovMeasure n d δ θ).real {x₃ | ((x₁, x₂), x₃) ∈ S₃} := by
    intro x₁ hx₁ x₂ hx₂
    rcases stageA_bounds hn hd hlamθ hdim θ x₁ hx₁ with ⟨⟨hdn, hL, h56, hLrU⟩, hA_le, hA_gt⟩
    by_cases hU : ‖θAfn x₁‖ ≤ u2
    · refine prob_univ_ge_one_sub _ (by positivity) fun x₃ ↦ ?_
      dsimp only [S₃, Set.mem_ofPred_eq, stageCEstFn]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hU h, signLoss_zero_left]
      have h9100 : ‖θ‖ ≤ 9100 * L * thm6TargetRate n d δ (3 * lamθ) lamδ ‖θ‖ := by
        rw [thm6TargetRate_eq_self ((hA_le hU).trans_eq (by ring))]
        nlinarith only [hL, norm_nonneg θ]
      dsimp only [B_err]; linarith only [h9100, hb1, hb2, hb3, hb4]
    · have hgtU : 2 * U < ‖θAfn x₁‖ := not_le.mp hU
      have hθA_pos : 0 < ‖θAfn x₁‖ := lt_of_le_of_lt (by positivity) hgtU
      have ⟨hθ_gt, hlo, hhi, hΔ, hloss⟩ := hA_gt hgtU
      have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt (by positivity) hθ_gt
      by_cases hhalf : (1 / 2 : ℝ) ≤ ‖θAfn x₁‖
      · have hEarly := stageAB_earlyExit_le hn hdn hδ_pos hδ1 hcB hlamθ hlamδ hL h56 hLrU
          hθ_gt hlo hhi hloss (Or.inl hhalf)
        refine prob_univ_ge_one_sub _ (by positivity) fun x₃ ↦ ?_
        dsimp only [S₃, Set.mem_ofPred_eq, stageCEstFn]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, ite_eq_left_iff.mpr fun h ↦ absurd hhalf h]
        dsimp only [B_err, t3, t4, L, r]; linarith only [hEarly, hb1, hb2]
      · have hlt_half : ‖θAfn x₁‖ < 1 / 2 := not_le.mp hhalf
        have hS2 : |δBfn (x₁, x₂) - δ| ≤ |‖θ‖ ^ 2 - ‖θAfn x₁‖ ^ 2| / ‖θAfn x₁‖ ^ 2 +
            112 * (Real.log (2 * ↑(n / 2)) / ‖θAfn x₁‖ ^ 2) *
              Real.sqrt ((d : ℝ) / (2 * ↑(n / 2))) := by
          rcases hx₂ with h | h | h <;> [exact absurd h hU; exact absurd h hhalf; exact h]
        have ⟨hθ_lt1, hδB_err⟩ := stageB_delta_err_le hn hlt_half hθ_pos hlo hΔ hS2
        by_cases hthr : δBfn (x₁, x₂) ≤ cB * lamδ * lamθ * (L / ‖θAfn x₁‖ ^ 2) * r
        · have hEarly := stageAB_earlyExit_le hn hdn hδ_pos hδ1 hcB hlamθ hlamδ hL h56 hLrU
            hθ_gt hlo hhi hloss (Or.inr ⟨hlt_half, δBfn (x₁, x₂), hthr, hθ_lt1, hδB_err⟩)
          refine prob_univ_ge_one_sub _ (by positivity) fun x₃ ↦ ?_
          dsimp only [S₃, Set.mem_ofPred_eq, stageCEstFn]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, ite_eq_right_iff.mpr fun h ↦
            absurd h hhalf, ite_eq_left_iff.mpr fun h ↦ absurd hthr h]
          dsimp only [B_err, t3, t4, L, r]; linarith only [hEarly, hb1, hb2]
        · have hestC (x₃ : Fin n → EuclideanSpace ℝ (Fin d)) :
              stageCEstFn cB lamθ lamδ u2 r L ((x₁, x₂), x₃) =
                stepCEstimatorRaw (δBfn (x₁, x₂)) x₃ := by
            dsimp only [stageCEstFn]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hU, ite_eq_right_iff.mpr fun h ↦
              absurd h hhalf, ite_eq_right_iff.mpr fun h ↦ absurd h hthr]
          have hU_lt : U < ‖θ‖ := by linarith only [hθ_gt, show 0 ≤ U by positivity]
          have ⟨hδB0, hδB1, _, _, h36_fn, hk_bds⟩ := stageC_deltaB_bounds hn hδ_low hδ1 hcB
            hlamθ hlamδ hL hθA_pos hhi hδB_err (not_le.mp hthr)
          have ⟨hrT, hsdT⟩ :=
            r_and_inv_le_thm6TargetRate hn hd hδ_pos hδ1 hlamθ hlamδ hL hdim hθ_lt1 hU_lt
          have hmeas_sl (k ℓ) : Measurable (fun y : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
                signLoss (pcaEstimator k ℓ (δBfn (x₁, x₂)) y) θ) :=
            Measurable.comp (g := fun p : EuclideanSpace ℝ (Fin d) × _ ↦ signLoss p.1 p.2)
              (f := fun y ↦ (pcaEstimator k ℓ (δBfn (x₁, x₂)) y, θ))
              (measurable_signLoss (d := d)) ((measurable_pcaEstimator _).prodMk measurable_const)
          by_cases hk1 : stepCBlockLen n (δBfn (x₁, x₂)) = 1
          · let ℓ₁ := stepCBlockCount n 1
            have hℓ1 : ℓ₁ = n := by rw [show ℓ₁ = stepCBlockCount n 1 from rfl,
              stepCBlockCount_def, Nat.div_one]
            have hpre_eq : {x₃ : Fin n → EuclideanSpace ℝ (Fin d) | signLoss (pcaEstimator 1 ℓ₁
                (δBfn (x₁, x₂)) (fun j ↦ x₃ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by omega)⟩)) θ ≤
                B_err} = {x₃ | ((x₁, x₂), x₃) ∈ S₃} := by
              ext x₃; simp only [Set.mem_ofPred_eq, S₃, hestC x₃,
                stepCEstimatorRaw_eq_one (by omega) hk1 x₃]; rfl
            rw [← hpre_eq]
            exact prob_prefix_goodEvent_le Nat.one_pos (by omega) hd hn (by omega) (by omega)
              hδ_low hδ1 θ _ (hmeas_sl 1 ℓ₁) B_err fun sz hsz ↦ by
                have h1 := stageC_error_one_le (δBfn (x₁, x₂)) hn hd hL (h36_fn hk1) hθ_lt1 h56
                  hθ_gt hrT hsdT hsz
                dsimp only [B_err, L]; linarith only [h1, hb1, hb2, hb3, hb4]
          · set kC := stepCBlockLen n (δBfn (x₁, x₂)); set ℓC := stepCBlockCount n kC
            have hk2 : 2 ≤ kC := lt_of_le_of_ne (one_le_stepCBlockLen n _) (Ne.symm hk1)
            have ⟨hlo_k, hhi_k, h8δk, h8δBk⟩ := hk_bds hk2
            have hkℓ_le := stepCBlockLen_mul_stepCBlockCount_le n (δBfn (x₁, x₂))
            have hpre_eq : {x₃ : Fin n → EuclideanSpace ℝ (Fin d) | signLoss (pcaEstimator kC ℓC
                (δBfn (x₁, x₂)) (fun j ↦ x₃ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkℓ_le⟩)) θ ≤
                B_err} = {x₃ | ((x₁, x₂), x₃) ∈ S₃} := by
              ext x₃; simp only [Set.mem_ofPred_eq, S₃, hestC x₃,
                stepCEstimatorRaw_eq_pcaEstimator]; rfl
            rw [← hpre_eq]
            exact prob_prefix_goodEvent_le (by omega) (one_le_stepCBlockCount (by omega) _) hd hn
              hkℓ_le (lt_two_mul_stepCBlockLen_mul_stepCBlockCount (n := n) (by omega) _)
              hδ_low hδ1 θ _ (hmeas_sl kC ℓC) B_err fun sz hsz ↦ by
                have h1 := stageC_error_gt_one_le hn hd hδ_low hδ1 hL h56 hθ_gt hδB_err hk2
                  hδB0 hδB1 hlo_k hhi_k h8δk h8δBk hrT hsdT hsz
                have hb1_eq : t1 = L * (1 / (δ * ‖θ‖)) * r :=
                  ite_eq_left_iff.mpr fun h ↦ absurd ⟨hU_lt, hθ_lt1⟩ h
                have hb2_eq : t2 = if Real.sqrt (δ * d) < ‖θ‖ then
                    L * ‖θ‖ * Real.sqrt (1 / (δ * n)) else 0 := by
                  dsimp [t2]; simp [hU_lt, hθ_lt1]
                dsimp only [B_err, L]; rw [hb1_eq, hb2_eq]; linarith only [h1, hb3, hb4]
  have hsplit := threeStage_signInvariant_prob_sub_le θ hS₁_meas hS₂_meas hS₃_meas
    (by positivity) (by positivity) (by positivity) h₁ h₂_neg h₂ h₃_neg h₃
  refine (le_of_eq_of_le (by ring) hsplit).trans (measureReal_mono (fun X hX ↦ ?_)
    (measure_ne_top _ _))
  have hX3 := hX.2.2
  dsimp only [Set.mem_ofPred_eq, S₃, stageCEstFn, u2, U, L, r, t1, t2, t3, t4, B_err] at hX3 ⊢
  rw [unknownFlipEstimatorWith_eq_stepCEstimatorRaw, ← hu2]; exact hX3

end PositiveBounds

end Papers.arxiv_2206_02455
