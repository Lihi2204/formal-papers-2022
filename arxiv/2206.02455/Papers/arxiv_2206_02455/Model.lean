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

public import PaperLib.Probability.SpikedSampleCovariance.Concentration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Binary Markov Sign Chain, Gaussian-Markov Observation Model, and Block PCA Carriers

Core probabilistic, decision-theoretic, spectral, and block-statistic definitions and foundational
lemmas for *Mean Estimation in High-Dimensional Binary Markov Gaussian Mixture Models*
(`arXiv:2206.02455`):

1. **Homogeneous binary symmetric Markov chain**: `signVal`, the innovation measure
   `markovInnovationMeasure`, and the chain law `markovSignMeasure` on `Fin (n + 1) → Bool`, with
   exact singleton path probabilities, tail marginalization, single-site uniformity, sign-negation
   invariance, shift stationarity, adjacent correlation `markovCorr`, and pairwise moments.
2. **Gaussian-Markov observation models**: standard Gaussian noise `stdGaussianNoiseMeasure`, joint
   latent-and-noise measure `gaussianMarkovJointMeasure`, sample map `gaussianMarkovSample`,
   marginal observation law `gaussianMarkovMeasure`, and the 1D projections
   `oneDimMarkovJointMeasure` and `oneDimMarkovMeasure` together with rotational invariance.
3. **Sign-ambiguous loss and minimax rates**: `signLoss`, triangle/norm/direction bounds,
   minimax risk `localMinimaxERisk` and `localMinimaxRisk` over randomized Markov kernels and
   deterministic estimators `detLocalMinimaxRisk`, `globalMinimaxRisk`, and rate `betaRate`.
   (Block averages, spectral estimators, correlation estimators, and Lemma 6 live in
   `Papers.arxiv_2206_02455.Spectral`.)

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Eq. `\eqref{eq: Markov sign model}`: `signVal`, `markovInnovationMeasure`,
    `markovSignMeasure`, `markovCorr`.
  - Eq. `\eqref{eq: Gaussian Markov model}` and `\eqref{eq: model for estimating delta given
    known theta_star}`: `gaussianMarkovJointMeasure`, `gaussianMarkovSample`,
    `gaussianMarkovMeasure`, `oneDimMarkovJointMeasure`, `oneDimMarkovMeasure`.
  - Eq. `\eqref{eq: loss function for means}` and Section 1.1: `signLoss`,
    `localMinimaxERisk`, `localMinimaxRisk`, `detLocalMinimaxRisk`, `globalMinimaxRisk`,
    `betaRate`.

## Formalization Notes

None for the definitions formalized in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. Binary Signs and Homogeneous Binary Symmetric Markov Chain -/

section MarkovSigns

/-- Real sign `±1` associated to a Boolean value (`true ↦ 1`, `false ↦ -1`). -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_def (b : Bool) : signVal b = if b then 1 else -1 := rfl

@[simp, grind =] lemma signVal_true : signVal true = 1 := rfl
@[simp, grind =] lemma signVal_false : signVal false = -1 := rfl

@[simp] lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num

lemma norm_signVal (b : Bool) : ‖signVal b‖ = 1 := by
  rw [Real.norm_eq_abs, abs_signVal]

@[simp] lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num

@[simp] lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num

@[simp] lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> norm_num

@[simp] lemma signVal_xor (s f : Bool) :
    signVal (xor s f) = signVal s * (-signVal f) := by
  cases s <;> cases f <;> norm_num

lemma signVal_beq (a b : Bool) :
    signVal (a == b) = signVal a * signVal b := by
  cases a <;> cases b <;> norm_num

lemma measurable_signVal : Measurable signVal := .of_discrete

/-- Markov correlation parameter `ρ = 1 - 2 * δ`. -/
def markovCorr (δ : ℝ) : ℝ := 1 - 2 * δ

lemma markovCorr_def (δ : ℝ) : markovCorr δ = 1 - 2 * δ := rfl

lemma abs_markovCorr_le_one {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    |markovCorr δ| ≤ 1 := by
  rw [markovCorr_def, abs_le]; constructor <;> linarith

lemma markovCorr_nonneg {δ : ℝ} (h1 : δ ≤ 1 / 2) : 0 ≤ markovCorr δ := by
  rw [markovCorr_def]; linarith

/-- Clamp a real parameter into the closed unit interval `[0, 1]`. -/
noncomputable def unitClamped (p : ℝ) : unitInterval :=
  ⟨min (max p 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

private lemma unitClamped_coe {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((unitClamped p : unitInterval) : ℝ) = p := by
  simp [unitClamped, max_eq_left hp0, min_eq_left hp1]

/-- Bernoulli distribution on `Bool` putting mass `p` (clamped to `[0, 1]`) on `true` and
`1 - p` on `false`. -/
noncomputable def boolBernoulli (p : ℝ) : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false (unitClamped p)

instance isProbabilityMeasure_boolBernoulli (p : ℝ) :
    IsProbabilityMeasure (boolBernoulli p) := by
  dsimp [boolBernoulli]; infer_instance

private lemma boolBernoulli_singleton_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p) {true} = ENNReal.ofReal p := by
  rw [boolBernoulli, bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide)]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitClamped_coe hp0 hp1]

private lemma boolBernoulli_singleton_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p) {false} = ENNReal.ofReal (1 - p) := by
  rw [boolBernoulli, bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by decide) (Set.mem_singleton false)]
  rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    unitClamped_coe hp0 hp1]

private lemma boolBernoulli_real_singleton_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {true} = p := by
  rw [Measure.real, boolBernoulli_singleton_true hp0 hp1, ENNReal.toReal_ofReal hp0]

private lemma boolBernoulli_real_singleton_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {false} = 1 - p := by
  rw [Measure.real, boolBernoulli_singleton_false hp0 hp1, ENNReal.toReal_ofReal (by linarith)]

private lemma integral_boolBernoulli_signVal {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∫ b, (-signVal b) ∂(boolBernoulli δ) = markovCorr δ := by
  have hi : Integrable (fun b ↦ -signVal b) (boolBernoulli δ) := by
    rw [boolBernoulli]
    exact integrable_bernoulliMeasure _ _ _ _
  have huniv : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
  have hdisj : Disjoint ({true} : Set Bool) {false} := Set.disjoint_singleton.mpr (by decide)
  rw [← setIntegral_univ, huniv, setIntegral_union hdisj
    (measurableSet_singleton _) hi.integrableOn hi.integrableOn]
  simp only [integral_singleton, smul_eq_mul, signVal_true, signVal_false, neg_neg,
    boolBernoulli_real_singleton_true h0 h1, boolBernoulli_real_singleton_false h0 h1]
  rw [markovCorr_def]; ring

private lemma boolBernoulli_half_map_not :
    (boolBernoulli (1 / 2)).map (fun b ↦ !b) = boolBernoulli (1 / 2) := by
  rw [boolBernoulli, map_bernoulliMeasure' _ _ .of_discrete]
  have hcoe : ((unitClamped (1 / 2) : unitInterval) : ℝ) = 1 / 2 :=
    unitClamped_coe (by norm_num) (by norm_num)
  have hsymm : unitInterval.toNNReal (unitInterval.symm (unitClamped (1 / 2))) =
      unitInterval.toNNReal (unitClamped (1 / 2)) := by
    apply Subtype.ext
    change ((unitInterval.symm (unitClamped (1 / 2)) : unitInterval) : ℝ) =
      ((unitClamped (1 / 2) : unitInterval) : ℝ)
    rw [unitInterval.coe_symm_eq, hcoe]
    norm_num
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ ht hf
    have huniv : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    subst huniv; exact measure_univ
  · intro s _ ht hf
    have hs' : s = {true} := by ext b; cases b <;> simp [ht, hf]
    subst hs'
    change Ber(false, true, unitClamped (1 / 2)) {true} =
      (unitInterval.toNNReal (unitClamped (1 / 2)) : ℝ≥0∞)
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton true)
      (by simp) (Set.mem_singleton true), hsymm]
  · intro s _ ht hf
    have hs' : s = {false} := by ext b; cases b <;> simp [ht, hf]
    subst hs'
    change Ber(false, true, unitClamped (1 / 2)) {false} =
      (unitInterval.toNNReal (unitInterval.symm (unitClamped (1 / 2))) : ℝ≥0∞)
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton false)
      (Set.mem_singleton false) (by simp), hsymm]
  · intro s _ ht hf
    have hemp : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    subst hemp; exact measure_empty

/-- Innovation probability space `(s₀, flips)` for a length-`n` binary symmetric Markov chain:
`s₀ ~ Bernoulli(1/2)` and `flips : Fin n → Bool` are i.i.d. `Bernoulli(δ)` (where `true` flips). -/
noncomputable def markovInnovationMeasure (n : ℕ) (δ : ℝ) : Measure (Bool × (Fin n → Bool)) :=
  (boolBernoulli (1 / 2)).prod (Measure.pi fun _ : Fin n ↦ boolBernoulli δ)

lemma markovInnovationMeasure_def (n : ℕ) (δ : ℝ) :
    markovInnovationMeasure n δ =
      (boolBernoulli (1 / 2)).prod (Measure.pi fun _ : Fin n ↦ boolBernoulli δ) := rfl

instance isProbabilityMeasure_markovInnovationMeasure (n : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (markovInnovationMeasure n δ) := by
  rw [markovInnovationMeasure_def]; infer_instance

/-- Deterministic path reconstruction `Bool × (Fin n → Bool) → (Fin (n + 1) → Bool)` from
initial sign `s₀` and step flips `flips : Fin n → Bool`, defined by `s_{i+1} = xor s_i flips_i`. -/
def markovPathFromInnovations : ∀ {n : ℕ}, Bool × (Fin n → Bool) → (Fin (n + 1) → Bool)
  | 0, (s₀, _) => fun _ ↦ s₀
  | n + 1, (s₀, flips) =>
      Fin.snoc (α := fun _ ↦ Bool)
        (markovPathFromInnovations (s₀, fun i : Fin n ↦ flips i.castSucc))
        (xor (markovPathFromInnovations (s₀, fun i : Fin n ↦ flips i.castSucc) (Fin.last n))
          (flips (Fin.last n)))

@[simp] lemma markovPathFromInnovations_zero {n : ℕ} (sf : Bool × (Fin n → Bool)) :
    markovPathFromInnovations sf 0 = sf.1 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rcases sf with ⟨s₀, flips⟩
    simp only [markovPathFromInnovations]
    rw [show (0 : Fin (m + 2)) = Fin.castSucc (0 : Fin (m + 1)) from rfl, Fin.snoc_castSucc]
    exact ih (s₀, fun i : Fin m ↦ flips i.castSucc)

@[simp] lemma markovPathFromInnovations_succ {n : ℕ} (sf : Bool × (Fin n → Bool)) (i : Fin n) :
    markovPathFromInnovations sf i.succ =
      xor (markovPathFromInnovations sf i.castSucc) (sf.2 i) := by
  induction n with
  | zero => exact i.elim0
  | succ m ih =>
    rcases sf with ⟨s₀, flips⟩
    rcases i.eq_castSucc_or_eq_last with ⟨j, rfl⟩ | rfl
    · simp only [markovPathFromInnovations]
      change (Fin.snoc (α := fun _ ↦ Bool)
          (markovPathFromInnovations (s₀, fun k : Fin m ↦ flips k.castSucc))
          (xor (markovPathFromInnovations (s₀, fun k : Fin m ↦ flips k.castSucc) (Fin.last m))
            (flips (Fin.last m))))
          j.succ.castSucc =
        xor ((Fin.snoc (α := fun _ ↦ Bool)
          (markovPathFromInnovations (s₀, fun k : Fin m ↦ flips k.castSucc))
          (xor (markovPathFromInnovations (s₀, fun k : Fin m ↦ flips k.castSucc) (Fin.last m))
            (flips (Fin.last m))))
          j.castSucc.castSucc) (flips j.castSucc)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ih (s₀, fun k : Fin m ↦ flips k.castSucc) j
    · simp only [markovPathFromInnovations]
      rw [show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last,
        Fin.snoc_castSucc]

lemma markovPathFromInnovations_measurable (n : ℕ) :
    Measurable (markovPathFromInnovations (n := n)) := .of_discrete

/-- Inverse map extracting `(s₀, flips)` from a path `s : Fin (n + 1) → Bool`. -/
def markovInnovationsOfPath {n : ℕ} (s : Fin (n + 1) → Bool) : Bool × (Fin n → Bool) :=
  (s 0, fun i ↦ xor (s i.castSucc) (s i.succ))

lemma markovInnovationsOfPath_leftInverse (n : ℕ) :
    Function.LeftInverse (markovInnovationsOfPath (n := n)) markovPathFromInnovations := by
  rintro ⟨s₀, flips⟩
  ext
  · simp [markovInnovationsOfPath]
  · simp [markovInnovationsOfPath]

lemma markovInnovationsOfPath_rightInverse (n : ℕ) :
    Function.RightInverse (markovInnovationsOfPath (n := n)) markovPathFromInnovations := by
  intro s
  ext i
  induction i using Fin.induction with
  | zero => simp [markovInnovationsOfPath]
  | succ j ih =>
    rw [markovPathFromInnovations_succ, ih]
    simp [markovInnovationsOfPath]

lemma markovPathFromInnovations_bijective (n : ℕ) :
    Function.Bijective (markovPathFromInnovations (n := n)) :=
  (Function.bijective_iff_has_inverse).2
    ⟨markovInnovationsOfPath, markovInnovationsOfPath_leftInverse n,
      markovInnovationsOfPath_rightInverse n⟩

/-- Law of the homogeneous binary symmetric Markov sign chain `S₀^n : Fin (n + 1) → Bool` with
`P[S₀ = true] = 1 / 2` and flip probability `δ` (`P[S_i ≠ S_{i-1} | S_{i-1}] = δ` for
`δ ∈ [0, 1]`). Constructed as the pushforward of `markovInnovationMeasure n δ` along
`markovPathFromInnovations`. -/
noncomputable def markovSignMeasure (n : ℕ) (δ : ℝ) : Measure (Fin (n + 1) → Bool) :=
  (markovInnovationMeasure n δ).map markovPathFromInnovations

lemma markovSignMeasure_def (n : ℕ) (δ : ℝ) :
    markovSignMeasure n δ =
      (markovInnovationMeasure n δ).map markovPathFromInnovations := rfl

instance isProbabilityMeasure_markovSignMeasure (n : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (markovSignMeasure n δ) := by
  rw [markovSignMeasure_def]
  infer_instance

lemma markovSignMeasure_singleton {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (s : Fin (n + 1) → Bool) :
    (markovSignMeasure n δ) {s} =
      ENNReal.ofReal (1 / 2) *
        ∏ i : Fin n, ENNReal.ofReal (if s i.succ = s i.castSucc then 1 - δ else δ) := by
  let e := markovInnovationsOfPath s
  have hpre : markovPathFromInnovations ⁻¹' {s} = {e} := by
    ext sf
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg (markovInnovationsOfPath (n := n)) h
      simpa [markovInnovationsOfPath_leftInverse n sf, e] using this
    · intro h
      rw [h]
      exact markovInnovationsOfPath_rightInverse n s
  rw [markovSignMeasure_def,
    Measure.map_apply (markovPathFromInnovations_measurable n) (measurableSet_singleton s),
    hpre, markovInnovationMeasure_def]
  have hsing : ({e} : Set (Bool × (Fin n → Bool))) = {e.1} ×ˢ Set.univ.pi (fun i ↦ {e.2 i}) := by
    ext ⟨a, f⟩
    simp [Prod.ext_iff, funext_iff, e]
  rw [hsing, Measure.prod_prod, Measure.pi_pi]
  congr 1
  · cases hs0 : s 0 with
    | true =>
      simpa [e, markovInnovationsOfPath, hs0] using
        boolBernoulli_singleton_true (p := 1 / 2) (by norm_num) (by norm_num)
    | false =>
      have h := boolBernoulli_singleton_false (p := 1 / 2) (by norm_num) (by norm_num)
      norm_num at h
      simpa [e, markovInnovationsOfPath, hs0] using h
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    change (boolBernoulli δ) {xor (s i.castSucc) (s i.succ)} =
      ENNReal.ofReal (if s i.succ = s i.castSucc then 1 - δ else δ)
    cases h1s : s i.castSucc <;> cases h2s : s i.succ
    · simpa using boolBernoulli_singleton_false h0 h1
    · simpa using boolBernoulli_singleton_true h0 h1
    · simpa using boolBernoulli_singleton_true h0 h1
    · simpa using boolBernoulli_singleton_false h0 h1

lemma markovSignMeasure_real_singleton {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (s : Fin (n + 1) → Bool) :
    (markovSignMeasure n δ).real {s} =
      (1 / 2) * ∏ i : Fin n, (if s i.succ = s i.castSucc then 1 - δ else δ) := by
  rw [Measure.real, markovSignMeasure_singleton h0 h1, ENNReal.toReal_mul, ENNReal.toReal_prod,
    ENNReal.toReal_ofReal (by norm_num)]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_ofReal]
  split_ifs <;> linarith

lemma markovSignMeasure_map_neg {n : ℕ} (δ : ℝ) :
    (markovSignMeasure n δ).map (fun s i ↦ !s i) = markovSignMeasure n δ := by
  have hcomm : (fun s : Fin (n + 1) → Bool ↦ fun i ↦ !s i) ∘ markovPathFromInnovations =
      markovPathFromInnovations ∘ (fun sf : Bool × (Fin n → Bool) ↦ (!sf.1, sf.2)) := by
    ext ⟨s₀, flips⟩ i
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      simp only [Function.comp_apply, markovPathFromInnovations_succ]
      have hih : (!markovPathFromInnovations (s₀, flips) j.castSucc) =
          markovPathFromInnovations (!s₀, flips) j.castSucc := ih
      rw [← hih]
      cases markovPathFromInnovations (s₀, flips) j.castSucc <;> cases flips j <;> rfl
  rw [markovSignMeasure_def,
    Measure.map_map (.of_discrete) (markovPathFromInnovations_measurable n),
    hcomm, ← Measure.map_map (markovPathFromInnovations_measurable n) (.of_discrete)]
  congr 1
  rw [markovInnovationMeasure_def,
    show (fun sf : Bool × (Fin n → Bool) ↦ (!sf.1, sf.2)) = Prod.map not id from rfl,
    ← Measure.map_prod_map _ _ .of_discrete .of_discrete,
    boolBernoulli_half_map_not, Measure.map_id]

/-- Extract the positive-time path `(S₁, ..., Sₙ)` from `S₀^n : Fin (n + 1) → Bool`. -/
def tailPath {n : ℕ} (s : Fin (n + 1) → Bool) : Fin n → Bool :=
  fun i ↦ s i.succ

lemma tailPath_def {n : ℕ} (s : Fin (n + 1) → Bool) :
    tailPath s = fun i ↦ s i.succ := rfl

@[simp] lemma tailPath_apply {n : ℕ} (s : Fin (n + 1) → Bool) (i : Fin n) :
    tailPath s i = s i.succ := rfl

lemma measurable_tailPath (n : ℕ) : Measurable (tailPath (n := n)) := .of_discrete

/-- Shift-window restriction `(S_a, S_{a+1}, ..., S_{a+m})` of length `m + 1` inside
`Fin (n + 1) → Bool`. -/
def shiftWindow {n m a : ℕ} (ham : a + m ≤ n) (s : Fin (n + 1) → Bool) : Fin (m + 1) → Bool :=
  fun j ↦ s ⟨a + j.val, by omega⟩

lemma shiftWindow_def {n m a : ℕ} (ham : a + m ≤ n) (s : Fin (n + 1) → Bool) :
    shiftWindow ham s = fun j ↦ s ⟨a + j.val, by omega⟩ := rfl

@[simp] lemma shiftWindow_apply {n m a : ℕ} (ham : a + m ≤ n) (s : Fin (n + 1) → Bool)
    (j : Fin (m + 1)) :
    shiftWindow ham s j = s ⟨a + j.val, by omega⟩ := rfl

lemma measurable_shiftWindow {n m a : ℕ} (ham : a + m ≤ n) :
    Measurable (shiftWindow (n := n) (m := m) ham) := .of_discrete

/-- Marginal law of `tailPath` on `Fin (m + 1) → Bool` (i.e. `S₁^{m+1}` under
`markovSignMeasure (m + 1) δ`) equals `markovSignMeasure m δ`. -/
theorem markovSignMeasure_map_tailPath {m : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (markovSignMeasure (m + 1) δ).map tailPath = markovSignMeasure m δ := by
  classical
  ext U _
  rw [Measure.map_apply (measurable_tailPath (m + 1)) (.of_discrete)]
  have hsum (μ : Measure (Fin (m + 1) → Bool)) :
      μ U = ∑ r ∈ Finset.univ.filter (· ∈ U), μ {r} := by
    have hU : U = ⋃ r ∈ Finset.univ.filter (· ∈ U), ({r} : Set (Fin (m + 1) → Bool)) := by
      ext r; simp
    conv_lhs => rw [hU]
    rw [measure_biUnion_finset]
    · intro r₁ _ r₂ _ hne
      exact Set.disjoint_singleton.mpr hne
    · intro r _; exact measurableSet_singleton r
  rw [hsum (markovSignMeasure m δ)]
  have hpre : (markovSignMeasure (m + 1) δ) (tailPath ⁻¹' U) =
      ∑ r ∈ Finset.univ.filter (· ∈ U),
        (markovSignMeasure (m + 1) δ) (tailPath ⁻¹' {r}) := by
    have hU : tailPath ⁻¹' U =
        ⋃ r ∈ Finset.univ.filter (· ∈ U), (tailPath ⁻¹' {r}) := by
      ext s; simp
    rw [hU, measure_biUnion_finset]
    · intro r₁ _ r₂ _ hne
      exact (Set.disjoint_singleton.mpr hne).preimage tailPath
    · intro r _; exact (measurable_tailPath _) (measurableSet_singleton r)
  rw [hpre]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfib : tailPath ⁻¹' {r} =
      {Fin.cons (α := fun _ ↦ Bool) true r, Fin.cons (α := fun _ ↦ Bool) false r} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · intro h
      have hs : ∀ i : Fin (m + 1), s i.succ = r i := fun i ↦ congrFun h i
      cases hs0 : s 0 with
      | true =>
        left; ext i
        cases i using Fin.cases with
        | zero => exact hs0
        | succ j => exact hs j
      | false =>
        right; ext i
        cases i using Fin.cases with
        | zero => exact hs0
        | succ j => exact hs j
    · rintro (rfl | rfl) <;> ext i <;> simp
  have hdisj : Fin.cons (α := fun _ ↦ Bool) true r ≠
      Fin.cons (α := fun _ ↦ Bool) false r := by
    intro h
    have h0' := congrFun h 0
    simp at h0'
  have hpair : (markovSignMeasure (m + 1) δ)
      {Fin.cons (α := fun _ ↦ Bool) true r, Fin.cons (α := fun _ ↦ Bool) false r} =
      (markovSignMeasure (m + 1) δ) {Fin.cons (α := fun _ ↦ Bool) true r} +
        (markovSignMeasure (m + 1) δ) {Fin.cons (α := fun _ ↦ Bool) false r} := by
    rw [Set.insert_eq, measure_union (Set.disjoint_singleton.mpr hdisj) (measurableSet_singleton _)]
  rw [hfib, hpair]
  rw [markovSignMeasure_singleton h0 h1 (Fin.cons (α := fun _ ↦ Bool) true r),
    markovSignMeasure_singleton h0 h1 (Fin.cons (α := fun _ ↦ Bool) false r),
    markovSignMeasure_singleton h0 h1 r]
  have hprod (b : Bool) :
      ∏ i : Fin (m + 1), ENNReal.ofReal
          (if Fin.cons (α := fun _ ↦ Bool) b r i.succ =
              Fin.cons (α := fun _ ↦ Bool) b r i.castSucc then 1 - δ else δ) =
        ENNReal.ofReal (if r 0 = b then 1 - δ else δ) *
          ∏ j : Fin m, ENNReal.ofReal (if r j.succ = r j.castSucc then 1 - δ else δ) := by
    rw [Fin.prod_univ_succ]
    congr 1
  rw [hprod true, hprod false]
  set P := ∏ j : Fin m, ENNReal.ofReal (if r j.succ = r j.castSucc then 1 - δ else δ)
  have hsum_step : ENNReal.ofReal (if r 0 = true then 1 - δ else δ) +
      ENNReal.ofReal (if r 0 = false then 1 - δ else δ) = 1 := by
    cases hr0 : r 0 with
    | true =>
      simp only [ite_true, Bool.true_eq_false, ite_false]
      rw [← ENNReal.ofReal_add (by linarith) h0]
      norm_num
    | false =>
      simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [← ENNReal.ofReal_add h0 (by linarith)]
      norm_num
  calc
    ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (if r 0 = true then 1 - δ else δ) * P) +
        ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (if r 0 = false then 1 - δ else δ) * P)
      = ENNReal.ofReal (1 / 2) *
          ((ENNReal.ofReal (if r 0 = true then 1 - δ else δ) +
            ENNReal.ofReal (if r 0 = false then 1 - δ else δ)) * P) := by ring
    _ = ENNReal.ofReal (1 / 2) * (1 * P) := by rw [hsum_step]
    _ = ENNReal.ofReal (1 / 2) * P := by rw [one_mul]

/-- Tail singleton probability formula matching `markovSignMeasure_map_tailPath`. -/
lemma markovSignMeasure_map_tailPath_real_singleton {m : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (r : Fin (m + 1) → Bool) :
    ((markovSignMeasure (m + 1) δ).map tailPath).real {r} =
      (1 / 2) * ∏ j : Fin m, (if r j.succ = r j.castSucc then 1 - δ else δ) := by
  rw [markovSignMeasure_map_tailPath h0 h1, markovSignMeasure_real_singleton h0 h1]

lemma markovSignMeasure_map_init {n : ℕ} :
    ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      (markovSignMeasure (n + 1) δ).map (fun s : Fin (n + 2) → Bool ↦ fun i : Fin (n + 1) ↦
        s i.castSucc) = markovSignMeasure n δ := by
  intro δ _ _
  have hcomp : (fun s : Fin (n + 2) → Bool ↦ fun i : Fin (n + 1) ↦ s i.castSucc) ∘
      markovPathFromInnovations =
      markovPathFromInnovations ∘
        (fun sf : Bool × (Fin (n + 1) → Bool) ↦ (sf.1, fun i : Fin n ↦ sf.2 i.castSucc)) := by
    ext ⟨s₀, flips⟩ i
    simp [markovPathFromInnovations, Fin.snoc_castSucc]
  rw [markovSignMeasure_def,
    Measure.map_map (.of_discrete) (markovPathFromInnovations_measurable _),
    hcomp, ← Measure.map_map (markovPathFromInnovations_measurable n) (.of_discrete)]
  congr 1
  rw [markovInnovationMeasure_def, markovInnovationMeasure_def]
  have hmap : ((boolBernoulli (1 / 2)).prod (Measure.pi fun _ : Fin (n + 1) ↦ boolBernoulli δ)).map
      (fun sf : Bool × (Fin (n + 1) → Bool) ↦ (sf.1, fun i : Fin n ↦ sf.2 i.castSucc)) =
      (boolBernoulli (1 / 2)).prod
        ((Measure.pi fun _ : Fin (n + 1) ↦ boolBernoulli δ).map
          (fun f : Fin (n + 1) → Bool ↦ fun i : Fin n ↦ f i.castSucc)) := by
    rw [show (fun sf : Bool × (Fin (n + 1) → Bool) ↦ (sf.1, fun i : Fin n ↦ sf.2 i.castSucc)) =
      Prod.map id (fun f : Fin (n + 1) → Bool ↦ fun i : Fin n ↦ f i.castSucc) from rfl,
      ← Measure.map_prod_map _ _ .of_discrete .of_discrete, Measure.map_id]
  rw [hmap]
  congr 1
  symm
  refine Measure.pi_eq fun U _ ↦ ?_
  rw [Measure.map_apply (.of_discrete) (.univ_pi fun _ ↦ .of_discrete)]
  have hpre : (fun (f : Fin (n + 1) → Bool) (i : Fin n) ↦ f i.castSucc) ⁻¹' Set.univ.pi U =
      Set.univ.pi (Fin.snoc (α := fun _ ↦ Set Bool) U Set.univ) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_succ']
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, by simp⟩
      simpa [Fin.snoc_castSucc] using h i
    · rintro ⟨h, _⟩ i
      simpa [Fin.snoc_castSucc] using h i
  have hsnoc := Measure.pi_pi (fun _ : Fin (n + 1) ↦ boolBernoulli δ)
    (Fin.snoc (α := fun _ ↦ Set Bool) U Set.univ)
  rw [hpre, hsnoc, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, measure_univ, mul_one]

/-- Shift stationarity: any contiguous window `(S_a, ..., S_{a+m})` of a length-`n` chain has
marginal law `markovSignMeasure m δ`. -/
theorem markovSignMeasure_map_shiftWindow {n m a : ℕ} (ham : a + m ≤ n)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (markovSignMeasure n δ).map (shiftWindow ham) = markovSignMeasure m δ := by
  induction a generalizing n with
  | zero =>
    have hrem : ∀ k : ℕ, ∀ n' : ℕ, (hk : m + k = n') →
        (markovSignMeasure n' δ).map
          (fun s (j : Fin (m + 1)) ↦ s ⟨j.val, Nat.lt_of_lt_of_le j.isLt
            (Nat.succ_le_succ (hk ▸ Nat.le_add_right m k))⟩) = markovSignMeasure m δ := by
      intro k
      induction k with
      | zero =>
        intro n' hmk
        have heq : n' = m := by omega
        subst heq
        convert Measure.map_id using 2
        ext s j
        rfl
      | succ k' ihk =>
        intro n' hmk
        obtain ⟨r, rfl⟩ : ∃ r, n' = r + 1 := ⟨n' - 1, by omega⟩
        have hr_eq : m + k' = r := by omega
        have hcomp : (fun s : Fin (r + 2) → Bool ↦ fun j : Fin (m + 1) ↦
            s ⟨j.val, Nat.lt_of_lt_of_le j.isLt
              (Nat.succ_le_succ (hmk ▸ Nat.le_add_right m (k' + 1)))⟩) =
            (fun s : Fin (r + 1) → Bool ↦ fun j : Fin (m + 1) ↦
              s ⟨j.val, Nat.lt_of_lt_of_le j.isLt
                (Nat.succ_le_succ (hr_eq ▸ Nat.le_add_right m k'))⟩) ∘
              (fun s : Fin (r + 2) → Bool ↦ fun i : Fin (r + 1) ↦ s i.castSucc) := rfl
        rw [hcomp, ← Measure.map_map (.of_discrete) (.of_discrete),
          markovSignMeasure_map_init h0 h1]
        exact ihk r hr_eq
    have hmn : m + (n - m) = n := by omega
    have hshift : shiftWindow ham =
        fun s : Fin (n + 1) → Bool ↦ fun j : Fin (m + 1) ↦
          s ⟨j.val, Nat.lt_of_lt_of_le j.isLt
            (Nat.succ_le_succ (hmn ▸ Nat.le_add_right m (n - m)))⟩ := by
      ext s j; simp [shiftWindow]
    rw [hshift]
    exact hrem (n - m) n hmn
  | succ a' iha =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have ham' : a' + m ≤ n' := by omega
    have hcomp : shiftWindow (n := n' + 1) (m := m) (a := a' + 1) ham =
        shiftWindow (n := n') (m := m) (a := a') ham' ∘ tailPath := by
      ext s j
      simp only [shiftWindow_apply, Function.comp_apply, tailPath_apply, Fin.succ_mk]
      congr 1
      ext
      simp [Nat.add_right_comm]
    rw [hcomp, ← Measure.map_map (measurable_shiftWindow ham') (measurable_tailPath (n' + 1)),
      markovSignMeasure_map_tailPath h0 h1]
    exact iha ham'

/-- Single-site marginal uniformity: `P[S_i = true] = 1 / 2` and `P[S_i = false] = 1 / 2` for
every `i : Fin (n + 1)`. -/
lemma markovSignMeasure_site_bool {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (i : Fin (n + 1)) (b : Bool) :
    (markovSignMeasure n δ).real {s | s i = b} = 1 / 2 := by
  have hi : i.val + 0 ≤ n := Nat.le_of_lt_succ i.isLt
  have hmap := markovSignMeasure_map_shiftWindow hi h0 h1
  have hpre : {s : Fin (n + 1) → Bool | s i = b} =
      shiftWindow hi ⁻¹' {r : Fin 1 → Bool | r 0 = b} := by
    ext s; simp [shiftWindow]
  rw [hpre, ← map_measureReal_apply (measurable_shiftWindow hi) (.of_discrete), hmap]
  have hsing : {r : Fin 1 → Bool | r 0 = b} = {fun _ ↦ b} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; ext j; fin_cases j; exact h
    · intro h; rw [h]
  rw [hsing, markovSignMeasure_real_singleton h0 h1]
  simp

/-- Expected real sign `E[signVal (S_i)] = 0` at every site `i`. -/
lemma integral_signVal_markovSignMeasure {n : ℕ} {δ : ℝ}
    (i : Fin (n + 1)) :
    ∫ s, signVal (s i) ∂(markovSignMeasure n δ) = 0 := by
  have hneg := markovSignMeasure_map_neg (n := n) δ
  have hint_neg : ∫ s, signVal (s i) ∂(markovSignMeasure n δ) =
      ∫ s, -signVal (s i) ∂(markovSignMeasure n δ) := by
    conv_lhs => rw [← hneg]
    rw [integral_map (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete)]
    simp [signVal_not]
  rw [integral_neg] at hint_neg
  linarith

lemma markovInnovations_fold_sign {n : ℕ} (sf : Bool × (Fin n → Bool)) (j : Fin (n + 1)) :
    signVal (markovPathFromInnovations sf j) =
      signVal sf.1 * ∏ k : Fin j.val, (-signVal (sf.2 ⟨k.val, by omega⟩)) := by
  induction j using Fin.induction with
  | zero =>
    rw [markovPathFromInnovations_zero]
    have hprod : (∏ k : Fin (0 : Fin (n + 1)).val,
        (-signVal (sf.2 ⟨k.val, by omega⟩))) = 1 := Finset.prod_empty
    rw [hprod, mul_one]
  | succ r ih =>
    rw [markovPathFromInnovations_succ, signVal_xor, ih, mul_assoc]
    congr 1
    let g : (m : ℕ) → m ≤ n → ℝ := fun m _ ↦
      ∏ k : Fin m, (-signVal (sf.2 ⟨k.val, by omega⟩))
    have hstep : g r.val r.isLt.le * (-signVal (sf.2 r)) =
        g (r.val + 1) (Nat.succ_le_of_lt r.isLt) := by
      simp only [g, Fin.prod_univ_castSucc]
      rfl
    have hrs : r.succ.val = r.val + 1 := Fin.val_succ r
    exact hstep.trans (by grind)

/-- Exact two-point moment `E[signVal (S_i) * signVal (S_j)] = ρ ^ (j - i)` for `i ≤ j`. -/
theorem integral_signVal_mul_markovSignMeasure {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    {i j : Fin (n + 1)} (hij : i ≤ j) :
    ∫ s, signVal (s i) * signVal (s j) ∂(markovSignMeasure n δ) =
      markovCorr δ ^ (j.val - i.val) := by
  rw [markovSignMeasure_def, integral_map (markovPathFromInnovations_measurable n).aemeasurable
    (Measurable.aestronglyMeasurable .of_discrete)]
  let F : Bool × (Fin n → Bool) → ℝ := fun sf ↦
    ∏ k : Fin (j.val - i.val), (-signVal (sf.2 ⟨i.val + k.val, by omega⟩))
  have hpt : ∀ sf : Bool × (Fin n → Bool),
      signVal (markovPathFromInnovations sf i) * signVal (markovPathFromInnovations sf j) =
        F sf := by
    intro sf
    rw [markovInnovations_fold_sign sf i, markovInnovations_fold_sign sf j]
    have hsq : signVal sf.1 * signVal sf.1 = 1 := signVal_mul_self sf.1
    have hsplit : (∏ k : Fin j.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) =
        (∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) * F sf := by
      have hj : j.val = i.val + (j.val - i.val) := by omega
      let e : Fin j.val ≃ Fin i.val ⊕ Fin (j.val - i.val) :=
        (Fin.castOrderIso hj).toEquiv.trans finSumFinEquiv.symm
      rw [← Equiv.prod_comp e.symm, Fintype.prod_sum_type]
      · refine congrArg₂ (· * ·) ?_ ?_
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp [e]
        · refine Finset.prod_congr rfl fun k _ ↦ ?_
          simp [e]
    have hprod_sq : (∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) *
        (∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      simp
    calc
      (signVal sf.1 * ∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) *
          (signVal sf.1 * ∏ k : Fin j.val, (-signVal (sf.2 ⟨k.val, by omega⟩)))
        = (signVal sf.1 * signVal sf.1) *
            ((∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩))) *
              (∏ k : Fin i.val, (-signVal (sf.2 ⟨k.val, by omega⟩)))) * F sf := by
            rw [hsplit]; ring
      _ = F sf := by rw [hsq, hprod_sq, one_mul, one_mul]
  simp_rw [hpt, F, markovInnovationMeasure_def]
  rw [integral_prod _ (Integrable.of_finite)]
  simp_rw [integral_const, probReal_univ, one_smul]
  have hind : iIndepFun (fun k : Fin (j.val - i.val) ↦ fun f : Fin n → Bool ↦
      (-signVal (f ⟨i.val + k.val, by omega⟩)))
      (Measure.pi fun _ : Fin n ↦ boolBernoulli δ) := by
    have hpi : iIndepFun (fun m : Fin n ↦ fun f : Fin n → Bool ↦ f m)
        (Measure.pi fun _ : Fin n ↦ boolBernoulli δ) :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hinj : Function.Injective (fun k : Fin (j.val - i.val) ↦
        (⟨i.val + k.val, by omega⟩ : Fin n)) := by
      intro a b h
      ext
      have hk := congrArg Fin.val h
      simp only at hk
      omega
    exact (hpi.precomp hinj).comp (fun _ b ↦ -signVal b) (fun _ ↦ .of_discrete)
  have hint_prod : ∫ f : Fin n → Bool,
      (∏ k : Fin (j.val - i.val), (-signVal (f ⟨i.val + k.val, by omega⟩)))
      ∂(Measure.pi fun _ : Fin n ↦ boolBernoulli δ) =
      ∏ k : Fin (j.val - i.val),
        ∫ f : Fin n → Bool, (-signVal (f ⟨i.val + k.val, by omega⟩))
          ∂(Measure.pi fun _ : Fin n ↦ boolBernoulli δ) := by
    have hmap := hind.map_fun_eq_pi_map (fun _ ↦ Measurable.aemeasurable .of_discrete)
    have hφ : Measurable (fun (f : Fin n → Bool) (k : Fin (j.val - i.val)) ↦
        -signVal (f ⟨i.val + k.val, by omega⟩)) :=
      Measurable.of_eval fun k ↦
        (measurable_signVal.neg.comp
          (measurable_pi_apply (⟨i.val + k.val, by omega⟩ : Fin n)))
    have hf_cont : Continuous (fun y : Fin (j.val - i.val) → ℝ ↦ ∏ k, y k) := by fun_prop
    have hid := integral_map (μ := Measure.pi fun _ : Fin n ↦ boolBernoulli δ)
      hφ.aemeasurable hf_cont.aestronglyMeasurable
    rw [hmap] at hid
    have hfub : ∫ y : Fin (j.val - i.val) → ℝ, (∏ k, y k)
        ∂(Measure.pi fun k : Fin (j.val - i.val) ↦
          (Measure.pi fun _ : Fin n ↦ boolBernoulli δ).map
            fun f ↦ -signVal (f ⟨i.val + k.val, by omega⟩)) =
        ∏ k : Fin (j.val - i.val), ∫ x : ℝ, x
          ∂((Measure.pi fun _ : Fin n ↦ boolBernoulli δ).map
            fun f ↦ -signVal (f ⟨i.val + k.val, by omega⟩)) :=
      MeasureTheory.integral_fintype_prod_eq_prod (ι := Fin (j.val - i.val))
        (μ := fun k ↦ (Measure.pi fun _ : Fin n ↦ boolBernoulli δ).map
          fun f ↦ -signVal (f ⟨i.val + k.val, by omega⟩))
        (fun _ x ↦ x)
    rw [← hid, hfub]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact integral_map (μ := Measure.pi fun _ : Fin n ↦ boolBernoulli δ)
      (Measurable.aemeasurable .of_discrete) aestronglyMeasurable_id
  rw [hint_prod]
  have hfactor : ∀ k : Fin (j.val - i.val),
      ∫ f : Fin n → Bool, (-signVal (f ⟨i.val + k.val, by omega⟩))
        ∂(Measure.pi fun _ : Fin n ↦ boolBernoulli δ) = markovCorr δ := by
    intro k
    let idx : Fin n := ⟨i.val + k.val, by omega⟩
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ boolBernoulli δ) idx
    have hidk := integral_map (μ := Measure.pi fun _ : Fin n ↦ boolBernoulli δ)
      (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete)
      (f := fun b : Bool ↦ -signVal b) (φ := fun f : Fin n → Bool ↦ f idx)
    rw [hmp.map_eq] at hidk
    rw [← hidk]
    exact integral_boolBernoulli_signVal h0 h1
  simp_rw [hfactor]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Conditional expectation `E[S_j | S₀ = true] = ρ^j` (written as `2 * E[1_{S₀ = true} S_j]`). -/
lemma integral_cond_start_true_signVal {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (j : Fin (n + 1)) :
    2 * ∫ s in {s : Fin (n + 1) → Bool | s 0 = true},
        signVal (s j) ∂(markovSignMeasure n δ) =
      markovCorr δ ^ j.val := by
  have hint := integral_signVal_mul_markovSignMeasure (n := n) h0 h1 (Fin.zero_le j)
  simp only [Fin.val_zero, Nat.sub_zero] at hint
  have hneg := markovSignMeasure_map_neg (n := n) δ
  have hsplit : ∫ s, signVal (s 0) * signVal (s j) ∂(markovSignMeasure n δ) =
      (∫ s in {s : Fin (n + 1) → Bool | s 0 = true},
          signVal (s 0) * signVal (s j) ∂(markovSignMeasure n δ)) +
        (∫ s in {s : Fin (n + 1) → Bool | s 0 = false},
          signVal (s 0) * signVal (s j) ∂(markovSignMeasure n δ)) := by
    rw [← setIntegral_union]
    · have huniv : {s : Fin (n + 1) → Bool | s 0 = true} ∪
          {s : Fin (n + 1) → Bool | s 0 = false} = Set.univ := by
        ext s; cases hs : s 0 <;> simp [hs]
      rw [huniv, setIntegral_univ]
    · rw [Set.disjoint_left]; intro s h1s h2s; simp_all
    · exact .of_discrete
    · exact (Integrable.of_finite (μ := markovSignMeasure n δ)).integrableOn
    · exact (Integrable.of_finite (μ := markovSignMeasure n δ)).integrableOn
  have hpart1 : (∫ s in {s : Fin (n + 1) → Bool | s 0 = true},
      signVal (s 0) * signVal (s j) ∂(markovSignMeasure n δ)) =
      ∫ s in {s : Fin (n + 1) → Bool | s 0 = true},
        signVal (s j) ∂(markovSignMeasure n δ) := by
    refine setIntegral_congr_fun (.of_discrete) fun s hs ↦ ?_
    rw [Set.mem_ofPred_eq] at hs
    simp [hs]
  have hpart2 : (∫ s in {s : Fin (n + 1) → Bool | s 0 = false},
      signVal (s 0) * signVal (s j) ∂(markovSignMeasure n δ)) =
      ∫ s in {s : Fin (n + 1) → Bool | s 0 = true},
        signVal (s j) ∂(markovSignMeasure n δ) := by
    conv_lhs => rw [← hneg]
    have hpre : (fun s : Fin (n + 1) → Bool ↦ fun k ↦ !s k) ⁻¹'
        {s : Fin (n + 1) → Bool | s 0 = false} =
        {s : Fin (n + 1) → Bool | s 0 = true} := by
      ext s; simp
    rw [setIntegral_map (.of_discrete) (Measurable.aestronglyMeasurable .of_discrete)
      (Measurable.aemeasurable .of_discrete), hpre]
    refine setIntegral_congr_fun (.of_discrete) fun s hs ↦ ?_
    rw [Set.mem_ofPred_eq] at hs
    simp [hs, signVal_not]
  rw [hpart1, hpart2] at hsplit
  linarith

end MarkovSigns

/-! ### 2. Gaussian-Markov Observation Model and Rotational Invariance -/

section GaussianMarkovModel

/-- Standard isotropic Gaussian noise law on `Fin n → EuclideanSpace ℝ (Fin d)`. -/
noncomputable def stdGaussianNoiseMeasure (n d : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))

lemma stdGaussianNoiseMeasure_def (n d : ℕ) :
    stdGaussianNoiseMeasure n d =
      Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)) := rfl

instance isProbabilityMeasure_stdGaussianNoiseMeasure (n d : ℕ) :
    IsProbabilityMeasure (stdGaussianNoiseMeasure n d) := by
  rw [stdGaussianNoiseMeasure_def]; infer_instance

/-- Joint latent-sign and noise measure `(S₀^n, Z₁^n)` for `X_j = signVal (S_{j+1}) • θ + Z_j`. -/
noncomputable def gaussianMarkovJointMeasure (n d : ℕ) (δ : ℝ) :
    Measure ((Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (markovSignMeasure n δ).prod (stdGaussianNoiseMeasure n d)

lemma gaussianMarkovJointMeasure_def (n d : ℕ) (δ : ℝ) :
    gaussianMarkovJointMeasure n d δ =
      (markovSignMeasure n δ).prod (stdGaussianNoiseMeasure n d) := rfl

instance isProbabilityMeasure_gaussianMarkovJointMeasure (n d : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (gaussianMarkovJointMeasure n d δ) := by
  rw [gaussianMarkovJointMeasure_def]; infer_instance

/-- Observation map `(S₀^n, Z₁^n) ↦ (j ↦ signVal (S_{j+1}) • θ + Z_j)`. -/
noncomputable def gaussianMarkovSample {n d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ signVal (sz.1 j.succ) • θ + sz.2 j

lemma gaussianMarkovSample_def {n d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) :
    gaussianMarkovSample θ sz = fun j ↦ signVal (sz.1 j.succ) • θ + sz.2 j := rfl

@[simp] lemma gaussianMarkovSample_apply {n d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) (j : Fin n) :
    gaussianMarkovSample θ sz j = signVal (sz.1 j.succ) • θ + sz.2 j := rfl

@[fun_prop] lemma measurable_gaussianMarkovSample {n d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (gaussianMarkovSample (n := n) θ) := by
  refine Measurable.of_eval fun j ↦ ?_
  have h1 : Measurable (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      signVal (sz.1 j.succ)) :=
    measurable_signVal.comp ((measurable_pi_apply j.succ).comp measurable_fst)
  have h2 : Measurable (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      sz.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  exact (h1.smul_const θ).add h2

/-- Marginal observation law `P_θ^(n)` of `X₁^n` under the binary Markov Gaussian mixture model
with dimension `d`, flip probability `δ`, and mean `θ : EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gaussianMarkovMeasure (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  (gaussianMarkovJointMeasure n d δ).map (gaussianMarkovSample θ)

lemma gaussianMarkovMeasure_def (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMarkovMeasure n d δ θ =
      (gaussianMarkovJointMeasure n d δ).map (gaussianMarkovSample θ) := rfl

instance isProbabilityMeasure_gaussianMarkovMeasure (n d : ℕ) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gaussianMarkovMeasure n d δ θ) := by
  rw [gaussianMarkovMeasure_def]; infer_instance

lemma measurable_gaussianMarkovMeasure (n d : ℕ) (δ : ℝ) :
    Measurable (gaussianMarkovMeasure n d δ) := by
  rw [Measure.measurable_measure]
  intro s hs
  simp only [gaussianMarkovMeasure_def]
  have hmap : ∀ θ : EuclideanSpace ℝ (Fin d),
      (gaussianMarkovJointMeasure n d δ).map (gaussianMarkovSample θ) s =
        gaussianMarkovJointMeasure n d δ
          {sz | gaussianMarkovSample θ sz ∈ s} := fun θ ↦ by
    rw [Measure.map_apply (measurable_gaussianMarkovSample θ) hs]
    rfl
  simp_rw [hmap]
  let A : Set (EuclideanSpace ℝ (Fin d) ×
      ((Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)))) :=
    {p | gaussianMarkovSample p.1 p.2 ∈ s}
  have hA : MeasurableSet A := by
    refine hs.preimage ?_
    refine Measurable.of_eval fun j ↦ ?_
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        ((Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦
        signVal (p.2.1 j.succ)) :=
      measurable_signVal.comp
        ((measurable_pi_apply j.succ).comp (measurable_fst.comp measurable_snd))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        ((Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦ p.1) := measurable_fst
    have h3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        ((Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) ↦ p.2.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact (h1.smul h2).add h3
  exact measurable_measure_prodMk_left hA

/-- Canonical Markov kernel `θ ↦ gaussianMarkovMeasure n d δ θ`. -/
noncomputable def gaussianMarkovKernel (n d : ℕ) (δ : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun := gaussianMarkovMeasure n d δ
  measurable' := measurable_gaussianMarkovMeasure n d δ

instance isMarkovKernel_gaussianMarkovKernel (n d : ℕ) (δ : ℝ) :
    IsMarkovKernel (gaussianMarkovKernel n d δ) :=
  ⟨fun θ ↦ isProbabilityMeasure_gaussianMarkovMeasure n d δ θ⟩

/-- Sign-symmetry invariance: `gaussianMarkovMeasure n d δ (-θ) = gaussianMarkovMeasure n d δ θ`. -/
theorem gaussianMarkovMeasure_neg (n d : ℕ) (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMarkovMeasure n d δ (-θ) = gaussianMarkovMeasure n d δ θ := by
  let flipS : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) →
      (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) :=
    Prod.map (fun s k ↦ !s k) id
  have hneg : gaussianMarkovSample θ ∘ flipS = gaussianMarkovSample (-θ) := by
    ext sz j i
    simp [flipS, gaussianMarkovSample]
  have hmp : (gaussianMarkovJointMeasure n d δ).map flipS =
      gaussianMarkovJointMeasure n d δ := by
    rw [gaussianMarkovJointMeasure_def,
      ← Measure.map_prod_map _ _ .of_discrete measurable_id,
      markovSignMeasure_map_neg, Measure.map_id]
  rw [gaussianMarkovMeasure_def, gaussianMarkovMeasure_def]
  conv_rhs => rw [← hmp]
  rw [Measure.map_map (measurable_gaussianMarkovSample θ)
    (Measurable.prodMap .of_discrete measurable_id), hneg]

/-- Orthogonal invariance of `gaussianMarkovMeasure`: applying an orthogonal linear isometry
`O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)` coordinatewise sends
`gaussianMarkovMeasure n d δ θ` to `gaussianMarkovMeasure n d δ (O θ)`. -/
theorem gaussianMarkovMeasure_map_linearIsometryEquiv {n d : ℕ} (δ : ℝ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure n d δ θ).map (fun x j ↦ O (x j)) =
      gaussianMarkovMeasure n d δ (O θ) := by
  let mapO : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun x j ↦ O (x j)
  have hO : Measurable mapO :=
    Measurable.of_eval fun j ↦ O.continuous.measurable.comp (measurable_pi_apply j)
  have hstd : (stdGaussianNoiseMeasure n d).map mapO =
      stdGaussianNoiseMeasure n d := by
    rw [stdGaussianNoiseMeasure_def,
      Measure.pi_map_pi (fun _ ↦ O.continuous.measurable.aemeasurable)]
    congr 1; funext j
    exact stdGaussian_map O
  have hjoint : (gaussianMarkovJointMeasure n d δ).map (Prod.map id mapO) =
      gaussianMarkovJointMeasure n d δ := by
    rw [gaussianMarkovJointMeasure_def,
      ← Measure.map_prod_map _ _ measurable_id hO,
      Measure.map_id, hstd]
  rw [gaussianMarkovMeasure_def, Measure.map_map hO (measurable_gaussianMarkovSample θ)]
  have hcomm : mapO ∘ gaussianMarkovSample θ =
      gaussianMarkovSample (O θ) ∘ (Prod.map id mapO) := by
    ext sz j
    simp [mapO, gaussianMarkovSample, map_add, map_smul]
  rw [hcomm, ← Measure.map_map (measurable_gaussianMarkovSample (O θ))
    (Measurable.prodMap measurable_id hO), hjoint]
  rfl

/-- One-dimensional joint latent-sign and standard normal noise measure `(S₀^n, W₁^n)`. -/
noncomputable def oneDimMarkovJointMeasure (n : ℕ) (δ : ℝ) :
    Measure ((Fin (n + 1) → Bool) × (Fin n → ℝ)) :=
  (markovSignMeasure n δ).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)

lemma oneDimMarkovJointMeasure_def (n : ℕ) (δ : ℝ) :
    oneDimMarkovJointMeasure n δ =
      (markovSignMeasure n δ).prod (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := rfl

instance isProbabilityMeasure_oneDimMarkovJointMeasure (n : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (oneDimMarkovJointMeasure n δ) := by
  rw [oneDimMarkovJointMeasure_def]; infer_instance

/-- One-dimensional observation map `U_j = t * signVal (S_{j+1}) + W_j`. -/
def oneDimMarkovSample {n : ℕ} (t : ℝ) (sw : (Fin (n + 1) → Bool) × (Fin n → ℝ)) :
    Fin n → ℝ :=
  fun j ↦ t * signVal (sw.1 j.succ) + sw.2 j

lemma oneDimMarkovSample_def {n : ℕ} (t : ℝ) (sw : (Fin (n + 1) → Bool) × (Fin n → ℝ)) :
    oneDimMarkovSample t sw = fun j ↦ t * signVal (sw.1 j.succ) + sw.2 j := rfl

@[fun_prop] lemma measurable_oneDimMarkovSample {n : ℕ} (t : ℝ) :
    Measurable (oneDimMarkovSample (n := n) t) := by
  refine Measurable.of_eval fun j ↦ ?_
  have h1 : Measurable (fun sw : (Fin (n + 1) → Bool) × (Fin n → ℝ) ↦
      t * signVal (sw.1 j.succ)) :=
    measurable_const.mul
      (measurable_signVal.comp ((measurable_pi_apply j.succ).comp measurable_fst))
  exact h1.add ((measurable_pi_apply j).comp measurable_snd)

/-- One-dimensional Markov Gaussian mixture law of `U_j = t * S_j + W_j` (`j = 1, ..., n`). -/
noncomputable def oneDimMarkovMeasure (n : ℕ) (δ t : ℝ) : Measure (Fin n → ℝ) :=
  (oneDimMarkovJointMeasure n δ).map (oneDimMarkovSample t)

lemma oneDimMarkovMeasure_def (n : ℕ) (δ t : ℝ) :
    oneDimMarkovMeasure n δ t =
      (oneDimMarkovJointMeasure n δ).map (oneDimMarkovSample t) := rfl

instance isProbabilityMeasure_oneDimMarkovMeasure (n : ℕ) (δ t : ℝ) :
    IsProbabilityMeasure (oneDimMarkovMeasure n δ t) := by
  rw [oneDimMarkovMeasure_def]; infer_instance

end GaussianMarkovModel

/-! ### 3. Sign-Ambiguous Loss, Minimax Risks, and Minimax Rate `β` -/

section LossAndMinimax

/-- Sign-ambiguous Euclidean loss `min ‖θ₁ - θ₂‖ ‖θ₁ + θ₂‖` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def signLoss {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min ‖θ₁ - θ₂‖ ‖θ₁ + θ₂‖

lemma signLoss_def {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₂ = min ‖θ₁ - θ₂‖ ‖θ₁ + θ₂‖ := rfl

@[simp] lemma signLoss_self {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ θ = 0 := by
  simp [signLoss_def]

lemma signLoss_nonneg {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ signLoss θ₁ θ₂ := le_min (norm_nonneg _) (norm_nonneg _)

lemma signLoss_comm {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₂ = signLoss θ₂ θ₁ := by
  simp only [signLoss_def, norm_sub_rev, add_comm]

@[simp] lemma signLoss_neg_left {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss (-θ₁) θ₂ = signLoss θ₁ θ₂ := by
  rw [signLoss_def, signLoss_def, min_comm]
  congr 1
  · rw [neg_add_eq_sub, norm_sub_rev]
  · rw [sub_eq_add_neg, ← neg_add, norm_neg]

@[simp] lemma signLoss_neg_right {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ (-θ₂) = signLoss θ₁ θ₂ := by
  rw [signLoss_comm, signLoss_neg_left, signLoss_comm]

@[simp] lemma signLoss_zero_left {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    signLoss 0 θ = ‖θ‖ := by
  simp [signLoss_def]

@[simp] lemma signLoss_zero_right {d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ 0 = ‖θ‖ := by
  simp [signLoss_def]

lemma signLoss_le_norm_sub {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₂ ≤ ‖θ₁ - θ₂‖ := min_le_left _ _

lemma signLoss_le_norm_add {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₂ ≤ ‖θ₁ + θ₂‖ := min_le_right _ _

lemma signLoss_le_add_norm {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₂ ≤ ‖θ₁‖ + ‖θ₂‖ :=
  (signLoss_le_norm_sub θ₁ θ₂).trans (norm_sub_le θ₁ θ₂)

lemma abs_norm_sub_le_signLoss {d : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |‖θ₁‖ - ‖θ₂‖| ≤ signLoss θ₁ θ₂ := by
  rw [signLoss_def, le_min_iff]
  constructor
  · exact abs_norm_sub_norm_le θ₁ θ₂
  · have h := abs_norm_sub_norm_le θ₁ (-θ₂)
    rw [norm_neg, sub_neg_eq_add] at h
    exact h

theorem signLoss_triangle {d : ℕ} (θ₁ θ₂ θ₃ : EuclideanSpace ℝ (Fin d)) :
    signLoss θ₁ θ₃ ≤ signLoss θ₁ θ₂ + signLoss θ₂ θ₃ := by
  rw [signLoss_def]
  rcases le_total ‖θ₁ - θ₂‖ ‖θ₁ + θ₂‖ with h12 | h12 <;>
    rcases le_total ‖θ₂ - θ₃‖ ‖θ₂ + θ₃‖ with h23 | h23
  · rw [show signLoss θ₁ θ₂ = ‖θ₁ - θ₂‖ from min_eq_left h12,
      show signLoss θ₂ θ₃ = ‖θ₂ - θ₃‖ from min_eq_left h23]
    exact (min_le_left _ _).trans (norm_sub_le_norm_sub_add_norm_sub θ₁ θ₂ θ₃)
  · rw [show signLoss θ₁ θ₂ = ‖θ₁ - θ₂‖ from min_eq_left h12,
      show signLoss θ₂ θ₃ = ‖θ₂ + θ₃‖ from min_eq_right h23]
    refine (min_le_right _ _).trans ?_
    calc ‖θ₁ + θ₃‖ = ‖(θ₁ - θ₂) + (θ₂ + θ₃)‖ := by congr 1; abel
      _ ≤ ‖θ₁ - θ₂‖ + ‖θ₂ + θ₃‖ := norm_add_le _ _
  · rw [show signLoss θ₁ θ₂ = ‖θ₁ + θ₂‖ from min_eq_right h12,
      show signLoss θ₂ θ₃ = ‖θ₂ - θ₃‖ from min_eq_left h23]
    refine (min_le_right _ _).trans ?_
    calc ‖θ₁ + θ₃‖ = ‖(θ₁ + θ₂) - (θ₂ - θ₃)‖ := by congr 1; abel
      _ ≤ ‖θ₁ + θ₂‖ + ‖θ₂ - θ₃‖ := norm_sub_le _ _
  · rw [show signLoss θ₁ θ₂ = ‖θ₁ + θ₂‖ from min_eq_right h12,
      show signLoss θ₂ θ₃ = ‖θ₂ + θ₃‖ from min_eq_right h23]
    refine (min_le_left _ _).trans ?_
    calc ‖θ₁ - θ₃‖ = ‖(θ₁ + θ₂) - (θ₂ + θ₃)‖ := by congr 1; abel
      _ ≤ ‖θ₁ + θ₂‖ + ‖θ₂ + θ₃‖ := norm_sub_le _ _

@[fun_prop] lemma measurable_signLoss {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      signLoss p.1 p.2) := by
  change Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    min ‖p.1 - p.2‖ ‖p.1 + p.2‖)
  exact (measurable_norm.comp (measurable_fst.sub measurable_snd)).min
    (measurable_norm.comp (measurable_fst.add measurable_snd))

/-- Scale-direction decomposition bound: for unit `u`, `‖u‖ = 1`, and `θ ≠ 0`,
`signLoss (r • u) θ ≤ |r - ‖θ‖| + ‖θ‖ * signLoss u (‖θ‖⁻¹ • θ)`. -/
theorem signLoss_smul_le_norm_sub_add {d : ℕ} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (θ : EuclideanSpace ℝ (Fin d)) :
    signLoss (r • u) θ ≤ |r - ‖θ‖| + ‖θ‖ * signLoss u (‖θ‖⁻¹ • θ) := by
  by_cases hθ : θ = 0
  · subst hθ
    rw [norm_zero, sub_zero, zero_mul, add_zero, signLoss_zero_right, norm_smul, hu, mul_one,
      Real.norm_eq_abs]
  · have hnorm : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
    have hθ_eq : ‖θ‖ • (‖θ‖⁻¹ • θ) = θ := by
      rw [smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    have hsmul_diff : ‖r • u - ‖θ‖ • u‖ = |r - ‖θ‖| := by
      rw [← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs]
    have hsmul_sign : signLoss (‖θ‖ • u) (‖θ‖ • (‖θ‖⁻¹ • θ)) =
        ‖θ‖ * signLoss u (‖θ‖⁻¹ • θ) := by
      rw [signLoss_def, signLoss_def, ← smul_sub, ← smul_add, norm_smul, norm_smul,
        Real.norm_of_nonneg hnorm.le, mul_min_of_nonneg _ _ hnorm.le]
    calc
      signLoss (r • u) θ ≤ signLoss (r • u) (‖θ‖ • u) + signLoss (‖θ‖ • u) θ :=
        signLoss_triangle _ _ _
      _ ≤ ‖r • u - ‖θ‖ • u‖ + signLoss (‖θ‖ • u) (‖θ‖ • (‖θ‖⁻¹ • θ)) := by
          gcongr
          · exact signLoss_le_norm_sub _ _
          · rw [hθ_eq]
      _ = |r - ‖θ‖| + ‖θ‖ * signLoss u (‖θ‖⁻¹ • θ) := by
          rw [hsmul_diff, hsmul_sign]

/-- `ℝ≥0∞`-valued randomized local minimax risk at norm sphere `‖θ‖ = t` over all Markov-kernel
estimators `κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))`. -/
noncomputable def localMinimaxERisk (n d : ℕ) (δ t : ℝ) : ℝ≥0∞ :=
  ⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (_ : IsMarkovKernel κ),
    ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t},
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x)) ∂(gaussianMarkovMeasure n d δ θ.1)

/-- Real-valued randomized local minimax risk `M(n, d, δ, t)` at norm sphere `‖θ‖ = t`. -/
noncomputable def localMinimaxRisk (n d : ℕ) (δ t : ℝ) : ℝ :=
  (localMinimaxERisk n d δ t).toReal

/-- Deterministic local minimax risk over measurable estimators `est` with integrable `signLoss`. -/
noncomputable def detLocalMinimaxRisk (n d : ℕ) (δ t : ℝ) : ℝ :=
  sInf {R : ℝ | ∃ (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)),
    Measurable est ∧
    (∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = t →
      Integrable (fun x ↦ signLoss (est x) θ) (gaussianMarkovMeasure n d δ θ)) ∧
    R = ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t},
      ∫ x, signLoss (est x) θ.1 ∂(gaussianMarkovMeasure n d δ θ.1)}

/-- Global minimax risk over the ball `‖θ‖ ≤ t`. -/
noncomputable def globalMinimaxRisk (n d : ℕ) (δ t : ℝ) : ℝ :=
  (⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (_ : IsMarkovKernel κ),
    ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t},
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x))
        ∂(gaussianMarkovMeasure n d δ θ.1)).toReal

lemma localMinimaxERisk_le_det {n d : ℕ} {δ t : ℝ}
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) (hest : Measurable est) :
    localMinimaxERisk n d δ t ≤
      ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t},
        ∫⁻ x, ENNReal.ofReal (signLoss (est x) θ.1) ∂(gaussianMarkovMeasure n d δ θ.1) := by
  refine (iInf₂_le (Kernel.deterministic est hest)
    (Kernel.isMarkovKernel_deterministic hest)).trans_eq ?_
  refine iSup_congr fun θ ↦ lintegral_congr fun x ↦ ?_
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (signLoss y θ.1)) :=
    (measurable_signLoss.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [Kernel.deterministic_apply, lintegral_dirac' _ hm]

/-- Benchmark minimax rate `β(n, d, δ) = max(√(d / n), (δ d / n)^(1/4))`. -/
noncomputable def betaRate (n d : ℕ) (δ : ℝ) : ℝ :=
  max (Real.sqrt ((d : ℝ) / n)) (((δ * d) / n) ^ ((1 : ℝ) / 4))

lemma betaRate_def (n d : ℕ) (δ : ℝ) :
    betaRate n d δ = max (Real.sqrt ((d : ℝ) / n)) (((δ * d) / n) ^ ((1 : ℝ) / 4)) := rfl

lemma betaRate_nonneg (n d : ℕ) (δ : ℝ) : 0 ≤ betaRate n d δ :=
  le_max_of_le_left (Real.sqrt_nonneg _)

end LossAndMinimax

end Papers.arxiv_2206_02455
