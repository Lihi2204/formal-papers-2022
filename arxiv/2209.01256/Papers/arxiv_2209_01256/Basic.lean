module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ibrahim Ekren, Xin Zhang,
   "A PDE approach for regret bounds under partial monitoring", arXiv:2209.01256,
   https://arxiv.org/abs/2209.01256. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.MeasureTheory.Function.Floor

/-!
# Partial Monitoring Game Setup, Bayesian Belief Update, and Dynamic Programming Principle

Formalization of Section 1.1 and Section 2 of Bayraktar, Ekren, and Zhang, *A PDE approach for
regret bounds under partial monitoring* (`arXiv:2209.01256`).

## Main declarations

- `basisVec`, `subsetVec`, `onesVec`, `maxCoord`: basis/indicator vectors and max payoff.
- `ForecasterDist`, `AdvDist`, `Signal`, `signalOf`, `stepVec`, `hatAdv`: action distributions,
  signals $\{\pm i\}$, state increments, and signal marginals $\hat{a}(\pm i)$.
- `shiftMeasure`, `scaleMeasure`, `shiftWasserstein`, `scaleWasserstein`, `updateBelief`,
  `oneStepJointMeasure`: pushforwards on $\mathcal{P}(\mathbb{R}^K)$ and $\mathcal{P}_2$, explicit
  Bayesian update $l(m, a, y)$, and conditional law derivation.
- `History`, `AdvStrategy`, `ForecasterStrategy`, `terminalLaw`, `regret`, `valueFun`,
  `regretGame`, `valueGame`, `valueFun_succ`, `valueGame_dpp`: dynamic game and DPP.

## Source correspondence

- Sec. 1.1: `basisVec`, `subsetVec`, `onesVec`, `maxCoord`, `shiftMeasure`, `scaleMeasure`,
  `shiftWasserstein`, `scaleWasserstein`.
- Sec. 2: `ForecasterDist`, `AdvDist`, `Signal`, `signalOf`, `stepVec`, `History`, `AdvStrategy`,
  `ForecasterStrategy`, `regret`, `valueFun`, `regretGame`, `valueGame`.
- Sec. 2.1, Prop. 2.1: `hatAdv`, `updateBelief`, `oneStepJointMeasure`,
  `oneStepJointMeasure_signal_eq`, `cond_map_oneStepJointMeasure_eq`, `toMeasure_updateBelief_pos`,
  `toMeasure_updateBelief_neg`, `toMeasure_updateBelief_eq_zero`.
- Sec. 2.1, Thm. 2.1: `regret_succ`, `valueFun_succ`, `valueGame_dpp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2209_01256

private abbrev ProbRK (K : ℕ) : Type := ProbabilityMeasure (EuclideanSpace ℝ (Fin K))
private abbrev MeasRK (K : ℕ) : Type := Measure (EuclideanSpace ℝ (Fin K))

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-! ### Vectors and Payoff on $\mathbb{R}^K$ -/

section VectorsAndPayoff

/-- The $i$-th canonical basis vector $e_i$ in $\mathbb{R}^K$. -/
@[expose]
def basisVec (K : ℕ) (i : Fin K) : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single i (1 : ℝ)
/-- Unfolding formula for `basisVec`. -/
lemma basisVec_def (K : ℕ) (i : Fin K) : basisVec K i = EuclideanSpace.single i (1 : ℝ) := rfl
/-- Coordinate evaluation of `basisVec`. -/
@[simp, grind =] lemma basisVec_apply (K : ℕ) (i k : Fin K) :
    basisVec K i k = if k = i then (1 : ℝ) else 0 := by simp [basisVec_def]
/-- The indicator vector $e_j = \sum_{i \in j} e_i \in \mathbb{R}^K$ for $j \subseteq [K]$. -/
@[expose] def subsetVec (K : ℕ) (j : Finset (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  ∑ i ∈ j, EuclideanSpace.single i (1 : ℝ)
/-- Unfolding formula for `subsetVec`. -/
lemma subsetVec_def (K : ℕ) (j : Finset (Fin K)) :
    subsetVec K j = ∑ i ∈ j, EuclideanSpace.single i (1 : ℝ) := rfl
private lemma sum_euclidean_apply {ι : Type*} {K : ℕ} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin K)) (k : Fin K) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k :=
  map_sum (EuclideanSpace.proj k) f s
/-- Coordinate evaluation of `subsetVec`. -/
@[simp, grind =] lemma subsetVec_apply (K : ℕ) (j : Finset (Fin K)) (k : Fin K) :
    subsetVec K j k = if k ∈ j then (1 : ℝ) else 0 := by
  rw [subsetVec_def, sum_euclidean_apply]; simp
/-- The all-ones vector $e = \sum_{i=1}^K e_i \in \mathbb{R}^K$. -/
@[expose]
def onesVec (K : ℕ) : EuclideanSpace ℝ (Fin K) := ∑ i : Fin K, EuclideanSpace.single i (1 : ℝ)
/-- Unfolding formula for `onesVec`. -/
lemma onesVec_def (K : ℕ) : onesVec K = ∑ i : Fin K, EuclideanSpace.single i (1 : ℝ) := rfl
/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =] lemma onesVec_apply (K : ℕ) (k : Fin K) : onesVec K k = 1 := by
  rw [onesVec_def, sum_euclidean_apply]; simp
/-- `subsetVec K Finset.univ` equals `onesVec K`. -/
@[simp] lemma subsetVec_univ (K : ℕ) : subsetVec K Finset.univ = onesVec K := rfl
/-- `subsetVec K ∅` equals `0`. -/
@[simp] lemma subsetVec_empty (K : ℕ) : subsetVec K ∅ = 0 := by simp [subsetVec_def]
/-- Complementary indicator vectors sum to the all-ones vector. -/
lemma subsetVec_add_compl (K : ℕ) (j : Finset (Fin K)) :
    subsetVec K j + subsetVec K jᶜ = onesVec K := by
  ext k; change subsetVec K j k + subsetVec K jᶜ k = onesVec K k; by_cases hk : k ∈ j <;> simp [hk]
/-- Euclidean norm of `subsetVec K j`. -/
lemma norm_subsetVec (K : ℕ) (j : Finset (Fin K)) : ‖subsetVec K j‖ = √(j.card : ℝ) := by
  rw [EuclideanSpace.norm_eq]; simp [apply_ite]
/-- Uniform norm bound $\lVert e_j \rVert \le \sqrt{K}$. -/
lemma norm_subsetVec_le (K : ℕ) (j : Finset (Fin K)) : ‖subsetVec K j‖ ≤ √(K : ℝ) := by
  rw [norm_subsetVec]
  exact Real.sqrt_le_sqrt (by simpa using (Nat.cast_le (α := ℝ)).mpr j.card_le_univ)
/-- Euclidean norm of `onesVec K`. -/
lemma norm_onesVec (K : ℕ) : ‖onesVec K‖ = √(K : ℝ) := by simpa using norm_subsetVec K Finset.univ

/-- Maximum coordinate $x \mapsto \max_i x^i$ on $\mathbb{R}^K$ (totalized to $0$ when $K = 0$). -/
@[expose] def maxCoord {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) : ℝ :=
  if h : 0 < K then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ x i) else 0
/-- Unfolding formula for `maxCoord`. -/
lemma maxCoord_def {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) : maxCoord x =
    if h : 0 < K then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i ↦ x i) else 0 := rfl
/-- Every coordinate is bounded above by `maxCoord`. -/
lemma le_maxCoord {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) : x i ≤ maxCoord x := by
  have hK : 0 < K := Nat.zero_lt_of_lt i.isLt; rw [maxCoord_def]; split_ifs
  exact Finset.le_sup' (fun k : Fin K ↦ x k) (Finset.mem_univ i)
/-- If every coordinate of $x$ is at most $r$ and $0 < K$, then `maxCoord x ≤ r`. -/
lemma maxCoord_le {K : ℕ} {x : EuclideanSpace ℝ (Fin K)} {r : ℝ} (hK : 0 < K)
    (hx : ∀ i, x i ≤ r) : maxCoord x ≤ r := by
  rw [maxCoord_def]; split_ifs; exact Finset.sup'_le _ _ fun i _ ↦ hx i
/-- For $0 < K$, `maxCoord x` is attained at some coordinate $i$. -/
lemma exists_eq_maxCoord {K : ℕ} (hK : 0 < K) (x : EuclideanSpace ℝ (Fin K)) :
    ∃ i : Fin K, maxCoord x = x i := by
  rw [maxCoord_def]; split_ifs
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun i : Fin K ↦ x i)
  exact ⟨i, hi⟩
/-- `maxCoord 0 = 0`. -/
@[simp] lemma maxCoord_zero (K : ℕ) : maxCoord (0 : EuclideanSpace ℝ (Fin K)) = 0 := by
  by_cases hK : 0 < K
  · exact le_antisymm (maxCoord_le hK fun _ ↦ le_rfl) (le_maxCoord 0 ⟨0, hK⟩)
  · simp [maxCoord_def, hK]
/-- Translation equivariance of `maxCoord` along multiples of the all-ones vector when $0 < K$. -/
@[simp] lemma maxCoord_add_smul_onesVec {K : ℕ} (hK : 0 < K) (x : EuclideanSpace ℝ (Fin K))
    (c : ℝ) : maxCoord (x + c • onesVec K) = maxCoord x + c := by
  refine le_antisymm (maxCoord_le hK fun i ↦ by
    change x i + c * onesVec K i ≤ _; simp [le_maxCoord x i]) ?_
  obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x; rw [hi]
  have hle := le_maxCoord (x + c • onesVec K) i
  change x i + c * onesVec K i ≤ _ at hle; simpa using hle
/-- Positive homogeneity of `maxCoord` for nonnegative scalars. -/
lemma maxCoord_smul_nonneg {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) {c : ℝ} (hc : 0 ≤ c) :
    maxCoord (c • x) = c * maxCoord x := by
  by_cases hK : 0 < K
  · refine le_antisymm (maxCoord_le hK fun i ↦
      mul_le_mul_of_nonneg_left (le_maxCoord x i) hc) ?_
    obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x; rw [hi]; exact le_maxCoord (c • x) i
  · simp [maxCoord_def, hK]
private lemma abs_coord_le_norm {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) (i : Fin K) :
    |x i| ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (abs_nonneg (x i)), ← Real.sqrt_sq (norm_nonneg x), sq_abs]
  refine Real.sqrt_le_sqrt ?_; rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ i)
/-- Absolute value of `maxCoord` is bounded by the Euclidean norm. -/
lemma abs_maxCoord_le_norm {K : ℕ} (x : EuclideanSpace ℝ (Fin K)) : |maxCoord x| ≤ ‖x‖ := by
  by_cases hK : 0 < K
  · obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x; rw [hi]; exact abs_coord_le_norm x i
  · simp [maxCoord_def, hK]
/-- `maxCoord` is $1$-Lipschitz in the Euclidean norm. -/
lemma abs_maxCoord_sub_le {K : ℕ} (x y : EuclideanSpace ℝ (Fin K)) :
    |maxCoord x - maxCoord y| ≤ ‖x - y‖ := by
  by_cases hK : 0 < K
  · refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_eq_maxCoord hK x; rw [hi]
      exact ((sub_le_sub_left (le_maxCoord y i) _).trans (le_abs_self _)).trans
        (abs_coord_le_norm (x - y) i)
    · obtain ⟨i, hi⟩ := exists_eq_maxCoord hK y; rw [hi]
      exact ((sub_le_sub_left (le_maxCoord x i) _).trans (le_abs_self _)).trans
        ((abs_coord_le_norm (y - x) i).trans_eq (norm_sub_rev y x))
  · simp [maxCoord_def, hK]
/-- `maxCoord` is $1$-Lipschitz. -/
lemma lipschitzWith_maxCoord (K : ℕ) : LipschitzWith 1 (maxCoord (K := K)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_maxCoord_sub_le x y
/-- `maxCoord` is continuous on $\mathbb{R}^K$. -/
lemma continuous_maxCoord (K : ℕ) : Continuous (maxCoord (K := K)) :=
  (lipschitzWith_maxCoord K).continuous
/-- `maxCoord` is Borel measurable on $\mathbb{R}^K$. -/
lemma measurable_maxCoord (K : ℕ) : Measurable (maxCoord (K := K)) :=
  (continuous_maxCoord K).measurable
/-- `maxCoord` is integrable whenever the Euclidean norm is integrable. -/
lemma integrable_maxCoord_of_norm {K : ℕ}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (fun x : EuclideanSpace ℝ (Fin K) ↦ ‖x‖)
      (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))) :=
  hm.mono' (continuous_maxCoord K).aestronglyMeasurable
    (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_maxCoord_le_norm x)

end VectorsAndPayoff

/-! ### Action Spaces, Signal Space, and Marginals -/

section ActionsAndSignals

/-- Mixed strategies of the forecaster on $[K]$: probability distributions on `Fin K`. -/
@[expose] def ForecasterDist (K : ℕ) : Type := {b : Fin K → ℝ // ProbabilityTheory.IsProbDist b}
/-- Subtype Euclidean topology on `ForecasterDist K`. -/
instance instTopologicalSpaceForecasterDist (K : ℕ) : TopologicalSpace (ForecasterDist K) :=
  inferInstanceAs (TopologicalSpace {b : Fin K → ℝ // ProbabilityTheory.IsProbDist b})
/-- Subtype Borel measurable structure on `ForecasterDist K`. -/
instance instMeasurableSpaceForecasterDist (K : ℕ) : MeasurableSpace (ForecasterDist K) :=
  inferInstanceAs (MeasurableSpace {b : Fin K → ℝ // ProbabilityTheory.IsProbDist b})
/-- Subtype `BorelSpace` instance on `ForecasterDist K`. -/
@[expose] instance instBorelSpaceForecasterDist (K : ℕ) : BorelSpace (ForecasterDist K) :=
  inferInstanceAs (BorelSpace {b : Fin K → ℝ // ProbabilityTheory.IsProbDist b})
/-- Extensionality for `ForecasterDist K`. -/
@[ext] lemma ForecasterDist.ext {K : ℕ} {b₁ b₂ : ForecasterDist K} (h : ∀ i, b₁.1 i = b₂.1 i) :
    b₁ = b₂ := Subtype.ext (funext h)
/-- Coordinate evaluation on `ForecasterDist K` is continuous. -/
lemma continuous_forecasterDist_apply {K : ℕ} (i : Fin K) :
    Continuous (fun b : ForecasterDist K ↦ b.1 i) :=
  (continuous_apply i).comp continuous_subtype_val
/-- Coordinate evaluation on `ForecasterDist K` is measurable. -/
lemma measurable_forecasterDist_apply {K : ℕ} (i : Fin K) :
    Measurable (fun b : ForecasterDist K ↦ b.1 i) := (continuous_forecasterDist_apply i).measurable
/-- Deterministic forecaster strategy concentrated on action $i \in [K]$. -/
@[expose] def diracForecaster {K : ℕ} (i : Fin K) : ForecasterDist K :=
  ⟨fun k ↦ if k = i then 1 else 0, ProbabilityTheory.isProbDist_ite_eq i⟩
/-- Coordinate evaluation of `diracForecaster`. -/
@[simp, grind =] lemma diracForecaster_apply {K : ℕ} (i k : Fin K) :
    (diracForecaster i).1 k = if k = i then 1 else 0 := rfl

/-- Mixed strategies of the adversary on $\{0,1\}^K$. -/
@[expose] def AdvDist (K : ℕ) : Type := {a : Finset (Fin K) → ℝ // ProbabilityTheory.IsProbDist a}
/-- Subtype Euclidean topology on `AdvDist K`. -/
instance instTopologicalSpaceAdvDist (K : ℕ) : TopologicalSpace (AdvDist K) :=
  inferInstanceAs (TopologicalSpace {a : Finset (Fin K) → ℝ // ProbabilityTheory.IsProbDist a})
/-- Subtype Borel measurable structure on `AdvDist K`. -/
instance instMeasurableSpaceAdvDist (K : ℕ) : MeasurableSpace (AdvDist K) :=
  inferInstanceAs (MeasurableSpace {a : Finset (Fin K) → ℝ // ProbabilityTheory.IsProbDist a})
/-- Subtype `BorelSpace` instance on `AdvDist K`. -/
@[expose] instance instBorelSpaceAdvDist (K : ℕ) : BorelSpace (AdvDist K) :=
  inferInstanceAs (BorelSpace {a : Finset (Fin K) → ℝ // ProbabilityTheory.IsProbDist a})
/-- Extensionality for `AdvDist K`. -/
@[ext] lemma AdvDist.ext {K : ℕ} {a₁ a₂ : AdvDist K} (h : ∀ j, a₁.1 j = a₂.1 j) : a₁ = a₂ :=
  Subtype.ext (funext h)
/-- Coordinate evaluation on `AdvDist K` is continuous. -/
lemma continuous_advDist_apply {K : ℕ} (j : Finset (Fin K)) :
    Continuous (fun a : AdvDist K ↦ a.1 j) := (continuous_apply j).comp continuous_subtype_val
/-- Coordinate evaluation on `AdvDist K` is measurable. -/
lemma measurable_advDist_apply {K : ℕ} (j : Finset (Fin K)) :
    Measurable (fun a : AdvDist K ↦ a.1 j) := (continuous_advDist_apply j).measurable
/-- Deterministic adversary strategy concentrated on reward subset $j \subseteq [K]$. -/
@[expose] def diracAdv {K : ℕ} (j : Finset (Fin K)) : AdvDist K :=
  ⟨fun j' ↦ if j' = j then 1 else 0, ProbabilityTheory.isProbDist_ite_eq j⟩
/-- `AdvDist K` is nonempty for all $K$. -/
@[expose] instance instNonemptyAdvDist (K : ℕ) : Nonempty (AdvDist K) := ⟨diracAdv ∅⟩
/-- Coordinate evaluation of `diracAdv`. -/
@[simp, grind =] lemma diracAdv_apply {K : ℕ} (j j' : Finset (Fin K)) :
    (diracAdv j).1 j' = if j' = j then 1 else 0 := rfl

/-- Signal space $\{\pm i : i \in [K]\}$, encoded as `Fin K × Bool`. -/
abbrev Signal (K : ℕ) : Type := Fin K × Bool
/-- Observation signal produced when the forecaster plays $i$ and the adversary picks subset $j$. -/
@[expose] def signalOf {K : ℕ} (i : Fin K) (j : Finset (Fin K)) : Signal K := (i, decide (i ∈ j))
/-- Unfolding formula for `signalOf`. -/
lemma signalOf_def {K : ℕ} (i : Fin K) (j : Finset (Fin K)) :
    signalOf i j = (i, decide (i ∈ j)) := rfl
/-- Characterization of `signalOf i j = y`. -/
@[simp] lemma signalOf_eq_iff {K : ℕ} (i : Fin K) (j : Finset (Fin K)) (y : Signal K) :
    signalOf i j = y ↔ i = y.1 ∧ decide (i ∈ j) = y.2 := Prod.ext_iff
/-- Decomposition of a sum over `Signal K` into positive and negative signals. -/
lemma sum_signal {K : ℕ} {M : Type*} [AddCommMonoid M] (f : Signal K → M) :
    ∑ y : Signal K, f y = ∑ i : Fin K, (f (i, true) + f (i, false)) := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun i _ ↦ by simp [add_comm]
/-- Decomposition of a sum over `Fin K × Finset (Fin K)` by the induced signal `signalOf`. -/
lemma sum_action_by_signal {K : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin K → Finset (Fin K) → M) :
    ∑ i : Fin K, ∑ j : Finset (Fin K), f i j =
      ∑ y : Signal K, ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y), f y.1 j := by
  rw [sum_signal]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [show ∀ j, (signalOf i j = (i, true)) ↔ i ∈ j by simp [signalOf_def],
    show ∀ j, (signalOf i j = (i, false)) ↔ i ∉ j by simp [signalOf_def]]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- Single-round state increment $e_j - \mathbf{1}_{i \in j} e \in \mathbb{R}^K$. -/
@[expose] def stepVec {K : ℕ} (i : Fin K) (j : Finset (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  subsetVec K j - (if i ∈ j then (1 : ℝ) else 0) • onesVec K
/-- Unfolding formula for `stepVec`. -/
lemma stepVec_def {K : ℕ} (i : Fin K) (j : Finset (Fin K)) :
    stepVec i j = subsetVec K j - (if i ∈ j then (1 : ℝ) else 0) • onesVec K := rfl
/-- When $i \in j$, the state increment equals $-e_{j^c}$. -/
@[simp] lemma stepVec_of_mem {K : ℕ} {i : Fin K} {j : Finset (Fin K)} (hi : i ∈ j) :
    stepVec i j = -subsetVec K jᶜ := by
  simp only [stepVec_def, hi, ↓reduceIte, one_smul]; rw [← subsetVec_add_compl K j]; abel
/-- When $i \notin j$, the state increment equals $e_j$. -/
@[simp] lemma stepVec_of_not_mem {K : ℕ} {i : Fin K} {j : Finset (Fin K)} (hi : i ∉ j) :
    stepVec i j = subsetVec K j := by simp [stepVec_def, hi]
/-- Uniform Euclidean norm bound $\lVert \Delta X \rVert \le \sqrt{K}$. -/
lemma norm_stepVec_le {K : ℕ} (i : Fin K) (j : Finset (Fin K)) : ‖stepVec i j‖ ≤ √(K : ℝ) := by
  by_cases hi : i ∈ j
  · rw [stepVec_of_mem hi, norm_neg]; exact norm_subsetVec_le K jᶜ
  · rw [stepVec_of_not_mem hi]; exact norm_subsetVec_le K j

/-- Marginal signal probability $\hat{a}(y)$ given adversary mixed action $a$. -/
@[expose] def hatAdv {K : ℕ} (a : AdvDist K) (y : Signal K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y), a.1 j
/-- Unfolding formula for `hatAdv`. -/
lemma hatAdv_def {K : ℕ} (a : AdvDist K) (y : Signal K) :
    hatAdv a y = ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y), a.1 j := rfl
/-- Formula for `hatAdv` on positive signals $(i, \mathrm{true})$. -/
lemma hatAdv_true {K : ℕ} (a : AdvDist K) (i : Fin K) :
    hatAdv a (i, true) = ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j), a.1 j := by
  rw [hatAdv_def]; congr 1; ext j; simp [signalOf_def]
/-- Formula for `hatAdv` on negative signals $(i, \mathrm{false})$. -/
lemma hatAdv_false {K : ℕ} (a : AdvDist K) (i : Fin K) :
    hatAdv a (i, false) = ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j), a.1 j := by
  rw [hatAdv_def]; congr 1; ext j; simp [signalOf_def]
/-- `hatAdv a y` is nonnegative. -/
lemma hatAdv_nonneg {K : ℕ} (a : AdvDist K) (y : Signal K) : 0 ≤ hatAdv a y :=
  Finset.sum_nonneg fun j _ ↦ a.2.nonneg j
/-- `hatAdv a y` is at most $1$. -/
lemma hatAdv_le_one {K : ℕ} (a : AdvDist K) (y : Signal K) : hatAdv a y ≤ 1 := by
  rw [hatAdv_def, ← a.2.sum_eq_one]; exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ a.2.nonneg j
/-- For every $i \in [K]$, $\hat{a}(i) + \hat{a}(-i) = 1$. -/
@[simp] lemma hatAdv_true_add_false {K : ℕ} (a : AdvDist K) (i : Fin K) :
    hatAdv a (i, true) + hatAdv a (i, false) = 1 := by
  rw [hatAdv_true, hatAdv_false, Finset.sum_filter_add_sum_filter_not, a.2.sum_eq_one]
/-- Evaluation of `hatAdv` on a deterministic adversary action. -/
lemma hatAdv_diracAdv {K : ℕ} (j : Finset (Fin K)) (y : Signal K) :
    hatAdv (diracAdv j) y = if signalOf y.1 j = y then 1 else 0 := by
  rw [hatAdv_def]; by_cases hy : signalOf y.1 j = y
  · simp only [hy, ↓reduceIte, diracAdv_apply]; rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; exact absurd hy h
  · simp only [hy, ↓reduceIte, diracAdv_apply]; exact Finset.sum_eq_zero fun j' hj' ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp [show j' ≠ j from fun h ↦ hy (h ▸ hj')]
/-- `fun a ↦ hatAdv a y` is continuous on `AdvDist K`. -/
lemma continuous_hatAdv {K : ℕ} (y : Signal K) : Continuous (fun a : AdvDist K ↦ hatAdv a y) := by
  unfold hatAdv; classical
  refine Finset.induction_on (Finset.univ.filter fun j ↦ signalOf y.1 j = y)
    continuous_const fun j s hjs ih ↦ ?_
  rw [show (fun a : AdvDist K ↦ ∑ j' ∈ insert j s, a.1 j') =
    fun a ↦ a.1 j + ∑ j' ∈ s, a.1 j' from funext fun a ↦ Finset.sum_insert hjs]
  exact (continuous_advDist_apply j).add ih
/-- `fun a ↦ hatAdv a y` is Borel measurable on `AdvDist K`. -/
lemma measurable_hatAdv {K : ℕ} (y : Signal K) : Measurable (fun a : AdvDist K ↦ hatAdv a y) :=
  (continuous_hatAdv y).measurable
end ActionsAndSignals

/-! ### Measure Shifts, Rescalings, and Bayesian Belief Update -/

section MeasuresAndBayes

/-- Translation pushforward $m_{\sharp v} = (\mathrm{Id} + v)_\# m$ on
$\mathcal{P}(\mathbb{R}^K)$. -/
@[expose] def shiftMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) := m.map (· + v)
/-- Unfolding formula for `shiftMeasure`. -/
lemma shiftMeasure_def {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) : shiftMeasure m v = m.map (· + v) := rfl
/-- Underlying measure of `shiftMeasure`. -/
@[simp] lemma toMeasure_shiftMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) :
    (shiftMeasure m v : Measure (EuclideanSpace ℝ (Fin K))) = (m : Measure _).map (· + v) := rfl
/-- Scaling pushforward $m^{*\lambda} = (\lambda \, \mathrm{Id})_\# m$ on
$\mathcal{P}(\mathbb{R}^K)$. -/
@[expose] def scaleMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (lam : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) := m.map (lam • ·)
/-- Unfolding formula for `scaleMeasure`. -/
lemma scaleMeasure_def {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (lam : ℝ) :
    scaleMeasure m lam = m.map (lam • ·) := rfl
/-- Underlying measure of `scaleMeasure`. -/
@[simp] lemma toMeasure_scaleMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (lam : ℝ) :
    (scaleMeasure m lam : Measure (EuclideanSpace ℝ (Fin K))) = (m : Measure _).map (lam • ·) := rfl
/-- Shifting by $0$ leaves the measure unchanged. -/
@[simp] lemma shiftMeasure_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    shiftMeasure m 0 = m := by apply ProbabilityMeasure.toMeasure_injective; simp
/-- Scaling by $1$ leaves the measure unchanged. -/
@[simp] lemma scaleMeasure_one {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    scaleMeasure m 1 = m := by apply ProbabilityMeasure.toMeasure_injective; simp
/-- Scaling by $0$ produces the Dirac mass at $0$. -/
@[simp] lemma scaleMeasure_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) :
    scaleMeasure m 0 = diracProba 0 :=
  ProbabilityMeasure.toMeasure_injective (by simp [diracProba])
/-- Successive translations add: $(m_{\sharp u})_{\sharp v} = m_{\sharp (u + v)}$. -/
lemma shiftMeasure_shiftMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (u v : EuclideanSpace ℝ (Fin K)) :
    shiftMeasure (shiftMeasure m u) v = shiftMeasure m (u + v) := by
  apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_shiftMeasure, toMeasure_shiftMeasure,
    toMeasure_shiftMeasure, Measure.map_map (continuous_add_const _).measurable
      (continuous_add_const _).measurable]; congr 1; ext1 x; simp [add_assoc]
/-- Successive scalings multiply: $(m^{*\lambda_1})^{*\lambda_2} = m^{*(\lambda_2 \lambda_1)}$. -/
lemma scaleMeasure_mul {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (lam₁ lam₂ : ℝ) : scaleMeasure (scaleMeasure m lam₁) lam₂ = scaleMeasure m (lam₂ * lam₁) := by
  apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_scaleMeasure, toMeasure_scaleMeasure,
    toMeasure_scaleMeasure, Measure.map_map (continuous_const_smul _).measurable
      (continuous_const_smul _).measurable]; congr 1; ext1 x; simp [mul_smul]
/-- Scaling commutes with translation via rescaled shift. -/
lemma scaleMeasure_shiftMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) (lam : ℝ) :
    scaleMeasure (shiftMeasure m v) lam = shiftMeasure (scaleMeasure m lam) (lam • v) := by
  apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_scaleMeasure, toMeasure_shiftMeasure,
    toMeasure_shiftMeasure, toMeasure_scaleMeasure,
    Measure.map_map (continuous_const_smul _).measurable (continuous_add_const _).measurable,
    Measure.map_map (continuous_add_const _).measurable (continuous_const_smul _).measurable]
  congr 1; ext1 x; simp [smul_add]
/-- Integration against `shiftMeasure m v`. -/
lemma integral_shiftMeasure {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (v : EuclideanSpace ℝ (Fin K))
    {f : EuclideanSpace ℝ (Fin K) → E}
    (hf : AEStronglyMeasurable f (shiftMeasure m v : Measure _)) :
    ∫ x, f x ∂(shiftMeasure m v : Measure (EuclideanSpace ℝ (Fin K))) =
      ∫ x, f (x + v) ∂(m : Measure (EuclideanSpace ℝ (Fin K))) :=
  integral_map (continuous_add_const v).measurable.aemeasurable hf
/-- Integration against `scaleMeasure m lam`. -/
lemma integral_scaleMeasure {K : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin K) → E}
    (hf : AEStronglyMeasurable f (scaleMeasure m lam : Measure _)) :
    ∫ x, f x ∂(scaleMeasure m lam : Measure (EuclideanSpace ℝ (Fin K))) =
      ∫ x, f (lam • x) ∂(m : Measure (EuclideanSpace ℝ (Fin K))) :=
  integral_map (continuous_const_smul lam).measurable.aemeasurable hf
/-- Integrability of `fun x ↦ maxCoord (x + v)` under $m$ is equivalent to integrability of
`maxCoord` under $m$. -/
lemma integrable_maxCoord_add_iff {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (v : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ maxCoord (x + v)) (m : Measure (EuclideanSpace ℝ (Fin K))) ↔
      Integrable maxCoord (m : Measure (EuclideanSpace ℝ (Fin K))) := by
  have hdiff : Integrable (fun x ↦ maxCoord (x + v) - maxCoord x) (m : MeasRK K) :=
    Integrable.of_bound (((continuous_maxCoord K).comp (continuous_add_const v)).sub
      (continuous_maxCoord K)).aestronglyMeasurable ‖v‖ (.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs, add_sub_cancel_left] using abs_maxCoord_sub_le (x + v) x)
  exact ⟨fun hv ↦ (hv.sub hdiff).congr (.of_forall fun x ↦ by simp),
    fun hm ↦ (hm.add hdiff).congr (.of_forall fun x ↦ by simp)⟩
/-- `maxCoord` is integrable against `shiftMeasure m v` iff it is integrable against $m$. -/
lemma integrable_maxCoord_shiftMeasure_iff {K : ℕ}
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) (v : EuclideanSpace ℝ (Fin K)) :
    Integrable maxCoord (shiftMeasure m v : Measure (EuclideanSpace ℝ (Fin K))) ↔
      Integrable maxCoord (m : Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [toMeasure_shiftMeasure, integrable_map_measure (continuous_maxCoord K).aestronglyMeasurable
    (continuous_add_const v).measurable.aemeasurable]; exact integrable_maxCoord_add_iff m v
/-- Translation preserves finite $p$-moments for every exponent $p$. -/
lemma hasFiniteMoment_shiftMeasure {K : ℕ} {p : ℝ≥0∞}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : TauCeti.HasFiniteMoment p (m : Measure (EuclideanSpace ℝ (Fin K))))
    (v : EuclideanSpace ℝ (Fin K)) :
    TauCeti.HasFiniteMoment p (shiftMeasure m v : Measure (EuclideanSpace ℝ (Fin K))) :=
  hm.map (fun _ ↦ measurable_edist_right) (continuous_add_const v).measurable
    (isometry_add_right v).lipschitzWith
/-- Scaling preserves finite $p$-moments for every exponent $p$. -/
lemma hasFiniteMoment_scaleMeasure {K : ℕ} {p : ℝ≥0∞}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : TauCeti.HasFiniteMoment p (m : Measure (EuclideanSpace ℝ (Fin K)))) (lam : ℝ) :
    TauCeti.HasFiniteMoment p (scaleMeasure m lam : Measure (EuclideanSpace ℝ (Fin K))) :=
  hm.map (fun _ ↦ measurable_edist_right) (continuous_const_smul lam).measurable
    (K := ‖lam‖₊) (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp [dist_eq_norm, ← smul_sub, norm_smul])
/-- Translation pushforward lifted to the $2$-Wasserstein space $\mathcal{P}_2(\mathbb{R}^K)$. -/
@[expose] def shiftWasserstein {K : ℕ} (v : EuclideanSpace ℝ (Fin K))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) :=
  TauCeti.WassersteinSpace.map (· + v) (fun _ ↦ measurable_edist_right)
    (continuous_add_const v).measurable (isometry_add_right v).lipschitzWith m
/-- Underlying probability measure of `shiftWasserstein`. -/
@[simp] lemma coe_shiftWasserstein {K : ℕ} (v : EuclideanSpace ℝ (Fin K))
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    (shiftWasserstein v m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
      shiftMeasure (m : ProbabilityMeasure _) v := TauCeti.WassersteinSpace.coe_map _ _ _ _ m
/-- Rescaling pushforward lifted to the $2$-Wasserstein space $\mathcal{P}_2(\mathbb{R}^K)$. -/
@[expose] def scaleWasserstein {K : ℕ} (lam : ℝ)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K)) :=
  TauCeti.WassersteinSpace.map (lam • ·) (fun _ ↦ measurable_edist_right)
    (continuous_const_smul lam).measurable (K := ‖lam‖₊)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by simp [dist_eq_norm, ← smul_sub, norm_smul]) m
/-- Underlying probability measure of `scaleWasserstein`. -/
@[simp] lemma coe_scaleWasserstein {K : ℕ} (lam : ℝ)
    (m : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin K))) :
    (scaleWasserstein lam m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) =
      scaleMeasure (m : ProbabilityMeasure _) lam := TauCeti.WassersteinSpace.coe_map _ _ _ _ m

private abbrev sigSet {K : ℕ} (y : Signal K) : Finset (Finset (Fin K)) :=
  Finset.univ.filter fun j ↦ signalOf y.1 j = y

/-- Bayesian belief update $l(m, a, y) \in \mathcal{P}(\mathbb{R}^K)$ given current belief $m$,
adversary action $a$, and signal $y$, with $l(m, a, y) = \delta_0$ when $\hat{a}(y) = 0$. -/
@[expose] def updateBelief {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (y : Signal K) : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) :=
  ⟨if hatAdv a y = 0 then Measure.dirac 0
    else ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y),
      ENNReal.ofReal (a.1 j / hatAdv a y) •
        (shiftMeasure m (stepVec y.1 j) : Measure (EuclideanSpace ℝ (Fin K))), by
    refine ⟨?_⟩; split_ifs with h0
    · simp
    · have hpos : 0 < hatAdv a y := lt_of_le_of_ne (hatAdv_nonneg a y) (Ne.symm h0)
      rw [measure_finset_sum_apply]; simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg (a.2.nonneg j) hpos.le),
        ← Finset.sum_div, ← hatAdv_def, div_self h0, ENNReal.ofReal_one]⟩
/-- When $\hat{a}(y) = 0$, the Bayesian belief update equals $\delta_0$. -/
lemma toMeasure_updateBelief_eq_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (h0 : hatAdv a y = 0) :
    (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) = Measure.dirac 0 := by
  simp [updateBelief, h0]
/-- Explicit finite-mixture formula for the Bayesian belief update when $\hat{a}(y) \ne 0$. -/
lemma toMeasure_updateBelief_of_ne_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hne : hatAdv a y ≠ 0) :
    (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y), ENNReal.ofReal (a.1 j / hatAdv a y) •
        (shiftMeasure m (stepVec y.1 j) : Measure (EuclideanSpace ℝ (Fin K))) := by
  simp [updateBelief, hne]
/-- Explicit Bayesian belief update for positive signal $y = (i, \mathrm{true})$. -/
lemma toMeasure_updateBelief_pos {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {i : Fin K} (hne : hatAdv a (i, true) ≠ 0) :
    (updateBelief m a (i, true) : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j),
        ENNReal.ofReal (a.1 j / hatAdv a (i, true)) •
          (shiftMeasure m (-subsetVec K jᶜ) : Measure _) := by
  rw [toMeasure_updateBelief_of_ne_zero m hne, show
    Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, true)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∈ j) from by ext j; simp [signalOf_def]]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [stepVec_of_mem hj]
/-- Explicit Bayesian belief update for negative signal $y = (i, \mathrm{false})$. -/
lemma toMeasure_updateBelief_neg {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {i : Fin K} (hne : hatAdv a (i, false) ≠ 0) :
    (updateBelief m a (i, false) : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j),
        ENNReal.ofReal (a.1 j / hatAdv a (i, false)) •
          (shiftMeasure m (subsetVec K j) : Measure _) := by
  rw [toMeasure_updateBelief_of_ne_zero m hne, show
    Finset.univ.filter (fun j : Finset (Fin K) ↦ signalOf i j = (i, false)) =
      Finset.univ.filter (fun j : Finset (Fin K) ↦ i ∉ j) from by ext j; simp [signalOf_def]]
  exact Finset.sum_congr rfl fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; rw [stepVec_of_not_mem hj]
/-- Integration against `updateBelief m a y` when $0 < \hat{a}(y)$. -/
lemma integral_updateBelief_of_pos {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hpos : 0 < hatAdv a y) {f : EuclideanSpace ℝ (Fin K) → ℝ}
    (hf : ∀ j, signalOf y.1 j = y →
      Integrable f (shiftMeasure m (stepVec y.1 j) : Measure (EuclideanSpace ℝ (Fin K)))) :
    ∫ x, f x ∂(updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ signalOf y.1 j = y), (a.1 j / hatAdv a y) *
        ∫ x, f x ∂(shiftMeasure m (stepVec y.1 j) : Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [toMeasure_updateBelief_of_ne_zero m hpos.ne', integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul,
      ENNReal.toReal_ofReal (div_nonneg (a.2.nonneg j) hpos.le)]
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact (hf j hj).smul_measure ENNReal.ofReal_ne_top
/-- `maxCoord` is integrable against `updateBelief m a y` whenever it is integrable against $m$. -/
lemma integrable_maxCoord_updateBelief {K : ℕ} {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))))
    (a : AdvDist K) (y : Signal K) :
    Integrable (maxCoord (K := K)) (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) := by
  by_cases h0 : hatAdv a y = 0
  · rw [toMeasure_updateBelief_eq_zero m h0]; exact integrable_dirac (by simp)
  · rw [toMeasure_updateBelief_of_ne_zero m h0]; exact integrable_finsetSum_measure.mpr fun j _ ↦
      ((integrable_maxCoord_shiftMeasure_iff m (stepVec y.1 j)).mpr hm).smul_measure
        ENNReal.ofReal_ne_top
/-- When $\hat{a}(y) \ne 0$, integrability of `maxCoord` against `updateBelief m a y` is
equivalent to integrability against $m$. -/
lemma integrable_maxCoord_updateBelief_iff {K : ℕ}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))} {a : AdvDist K} {y : Signal K}
    (hne : hatAdv a y ≠ 0) :
    Integrable (maxCoord (K := K)) (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) ↔
      Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))) := by
  refine ⟨fun hup ↦ ?_, fun hm ↦ integrable_maxCoord_updateBelief hm a y⟩
  have hpos : 0 < hatAdv a y := lt_of_le_of_ne (hatAdv_nonneg a y) (Ne.symm hne)
  obtain ⟨j₀, hj₀, haj₀⟩ : ∃ j, signalOf y.1 j = y ∧ 0 < a.1 j := by
    by_contra! hle; apply hne; rw [hatAdv_def]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact le_antisymm (hle j hj) (a.2.nonneg j)
  have hle_sum : ENNReal.ofReal (a.1 j₀ / hatAdv a y) •
      (shiftMeasure m (stepVec y.1 j₀) : MeasRK K) ≤ (updateBelief m a y : MeasRK K) := by
    rw [toMeasure_updateBelief_of_ne_zero m hne]
    exact Finset.single_le_sum (f := fun j ↦ ENNReal.ofReal (a.1 j / hatAdv a y) •
      (shiftMeasure m (stepVec y.1 j) : MeasRK K)) (fun _ _ ↦ bot_le)
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj₀)
  have hc0 : ENNReal.ofReal (a.1 j₀ / hatAdv a y) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (div_pos haj₀ hpos)
  have hinv := (hup.mono_measure hle_sum).smul_measure
    (c := (ENNReal.ofReal (a.1 j₀ / hatAdv a y))⁻¹) (ENNReal.inv_ne_top.mpr hc0)
  rw [smul_smul, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul] at hinv
  exact (integrable_maxCoord_shiftMeasure_iff m (stepVec y.1 j₀)).mp hinv
/-- Bayesian belief update preserves finite $p$-moments for every exponent $p$. -/
lemma hasFiniteMoment_updateBelief {K : ℕ} {p : ℝ≥0∞}
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : TauCeti.HasFiniteMoment p (m : Measure (EuclideanSpace ℝ (Fin K))))
    (a : AdvDist K) (y : Signal K) :
    TauCeti.HasFiniteMoment p (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) := by
  by_cases h0 : hatAdv a y = 0
  · rw [toMeasure_updateBelief_eq_zero m h0]; exact TauCeti.hasFiniteMoment_dirac p 0
  · rw [toMeasure_updateBelief_of_ne_zero m h0]; classical
    refine Finset.induction_on (Finset.univ.filter fun j ↦ signalOf y.1 j = y)
      (by rw [Finset.sum_empty]; exact TauCeti.hasFiniteMoment_def.2 ⟨0, MemLp.of_eNorm_bound
        (C := 0) measurable_edist_right.aestronglyMeasurable (by simp) (by simp)⟩)
      fun j s hjs ih ↦ ?_
    rw [Finset.sum_insert hjs, add_comm]
    have _ : IsFiniteMeasure (ENNReal.ofReal (a.1 j / hatAdv a y) •
        (shiftMeasure m (stepVec y.1 j) : MeasRK K)) := ⟨by simp⟩
    exact ih.add_measure
      ((hasFiniteMoment_shiftMeasure hm (stepVec y.1 j)).smul_measure ENNReal.ofReal_ne_top)
/-- Translation commutes with the Bayesian belief update whenever $\hat{a}(y) \ne 0$. -/
lemma shiftMeasure_updateBelief {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    {a : AdvDist K} {y : Signal K} (hne : hatAdv a y ≠ 0) (v : EuclideanSpace ℝ (Fin K)) :
    shiftMeasure (updateBelief m a y) v = updateBelief (shiftMeasure m v) a y := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_shiftMeasure, toMeasure_updateBelief_of_ne_zero m hne,
    toMeasure_updateBelief_of_ne_zero (shiftMeasure m v) hne]
  have hm : Measurable (fun x : EuclideanSpace ℝ (Fin K) ↦ x + v) :=
    (continuous_add_const v).measurable
  classical
  refine Finset.induction_on (Finset.univ.filter fun j ↦ signalOf y.1 j = y)
    (by simp [Measure.map_zero]) fun j s hjs ih ↦ ?_
  rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Measure.map_add _ _ hm, ih,
    Measure.map_smul _ hm.aemeasurable]; simp_rw [toMeasure_shiftMeasure]
  rw [Measure.map_map hm (continuous_add_const (stepVec y.1 j)).measurable,
    Measure.map_map (continuous_add_const (stepVec y.1 j)).measurable hm]
  congr 2; congr 1; ext1 x; simp [add_assoc, add_comm v (stepVec y.1 j)]

/-- One-step joint law of $(X, I, J)$ on $\mathbb{R}^K \times [K] \times 2^{[K]}$. -/
@[expose] def oneStepJointMeasure {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) :
    Measure (EuclideanSpace ℝ (Fin K) × (Fin K × Finset (Fin K))) :=
  (m : Measure _).prod ((b.2.toPMF.toMeasure).prod (a.2.toPMF.toMeasure))
/-- Unfolding formula for `oneStepJointMeasure`. -/
lemma oneStepJointMeasure_def {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) : oneStepJointMeasure m a b =
      (m : Measure _).prod ((b.2.toPMF.toMeasure).prod (a.2.toPMF.toMeasure)) := rfl
private lemma signal_set_eq {K : ℕ} (y : Signal K) :
    {ω : EuclideanSpace ℝ (Fin K) × (Fin K × Finset (Fin K)) | signalOf ω.2.1 ω.2.2 = y} =
      Set.univ ×ˢ ({y.1} ×ˢ {j : Finset (Fin K) | signalOf y.1 j = y}) := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_singleton_iff,
    signalOf_eq_iff]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩⟩
/-- Signal probability identity $\mathbb{P}^{a, b}(Y = y) = b(y_1) \, \hat{a}(y)$. -/
theorem oneStepJointMeasure_signal_eq {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) (y : Signal K) :
    oneStepJointMeasure m a b {ω | signalOf ω.2.1 ω.2.2 = y} =
      ENNReal.ofReal (b.1 y.1 * hatAdv a y) := by
  rw [signal_set_eq, oneStepJointMeasure_def, Measure.prod_prod, Measure.prod_prod, measure_univ,
    one_mul, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y.1),
    ProbabilityTheory.IsProbDist.toPMF_apply, ENNReal.ofReal_mul (b.2.nonneg y.1)]
  congr 1; rw [PMF.toMeasure_apply_fintype, hatAdv_def,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ a.2.nonneg j]
  simp [Set.indicator_apply, Finset.sum_filter, ProbabilityTheory.IsProbDist.toPMF_apply]
/-- Conditional law of $X + \Delta X$ given $Y = y$ under the one-step joint measure equals
`updateBelief m a y` whenever $b(y_1) \hat{a}(y) > 0$. -/
theorem cond_map_oneStepJointMeasure_eq {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) (y : Signal K) (hpos : 0 < b.1 y.1 * hatAdv a y) :
    ((oneStepJointMeasure m a b)[|{ω | signalOf ω.2.1 ω.2.2 = y}]).map
        (fun ω ↦ ω.1 + stepVec ω.2.1 ω.2.2) =
      (updateBelief m a y : Measure (EuclideanSpace ℝ (Fin K))) := by
  have hb_pos : 0 < b.1 y.1 := by by_contra! hb; simp [le_antisymm hb (b.2.nonneg y.1)] at hpos
  have ha_pos : 0 < hatAdv a y := by
    by_contra! ha; simp [le_antisymm ha (hatAdv_nonneg a y)] at hpos
  have hE : MeasurableSet
      {ω : EuclideanSpace ℝ (Fin K) × (Fin K × Finset (Fin K)) | signalOf ω.2.1 ω.2.2 = y} :=
    signal_set_eq y ▸
      MeasurableSet.univ.prod ((measurableSet_singleton y.1).prod MeasurableSet.of_discrete)
  have hphi : Measurable (fun ω : EuclideanSpace ℝ (Fin K) × (Fin K × Finset (Fin K)) ↦
      ω.1 + stepVec ω.2.1 ω.2.2) := measurable_fst.add
    ((measurable_of_countable (fun p : Fin K × Finset (Fin K) ↦ stepVec p.1 p.2)).comp
      measurable_snd)
  ext A hA; rw [Measure.map_apply hphi hA, ProbabilityTheory.cond_apply hE,
    oneStepJointMeasure_signal_eq]
  have hinter :
      {ω : EuclideanSpace ℝ (Fin K) × (Fin K × Finset (Fin K)) | signalOf ω.2.1 ω.2.2 = y} ∩
          (fun ω ↦ ω.1 + stepVec ω.2.1 ω.2.2) ⁻¹' A = ⋃ j ∈ sigSet y,
        ((fun x : EuclideanSpace ℝ (Fin K) ↦ x + stepVec y.1 j) ⁻¹' A) ×ˢ ({y.1} ×ˢ {j}) := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion,
      sigSet, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun ⟨hy, hAω⟩ ↦ let h1 := ((signalOf_eq_iff _ _ _).mp hy).1;
        ⟨ω.2.2, by simpa [h1] using hy, by simpa [h1] using hAω, h1, rfl⟩,
      fun ⟨j, hj, hAω, h1, h2⟩ ↦ ⟨by simpa [h1, h2] using hj, by simpa [h1, h2] using hAω⟩⟩
  rw [hinter, measure_biUnion_finset]
  · rw [toMeasure_updateBelief_of_ne_zero m ha_pos.ne', measure_finset_sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hshift : (oneStepJointMeasure m a b)
        (((fun x ↦ x + stepVec y.1 j) ⁻¹' A) ×ˢ ({y.1} ×ˢ {j})) =
        (shiftMeasure m (stepVec y.1 j) : MeasRK K) A *
          (ENNReal.ofReal (b.1 y.1) * ENNReal.ofReal (a.1 j)) := by
      rw [oneStepJointMeasure_def, Measure.prod_prod, Measure.prod_prod, toMeasure_shiftMeasure,
        Measure.map_apply (continuous_add_const _).measurable hA,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y.1),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)]
      simp [ProbabilityTheory.IsProbDist.toPMF_apply]
    have hb0 : ENNReal.ofReal (b.1 y.1) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hb_pos
    have ha' : (ENNReal.ofReal (hatAdv a y))⁻¹ * ENNReal.ofReal (a.1 j) =
        ENNReal.ofReal (a.1 j / hatAdv a y) := by
      rw [div_eq_mul_inv, mul_comm (a.1 j), ENNReal.ofReal_mul (inv_nonneg.mpr ha_pos.le),
        ENNReal.ofReal_inv_of_pos ha_pos]
    rw [hshift, smul_apply, smul_eq_mul, ENNReal.ofReal_mul (b.2.nonneg y.1),
      ENNReal.mul_inv (Or.inl hb0) (Or.inl ENNReal.ofReal_ne_top), ← ha',
      show (ENNReal.ofReal (b.1 y.1))⁻¹ * (ENNReal.ofReal (hatAdv a y))⁻¹ *
          ((shiftMeasure m (stepVec y.1 j) : MeasRK K) A *
            (ENNReal.ofReal (b.1 y.1) * ENNReal.ofReal (a.1 j))) =
        ((ENNReal.ofReal (b.1 y.1))⁻¹ * ENNReal.ofReal (b.1 y.1)) *
          ((ENNReal.ofReal (hatAdv a y))⁻¹ * ENNReal.ofReal (a.1 j)) *
          (shiftMeasure m (stepVec y.1 j) : MeasRK K) A by ring,
      ENNReal.inv_mul_cancel hb0 ENNReal.ofReal_ne_top, one_mul]
  · intro j₁ _ j₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro ω h₁ h₂
    simp only [Set.mem_prod, Set.mem_singleton_iff] at h₁ h₂; exact hne (h₁.2.2.symm.trans h₂.2.2)
  · intro j _; exact ((continuous_add_const _).measurable hA).prod
      ((measurableSet_singleton y.1).prod (measurableSet_singleton j))
/-- Specialization of `cond_map_oneStepJointMeasure_eq` to positive signal $(i, \mathrm{true})$. -/
lemma cond_map_oneStepJointMeasure_pos {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) (i : Fin K) (hpos : 0 < b.1 i * hatAdv a (i, true)) :
    ((oneStepJointMeasure m a b)[|{ω | signalOf ω.2.1 ω.2.2 = (i, true)}]).map
        (fun ω ↦ ω.1 + stepVec ω.2.1 ω.2.2) =
      (updateBelief m a (i, true) : Measure (EuclideanSpace ℝ (Fin K))) :=
  cond_map_oneStepJointMeasure_eq m a b (i, true) hpos
/-- Specialization of `cond_map_oneStepJointMeasure_eq` to negative signal $(i, \mathrm{false})$. -/
lemma cond_map_oneStepJointMeasure_neg {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a : AdvDist K) (b : ForecasterDist K) (i : Fin K) (hpos : 0 < b.1 i * hatAdv a (i, false)) :
    ((oneStepJointMeasure m a b)[|{ω | signalOf ω.2.1 ω.2.2 = (i, false)}]).map
        (fun ω ↦ ω.1 + stepVec ω.2.1 ω.2.2) =
      (updateBelief m a (i, false) : Measure (EuclideanSpace ℝ (Fin K))) :=
  cond_map_oneStepJointMeasure_eq m a b (i, false) hpos
end MeasuresAndBayes

/-! ### Dynamic Game and Dynamic Programming Principle -/

section DynamicGameAndDPP

/-- Accumulated information history after $n$ rounds. -/
abbrev History (K n : ℕ) : Type :=
  ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) × (Fin n → AdvDist K × Signal K)
/-- Initial history `h_0` associated to an initial belief $m_0$. -/
@[expose]
def initHistory {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : History K 0 :=
  (m, Fin.elim0)
/-- Any zero-round history equals `initHistory h.1`. -/
lemma eq_initHistory {K : ℕ} (h : History K 0) : h = initHistory h.1 :=
  Prod.ext rfl (Subsingleton.elim _ _)
/-- Prepend $(a_0, y_0)$ while re-anchoring the initial belief to $m$. -/
@[expose] def prependHistory {K s : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a₀ : AdvDist K) (y₀ : Signal K) (h : History K s) : History K (s + 1) :=
  (m, Fin.cons (a₀, y₀) h.2)
/-- `prependHistory m a₀ y₀` is measurable. -/
lemma measurable_prependHistory {K s : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a₀ : AdvDist K) (y₀ : Signal K) :
    Measurable (prependHistory (K := K) (s := s) m a₀ y₀) := by
  refine measurable_const.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  cases j using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact measurable_const
  | succ k => simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp measurable_snd
/-- Admissible measurable strategies $\alpha = (\alpha_0, \dots, \alpha_{n-1})$ of the adversary. -/
abbrev AdvStrategy (K n : ℕ) : Type := ∀ s : Fin n, {f : History K s → AdvDist K // Measurable f}
/-- Admissible measurable strategies $\beta = (\beta_0, \dots, \beta_{n-1})$ of the forecaster. -/
abbrev ForecasterStrategy (K n : ℕ) : Type :=
  ∀ s : Fin n, {f : History K s → ForecasterDist K // Measurable f}
/-- Continuation adversary strategy induced by initial belief $m$ and $(a_0, y_0)$. -/
@[expose] def tailAdv {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a₀ : AdvDist K) (y₀ : Signal K) (α : AdvStrategy K (n + 1)) : AdvStrategy K n :=
  fun s ↦ ⟨fun h ↦ (α s.succ).1 (prependHistory m a₀ y₀ h),
    (α s.succ).2.comp (measurable_prependHistory m a₀ y₀)⟩
/-- Continuation forecaster strategy induced by initial belief $m$ and $(a_0, y_0)$. -/
@[expose] def tailForecaster {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (a₀ : AdvDist K) (y₀ : Signal K) (β : ForecasterStrategy K (n + 1)) : ForecasterStrategy K n :=
  fun s ↦ ⟨fun h ↦ (β s.succ).1 (prependHistory m a₀ y₀ h),
    (β s.succ).2.comp (measurable_prependHistory m a₀ y₀)⟩
private def reanchorAdv {K n : ℕ} (m₀ : ProbRK K) (α : AdvStrategy K n) : AdvStrategy K n :=
  fun s ↦ ⟨fun h ↦ (α s).1 (m₀, h.2), (α s).2.comp (measurable_const.prodMk measurable_snd)⟩
private def reanchorForecaster {K n : ℕ} (m₀ : ProbRK K) (β : ForecasterStrategy K n) :
    ForecasterStrategy K n :=
  fun s ↦ ⟨fun h ↦ (β s).1 (m₀, h.2), (β s).2.comp (measurable_const.prodMk measurable_snd)⟩
/-- History at round $s \le n$ along a realization path $\omega$. -/
@[expose] def pathHistory {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (ω : Fin n → Fin K × Finset (Fin K)) : (s : ℕ) → s ≤ n → History K s
  | 0, _ => initHistory m
  | s + 1, hs => let h := pathHistory m α ω s (Nat.le_of_succ_le hs)
      (m, Fin.snoc h.2 ((α ⟨s, hs⟩).1 h, signalOf (ω ⟨s, hs⟩).1 (ω ⟨s, hs⟩).2))
private lemma pathHistory_fst {K n : ℕ} (m : ProbRK K) (α : AdvStrategy K n)
    (ω : Fin n → Fin K × Finset (Fin K)) : ∀ (s : ℕ) (hs : s ≤ n), (pathHistory m α ω s hs).1 = m
  | 0, _ => rfl | _ + 1, _ => rfl
private lemma pathHistory_mk {K n : ℕ} (m : ProbRK K) (α : AdvStrategy K n)
    (ω : Fin n → Fin K × Finset (Fin K)) (s : ℕ) (hs : s ≤ n) :
    (m, (pathHistory m α ω s hs).2) = pathHistory m α ω s hs :=
  Prod.ext (pathHistory_fst m α ω s hs).symm rfl
private lemma fin_cons_snoc {A : Type*} {s : ℕ} (x : A) (f : Fin s → A) (y : A) :
    Fin.cons x (Fin.snoc (α := fun _ ↦ A) f y) = Fin.snoc (α := fun _ ↦ A) (Fin.cons x f) y := by
  ext i; cases i using Fin.lastCases with
  | last => simp
  | cast j => cases j using Fin.cases with
    | zero => simp | succ k => rw [Fin.snoc_castSucc, Fin.castSucc_succ]; simp
private lemma pathHistory_succ {K n : ℕ} (m m' : ProbRK K) (α : AdvStrategy K (n + 1))
    (ω : Fin (n + 1) → Fin K × Finset (Fin K)) : ∀ (s : ℕ) (hs : s ≤ n),
      pathHistory m α ω (s + 1) (Nat.succ_le_succ hs) = prependHistory m ((α 0).1 (initHistory m))
        (signalOf (ω 0).1 (ω 0).2) (pathHistory m' (tailAdv m ((α 0).1 (initHistory m))
          (signalOf (ω 0).1 (ω 0).2) α) (Fin.tail ω) s hs)
  | 0, _ => by
      dsimp only [pathHistory, prependHistory, initHistory]; exact Prod.ext rfl (funext fun i ↦
        Fin.cases (by simp [Fin.snoc]) (fun j ↦ j.elim0) i)
  | s + 1, hs => by
      have ih := pathHistory_succ m m' α ω s (Nat.le_of_succ_le hs)
      dsimp only [pathHistory, prependHistory]; refine Prod.ext rfl ?_; dsimp only
      rw [fin_cons_snoc]; congr 1
      · exact congrArg Prod.snd ih
      · refine congrArg₂ Prod.mk ?_ rfl; change (α ⟨s + 1, Nat.succ_le_succ hs⟩).1
          (pathHistory m α ω (s + 1) (Nat.le_of_succ_le (Nat.succ_le_succ hs))) = _; rw [ih]; rfl
/-- Probability weight of a realization path $\omega$. -/
@[expose] def pathWeight {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) (ω : Fin n → Fin K × Finset (Fin K)) : ℝ :=
  ∏ s : Fin n,
    let h := pathHistory m α ω s.1 s.isLt.le; ((β s).1 h).1 (ω s).1 * ((α s).1 h).1 (ω s).2
/-- Unfolding formula for `pathWeight`. -/
lemma pathWeight_def {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) (ω : Fin n → Fin K × Finset (Fin K)) :
    pathWeight m α β ω = ∏ s : Fin n,
      let h := pathHistory m α ω s.1 s.isLt.le; ((β s).1 h).1 (ω s).1 * ((α s).1 h).1 (ω s).2 := rfl
/-- `pathWeight` is nonnegative on every path. -/
lemma pathWeight_nonneg {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) (ω : Fin n → Fin K × Finset (Fin K)) :
    0 ≤ pathWeight m α β ω :=
  Finset.prod_nonneg fun s _ ↦ mul_nonneg (((β s).1 _).2.nonneg _) (((α s).1 _).2.nonneg _)
private lemma pathWeight_succ {K n : ℕ} (m m' : ProbRK K) (α : AdvStrategy K (n + 1))
    (β : ForecasterStrategy K (n + 1)) (p : Fin K × Finset (Fin K))
    (ω' : Fin n → Fin K × Finset (Fin K)) : pathWeight m α β (Fin.cons p ω') =
      (((β 0).1 (initHistory m)).1 p.1 * ((α 0).1 (initHistory m)).1 p.2) *
        pathWeight m' (tailAdv m ((α 0).1 (initHistory m)) (signalOf p.1 p.2) α)
          (tailForecaster m ((α 0).1 (initHistory m)) (signalOf p.1 p.2) β) ω' := by
  rw [pathWeight_def, Fin.prod_univ_succ]; congr 1; rw [pathWeight_def]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hstep := pathHistory_succ m m' α (Fin.cons p ω') s.1 s.isLt.le
  simp only [Fin.cons_zero, Fin.tail_cons, Fin.cons_succ] at hstep ⊢
  dsimp only [tailAdv, tailForecaster]; rw [← hstep]; rfl
/-- Path weights sum to $1$ over all realization paths. -/
lemma sum_pathWeight_eq_one {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) :
    ∑ ω : Fin n → Fin K × Finset (Fin K), pathWeight m α β ω = 1 := by
  induction n generalizing m with | zero => simp [pathWeight_def] | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin K × Finset (Fin K))).sum_comp,
      Fintype.sum_prod_type]
    simp_rw [Fin.consEquiv_apply, pathWeight_succ m m α β, ← Finset.mul_sum, ih, mul_one]
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum,
      ((α 0).1 (initHistory m)).2.sum_eq_one, mul_one, ((β 0).1 (initHistory m)).2.sum_eq_one]
/-- Cumulative state shift along a realization path $\omega$. -/
@[expose] def pathShift {K n : ℕ} (ω : Fin n → Fin K × Finset (Fin K)) : EuclideanSpace ℝ (Fin K) :=
  ∑ s : Fin n, stepVec (ω s).1 (ω s).2
/-- Uniform norm bound $\lVert \mathrm{pathShift}(\omega) \rVert \le n \sqrt{K}$. -/
lemma norm_pathShift_le {K n : ℕ} (ω : Fin n → Fin K × Finset (Fin K)) :
    ‖pathShift ω‖ ≤ (n : ℝ) * √(K : ℝ) :=
  (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ norm_stepVec_le _ _).trans_eq (by simp)
/-- Genuine $n$-round terminal law $\mathcal{L}^{m, \alpha, \beta}(X_n)$ on $\mathbb{R}^K$. -/
@[expose] def terminalLaw {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin K)) :=
  ⟨∑ ω : Fin n → Fin K × Finset (Fin K), ENNReal.ofReal (pathWeight m α β ω) •
      (shiftMeasure m (pathShift ω) : Measure (EuclideanSpace ℝ (Fin K))), by
    refine ⟨?_⟩; rw [measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ pathWeight_nonneg m α β ω),
      sum_pathWeight_eq_one, ENNReal.ofReal_one]⟩
/-- Unfolding formula for the underlying measure of `terminalLaw`. -/
lemma toMeasure_terminalLaw {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) :
    (terminalLaw n m α β : Measure (EuclideanSpace ℝ (Fin K))) =
      ∑ ω : Fin n → Fin K × Finset (Fin K), ENNReal.ofReal (pathWeight m α β ω) •
        (shiftMeasure m (pathShift ω) : Measure (EuclideanSpace ℝ (Fin K))) := rfl
/-- At horizon $n = 0$, the terminal law equals $m$. -/
@[simp] lemma terminalLaw_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K 0) (β : ForecasterStrategy K 0) : terminalLaw 0 m α β = m := by
  apply ProbabilityMeasure.toMeasure_injective; rw [toMeasure_terminalLaw]
  simp [pathWeight_def, pathShift]
/-- Expected regret $\mathbb{E}^{m, \alpha, \beta}[\max_i X_n^i]$ over an $n$-round game. -/
@[expose] def regret {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) : ℝ :=
  ∫ x, maxCoord x ∂(terminalLaw n m α β : Measure (EuclideanSpace ℝ (Fin K)))
/-- Unfolding formula for `regret`. -/
lemma regret_def {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) : regret n m α β =
      ∫ x, maxCoord x ∂(terminalLaw n m α β : Measure (EuclideanSpace ℝ (Fin K))) := rfl
/-- At horizon $0$, the expected regret is $\int \max_i x^i \, m(dx)$. -/
@[simp] lemma regret_zero {K : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K 0) (β : ForecasterStrategy K 0) :
    regret 0 m α β = ∫ x, maxCoord x ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := by
  simp [regret_def]
/-- Path-sum formula for `regret` when `maxCoord` is integrable under $m$. -/
lemma regret_eq_sum_pathWeight {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) :
    regret n m α β = ∑ ω : Fin n → Fin K × Finset (Fin K), pathWeight m α β ω *
      ∫ x, maxCoord (x + pathShift ω) ∂(m : Measure (EuclideanSpace ℝ (Fin K))) := by
  rw [regret_def, toMeasure_terminalLaw, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal (pathWeight_nonneg m α β ω),
        integral_shiftMeasure m (pathShift ω) (continuous_maxCoord K).aestronglyMeasurable]
  · intro ω _; exact ((integrable_maxCoord_shiftMeasure_iff m (pathShift ω)).mpr hm).smul_measure
      ENNReal.ofReal_ne_top
/-- Uniform finite regret bound:
$|\mathrm{regret}\,n\,m\,\alpha\,\beta - \int \max_i x^i \, dm| \le n \sqrt{K}$. -/
lemma abs_regret_sub_le {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))))
    (α : AdvStrategy K n) (β : ForecasterStrategy K n) :
    |regret n m α β - ∫ x, maxCoord x ∂(m : Measure (EuclideanSpace ℝ (Fin K)))| ≤
      (n : ℝ) * √(K : ℝ) := by
  rw [regret_eq_sum_pathWeight n m hm α β]
  have hsum1 : ∑ ω : Fin n → Fin K × Finset (Fin K),
      pathWeight m α β ω * ∫ x, maxCoord x ∂(m : MeasRK K) = ∫ x, maxCoord x ∂(m : MeasRK K) := by
    rw [← Finset.sum_mul, sum_pathWeight_eq_one, one_mul]
  calc _ = |∑ ω, pathWeight m α β ω * (∫ x, maxCoord (x + pathShift ω) ∂(m : MeasRK K) -
            ∫ x, maxCoord x ∂(m : MeasRK K))| := by
        conv_lhs => rw [← hsum1, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun ω _ ↦ by ring
    _ ≤ ∑ ω, pathWeight m α β ω * ((n : ℝ) * √(K : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (pathWeight_nonneg m α β ω)]
        refine mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg m α β ω)
        rw [← integral_sub ((integrable_maxCoord_add_iff m (pathShift ω)).mpr hm) hm]
        refine le_trans ?_ (norm_pathShift_le ω)
        calc |∫ x, (maxCoord (x + pathShift ω) - maxCoord x) ∂(m : MeasRK K)|
            _ ≤ ∫ x, |maxCoord (x + pathShift ω) - maxCoord x| ∂(m : MeasRK K) := by
                simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                  (fun x ↦ maxCoord (x + pathShift ω) - maxCoord x)
            _ ≤ ∫ _x, ‖pathShift ω‖ ∂(m : MeasRK K) := integral_mono_of_nonneg
                (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _) (.of_forall fun x ↦ by
                  simpa [add_sub_cancel_left] using abs_maxCoord_sub_le (x + pathShift ω) x)
            _ = ‖pathShift ω‖ := by simp
    _ = (n : ℝ) * √(K : ℝ) := by rw [← Finset.sum_mul, sum_pathWeight_eq_one, one_mul]
/-- Minimax value $v_n(m) = \inf_{\beta} \sup_{\alpha} \mathrm{regret}(n, m, \alpha, \beta)$. -/
@[expose] def valueFun {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : ℝ :=
  sInf (Set.range fun β : ForecasterStrategy K n ↦
    sSup (Set.range fun α : AdvStrategy K n ↦ regret n m α β))
/-- Expected regret $\gamma_T(t, m, \alpha, \beta)$ for horizon $T$ starting at time $t$. -/
@[expose] def regretGame {K : ℕ} (T t : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (α : AdvStrategy K (T - t)) (β : ForecasterStrategy K (T - t)) : ℝ := regret (T - t) m α β
/-- Minimax value $v_T(t, m)$ for horizon $T$ starting at time $t$. -/
@[expose] def valueGame {K : ℕ} (T t : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))) : ℝ :=
  valueFun (T - t) m
/-- For every forecaster strategy $\beta$, the set of regrets is bounded above. -/
lemma bddAbove_regret {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))))
    (β : ForecasterStrategy K n) :
    BddAbove (Set.range fun α : AdvStrategy K n ↦ regret n m α β) := by
  refine ⟨∫ x, maxCoord x ∂(m : MeasRK K) + (n : ℝ) * √(K : ℝ), ?_⟩
  rintro _ ⟨α, rfl⟩; linarith [(abs_sub_le_iff.mp (abs_regret_sub_le n m hm α β)).1]
private lemma sup_regret_ge {K : ℕ} (n : ℕ) (m : ProbRK K)
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) (β : ForecasterStrategy K n) :
    ∫ x, maxCoord x ∂(m : MeasRK K) - (n : ℝ) * √(K : ℝ) ≤
      sSup (Set.range fun α : AdvStrategy K n ↦ regret n m α β) := by
  let α₀ : AdvStrategy K n := fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩
  exact (by linarith [(abs_sub_le_iff.mp (abs_regret_sub_le n m hm α₀ β)).2] :
    _ ≤ regret n m α₀ β).trans (le_csSup (bddAbove_regret n m hm β) ⟨α₀, rfl⟩)
/-- The set of worst-case regrets over forecaster strategies is bounded below. -/
lemma bddBelow_sup_regret {K : ℕ} (n : ℕ) (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    BddBelow (Set.range fun β : ForecasterStrategy K n ↦
      sSup (Set.range fun α : AdvStrategy K n ↦ regret n m α β)) := by
  refine ⟨∫ x, maxCoord x ∂(m : MeasRK K) - (n : ℝ) * √(K : ℝ), ?_⟩
  rintro _ ⟨β, rfl⟩; exact sup_regret_ge n m hm β
/-- Uniform finite value bound $|v_n(m) - \int \max_i x^i \, dm| \le n \sqrt{K}$ when $0 < K$. -/
lemma abs_valueFun_sub_le {K : ℕ} (hK : 0 < K) (n : ℕ)
    (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    |valueFun n m - ∫ x, maxCoord x ∂(m : Measure (EuclideanSpace ℝ (Fin K)))| ≤
      (n : ℝ) * √(K : ℝ) := by
  let β₀ : ForecasterStrategy K n := fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩
  have hup : valueFun n m ≤ ∫ x, maxCoord x ∂(m : MeasRK K) + (n : ℝ) * √(K : ℝ) :=
    (csInf_le (bddBelow_sup_regret n m hm) ⟨β₀, rfl⟩).trans <|
      csSup_le ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩, rfl⟩⟩
        (by rintro _ ⟨α, rfl⟩; linarith [(abs_sub_le_iff.mp (abs_regret_sub_le n m hm α β₀)).1])
  have hlo : ∫ x, maxCoord x ∂(m : MeasRK K) - (n : ℝ) * √(K : ℝ) ≤ valueFun n m :=
    le_csInf ⟨_, ⟨β₀, rfl⟩⟩ (by rintro _ ⟨β, rfl⟩; exact sup_regret_ge n m hm β)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
private lemma pathWeight_congr {K n : ℕ} (m₁ m₂ : ProbRK K)
    {α₁ α₂ : AdvStrategy K n} {β₁ β₂ : ForecasterStrategy K n}
    (hα : ∀ (s : Fin n) (hist : Fin s.1 → AdvDist K × Signal K),
      (α₁ s).1 (m₁, hist) = (α₂ s).1 (m₂, hist))
    (hβ : ∀ (s : Fin n) (hist : Fin s.1 → AdvDist K × Signal K),
      (β₁ s).1 (m₁, hist) = (β₂ s).1 (m₂, hist))
    (ω : Fin n → Fin K × Finset (Fin K)) : pathWeight m₁ α₁ β₁ ω = pathWeight m₂ α₂ β₂ ω := by
  rw [pathWeight_def, pathWeight_def]
  have hhist : ∀ (s : ℕ) (hs : s ≤ n),
      (pathHistory m₁ α₁ ω s hs).2 = (pathHistory m₂ α₂ ω s hs).2 := fun s hs ↦ by
    induction s with | zero => rfl | succ s ih =>
      have ih' := ih (Nat.le_of_succ_le hs)
      have hαs := hα ⟨s, hs⟩ (pathHistory m₂ α₂ ω s (Nat.le_of_succ_le hs)).2
      rw [pathHistory_mk, ← ih', pathHistory_mk] at hαs; dsimp only [pathHistory]; rw [ih', hαs]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hαs := hα s (pathHistory m₂ α₂ ω s.1 s.isLt.le).2
  have hβs := hβ s (pathHistory m₂ α₂ ω s.1 s.isLt.le).2
  rw [pathHistory_mk, ← hhist s.1 s.isLt.le, pathHistory_mk] at hαs hβs; dsimp only; rw [hαs, hβs]
private lemma regret_congr_strategies {K n : ℕ} (m : ProbRK K)
    {α₁ α₂ : AdvStrategy K n} {β₁ β₂ : ForecasterStrategy K n}
    (hα : ∀ (s : Fin n) (hist : Fin s.1 → AdvDist K × Signal K),
      (α₁ s).1 (m, hist) = (α₂ s).1 (m, hist))
    (hβ : ∀ (s : Fin n) (hist : Fin s.1 → AdvDist K × Signal K),
      (β₁ s).1 (m, hist) = (β₂ s).1 (m, hist)) : regret n m α₁ β₁ = regret n m α₂ β₂ := by
  have hlaw : terminalLaw n m α₁ β₁ = terminalLaw n m α₂ β₂ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_terminalLaw, toMeasure_terminalLaw]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [pathWeight_congr m m hα hβ ω]
  simp only [regret_def, hlaw]
private lemma integrable_maxCoord_add_shift {K : ℕ} {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) (v w : EuclideanSpace ℝ (Fin K)) :
    Integrable (fun x ↦ maxCoord (x + w)) (shiftMeasure m v : MeasRK K) := by
  have hcont : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin K) ↦ maxCoord (x + w))
      (shiftMeasure m v : MeasRK K) :=
    ((continuous_maxCoord K).comp (continuous_add_const w)).aestronglyMeasurable
  rw [toMeasure_shiftMeasure, integrable_map_measure hcont
    (continuous_add_const v).measurable.aemeasurable]
  simpa [Function.comp_def, add_assoc] using (integrable_maxCoord_add_iff m (v + w)).mpr hm

/-- One-step induction formula for expected regret across the first round. -/
theorem regret_succ {K n : ℕ} (m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K)))
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K))))
    (α : AdvStrategy K (n + 1)) (β : ForecasterStrategy K (n + 1)) :
    regret (n + 1) m α β = ∑ y : Signal K,
      ((β 0).1 (initHistory m)).1 y.1 * hatAdv ((α 0).1 (initHistory m)) y *
        regret n (updateBelief m ((α 0).1 (initHistory m)) y)
          (tailAdv m ((α 0).1 (initHistory m)) y α)
          (tailForecaster m ((α 0).1 (initHistory m)) y β) := by
  let a₀ := (α 0).1 (initHistory m); let b₀ := (β 0).1 (initHistory m)
  rw [regret_eq_sum_pathWeight (n + 1) m hm α β,
    ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin K × Finset (Fin K))).sum_comp,
    Fintype.sum_prod_type]
  have hsplit : (∑ p : Fin K × Finset (Fin K), ∑ ω' : Fin n → Fin K × Finset (Fin K),
      pathWeight m α β ((Fin.consEquiv fun _ ↦ Fin K × Finset (Fin K)) (p, ω')) *
        ∫ x, maxCoord (x + pathShift
          ((Fin.consEquiv fun _ ↦ Fin K × Finset (Fin K)) (p, ω'))) ∂(m : MeasRK K)) =
      ∑ y : Signal K, ∑ j ∈ sigSet y, ∑ ω' : Fin n → Fin K × Finset (Fin K),
        pathWeight m α β (Fin.cons (y.1, j) ω') *
          ∫ x, maxCoord (x + pathShift (Fin.cons (y.1, j) ω')) ∂(m : MeasRK K) := by
    rw [Fintype.sum_prod_type, sum_action_by_signal]; rfl
  rw [hsplit]; refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : hatAdv a₀ y = 0
  · have hzero : ∑ j ∈ sigSet y, ∑ ω' : Fin n → Fin K × Finset (Fin K),
        pathWeight m α β (Fin.cons (y.1, j) ω') *
          ∫ x, maxCoord (x + pathShift (Fin.cons (y.1, j) ω')) ∂(m : MeasRK K) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun ω' _ ↦ ?_
      simp only [sigSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have haj : a₀.1 j = 0 := by
        by_contra hne
        have hle : a₀.1 j ≤ hatAdv a₀ y := by
          rw [hatAdv_def]; exact Finset.single_le_sum (fun j' _ ↦ a₀.2.nonneg j')
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hj)
        linarith [lt_of_le_of_ne (a₀.2.nonneg j) (Ne.symm hne)]
      rw [pathWeight_succ m (updateBelief m a₀ y) α β (y.1, j) ω']; simp [a₀, haj]
    rw [hzero]; simp [a₀, hy0]
  · have hy_pos : 0 < hatAdv a₀ y := lt_of_le_of_ne (hatAdv_nonneg a₀ y) (Ne.symm hy0)
    have hstep_sum : ∑ j ∈ sigSet y, ∑ ω' : Fin n → Fin K × Finset (Fin K),
        pathWeight m α β (Fin.cons (y.1, j) ω') *
          ∫ x, maxCoord (x + pathShift (Fin.cons (y.1, j) ω')) ∂(m : MeasRK K) =
        b₀.1 y.1 * hatAdv a₀ y * ∑ ω' : Fin n → Fin K × Finset (Fin K),
          pathWeight (updateBelief m a₀ y) (tailAdv m a₀ y α) (tailForecaster m a₀ y β) ω' *
            ∑ j ∈ sigSet y, (a₀.1 j / hatAdv a₀ y) *
              ∫ x, maxCoord (x + stepVec y.1 j + pathShift ω') ∂(m : MeasRK K) := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω' _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [sigSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [pathWeight_succ m (updateBelief m a₀ y) α β (y.1, j) ω', hj,
        show pathShift (Fin.cons (y.1, j) ω') = stepVec y.1 j + pathShift ω' by
          simp [pathShift, Fin.sum_univ_succ],
        show (β 0).1 (initHistory m) = b₀ from rfl, show (α 0).1 (initHistory m) = a₀ from rfl]
      simp_rw [← add_assoc]; rw [show b₀.1 y.1 * a₀.1 j * pathWeight (updateBelief m a₀ y)
        (tailAdv m a₀ y α) (tailForecaster m a₀ y β) ω' *
          ∫ x, maxCoord (x + stepVec y.1 j + pathShift ω') ∂(m : MeasRK K) =
        b₀.1 y.1 * (hatAdv a₀ y * (a₀.1 j / hatAdv a₀ y)) * pathWeight (updateBelief m a₀ y)
          (tailAdv m a₀ y α) (tailForecaster m a₀ y β) ω' *
          ∫ x, maxCoord (x + stepVec y.1 j + pathShift ω') ∂(m : MeasRK K) by
          rw [mul_div_cancel₀ _ hy0]]; ring
    have hm_up : Integrable (maxCoord (K := K)) (updateBelief m a₀ y : MeasRK K) :=
      integrable_maxCoord_updateBelief hm a₀ y
    rw [hstep_sum, regret_eq_sum_pathWeight n (updateBelief m a₀ y) hm_up]
    refine congrArg (b₀.1 y.1 * hatAdv a₀ y * ·) (Finset.sum_congr rfl fun ω' _ ↦ congrArg _ ?_)
    rw [integral_updateBelief_of_pos m hy_pos (fun j _ ↦ integrable_maxCoord_add_shift hm _ _)]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (integral_shiftMeasure
      (f := fun x ↦ maxCoord (x + pathShift ω')) m _
      ((continuous_maxCoord K).comp (continuous_add_const _)).aestronglyMeasurable).symm

private lemma measurable_piecewise_countable {Ω ι Z : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    [Countable ι] [MeasurableSingletonClass ι] [MeasurableSpace Z] {g : Ω → ι} (hg : Measurable g)
    {f : ι → Ω → Z} (hf : ∀ i, Measurable (f i)) : Measurable (fun x ↦ f (g x) x) := fun S hS ↦ by
  rw [show (fun x ↦ f (g x) x) ⁻¹' S = ⋃ i : ι, (g ⁻¹' {i}) ∩ (f i ⁻¹' S) by ext x; simp]
  exact MeasurableSet.iUnion fun i ↦ (hg (measurableSet_singleton i)).inter (hf i hS)
private lemma measurable_tailSlice {K r : ℕ} :
    Measurable (fun h : History K (r + 1) ↦
      (fun j : Fin r ↦ h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩)) :=
  measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (r + 1))).comp measurable_snd
private def stepBound {K : ℕ} (n : ℕ) (m : ProbRK K) : ℝ :=
  ∫ x, |maxCoord x| ∂(m : MeasRK K) + ((n : ℝ) + 1) * √(K : ℝ) + 1
private lemma stepBound_pos {K : ℕ} (n : ℕ) (m : ProbRK K) : 0 < stepBound n m := by
  have h0 : 0 ≤ ∫ x, |maxCoord x| ∂(m : MeasRK K) := integral_nonneg fun _ ↦ abs_nonneg _
  have h1 : (0 : ℝ) ≤ ((n : ℝ) + 1) * √(K : ℝ) := by positivity
  dsimp only [stepBound]; linarith
private lemma abs_integral_maxCoord_shift_le {K : ℕ} {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) (v : EuclideanSpace ℝ (Fin K)) :
    |∫ x, maxCoord (x + v) ∂(m : MeasRK K)| ≤ ∫ x, |maxCoord x| ∂(m : MeasRK K) + ‖v‖ := by
  calc _ ≤ ∫ x, |maxCoord (x + v)| ∂(m : MeasRK K) := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ maxCoord (x + v))
    _ ≤ ∫ x, (|maxCoord x| + ‖v‖) ∂(m : MeasRK K) := integral_mono_of_nonneg
        (.of_forall fun _ ↦ abs_nonneg _) (hm.abs.add (integrable_const _)) (.of_forall fun x ↦ by
          have hsub := abs_maxCoord_sub_le (x + v) x; rw [add_sub_cancel_left] at hsub
          linarith [abs_sub_abs_le_abs_sub (maxCoord (x + v)) (maxCoord x)])
    _ = ∫ x, |maxCoord x| ∂(m : MeasRK K) + ‖v‖ := by
        rw [integral_add hm.abs (integrable_const _)]; simp
private lemma abs_regret_updateBelief_sub_le {K n : ℕ} {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) {a₁ a₂ : AdvDist K} {y : Signal K}
    (h₁ : 0 < hatAdv a₁ y) (h₂ : 0 < hatAdv a₂ y) (α : AdvStrategy K n)
    (β : ForecasterStrategy K n)
    (hα : ∀ (s : Fin n) (m₁ m₂ : ProbRK K) (rest), (α s).1 (m₁, rest) = (α s).1 (m₂, rest))
    (hβ : ∀ (s : Fin n) (m₁ m₂ : ProbRK K) (rest), (β s).1 (m₁, rest) = (β s).1 (m₂, rest)) :
    |regret n (updateBelief m a₁ y) α β - regret n (updateBelief m a₂ y) α β| ≤
      stepBound n m * ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| := by
  rw [regret_eq_sum_pathWeight n (updateBelief m a₁ y) (integrable_maxCoord_updateBelief hm a₁ y),
    regret_eq_sum_pathWeight n (updateBelief m a₂ y) (integrable_maxCoord_updateBelief hm a₂ y)]
  simp_rw [pathWeight_congr (updateBelief m a₁ y) (updateBelief m a₂ y)
    (fun s rest ↦ hα s _ _ rest) (fun s rest ↦ hβ s _ _ rest)]; rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ ω, pathWeight (updateBelief m a₂ y) α β ω *
          (stepBound n m * ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (pathWeight_nonneg _ _ _ _)]
        refine mul_le_mul_of_nonneg_left ?_ (pathWeight_nonneg _ _ _ _)
        rw [integral_updateBelief_of_pos m h₁ (fun j _ ↦ integrable_maxCoord_add_shift hm _ _),
          integral_updateBelief_of_pos m h₂ (fun j _ ↦ integrable_maxCoord_add_shift hm _ _),
          ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| * stepBound n m := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [← sub_mul, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [integral_shiftMeasure (f := fun x ↦ maxCoord (x + pathShift ω)) m _
                ((continuous_maxCoord K).comp (continuous_add_const _)).aestronglyMeasurable]
              simp_rw [add_assoc]
              have hnorm := (norm_add_le (stepVec y.1 j) (pathShift ω)).trans
                (add_le_add (norm_stepVec_le y.1 j) (norm_pathShift_le ω))
              exact (abs_integral_maxCoord_shift_le hm _).trans (by dsimp [stepBound]; linarith)
          _ = stepBound n m * ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| := by
              rw [← Finset.sum_mul, mul_comm]
    _ = stepBound n m * ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| := by
        rw [← Finset.sum_mul, sum_pathWeight_eq_one, one_mul]
private lemma abs_valueFun_updateBelief_sub_le {K n : ℕ} {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) {a₁ a₂ : AdvDist K} {y : Signal K}
    (h₁ : 0 < hatAdv a₁ y) (h₂ : 0 < hatAdv a₂ y) :
    |valueFun n (updateBelief m a₁ y) - valueFun n (updateBelief m a₂ y)| ≤
      stepBound n m * ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| := by
  have hhalf : ∀ {u₁ u₂ : AdvDist K}, 0 < hatAdv u₁ y → 0 < hatAdv u₂ y →
      valueFun n (updateBelief m u₁ y) ≤ valueFun n (updateBelief m u₂ y) +
        stepBound n m * ∑ j ∈ sigSet y, |u₁.1 j / hatAdv u₁ y - u₂.1 j / hatAdv u₂ y| := by
    intro u₁ u₂ hu₁ hu₂
    set D := stepBound n m * ∑ j ∈ sigSet y, |u₁.1 j / hatAdv u₁ y - u₂.1 j / hatAdv u₂ y|
    have hsup_le : ∀ β : ForecasterStrategy K n, sSup (Set.range fun α ↦ regret n
        (updateBelief m u₁ y) α (reanchorForecaster (updateBelief m u₂ y) β)) ≤
          sSup (Set.range fun α ↦ regret n (updateBelief m u₂ y) α β) + D := fun β ↦ by
      refine csSup_le ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩; let α' := reanchorAdv (updateBelief m u₁ y) α
      let β' := reanchorForecaster (updateBelief m u₂ y) β
      have hreg1 : regret n (updateBelief m u₁ y) α β' = regret n (updateBelief m u₁ y) α' β' :=
        regret_congr_strategies _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hreg2 : regret n (updateBelief m u₂ y) α' β' = regret n (updateBelief m u₂ y) α' β :=
        regret_congr_strategies _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      have hdiff := abs_regret_updateBelief_sub_le hm hu₁ hu₂ α' β'
        (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
      have hsup := le_csSup (bddAbove_regret n (updateBelief m u₂ y)
        (integrable_maxCoord_updateBelief hm u₂ y) β) ⟨α', rfl⟩
      linarith [(abs_sub_le_iff.mp hdiff).1]
    suffices h : valueFun n (updateBelief m u₁ y) - D ≤ valueFun n (updateBelief m u₂ y) by linarith
    refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster y.1, measurable_const⟩, rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩
    have hinf := csInf_le (bddBelow_sup_regret n (updateBelief m u₁ y)
      (integrable_maxCoord_updateBelief hm u₁ y)) ⟨reanchorForecaster (updateBelief m u₂ y) β, rfl⟩
    change valueFun n (updateBelief m u₁ y) ≤ sSup (Set.range fun α ↦
      regret n (updateBelief m u₁ y) α (reanchorForecaster (updateBelief m u₂ y) β)) at hinf
    linarith [hsup_le β]
  have hsymm : ∑ j ∈ sigSet y, |a₂.1 j / hatAdv a₂ y - a₁.1 j / hatAdv a₁ y| =
      ∑ j ∈ sigSet y, |a₁.1 j / hatAdv a₁ y - a₂.1 j / hatAdv a₂ y| :=
    Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  refine abs_sub_le_iff.mpr ⟨by linarith [hhalf h₁ h₂], ?_⟩
  have h21 := hhalf h₂ h₁; rw [hsymm] at h21; linarith
private def binOf (N : ℕ) (hN : 0 < N) (t : ℝ) : Fin N := ⟨min (Nat.floor (t * (N : ℝ))) (N - 1),
  Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN zero_lt_one)⟩
private lemma measurable_binOf (N : ℕ) (hN : 0 < N) : Measurable (binOf N hN) := by
  have hfin : Measurable (fun t : ℝ ↦ min (Nat.floor (t * (N : ℝ))) (N - 1)) :=
    (measurable_id.mul measurable_const).nat_floor.min measurable_const
  refine measurable_to_countable' fun c ↦ ?_
  convert hfin (measurableSet_singleton c.1) using 1; ext t; simp [binOf, Fin.ext_iff]
private lemma abs_sub_le_of_binOf_eq {N : ℕ} {hN : 0 < N} {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁)
    (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 ≤ t₂) (ht₂1 : t₂ ≤ 1) (heq : binOf N hN t₁ = binOf N hN t₂) :
    |t₁ - t₂| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c := min (Nat.floor (t₁ * N)) (N - 1)
  have hmin : c = min (Nat.floor (t₂ * N)) (N - 1) := congrArg Fin.val heq
  have hbounds : (c : ℝ) ≤ t₁ * N ∧ t₁ * N ≤ (c : ℝ) + 1 ∧
      (c : ℝ) ≤ t₂ * N ∧ t₂ * N ≤ (c : ℝ) + 1 := by
    by_cases hc : c < N - 1
    · have hp1 := (Nat.floor_eq_iff (mul_nonneg ht₁0 hN_pos.le)).mp
        (by omega : Nat.floor (t₁ * N) = c)
      have hp2 := (Nat.floor_eq_iff (mul_nonneg ht₂0 hN_pos.le)).mp
        (by omega : Nat.floor (t₂ * N) = c)
      exact ⟨hp1.1, hp1.2.le, hp2.1, hp2.2.le⟩
    · have hceq : c = N - 1 := by omega
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by norm_cast; omega
      exact ⟨by rw [hceq]; exact (Nat.le_floor_iff (mul_nonneg ht₁0 hN_pos.le)).mp (by omega),
        by rw [hceq, hcast]; nlinarith,
        by rw [hceq]; exact (Nat.le_floor_iff (mul_nonneg ht₂0 hN_pos.le)).mp (by omega),
        by rw [hceq, hcast]; nlinarith⟩
  have hmul : |t₁ * N - t₂ * N| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  rw [← sub_mul, abs_mul, abs_of_pos hN_pos] at hmul; exact (le_div_iff₀ hN_pos).mpr hmul
private abbrev BoxIdx (K N : ℕ) : Type := Finset (Fin K) → Fin N
private def cellOf {K : ℕ} (N : ℕ) (hN : 0 < N) (y : Signal K) (a : AdvDist K) : BoxIdx K N :=
  fun j ↦ binOf N hN (if signalOf y.1 j = y then a.1 j / hatAdv a y else 0)
private lemma measurable_cellOf {K : ℕ} (N : ℕ) (hN : 0 < N) (y : Signal K) :
    Measurable (cellOf (K := K) N hN y) := measurable_pi_iff.mpr fun j ↦ by
  by_cases hj : signalOf y.1 j = y
  · simp only [cellOf, hj, ↓reduceIte]
    exact (measurable_binOf N hN).comp ((measurable_advDist_apply j).div (measurable_hatAdv y))
  · simp only [cellOf, hj, ↓reduceIte]; exact measurable_const
private abbrev PieceIdx (K N : ℕ) : Type := Signal K × Bool × BoxIdx K N
private def classifyStep {K : ℕ} (N : ℕ) (hN : 0 < N) (p : AdvDist K × Signal K) : PieceIdx K N :=
  (p.2, if hatAdv p.1 p.2 = 0 then false else true,
    if hatAdv p.1 p.2 = 0 then fun _ ↦ ⟨0, hN⟩ else cellOf N hN p.2 p.1)
private lemma measurable_classifyStep {K : ℕ} (N : ℕ) (hN : 0 < N) :
    Measurable (classifyStep (K := K) N hN) :=
  measurable_snd.prodMk (Measurable.prodMk (measurable_piecewise_countable measurable_snd fun y ↦
    Measurable.ite ((measurable_hatAdv y |>.comp measurable_fst) (measurableSet_singleton 0))
      measurable_const measurable_const)
    (measurable_piecewise_countable measurable_snd fun y ↦
      Measurable.ite ((measurable_hatAdv y |>.comp measurable_fst) (measurableSet_singleton 0))
        measurable_const ((measurable_cellOf N hN y).comp measurable_fst)))
private lemma sum_forecaster_mul_hatAdv {K : ℕ} (b : ForecasterDist K) (a : AdvDist K) :
    ∑ y : Signal K, b.1 y.1 * hatAdv a y = 1 := by
  rw [sum_signal]; simp_rw [← mul_add, hatAdv_true_add_false, mul_one, b.2.sum_eq_one]
private lemma abs_valueFun_updateBelief_le {K : ℕ} (hK : 0 < K) (n : ℕ) {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) (a : AdvDist K) (y : Signal K) :
    |valueFun n (updateBelief m a y)| ≤ stepBound n m := by
  have hval := abs_valueFun_sub_le hK n (updateBelief m a y)
    (integrable_maxCoord_updateBelief hm a y)
  have hint_le : |∫ x, maxCoord x ∂(updateBelief m a y : MeasRK K)| ≤
      ∫ x, |maxCoord x| ∂(m : MeasRK K) + √(K : ℝ) := by
    by_cases hy0 : hatAdv a y = 0
    · rw [toMeasure_updateBelief_eq_zero m hy0, integral_dirac]; simp only [maxCoord_zero, abs_zero]
      have h0 : 0 ≤ ∫ x, |maxCoord x| ∂(m : MeasRK K) := integral_nonneg fun _ ↦ abs_nonneg _
      have h1 : (0 : ℝ) ≤ √(K : ℝ) := Real.sqrt_nonneg _; linarith
    · have hy_pos : 0 < hatAdv a y := lt_of_le_of_ne (hatAdv_nonneg a y) (Ne.symm hy0)
      rw [integral_updateBelief_of_pos m hy_pos fun j _ ↦
        (integrable_maxCoord_shiftMeasure_iff m (stepVec y.1 j)).mpr hm]
      calc _ ≤ ∑ j ∈ sigSet y,
              (a.1 j / hatAdv a y) * (∫ x, |maxCoord x| ∂(m : MeasRK K) + √(K : ℝ)) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul, abs_of_nonneg (div_nonneg (a.2.nonneg j) hy_pos.le)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (a.2.nonneg j) hy_pos.le)
            rw [integral_shiftMeasure (f := maxCoord) m _
              (continuous_maxCoord K).aestronglyMeasurable]
            exact (abs_integral_maxCoord_shift_le hm _).trans
              (add_le_add le_rfl (norm_stepVec_le _ _))
        _ = ∫ x, |maxCoord x| ∂(m : MeasRK K) + √(K : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.sum_div, ← hatAdv_def, div_self hy0, one_mul]
  have htri := abs_sub_le (valueFun n (updateBelief m a y))
    (∫ x, maxCoord x ∂(updateBelief m a y : MeasRK K)) 0
  simp only [sub_zero] at htri; dsimp only [stepBound]; linarith
private lemma bddAbove_oneStepObj {K : ℕ} (hK : 0 < K) (n : ℕ) {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) (b : ForecasterDist K) :
    BddAbove (Set.range fun a : AdvDist K ↦
      ∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun n (updateBelief m a y)) :=
  ⟨stepBound n m, by
    rintro _ ⟨a, rfl⟩
    exact (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      ((abs_le.mp (abs_valueFun_updateBelief_le hK n hm a y)).2)
      (mul_nonneg (b.2.nonneg y.1) (hatAdv_nonneg a y))).trans_eq
        (by rw [← Finset.sum_mul, sum_forecaster_mul_hatAdv, one_mul])⟩
private lemma bddBelow_sup_oneStepObj {K : ℕ} (hK : 0 < K) (n : ℕ) {m : ProbRK K}
    (hm : Integrable (maxCoord (K := K)) (m : MeasRK K)) :
    BddBelow (Set.range fun b : ForecasterDist K ↦ sSup (Set.range fun a : AdvDist K ↦
      ∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun n (updateBelief m a y))) :=
  ⟨-stepBound n m, by
    rintro _ ⟨b, rfl⟩
    refine le_trans ?_ (le_csSup (bddAbove_oneStepObj hK n hm b) ⟨diracAdv ∅, rfl⟩)
    rw [show -stepBound n m = ∑ y : Signal K, b.1 y.1 * hatAdv (diracAdv ∅) y * (-stepBound n m)
      by rw [← Finset.sum_mul, sum_forecaster_mul_hatAdv, one_mul]]
    exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
      ((abs_le.mp (abs_valueFun_updateBelief_le hK n hm (diracAdv ∅) y)).1)
      (mul_nonneg (b.2.nonneg y.1) (hatAdv_nonneg (diracAdv ∅) y))⟩
private lemma cell_dist_le {K N : ℕ} {hN : 0 < N} {y : Signal K} {a₀ a₁ : AdvDist K}
    (h₀ : 0 < hatAdv a₀ y) (h₁ : 0 < hatAdv a₁ y) (hcell : cellOf N hN y a₀ = cellOf N hN y a₁) :
    ∑ j ∈ sigSet y, |a₀.1 j / hatAdv a₀ y - a₁.1 j / hatAdv a₁ y| ≤ (2 : ℝ) ^ K / (N : ℝ) := by
  refine (Finset.sum_le_sum (g := fun _ ↦ 1 / (N : ℝ)) fun j hj ↦ ?_).trans ?_
  · have hmem := hj; simp only [sigSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact abs_sub_le_of_binOf_eq (div_nonneg (a₀.2.nonneg j) h₀.le) ((div_le_one h₀).mpr <| by
      rw [hatAdv_def]; exact Finset.single_le_sum (fun j' _ ↦ a₀.2.nonneg j') hmem)
      (div_nonneg (a₁.2.nonneg j) h₁.le) ((div_le_one h₁).mpr <| by
        rw [hatAdv_def]; exact Finset.single_le_sum (fun j' _ ↦ a₁.2.nonneg j') hmem)
      (by simpa [cellOf, hj] using congrFun hcell j)
  · simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : ((sigSet y).card : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    simpa [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))

/-- Dynamic programming principle in horizon form: for $0 < K$ and `maxCoord` integrable under
$m$,
$$v_{n+1}(m) = \inf_{b \in \mathcal{P}([K])} \sup_{a \in \mathcal{P}(\{0,1\}^K)}
\sum_{y \in \{\pm i\}} b(y_1) \hat{a}(y) v_n(l(m, a, y)).$$ -/
theorem valueFun_succ {K : ℕ} (hK : 0 < K) (n : ℕ)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    valueFun (n + 1) m =
      sInf (Set.range fun b : ForecasterDist K ↦
        sSup (Set.range fun a : AdvDist K ↦
          ∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun n (updateBelief m a y))) := by
  let rhs : ℝ := sInf (Set.range fun b : ForecasterDist K ↦ sSup (Set.range fun a : AdvDist K ↦
    ∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun n (updateBelief m a y)))
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; have hM₀ : 0 < stepBound n m := stepBound_pos n m
    obtain ⟨_, ⟨b₀, rfl⟩, hb₀⟩ := (csInf_lt_iff (bddBelow_sup_oneStepObj hK n hm)
      ⟨_, ⟨diracForecaster ⟨0, hK⟩, rfl⟩⟩).mp (by linarith : rhs < rhs + ε / 4)
    let N : ℕ := Nat.ceil (4 * stepBound n m * (2 : ℝ) ^ K / ε) + 1
    have hN : 0 < N := Nat.succ_pos _
    have hN_bound : stepBound n m * ((2 : ℝ) ^ K / (N : ℝ)) ≤ ε / 4 := by
      have hmul : 4 * stepBound n m * (2 : ℝ) ^ K ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp <|
        (Nat.le_ceil _).trans (by dsimp only [N]; push_cast; linarith)
      rw [mul_div_assoc', div_le_div_iff₀ (Nat.cast_pos.mpr hN) (by norm_num)]; linarith
    let repAdv : PieceIdx K N → AdvDist K := fun q ↦ by
      classical exact if q.2.1 then (if h : ∃ a : AdvDist K, 0 < hatAdv a q.1 ∧
        cellOf N hN q.1 a = q.2.2 then h.choose else diracAdv ∅) else diracAdv ∅
    let repBelief : PieceIdx K N → ProbRK K := fun q ↦
      if q.2.1 then updateBelief m (repAdv q) q.1 else diracProba 0
    have hrep_int : ∀ q : PieceIdx K N,
        Integrable (maxCoord (K := K)) (repBelief q : MeasRK K) := fun q ↦ by
      dsimp only [repBelief]
      split_ifs
      · exact integrable_maxCoord_updateBelief hm (repAdv q) q.1
      · exact integrable_dirac (by simp)
    have hβ_exists : ∀ q : PieceIdx K N, ∃ β' : ForecasterStrategy K n,
        sSup (Set.range fun α' : AdvStrategy K n ↦ regret n (repBelief q) α' β') <
          valueFun n (repBelief q) + ε / 4 := fun q ↦
      (csInf_lt_iff (bddBelow_sup_regret n (repBelief q) (hrep_int q))
        ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩).mp
        (by linarith : valueFun n (repBelief q) < valueFun n (repBelief q) + ε / 4) |>
        fun ⟨_, ⟨β', rfl⟩, hβ'⟩ ↦ ⟨β', hβ'⟩
    let β_choice : PieceIdx K N → ForecasterStrategy K n := fun q ↦ Classical.choose (hβ_exists q)
    let β_star : ForecasterStrategy K (n + 1) := Fin.cases ⟨fun _ ↦ b₀, measurable_const⟩ fun r ↦
      ⟨fun h ↦ (β_choice (classifyStep N hN (h.2 ⟨0, Nat.succ_pos r.1⟩)) r).1 (repBelief
          (classifyStep N hN (h.2 ⟨0, Nat.succ_pos r.1⟩)),
          fun j : Fin r.1 ↦ h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩),
        measurable_piecewise_countable (f := fun q (h : History K r.succ) ↦ (β_choice q r).1
          (repBelief q, fun j : Fin r.1 ↦ h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩))
          ((measurable_classifyStep N hN).comp
            ((measurable_pi_apply (⟨0, Nat.succ_pos r.1⟩ : Fin r.succ)).comp measurable_snd))
          fun q ↦ (β_choice q r).2.comp (measurable_const.prodMk measurable_tailSlice)⟩
    have hsup_star : sSup (Set.range fun α : AdvStrategy K (n + 1) ↦
        regret (n + 1) m α β_star) ≤ rhs + ε := by
      refine csSup_le ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩, rfl⟩⟩ ?_
      rintro _ ⟨α, rfl⟩; dsimp only; rw [regret_succ m hm]
      let a₀ : AdvDist K := (α 0).1 (initHistory m)
      change ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * regret n (updateBelief m a₀ y)
        (tailAdv m a₀ y α) (tailForecaster m a₀ y β_star) ≤ rhs + ε
      have hbound_y : ∀ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * regret n (updateBelief m a₀ y)
          (tailAdv m a₀ y α) (tailForecaster m a₀ y β_star) ≤
            b₀.1 y.1 * hatAdv a₀ y * (valueFun n (updateBelief m a₀ y) + 3 * ε / 4) := by
        intro y; by_cases hy0 : hatAdv a₀ y = 0
        · simp [hy0]
        · have hy_pos : 0 < hatAdv a₀ y := lt_of_le_of_ne (hatAdv_nonneg a₀ y) (Ne.symm hy0)
          let q : PieceIdx K N := classifyStep N hN (a₀, y)
          have hq_eq : q = (y, true, cellOf N hN y a₀) := by simp [q, classifyStep, hy0]
          have hex_q : ∃ a : AdvDist K, 0 < hatAdv a q.1 ∧ cellOf N hN q.1 a = q.2.2 :=
            hq_eq ▸ ⟨a₀, hy_pos, rfl⟩
          have hrep_spec :
              0 < hatAdv (repAdv q) y ∧ cellOf N hN y (repAdv q) = cellOf N hN y a₀ := by
            rw [show repAdv q = Classical.choose hex_q by
              simp [repAdv, show q.2.1 = true by simp [hq_eq], hex_q]]
            simpa [hq_eq] using Classical.choose_spec hex_q
          have hrep_pos := hrep_spec.1
          have hrep_belief : repBelief q = updateBelief m (repAdv q) y := by simp [repBelief, hq_eq]
          let βtilde : ForecasterStrategy K n := reanchorForecaster (repBelief q) (β_choice q)
          have htail_eq : regret n (updateBelief m a₀ y) (tailAdv m a₀ y α)
              (tailForecaster m a₀ y β_star) =
                regret n (updateBelief m a₀ y) (tailAdv m a₀ y α) βtilde :=
            regret_congr_strategies _ (fun _ _ ↦ rfl) fun r rest ↦ by
              change (β_star r.succ).1 (m, Fin.cons (a₀, y) rest) =
                (β_choice q r).1 (repBelief q, rest); dsimp only [β_star]; rw [Fin.cases_succ]; rfl
          have hcell_dist := cell_dist_le hy_pos hrep_pos hrep_spec.2.symm
          have hdiff1 : regret n (updateBelief m a₀ y) (tailAdv m a₀ y α) βtilde ≤
              regret n (repBelief q) (tailAdv m a₀ y α) (β_choice q) + ε / 4 := by
            have hcongr := regret_congr_strategies (repBelief q) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
              (α₁ := tailAdv m a₀ y α) (β₁ := βtilde) (α₂ := tailAdv m a₀ y α) (β₂ := β_choice q)
            have hdist := abs_regret_updateBelief_sub_le hm hy_pos hrep_pos (tailAdv m a₀ y α)
              βtilde (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
            rw [← hrep_belief] at hdist
            have hle1 := (abs_sub_le_iff.mp hdist).1.trans
              (mul_le_mul_of_nonneg_left hcell_dist hM₀.le); linarith
          have hopt_q : regret n (repBelief q) (tailAdv m a₀ y α) (β_choice q) <
              valueFun n (repBelief q) + ε / 4 := lt_of_le_of_lt (le_csSup
            (bddAbove_regret n (repBelief q) (hrep_int q) (β_choice q)) ⟨_, rfl⟩)
            (Classical.choose_spec (hβ_exists q))
          have hdiff2 : valueFun n (repBelief q) ≤ valueFun n (updateBelief m a₀ y) + ε / 4 := by
            have hdist := abs_valueFun_updateBelief_sub_le (n := n) hm hrep_pos hy_pos
            rw [← hrep_belief] at hdist; have hle2 := (abs_sub_le_iff.mp hdist).1.trans
              (mul_le_mul_of_nonneg_left (cell_dist_le hrep_pos hy_pos hrep_spec.2) hM₀.le)
            linarith
          exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (b₀.2.nonneg y.1) hy_pos.le)
      have hsum_step : ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * valueFun n (updateBelief m a₀ y) <
          rhs + ε / 4 := lt_of_le_of_lt (le_csSup (bddAbove_oneStepObj hK n hm b₀) ⟨a₀, rfl⟩) hb₀
      calc _ ≤ ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y *
              (valueFun n (updateBelief m a₀ y) + 3 * ε / 4) :=
            Finset.sum_le_sum fun y _ ↦ hbound_y y
        _ = (∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * valueFun n (updateBelief m a₀ y)) +
              (∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y) * (3 * ε / 4) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ ≤ rhs + ε := by rw [sum_forecaster_mul_hatAdv]; linarith
    exact (csInf_le (bddBelow_sup_regret (n + 1) m hm) ⟨β_star, rfl⟩).trans hsup_star
  · refine le_csInf ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracForecaster ⟨0, hK⟩, measurable_const⟩, rfl⟩⟩ ?_
    rintro _ ⟨β, rfl⟩; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let b₀ : ForecasterDist K := (β 0).1 (initHistory m)
    have hrhs_le := csInf_le (bddBelow_sup_oneStepObj hK n hm) ⟨b₀, rfl⟩
    obtain ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := (lt_csSup_iff (bddAbove_oneStepObj hK n hm b₀)
      ⟨_, ⟨diracAdv ∅, rfl⟩⟩).mp (sub_lt_self _ (half_pos hε))
    have hα_exists : ∀ y : Signal K, ∃ α' : AdvStrategy K n, valueFun n (updateBelief m a₀ y) -
        ε / 2 < regret n (updateBelief m a₀ y) α' (tailForecaster m a₀ y β) := fun y ↦
      let ⟨_, ⟨α', rfl⟩, hα'⟩ := (lt_csSup_iff (bddAbove_regret n _
        (integrable_maxCoord_updateBelief hm a₀ y) (tailForecaster m a₀ y β))
        ⟨_, ⟨fun _ ↦ ⟨fun _ ↦ diracAdv ∅, measurable_const⟩, rfl⟩⟩).mp (sub_lt_self _ (half_pos hε))
      ⟨α', lt_of_le_of_lt (sub_le_sub_right
        (csInf_le (bddBelow_sup_regret n _ (integrable_maxCoord_updateBelief hm a₀ y))
          ⟨tailForecaster m a₀ y β, rfl⟩) (ε / 2)) hα'⟩
    let α_choice : Signal K → AdvStrategy K n := fun y ↦ Classical.choose (hα_exists y)
    let α_star : AdvStrategy K (n + 1) := Fin.cases ⟨fun _ ↦ a₀, measurable_const⟩ fun r ↦
      ⟨fun h ↦ (α_choice (h.2 ⟨0, Nat.succ_pos r.1⟩).2 r).1 (updateBelief m a₀
          (h.2 ⟨0, Nat.succ_pos r.1⟩).2, fun j : Fin r.1 ↦ h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩),
        measurable_piecewise_countable (f := fun y (h : History K r.succ) ↦ (α_choice y r).1
          (updateBelief m a₀ y, fun j : Fin r.1 ↦ h.2 ⟨j.1 + 1, Nat.succ_lt_succ j.isLt⟩))
          (measurable_snd.comp
            ((measurable_pi_apply (⟨0, Nat.succ_pos r.1⟩ : Fin r.succ)).comp measurable_snd))
          fun y ↦ (α_choice y r).2.comp (measurable_const.prodMk measurable_tailSlice)⟩
    have hreg_star : ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * valueFun n (updateBelief m a₀ y) -
        ε / 2 ≤ regret (n + 1) m α_star β := by
      rw [regret_succ m hm]
      change ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * valueFun n (updateBelief m a₀ y) - ε / 2 ≤
        ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y *
          regret n (updateBelief m a₀ y) (tailAdv m a₀ y α_star) (tailForecaster m a₀ y β)
      have hterm_ge : ∀ y : Signal K, b₀.1 y.1 * hatAdv a₀ y *
          (valueFun n (updateBelief m a₀ y) - ε / 2) ≤ b₀.1 y.1 * hatAdv a₀ y *
            regret n (updateBelief m a₀ y) (tailAdv m a₀ y α_star)
              (tailForecaster m a₀ y β) := fun y ↦ by
        have hcongr := regret_congr_strategies (updateBelief m a₀ y) (fun r rest ↦ by
            change (α_star r.succ).1 (m, Fin.cons (a₀, y) rest) =
              (α_choice y r).1 (updateBelief m a₀ y, rest)
            dsimp only [α_star]; rw [Fin.cases_succ]; rfl) (fun _ _ ↦ rfl)
          (α₁ := tailAdv m a₀ y α_star) (β₁ := tailForecaster m a₀ y β)
          (α₂ := α_choice y) (β₂ := tailForecaster m a₀ y β)
        rw [hcongr]; exact mul_le_mul_of_nonneg_left (Classical.choose_spec (hα_exists y)).le
          (mul_nonneg (b₀.2.nonneg y.1) (hatAdv_nonneg a₀ y))
      calc _ = (∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y * valueFun n (updateBelief m a₀ y)) -
              (∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y) * (ε / 2) := by
            rw [sum_forecaster_mul_hatAdv, one_mul]
        _ = ∑ y : Signal K, b₀.1 y.1 * hatAdv a₀ y *
              (valueFun n (updateBelief m a₀ y) - ε / 2) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ ≤ _ := Finset.sum_le_sum fun y _ ↦ hterm_ge y
    have hsup_ge := le_csSup (bddAbove_regret (n + 1) m hm β) ⟨α_star, rfl⟩; linarith

/-- Split form of the dynamic programming principle in horizon notation. -/
theorem valueFun_succ_split {K : ℕ} (hK : 0 < K) (n : ℕ)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    valueFun (n + 1) m = sInf (Set.range fun b : ForecasterDist K ↦
      sSup (Set.range fun a : AdvDist K ↦
        ∑ i : Fin K, b.1 i * hatAdv a (i, true) * valueFun n (updateBelief m a (i, true)) +
          ∑ i : Fin K, b.1 i * hatAdv a (i, false) *
            valueFun n (updateBelief m a (i, false)))) := by
  have hsum : ∀ (b : ForecasterDist K) (a : AdvDist K),
      (∑ y : Signal K, b.1 y.1 * hatAdv a y * valueFun n (updateBelief m a y)) =
        ∑ i : Fin K, b.1 i * hatAdv a (i, true) * valueFun n (updateBelief m a (i, true)) +
          ∑ i : Fin K, b.1 i * hatAdv a (i, false) * valueFun n (updateBelief m a (i, false)) :=
    fun b a ↦ by rw [sum_signal, Finset.sum_add_distrib]
  simpa [hsum] using valueFun_succ hK n hm

/-- Dynamic programming principle for `valueGame T t m` whenever $t < T$, $0 < K$, and
`maxCoord` is integrable under $m$. -/
theorem valueGame_dpp {K : ℕ} (hK : 0 < K) {T t : ℕ} (ht : t < T)
    {m : ProbabilityMeasure (EuclideanSpace ℝ (Fin K))}
    (hm : Integrable (maxCoord (K := K)) (m : Measure (EuclideanSpace ℝ (Fin K)))) :
    valueGame T t m = sInf (Set.range fun b : ForecasterDist K ↦
      sSup (Set.range fun a : AdvDist K ↦
        ∑ i : Fin K, b.1 i * hatAdv a (i, true) * valueGame T (t + 1) (updateBelief m a (i, true)) +
          ∑ i : Fin K, b.1 i * hatAdv a (i, false) *
            valueGame T (t + 1) (updateBelief m a (i, false)))) := by
  have hsub : T - t = (T - (t + 1)) + 1 := by omega
  simpa [valueGame, hsub] using valueFun_succ_split hK (T - (t + 1)) hm

end DynamicGameAndDPP

end Papers.arxiv_2209_01256
