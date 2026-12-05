module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v1), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Discounted MDP Setup, Bellman Contraction, Linear Features, and Truncation Projection

Foundational MDP setup, infinite-horizon value series, Bellman contraction operators, linear
function approximation on `EuclideanSpace ℝ (Fin d)`, and component-wise truncation projection
for *Target Network and Truncation Overcome the Deadly Triad in $Q$-learning* (Zaiwei Chen,
John-Paul Clarke, and Siva Theja Maguluri, `arXiv:2203.02628v1`), under standard Lean axioms.

## Main declarations and source correspondence

* Section 2 (, lines 112–130): `IsMDPTransition`, `IsBoundedReward`,
  `policySAMatrix`, `policyQSeries`, `bellmanOp`, `policyBellmanQOp`, `optimalQ`, `policyQValue`,
  `policyQValue_eq_policyQSeries`, `policyQValue_eq_optimalQ_iff_supported_argmax`, `featureVec`,
  `linApprox`, `featureSubspace`, `HasFullColumnRank`, and `IsNormalizedFeature`.
* Section 3.1 (line 135), Section 3.2 (line 201), Lemma 4.2 (, lines
  376–381), and Appendix C.4 (lines 676–686): `scalarTrunc`, `vecTrunc`,
  `isMinOn_weightedLpNorm_linfBall_vecTrunc`, `isMinOn_weightedLinfNorm_linfBall_vecTrunc`, and
  `isMinOn_norm_remarkProjFamily`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section

namespace Papers.arxiv_2203_02628
open ProbabilityTheory
variable {S A : Type*}

private theorem abs_apply_le_norm {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : |f i| ≤ ‖f‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm f i

/-! ### Part 1: Discounted MDP, Infinite-Horizon Value Series, and Bellman Operators -/

/-- MDP transition kernel where $P_a$ is row-stochastic for every action $a \in \mathcal{A}$. -/
def IsMDPTransition [Fintype S] (P : A → Matrix S S ℝ) : Prop := ∀ a, IsStochasticMatrix (P a)
theorem isMDPTransition_def [Fintype S] (P : A → Matrix S S ℝ) :
    IsMDPTransition P = ∀ a, IsStochasticMatrix (P a) := by rfl
@[simp, grind =] theorem isMDPTransition_iff [Fintype S] {P : A → Matrix S S ℝ} :
    IsMDPTransition P ↔ ∀ a, IsStochasticMatrix (P a) := by rfl
theorem IsMDPTransition.isStochasticMatrix [Fintype S] {P : A → Matrix S S ℝ}
    (hP : IsMDPTransition P) (a : A) : IsStochasticMatrix (P a) := by exact hP a
theorem IsMDPTransition.nonneg [Fintype S] {P : A → Matrix S S ℝ} (hP : IsMDPTransition P)
    (a : A) (s s' : S) : 0 ≤ P a s s' := by exact (hP a).nonneg s s'
theorem IsMDPTransition.row_sum [Fintype S] {P : A → Matrix S S ℝ} (hP : IsMDPTransition P)
    (a : A) (s : S) : ∑ s' : S, P a s s' = 1 := by exact (hP a).row_sum s

/-- Reward function $\mathcal{R} : \mathcal{S} \times \mathcal{A} \to [0, 1]$. -/
def IsBoundedReward (R : S × A → ℝ) : Prop := ∀ sa, 0 ≤ R sa ∧ R sa ≤ 1
theorem isBoundedReward_def (R : S × A → ℝ) : IsBoundedReward R = ∀ sa, 0 ≤ R sa ∧ R sa ≤ 1 := by
  rfl
@[simp, grind =] theorem isBoundedReward_iff {R : S × A → ℝ} :
    IsBoundedReward R ↔ ∀ sa, 0 ≤ R sa ∧ R sa ≤ 1 := by rfl
theorem IsBoundedReward.nonneg {R : S × A → ℝ} (hR : IsBoundedReward R) (sa : S × A) :
    0 ≤ R sa := by exact (hR sa).1
theorem IsBoundedReward.le_one {R : S × A → ℝ} (hR : IsBoundedReward R) (sa : S × A) :
    R sa ≤ 1 := by exact (hR sa).2
theorem IsBoundedReward.abs_le_one {R : S × A → ℝ} (hR : IsBoundedReward R) (sa : S × A) :
    |R sa| ≤ 1 := abs_le.mpr ⟨by linarith [hR.nonneg sa], hR.le_one sa⟩
theorem norm_le_one_of_isBoundedReward [Fintype S] [Fintype A] {R : S × A → ℝ}
    (hR : IsBoundedReward R) : ‖R‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun sa ↦ by
  simpa only [Real.norm_eq_abs] using hR.abs_le_one sa

/-- State-action transition matrix $P_\pi((s, a), (s', a')) = P_a(s, s') \pi(s', a')$. -/
def policySAMatrix (P : A → Matrix S S ℝ) (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ P sa.2 sa.1 sa'.1 * π sa'.1 sa'.2
theorem policySAMatrix_def (P : A → Matrix S S ℝ) (π : Matrix S A ℝ) :
    policySAMatrix P π = Matrix.of fun sa sa' ↦ P sa.2 sa.1 sa'.1 * π sa'.1 sa'.2 := by rfl
@[simp, grind =] theorem policySAMatrix_apply (P : A → Matrix S S ℝ) (π : Matrix S A ℝ)
    (sa sa' : S × A) : policySAMatrix P π sa sa' = P sa.2 sa.1 sa'.1 * π sa'.1 sa'.2 := by rfl

section PolicySeries
variable [Fintype S] [Fintype A]

theorem isStochasticMatrix_policySAMatrix {P : A → Matrix S S ℝ} {π : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (policySAMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun sa sa' ↦ mul_nonneg (hP.nonneg sa.2 sa.1 sa'.1) (hπ.nonneg sa'.1 sa'.2),
    fun sa ↦ ?_⟩
  simp only [policySAMatrix_apply, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hπ.row_sum, mul_one, hP.row_sum]
theorem policySAMatrix_mulVec_apply (P : A → Matrix S S ℝ) (π : Matrix S A ℝ) (Q : S × A → ℝ)
    (sa : S × A) : (policySAMatrix P π).mulVec Q sa =
      ∑ s' : S, P sa.2 sa.1 s' * ∑ a' : A, π s' a' * Q (s', a') := by
  simp only [Matrix.mulVec, dotProduct, policySAMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- Discounted state-action value series $\sum_{k=0}^\infty \gamma^k (P_\pi^k \mathcal{R})$. -/
def policyQSeries (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (sa : S × A) : ℝ :=
  ∑' k : ℕ, γ ^ k * (((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R) sa)
theorem policyQSeries_def (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ) :
    policyQSeries P R γ π =
      fun sa ↦ ∑' k : ℕ, γ ^ k * (((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R) sa) := by rfl
@[simp, grind =] theorem policyQSeries_apply (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (sa : S × A) : policyQSeries P R γ π sa =
      ∑' k : ℕ, γ ^ k * (((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R) sa) := by rfl
theorem iterate_policySAMatrix_mulVec_eq_pow [DecidableEq (S × A)] (P : A → Matrix S S ℝ)
    (π : Matrix S A ℝ) (R : S × A → ℝ) (k : ℕ) :
    ((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R) = ((policySAMatrix P π) ^ k).mulVec R := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, ← pow_succ']
theorem policyQSeries_eq_tsum_pow [DecidableEq (S × A)] (P : A → Matrix S S ℝ) (R : S × A → ℝ)
    (γ : ℝ) (π : Matrix S A ℝ) (sa : S × A) :
    policyQSeries P R γ π sa = ∑' k : ℕ, γ ^ k * (((policySAMatrix P π) ^ k).mulVec R) sa := by
  simp_rw [policyQSeries_apply, iterate_policySAMatrix_mulVec_eq_pow]
end PolicySeries

private theorem norm_mulVec_le_of_isStochasticMatrix {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : IsStochasticMatrix M) (Q : ι → ℝ) : ‖M.mulVec Q‖ ≤ ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  calc |M.mulVec Q i| ≤ ∑ j : ι, |M i j * Q j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, M i j * |Q j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hM.nonneg i j)]
    _ ≤ ∑ j : ι, M i j * ‖Q‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_norm Q j) (hM.nonneg i j)
    _ = ‖Q‖ := by rw [← Finset.sum_mul, hM.row_sum i, one_mul]

theorem summable_policyQSeries [Fintype S] [Fintype A] {P : A → Matrix S S ℝ} {π : Matrix S A ℝ}
    {γ : ℝ} (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (R : S × A → ℝ) (sa : S × A) :
    Summable (fun k : ℕ ↦ γ ^ k * (((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R) sa)) := by
  have hit : ∀ k : ℕ, ‖((fun Q ↦ (policySAMatrix P π).mulVec Q)^[k] R)‖ ≤ ‖R‖ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (norm_mulVec_le_of_isStochasticMatrix
        (isStochasticMatrix_policySAMatrix hP hπ) _).trans ih
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right ‖R‖) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ k)]
  exact mul_le_mul_of_nonneg_left ((abs_apply_le_norm _ sa).trans (hit k)) (pow_nonneg hγ₀ k)

/-- Greedy state value $\max_{a' \in \mathcal{A}} Q(s, a')$ of $Q$ at state $s$. -/
def maxActionQ [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s, a'))
theorem maxActionQ_def [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) :
    maxActionQ Q s = Finset.univ.sup' Finset.univ_nonempty (fun a' : A ↦ Q (s, a')) := by rfl
theorem apply_le_maxActionQ [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) (a : A) :
    Q (s, a) ≤ maxActionQ Q s := by
  exact Finset.le_sup' (fun a' : A ↦ Q (s, a')) (Finset.mem_univ a)
theorem maxActionQ_le_iff [Fintype A] [Nonempty A] {Q : S × A → ℝ} {s : S} {c : ℝ} :
    maxActionQ Q s ≤ c ↔ ∀ a : A, Q (s, a) ≤ c := by simp [maxActionQ_def]
theorem le_maxActionQ_iff [Fintype A] [Nonempty A] {Q : S × A → ℝ} {s : S} {c : ℝ} :
    c ≤ maxActionQ Q s ↔ ∃ a : A, c ≤ Q (s, a) := by simp [maxActionQ_def]
theorem maxActionQ_mono [Fintype A] [Nonempty A] {Q₁ Q₂ : S × A → ℝ} (h : Q₁ ≤ Q₂) (s : S) :
    maxActionQ Q₁ s ≤ maxActionQ Q₂ s :=
  maxActionQ_le_iff.mpr fun a ↦ (h (s, a)).trans (apply_le_maxActionQ Q₂ s a)
theorem abs_maxActionQ_sub_le [Fintype S] [Fintype A] [Nonempty A] (Q₁ Q₂ : S × A → ℝ) (s : S) :
    |maxActionQ Q₁ s - maxActionQ Q₂ s| ≤ ‖Q₁ - Q₂‖ := by
  rw [abs_sub_le_iff]; constructor <;> rw [sub_le_iff_le_add] <;>
    refine maxActionQ_le_iff.mpr fun a ↦ ?_
  · have h : |Q₁ (s, a) - Q₂ (s, a)| ≤ ‖Q₁ - Q₂‖ := abs_apply_le_norm (Q₁ - Q₂) (s, a)
    linarith [(abs_le.mp h).2, apply_le_maxActionQ Q₂ s a]
  · have h : |Q₁ (s, a) - Q₂ (s, a)| ≤ ‖Q₁ - Q₂‖ := abs_apply_le_norm (Q₁ - Q₂) (s, a)
    linarith [(abs_le.mp h).1, apply_le_maxActionQ Q₁ s a]
@[simp, grind =] theorem maxActionQ_zero [Fintype A] [Nonempty A] (s : S) :
    maxActionQ (0 : S × A → ℝ) s = 0 := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact le_antisymm (maxActionQ_le_iff.mpr fun _ ↦ le_rfl)
    (apply_le_maxActionQ (0 : S × A → ℝ) s a)
theorem abs_maxActionQ_le [Fintype S] [Fintype A] [Nonempty A] (Q : S × A → ℝ) (s : S) :
    |maxActionQ Q s| ≤ ‖Q‖ := by simpa using abs_maxActionQ_sub_le Q 0 s

private theorem sum_policy_mul_eq_maxActionQ_iff [Fintype A] [Nonempty A] {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (Q : S × A → ℝ) (s : S) :
    ∑ a : A, π s a * Q (s, a) = maxActionQ Q s ↔
      ∀ a : A, 0 < π s a → Q (s, a) = maxActionQ Q s := by
  have hgap : maxActionQ Q s - ∑ a : A, π s a * Q (s, a) =
      ∑ a : A, π s a * (maxActionQ Q s - Q (s, a)) := calc
    maxActionQ Q s - ∑ a : A, π s a * Q (s, a)
        = (∑ a : A, π s a) * maxActionQ Q s - ∑ a : A, π s a * Q (s, a) := by
          rw [hπ.row_sum s, one_mul]
    _ = ∑ a : A, π s a * (maxActionQ Q s - Q (s, a)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
  have hnn : ∀ a ∈ (Finset.univ : Finset A), 0 ≤ π s a * (maxActionQ Q s - Q (s, a)) :=
    fun a _ ↦ mul_nonneg (hπ.nonneg s a) (sub_nonneg.mpr (apply_le_maxActionQ Q s a))
  rw [eq_comm, ← sub_eq_zero, hgap, Finset.sum_eq_zero_iff_of_nonneg hnn]
  refine ⟨fun h a hpos ↦ ?_, fun h a _ ↦ ?_⟩
  · rcases mul_eq_zero.mp (h a (Finset.mem_univ a)) with h0 | h0 <;> linarith
  · rcases eq_or_lt_of_le (hπ.nonneg s a) with h0 | hpos; · simp [← h0]
    simp [h a hpos]

section Bellman
variable [Fintype S] [Fintype A]

/-- Bellman optimality operator $(\mathcal{H} Q)(s, a) = \mathcal{R}(s, a) + \gamma \sum_{s'}
P_a(s, s') \max_{a'} Q(s', a')$. -/
def bellmanOp [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * maxActionQ Q s'
theorem bellmanOp_def [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (Q : S × A → ℝ) :
    bellmanOp P R γ Q = fun sa ↦ R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * maxActionQ Q s' := by rfl
@[simp, grind =] theorem bellmanOp_apply [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ)
    (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    bellmanOp P R γ Q sa = R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * maxActionQ Q s' := by rfl

/-- Policy Bellman evaluation operator $(\mathcal{H}^\pi Q)(s, a) = \mathcal{R}(s, a) + \gamma
\sum_{s'} P_a(s, s') \sum_{a'} \pi(s', a') Q(s', a')$. -/
def policyBellmanQOp (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * ∑ a' : A, π s' a' * Q (s', a')
theorem policyBellmanQOp_def (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (Q : S × A → ℝ) : policyBellmanQOp P R γ π Q =
      fun sa ↦ R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * ∑ a' : A, π s' a' * Q (s', a') := by rfl
@[simp, grind =] theorem policyBellmanQOp_apply (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (Q : S × A → ℝ) (sa : S × A) : policyBellmanQOp P R γ π Q sa =
      R sa + γ * ∑ s' : S, P sa.2 sa.1 s' * ∑ a' : A, π s' a' * Q (s', a') := by rfl
theorem policyBellmanQOp_eq_add_smul_mulVec (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (π : Matrix S A ℝ) (Q : S × A → ℝ) :
    policyBellmanQOp P R γ π Q = R + γ • (policySAMatrix P π).mulVec Q := by
  ext sa; simp [policyBellmanQOp_apply, policySAMatrix_mulVec_apply]

section BellmanProps
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {π : Matrix S A ℝ}

theorem bellmanOp_mono [Nonempty A] (hP : IsMDPTransition P) (hγ : 0 ≤ γ) {Q₁ Q₂ : S × A → ℝ}
    (hQ : Q₁ ≤ Q₂) : bellmanOp P R γ Q₁ ≤ bellmanOp P R γ Q₂ := fun sa ↦ by
  simp only [bellmanOp_apply]; gcongr with s'
  · exact hP.nonneg sa.2 sa.1 s'
  · exact maxActionQ_mono hQ s'
theorem norm_bellmanOp_sub_le [Nonempty A] (hP : IsMDPTransition P) (hγ : 0 ≤ γ)
    (Q₁ Q₂ : S × A → ℝ) : ‖bellmanOp P R γ Q₁ - bellmanOp P R γ Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  have hmax : ‖maxActionQ Q₁ - maxActionQ Q₂‖ ≤ ‖Q₁ - Q₂‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s' ↦ by
      simpa [Real.norm_eq_abs] using abs_maxActionQ_sub_le Q₁ Q₂ s'
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg _))).mpr fun sa ↦ ?_
  have hdiff : bellmanOp P R γ Q₁ sa - bellmanOp P R γ Q₂ sa =
      γ * ((P sa.2).mulVec (maxActionQ Q₁ - maxActionQ Q₂) sa.1) := by
    simp [bellmanOp_apply, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [Real.norm_eq_abs, Pi.sub_apply, hdiff, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left ((abs_apply_le_norm _ sa.1).trans
    ((norm_mulVec_le_of_isStochasticMatrix (hP sa.2) _).trans hmax)) hγ
theorem contractingWith_bellmanOp [Nonempty A] (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : ContractingWith ⟨γ, hγ₀⟩ (bellmanOp P R γ) :=
  ⟨hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_bellmanOp_sub_le hP hγ₀ Q₁ Q₂⟩

theorem policyBellmanQOp_mono (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π) (hγ : 0 ≤ γ)
    {Q₁ Q₂ : S × A → ℝ} (hQ : Q₁ ≤ Q₂) :
    policyBellmanQOp P R γ π Q₁ ≤ policyBellmanQOp P R γ π Q₂ := fun sa ↦ by
  simp only [policyBellmanQOp_apply]; gcongr with s' _ a'
  · exact hP.nonneg sa.2 sa.1 s'
  · exact hπ.nonneg s' a'
  · exact hQ (s', a')
theorem policyBellmanQOp_le_bellmanOp [Nonempty A] (hP : IsMDPTransition P)
    (hπ : IsStochasticMatrix π) (hγ : 0 ≤ γ) (Q : S × A → ℝ) :
    policyBellmanQOp P R γ π Q ≤ bellmanOp P R γ Q := fun sa ↦ by
  simp only [policyBellmanQOp_apply, bellmanOp_apply]; gcongr with s'
  · exact hP.nonneg sa.2 sa.1 s'
  · calc ∑ a' : A, π s' a' * Q (s', a')
        ≤ ∑ a' : A, π s' a' * maxActionQ Q s' := Finset.sum_le_sum fun a' _ ↦
            mul_le_mul_of_nonneg_left (apply_le_maxActionQ Q s' a') (hπ.nonneg s' a')
      _ = maxActionQ Q s' := by rw [← Finset.sum_mul, hπ.row_sum s', one_mul]
theorem norm_policyBellmanQOp_sub_le (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π)
    (hγ : 0 ≤ γ) (Q₁ Q₂ : S × A → ℝ) :
    ‖policyBellmanQOp P R γ π Q₁ - policyBellmanQOp P R γ π Q₂‖ ≤ γ * ‖Q₁ - Q₂‖ := by
  have hdiff : policyBellmanQOp P R γ π Q₁ - policyBellmanQOp P R γ π Q₂ =
      γ • (policySAMatrix P π).mulVec (Q₁ - Q₂) := by
    ext sa; simp [policyBellmanQOp_eq_add_smul_mulVec, Matrix.mulVec_sub, mul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left
    (norm_mulVec_le_of_isStochasticMatrix (isStochasticMatrix_policySAMatrix hP hπ) _) hγ
theorem contractingWith_policyBellmanQOp (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ContractingWith ⟨γ, hγ₀⟩ (policyBellmanQOp P R γ π) :=
  ⟨hγ₁, LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_policyBellmanQOp_sub_le hP hπ hγ₀ Q₁ Q₂⟩
end BellmanProps

/-- State-action value function $Q^\pi$, the unique fixed point of $\mathcal{H}^\pi$. -/
def policyQValue (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    S × A → ℝ :=
  (contractingWith_policyBellmanQOp hP hπ hγ₀ hγ₁).efixedPoint
    (policyBellmanQOp P R γ π) 0 (edist_ne_top _ _)
theorem policyQValue_def (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ) (π : Matrix S A ℝ)
    (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyQValue P R γ π hP hπ hγ₀ hγ₁ =
      (contractingWith_policyBellmanQOp hP hπ hγ₀ hγ₁).efixedPoint
        (policyBellmanQOp P R γ π) 0 (edist_ne_top _ _) := by rfl

/-- Optimal state-action value function $Q^*$, the unique fixed point of $\mathcal{H}$. -/
def optimalQ [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : S × A → ℝ :=
  (contractingWith_bellmanOp hP hγ₀ hγ₁).efixedPoint (bellmanOp P R γ) 0 (edist_ne_top _ _)
theorem optimalQ_def [Nonempty A] (P : A → Matrix S S ℝ) (R : S × A → ℝ) (γ : ℝ)
    (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : optimalQ P R γ hP hγ₀ hγ₁ =
      (contractingWith_bellmanOp hP hγ₀ hγ₁).efixedPoint
        (bellmanOp P R γ) 0 (edist_ne_top _ _) := by rfl

section FixedPointProps
variable {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ} {π : Matrix S A ℝ}

theorem policyBellmanQOp_policyQValue (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyBellmanQOp P R γ π (policyQValue P R γ π hP hπ hγ₀ hγ₁) =
      policyQValue P R γ π hP hπ hγ₀ hγ₁ := by
  exact (contractingWith_policyBellmanQOp hP hπ hγ₀ hγ₁).efixedPoint_isFixedPt (edist_ne_top _ _)
theorem eq_policyQValue_of_policyBellmanQOp_eq (hP : IsMDPTransition P)
    (hπ : IsStochasticMatrix π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ}
    (hQ : policyBellmanQOp P R γ π Q = Q) : Q = policyQValue P R γ π hP hπ hγ₀ hγ₁ := by
  exact (contractingWith_policyBellmanQOp hP hπ hγ₀ hγ₁).fixedPoint_unique' hQ
    (policyBellmanQOp_policyQValue hP hπ hγ₀ hγ₁)

theorem policyQValue_eq_policyQSeries (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyQValue P R γ π hP hπ hγ₀ hγ₁ = policyQSeries P R γ π := by
  symm; refine eq_policyQValue_of_policyBellmanQOp_eq hP hπ hγ₀ hγ₁ ?_
  ext sa; rw [policyBellmanQOp_eq_add_smul_mulVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  let f : (S × A → ℝ) → (S × A → ℝ) := fun Q ↦ (policySAMatrix P π).mulVec Q
  have hsum := summable_policyQSeries hP hπ hγ₀ hγ₁ R
  have hmul : (policySAMatrix P π).mulVec (policyQSeries P R γ π) sa =
      ∑' k : ℕ, γ ^ k * (f^[k + 1] R sa) := calc
    (policySAMatrix P π).mulVec (policyQSeries P R γ π) sa
        = ∑' k : ℕ, ∑ sa' : S × A, policySAMatrix P π sa sa' * (γ ^ k * (f^[k] R sa')) := by
          simp_rw [Matrix.mulVec, dotProduct, policyQSeries_apply, ← tsum_mul_left]
          exact (Summable.tsum_finsetSum fun sa' _ ↦ (hsum sa').mul_left _).symm
    _ = ∑' k : ℕ, γ ^ k * (f^[k + 1] R sa) := tsum_congr fun k ↦ by
          rw [Function.iterate_succ_apply']
          change ∑ sa', _ = γ ^ k * ∑ sa', policySAMatrix P π sa sa' * (f^[k] R sa')
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hmul, ← tsum_mul_left]
  have hshift : (fun k : ℕ ↦ γ * (γ ^ k * (f^[k + 1] R sa))) =
      fun k : ℕ ↦ γ ^ (k + 1) * (f^[k + 1] R sa) :=
    funext fun k ↦ by rw [← mul_assoc, ← pow_succ']
  rw [hshift, policyQSeries_apply, (hsum sa).tsum_eq_zero_add]; simp; rfl
theorem bellmanOp_optimalQ [Nonempty A] (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    bellmanOp P R γ (optimalQ P R γ hP hγ₀ hγ₁) = optimalQ P R γ hP hγ₀ hγ₁ := by
  exact (contractingWith_bellmanOp hP hγ₀ hγ₁).efixedPoint_isFixedPt (edist_ne_top _ _)
theorem eq_optimalQ_of_bellmanOp_eq [Nonempty A] (hP : IsMDPTransition P) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Q : S × A → ℝ} (hQ : bellmanOp P R γ Q = Q) :
    Q = optimalQ P R γ hP hγ₀ hγ₁ := by
  exact (contractingWith_bellmanOp hP hγ₀ hγ₁).fixedPoint_unique' hQ
    (bellmanOp_optimalQ hP hγ₀ hγ₁)
theorem policyQValue_le_optimalQ [Nonempty A] (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    policyQValue P R γ π hP hπ hγ₀ hγ₁ ≤ optimalQ P R γ hP hγ₀ hγ₁ := fun sa ↦ by
  have hit : ∀ n : ℕ, (policyBellmanQOp P R γ π)^[n] 0 ≤ (bellmanOp P R γ)^[n] 0 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (policyBellmanQOp_le_bellmanOp hP hπ hγ₀ _).trans (bellmanOp_mono hP hγ₀ ih)
  exact le_of_tendsto_of_tendsto (((continuous_apply sa).tendsto _).comp <|
      (contractingWith_policyBellmanQOp hP hπ hγ₀ hγ₁).tendsto_iterate_efixedPoint
        (edist_ne_top _ _))
    (((continuous_apply sa).tendsto _).comp <|
      (contractingWith_bellmanOp hP hγ₀ hγ₁).tendsto_iterate_efixedPoint (edist_ne_top _ _))
    (Filter.Eventually.of_forall fun n ↦ hit n sa)
theorem policyQValue_eq_optimalQ_of_supported_argmax [Nonempty A] (hP : IsMDPTransition P)
    (hπ : IsStochasticMatrix π) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hsupp : ∀ (s : S) (a : A), 0 < π s a →
      optimalQ P R γ hP hγ₀ hγ₁ (s, a) = maxActionQ (optimalQ P R γ hP hγ₀ hγ₁) s) :
    policyQValue P R γ π hP hπ hγ₀ hγ₁ = optimalQ P R γ hP hγ₀ hγ₁ := by
  symm; refine eq_policyQValue_of_policyBellmanQOp_eq hP hπ hγ₀ hγ₁ ?_
  calc policyBellmanQOp P R γ π (optimalQ P R γ hP hγ₀ hγ₁)
      = bellmanOp P R γ (optimalQ P R γ hP hγ₀ hγ₁) := by
        ext sa; simp only [policyBellmanQOp_apply, bellmanOp_apply]; congr 2
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [(sum_policy_mul_eq_maxActionQ_iff hπ _ s').mpr (hsupp s')]
    _ = optimalQ P R γ hP hγ₀ hγ₁ := bellmanOp_optimalQ hP hγ₀ hγ₁
theorem policyQValue_eq_optimalQ_iff_supported_argmax [Nonempty A] (hP : IsMDPTransition P)
    (hπ : IsStochasticMatrix π) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hreach : ∀ s' : S, ∃ (s : S) (a : A), 0 < P a s s') :
    policyQValue P R γ π hP hπ hγ₀.le hγ₁ = optimalQ P R γ hP hγ₀.le hγ₁ ↔
      ∀ (s : S) (a : A), 0 < π s a →
        optimalQ P R γ hP hγ₀.le hγ₁ (s, a) = maxActionQ (optimalQ P R γ hP hγ₀.le hγ₁) s := by
  refine ⟨fun hEq s a hpos ↦ ?_, policyQValue_eq_optimalQ_of_supported_argmax hP hπ hγ₀.le hγ₁⟩
  set Qstar := optimalQ P R γ hP hγ₀.le hγ₁
  obtain ⟨s₀, a₀, hPpos⟩ := hreach s
  have h1 : policyBellmanQOp P R γ π Qstar = Qstar :=
    hEq ▸ policyBellmanQOp_policyQValue hP hπ hγ₀.le hγ₁
  have hBel : policyBellmanQOp P R γ π Qstar (s₀, a₀) = bellmanOp P R γ Qstar (s₀, a₀) := by
    rw [h1, bellmanOp_optimalQ hP hγ₀.le hγ₁]
  rw [policyBellmanQOp_apply, bellmanOp_apply, add_right_inj,
    mul_eq_mul_left_iff, or_iff_left hγ₀.ne'] at hBel
  have hzero : ∑ s' : S, P a₀ s₀ s' *
      (maxActionQ Qstar s' - ∑ a' : A, π s' a' * Qstar (s', a')) = 0 := by
    have hsub := fun s' : S ↦
      mul_sub (P a₀ s₀ s') (maxActionQ Qstar s') (∑ a' : A, π s' a' * Qstar (s', a'))
    simp_rw [hsub, Finset.sum_sub_distrib, hBel, sub_self]
  have hnn : ∀ s' ∈ (Finset.univ : Finset S),
      0 ≤ P a₀ s₀ s' * (maxActionQ Qstar s' - ∑ a' : A, π s' a' * Qstar (s', a')) :=
    fun s' _ ↦ mul_nonneg (hP.nonneg a₀ s₀ s') <| sub_nonneg.mpr <| calc
      ∑ a' : A, π s' a' * Qstar (s', a') ≤ ∑ a' : A, π s' a' * maxActionQ Qstar s' :=
          Finset.sum_le_sum fun a' _ ↦
            mul_le_mul_of_nonneg_left (apply_le_maxActionQ Qstar s' a') (hπ.nonneg s' a')
      _ = maxActionQ Qstar s' := by rw [← Finset.sum_mul, hπ.row_sum s', one_mul]
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero s (Finset.mem_univ s)
  exact (sum_policy_mul_eq_maxActionQ_iff hπ Qstar s).mp
    (by rcases mul_eq_zero.mp hs with h0 | h0 <;> linarith) a hpos
end FixedPointProps
end Bellman

/-- Truncation radius $r = 1 / (1 - \gamma)$ bounding $\|Q^*\|_\infty$ for rewards in $[0, 1]$. -/
def truncRadius (γ : ℝ) : ℝ := 1 / (1 - γ)
theorem truncRadius_def (γ : ℝ) : truncRadius γ = 1 / (1 - γ) := by rfl
theorem truncRadius_pos {γ : ℝ} (hγ₁ : γ < 1) : 0 < truncRadius γ := by
  rw [truncRadius_def]; exact div_pos one_pos (sub_pos.mpr hγ₁)
theorem truncRadius_nonneg {γ : ℝ} (hγ₁ : γ < 1) : 0 ≤ truncRadius γ := (truncRadius_pos hγ₁).le
theorem one_le_truncRadius {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : 1 ≤ truncRadius γ := by
  rw [truncRadius_def, le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith
theorem one_add_mul_truncRadius {γ : ℝ} (hγ₁ : γ < 1) :
    1 + γ * truncRadius γ = truncRadius γ := by
  rw [truncRadius_def]; have hne : 1 - γ ≠ 0 := ne_of_gt (sub_pos.mpr hγ₁); field_simp [hne]; ring

section OptimalQBounds
variable [Fintype S] [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}

private theorem norm_bellmanOp_le_one_add_mul (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 ≤ γ) (Q : S × A → ℝ) : ‖bellmanOp P R γ Q‖ ≤ 1 + γ * ‖Q‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun sa ↦ ?_
  have hmax : ‖maxActionQ Q‖ ≤ ‖Q‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg Q)).mpr fun s' ↦ by
    simpa [Real.norm_eq_abs] using abs_maxActionQ_le Q s'
  have hmul : |∑ s' : S, P sa.2 sa.1 s' * maxActionQ Q s'| ≤ ‖Q‖ :=
    (abs_apply_le_norm ((P sa.2).mulVec (maxActionQ Q)) sa.1).trans
      ((norm_mulVec_le_of_isStochasticMatrix (hP sa.2) _).trans hmax)
  rw [Real.norm_eq_abs, bellmanOp_apply]
  exact (abs_add_le _ _).trans (add_le_add (hR.abs_le_one sa)
    (by rw [abs_mul, abs_of_nonneg hγ₀]; exact mul_le_mul_of_nonneg_left hmul hγ₀))

theorem norm_bellmanOp_le_truncRadius (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Q : S × A → ℝ} (hQ : ‖Q‖ ≤ truncRadius γ) :
    ‖bellmanOp P R γ Q‖ ≤ truncRadius γ := by
  linarith [norm_bellmanOp_le_one_add_mul hP hR hγ₀ Q,
    mul_le_mul_of_nonneg_left hQ hγ₀, one_add_mul_truncRadius hγ₁]
theorem norm_optimalQ_le_truncRadius (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) : ‖optimalQ P R γ hP hγ₀ hγ₁‖ ≤ truncRadius γ := by
  set Qstar := optimalQ P R γ hP hγ₀ hγ₁
  have h1 : ‖Qstar‖ ≤ 1 + γ * ‖Qstar‖ := by
    calc ‖Qstar‖ = ‖bellmanOp P R γ Qstar‖ := by rw [bellmanOp_optimalQ hP hγ₀ hγ₁]
      _ ≤ 1 + γ * ‖Qstar‖ := norm_bellmanOp_le_one_add_mul hP hR hγ₀ Qstar
  rw [truncRadius_def, le_div_iff₀ (sub_pos.mpr hγ₁)]; linarith
theorem optimalQ_le_truncRadius (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (sa : S × A) : optimalQ P R γ hP hγ₀ hγ₁ sa ≤ truncRadius γ :=
  (le_abs_self _).trans
    ((abs_apply_le_norm _ sa).trans (norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁))
theorem optimalQ_nonneg (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (sa : S × A) : 0 ≤ optimalQ P R γ hP hγ₀ hγ₁ sa := by
  have hit : ∀ n : ℕ, (0 : S × A → ℝ) ≤ (bellmanOp P R γ)^[n] 0 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      intro sa'; rw [Function.iterate_succ_apply', bellmanOp_apply]
      exact add_nonneg (hR.nonneg sa') (mul_nonneg hγ₀ (Finset.sum_nonneg fun s' _ ↦
        mul_nonneg (hP.nonneg sa'.2 sa'.1 s')
          ((maxActionQ_zero s' : maxActionQ (0 : S × A → ℝ) s' = 0) ▸ maxActionQ_mono ih s')))
  exact ge_of_tendsto' (((continuous_apply sa).tendsto _).comp <|
    (contractingWith_bellmanOp hP hγ₀ hγ₁).tendsto_iterate_efixedPoint (edist_ne_top _ _))
    fun n ↦ hit n sa
end OptimalQBounds

/-! ### Part 2: Linear Function Approximation on `EuclideanSpace ℝ (Fin d)` -/

section LinearApprox
variable {d : ℕ}

/-- Feature vector $\phi(s, a)$ in `EuclideanSpace ℝ (Fin d)` from row $(s, a)$ of $\Phi$. -/
def featureVec (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ Φ sa i)
theorem featureVec_def (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) :
    featureVec Φ sa = WithLp.toLp 2 (fun i ↦ Φ sa i) := by rfl
@[simp, grind =] theorem featureVec_ofLp (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) :
    (featureVec Φ sa).ofLp = Φ sa := by rfl
theorem featureVec_apply (Φ : Matrix (S × A) (Fin d) ℝ) (sa : S × A) (i : Fin d) :
    featureVec Φ sa i = Φ sa i := by rfl

/-- Linear function approximation $Q_\theta = \Phi \theta$ for $\theta \in \mathbb{R}^d$. -/
def linApprox (Φ : Matrix (S × A) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) : S × A → ℝ :=
  Φ.mulVec θ.ofLp
theorem linApprox_def (Φ : Matrix (S × A) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ θ = Φ.mulVec θ.ofLp := by rfl
theorem linApprox_apply (Φ : Matrix (S × A) (Fin d) ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (sa : S × A) : linApprox Φ θ sa = ∑ i : Fin d, Φ sa i * θ.ofLp i := by rfl
@[simp, grind =] theorem linApprox_apply_eq_inner (Φ : Matrix (S × A) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (sa : S × A) :
    linApprox Φ θ sa = inner ℝ (featureVec Φ sa) θ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, featureVec_ofLp, dotProduct_comm]
  rfl
@[simp, grind =] theorem linApprox_zero (Φ : Matrix (S × A) (Fin d) ℝ) :
    linApprox Φ 0 = 0 := by simp [linApprox_def]
theorem linApprox_add (Φ : Matrix (S × A) (Fin d) ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ (θ₁ + θ₂) = linApprox Φ θ₁ + linApprox Φ θ₂ := by
  exact Matrix.mulVec_add Φ θ₁.ofLp θ₂.ofLp
theorem linApprox_sub (Φ : Matrix (S × A) (Fin d) ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ (θ₁ - θ₂) = linApprox Φ θ₁ - linApprox Φ θ₂ := by
  exact Matrix.mulVec_sub Φ θ₁.ofLp θ₂.ofLp
theorem linApprox_smul (Φ : Matrix (S × A) (Fin d) ℝ) (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    linApprox Φ (c • θ) = c • linApprox Φ θ := by exact Matrix.mulVec_smul Φ c θ.ofLp
@[simp, grind =] theorem linApprox_neg (Φ : Matrix (S × A) (Fin d) ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : linApprox Φ (-θ) = -linApprox Φ θ := by
  rw [linApprox_def, linApprox_def]; ext sa; simp [Matrix.mulVec, dotProduct]

/-- Linear function approximation subspace $\mathcal{W} = \{Q_\theta = \Phi \theta\}$. -/
def featureSubspace (Φ : Matrix (S × A) (Fin d) ℝ) : Set (S × A → ℝ) := Set.range (linApprox Φ)
theorem featureSubspace_def (Φ : Matrix (S × A) (Fin d) ℝ) :
    featureSubspace Φ = Set.range (linApprox Φ) := by rfl
@[simp, grind =] theorem mem_featureSubspace_iff {Φ : Matrix (S × A) (Fin d) ℝ} {Q : S × A → ℝ} :
    Q ∈ featureSubspace Φ ↔ ∃ θ : EuclideanSpace ℝ (Fin d), linApprox Φ θ = Q := by rfl

/-- Full column rank of $\Phi$: linear independence of columns $\{\phi_i\}_{1 \le i \le d}$. -/
def HasFullColumnRank (Φ : Matrix (S × A) (Fin d) ℝ) : Prop :=
  LinearIndependent ℝ (fun i : Fin d ↦ fun sa : S × A ↦ Φ sa i)
theorem hasFullColumnRank_def (Φ : Matrix (S × A) (Fin d) ℝ) :
    HasFullColumnRank Φ = LinearIndependent ℝ (fun i : Fin d ↦ fun sa : S × A ↦ Φ sa i) := by rfl
@[simp, grind =] theorem hasFullColumnRank_iff {Φ : Matrix (S × A) (Fin d) ℝ} :
    HasFullColumnRank Φ ↔ LinearIndependent ℝ (fun i : Fin d ↦ fun sa : S × A ↦ Φ sa i) := by rfl
theorem hasFullColumnRank_iff_injective_mulVec (Φ : Matrix (S × A) (Fin d) ℝ) :
    HasFullColumnRank Φ ↔ Function.Injective Φ.mulVec := by
  rw [hasFullColumnRank_iff, linearIndependent_iff_injective_fintypeLinearCombination]
  have heq : (Fintype.linearCombination ℝ fun i : Fin d ↦ fun sa : S × A ↦ Φ sa i) =
      Φ.mulVec := by
    ext θ sa; simp [Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [heq]
theorem hasFullColumnRank_iff_injective_linApprox (Φ : Matrix (S × A) (Fin d) ℝ) :
    HasFullColumnRank Φ ↔ Function.Injective (linApprox Φ) := by
  rw [hasFullColumnRank_iff_injective_mulVec]
  refine ⟨fun h θ₁ θ₂ heq ↦ WithLp.ofLp_injective 2 (h heq), fun h v₁ v₂ heq ↦ ?_⟩
  have hlp : linApprox Φ (WithLp.toLp 2 v₁) = linApprox Φ (WithLp.toLp 2 v₂) := heq
  exact congr_arg WithLp.ofLp (h hlp)

/-- Feature $\ell_1$-normalization $\|\phi(s, a)\|_1 = \sum_{i=1}^d |\phi_i(s, a)| \le 1$. -/
def IsNormalizedFeature (Φ : Matrix (S × A) (Fin d) ℝ) : Prop :=
  ∀ sa : S × A, ∑ i : Fin d, |Φ sa i| ≤ 1
theorem isNormalizedFeature_def (Φ : Matrix (S × A) (Fin d) ℝ) :
    IsNormalizedFeature Φ = ∀ sa : S × A, ∑ i : Fin d, |Φ sa i| ≤ 1 := by rfl
@[simp, grind =] theorem isNormalizedFeature_iff {Φ : Matrix (S × A) (Fin d) ℝ} :
    IsNormalizedFeature Φ ↔ ∀ sa : S × A, ∑ i : Fin d, |Φ sa i| ≤ 1 := by rfl

private theorem norm_euclidean_le_sum_abs (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x.ofLp i| := by
  have hnn : 0 ≤ ∑ i : Fin d, |x.ofLp i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq : ∑ i : Fin d, ‖x i‖ ^ 2 ≤ (∑ i : Fin d, |x.ofLp i|) ^ 2 := by
    simp only [Real.norm_eq_abs, sq]
    calc ∑ i : Fin d, |x.ofLp i| * |x.ofLp i|
        ≤ ∑ i : Fin d, |x.ofLp i| * ∑ j : Fin d, |x.ofLp j| := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x.ofLp j)) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = (∑ i : Fin d, |x.ofLp i|) * ∑ j : Fin d, |x.ofLp j| := (Finset.sum_mul _ _ _).symm
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hnn]; exact Real.sqrt_le_sqrt hsq

theorem norm_featureVec_le_one {Φ : Matrix (S × A) (Fin d) ℝ} (hΦ : IsNormalizedFeature Φ)
    (sa : S × A) : ‖featureVec Φ sa‖ ≤ 1 := by
  exact (norm_euclidean_le_sum_abs (featureVec Φ sa)).trans (hΦ sa)
theorem norm_ofLp_le_norm (θ : EuclideanSpace ℝ (Fin d)) : ‖θ.ofLp‖ ≤ ‖θ‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg θ)).mpr fun i ↦ PiLp.norm_apply_le θ i
theorem norm_linApprox_le_norm_ofLp [Fintype S] [Fintype A] {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsNormalizedFeature Φ) (θ : EuclideanSpace ℝ (Fin d)) : ‖linApprox Φ θ‖ ≤ ‖θ.ofLp‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg θ.ofLp)).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, linApprox_apply]
  calc |∑ i : Fin d, Φ sa i * θ.ofLp i| ≤ ∑ i : Fin d, |Φ sa i * θ.ofLp i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin d, |Φ sa i| * |θ.ofLp i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin d, |Φ sa i| * ‖θ.ofLp‖ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (abs_apply_le_norm θ.ofLp i) (abs_nonneg _)
    _ ≤ 1 * ‖θ.ofLp‖ := by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hΦ sa) (norm_nonneg θ.ofLp)
    _ = ‖θ.ofLp‖ := one_mul _
theorem norm_linApprox_le_norm [Fintype S] [Fintype A] {Φ : Matrix (S × A) (Fin d) ℝ}
    (hΦ : IsNormalizedFeature Φ) (θ : EuclideanSpace ℝ (Fin d)) : ‖linApprox Φ θ‖ ≤ ‖θ‖ :=
  (norm_linApprox_le_norm_ofLp hΦ θ).trans (norm_ofLp_le_norm θ)
end LinearApprox

/-! ### Part 3: Truncation Operator $\lceil \cdot \rceil$ and Weighted $\ell_p$ Projection -/
/-- Scalar truncation $\lceil x \rceil_r = \max(-r, \min(r, x))$ at radius $r$. -/
def scalarTrunc (r x : ℝ) : ℝ := max (-r) (min r x)
theorem scalarTrunc_def (r x : ℝ) : scalarTrunc r x = max (-r) (min r x) := by rfl
theorem scalarTrunc_of_gt {r x : ℝ} (hr : 0 ≤ r) (hx : r < x) : scalarTrunc r x = r := by
  rw [scalarTrunc_def, min_eq_left hx.le, max_eq_right (by linarith)]
theorem scalarTrunc_of_mem_Icc {r x : ℝ} (hx : x ∈ Set.Icc (-r) r) : scalarTrunc r x = x := by
  rcases hx with ⟨h1, h2⟩; rw [scalarTrunc_def, min_eq_right h2, max_eq_right h1]
theorem scalarTrunc_of_lt {r x : ℝ} (hr : 0 ≤ r) (hx : x < -r) : scalarTrunc r x = -r := by
  rw [scalarTrunc_def, min_eq_right (by linarith), max_eq_left hx.le]
theorem neg_le_scalarTrunc (r x : ℝ) : -r ≤ scalarTrunc r x := by
  rw [scalarTrunc_def]; exact le_max_left _ _
theorem scalarTrunc_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : scalarTrunc r x ≤ r := by
  rw [scalarTrunc_def]; exact max_le (by linarith) (min_le_left r x)
theorem abs_scalarTrunc_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |scalarTrunc r x| ≤ r :=
  abs_le.mpr ⟨neg_le_scalarTrunc r x, scalarTrunc_le hr x⟩
theorem scalarTrunc_eq_self_iff {r x : ℝ} (hr : 0 ≤ r) : scalarTrunc r x = x ↔ |x| ≤ r :=
  ⟨fun h ↦ h ▸ abs_scalarTrunc_le hr x, fun h ↦ scalarTrunc_of_mem_Icc (abs_le.mp h)⟩
theorem scalarTrunc_mono (r : ℝ) : Monotone (scalarTrunc r) := fun _ _ hxy ↦ by
  rw [scalarTrunc_def, scalarTrunc_def]; exact max_le_max le_rfl (min_le_min le_rfl hxy)
theorem abs_scalarTrunc_sub_scalarTrunc_le (r x y : ℝ) :
    |scalarTrunc r x - scalarTrunc r y| ≤ |x - y| := by
  rw [scalarTrunc_def, scalarTrunc_def]
  exact (abs_max_sub_max_le_max (-r) (min r x) (-r) (min r y)).trans
    (by simpa using abs_min_sub_min_le_max r x r y)
private theorem abs_sub_scalarTrunc_le_abs_sub {r : ℝ} (hr : 0 ≤ r) (x : ℝ) {y : ℝ}
    (hy : |y| ≤ r) : |x - scalarTrunc r x| ≤ |x - y| := by
  rcases abs_le.mp hy with ⟨hy1, hy2⟩; rcases lt_or_ge x (-r) with hlt | hge
  · rw [scalarTrunc_of_lt hr hlt, abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · rcases le_or_gt x r with hle | hgt
    · rw [scalarTrunc_of_mem_Icc ⟨hge, hle⟩, sub_self, abs_zero]; exact abs_nonneg _
    · rw [scalarTrunc_of_gt hr hgt, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

/-- Component-wise truncation operator $\lceil Q \rceil_r$ on state-action values. -/
def vecTrunc (r : ℝ) (Q : S × A → ℝ) : S × A → ℝ := fun sa ↦ scalarTrunc r (Q sa)
theorem vecTrunc_def (r : ℝ) (Q : S × A → ℝ) : vecTrunc r Q = fun sa ↦ scalarTrunc r (Q sa) := by
  rfl
@[simp, grind =] theorem vecTrunc_apply (r : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    vecTrunc r Q sa = scalarTrunc r (Q sa) := by rfl
theorem maxActionQ_vecTrunc_eq [Fintype A] [Nonempty A] (r : ℝ) (Q : S × A → ℝ) (s : S) :
    maxActionQ (vecTrunc r Q) s = scalarTrunc r (maxActionQ Q s) := by
  apply le_antisymm (maxActionQ_le_iff.mpr fun a ↦ scalarTrunc_mono r (apply_le_maxActionQ Q s a))
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a' : A ↦ Q (s, a'))
  rw [maxActionQ_def, ha]; exact apply_le_maxActionQ (vecTrunc r Q) s a

section VecTruncNorm
variable [Fintype S] [Fintype A]
theorem norm_vecTrunc_le {r : ℝ} (hr : 0 ≤ r) (Q : S × A → ℝ) : ‖vecTrunc r Q‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).mpr fun sa ↦ by
    rw [Real.norm_eq_abs, vecTrunc_apply]; exact abs_scalarTrunc_le hr (Q sa)
theorem vecTrunc_eq_self_iff {r : ℝ} (hr : 0 ≤ r) {Q : S × A → ℝ} : vecTrunc r Q = Q ↔ ‖Q‖ ≤ r :=
  ⟨fun h ↦ h ▸ norm_vecTrunc_le hr Q, fun h ↦ funext fun sa ↦ by
    rw [vecTrunc_apply]
    exact (scalarTrunc_eq_self_iff hr).mpr ((abs_apply_le_norm Q sa).trans h)⟩
theorem vecTrunc_optimalQ [Nonempty A] {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    vecTrunc (truncRadius γ) (optimalQ P R γ hP hγ₀ hγ₁) = optimalQ P R γ hP hγ₀ hγ₁ :=
  (vecTrunc_eq_self_iff (truncRadius_nonneg hγ₁)).mpr (norm_optimalQ_le_truncRadius hP hR hγ₀ hγ₁)
theorem norm_vecTrunc_sub_vecTrunc_le (r : ℝ) (Q₁ Q₂ : S × A → ℝ) :
    ‖vecTrunc r Q₁ - vecTrunc r Q₂‖ ≤ ‖Q₁ - Q₂‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun sa ↦ by
    rw [Real.norm_eq_abs, Pi.sub_apply, vecTrunc_apply, vecTrunc_apply]
    exact (abs_scalarTrunc_sub_scalarTrunc_le r (Q₁ sa) (Q₂ sa)).trans
      (abs_apply_le_norm (Q₁ - Q₂) sa)
theorem norm_vecTrunc_sub_le_of_norm_le {r : ℝ} (hr : 0 ≤ r) (Q₁ : S × A → ℝ)
    {Q₂ : S × A → ℝ} (hQ₂ : ‖Q₂‖ ≤ r) : ‖vecTrunc r Q₁ - Q₂‖ ≤ ‖Q₁ - Q₂‖ := by
  simpa [(vecTrunc_eq_self_iff hr).mpr hQ₂] using norm_vecTrunc_sub_vecTrunc_le r Q₁ Q₂
theorem norm_vecTrunc_sub_bellmanOp_le [Nonempty A] {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {Q : S × A → ℝ} (hQ : ‖Q‖ ≤ truncRadius γ) (Q' : S × A → ℝ) :
    ‖vecTrunc (truncRadius γ) Q' - bellmanOp P R γ Q‖ ≤ ‖Q' - bellmanOp P R γ Q‖ :=
  norm_vecTrunc_sub_le_of_norm_le (truncRadius_nonneg hγ₁) Q'
    (norm_bellmanOp_le_truncRadius hP hR hγ₀ hγ₁ hQ)
/-- Closed $\ell_\infty$-norm ball $B_r = \{y \mid \|y\|_\infty \le r\}$. -/
def linfBall (r : ℝ) : Set (S × A → ℝ) := {y : S × A → ℝ | ‖y‖ ≤ r}
theorem linfBall_def (r : ℝ) : (linfBall r : Set (S × A → ℝ)) = {y : S × A → ℝ | ‖y‖ ≤ r} := by
  rfl
@[simp, grind =] theorem mem_linfBall_iff {r : ℝ} {y : S × A → ℝ} :
    y ∈ linfBall r ↔ ‖y‖ ≤ r := by rfl
theorem vecTrunc_mem_linfBall {r : ℝ} (hr : 0 ≤ r) (x : S × A → ℝ) :
    vecTrunc r x ∈ linfBall r := by rw [mem_linfBall_iff]; exact norm_vecTrunc_le hr x
/-- Weighted $\ell_p$-norm $\|x\|_{\nu, p} = (\sum_{s, a} \nu(s, a) |x(s, a)|^p)^{1 / p}$. -/
def weightedLpNorm (ν : S × A → ℝ) (p : ℝ) (x : S × A → ℝ) : ℝ :=
  (∑ sa : S × A, ν sa * |x sa| ^ p) ^ (1 / p)
theorem weightedLpNorm_def (ν : S × A → ℝ) (p : ℝ) (x : S × A → ℝ) :
    weightedLpNorm ν p x = (∑ sa : S × A, ν sa * |x sa| ^ p) ^ (1 / p) := by rfl
/-- Weighted $\ell_\infty$-norm $\max_{s, a} \nu(s, a) |x(s, a)|$. -/
def weightedLinfNorm (ν : S × A → ℝ) (x : S × A → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (S × A)).Nonempty then Finset.univ.sup' h fun sa ↦ ν sa * |x sa|
  else 0
theorem weightedLinfNorm_def (ν : S × A → ℝ) (x : S × A → ℝ) : weightedLinfNorm ν x =
    if h : (Finset.univ : Finset (S × A)).Nonempty then Finset.univ.sup' h fun sa ↦ ν sa * |x sa|
    else 0 := by rfl
theorem isMinOn_weightedLpNorm_linfBall_vecTrunc {r p : ℝ} (hr : 0 ≤ r) (hp : 1 ≤ p)
    {ν : S × A → ℝ} (hν : ∀ sa, 0 ≤ ν sa) (x : S × A → ℝ) :
    IsMinOn (fun y ↦ weightedLpNorm ν p (x - y)) (linfBall r) (vecTrunc r x) := fun y hy ↦ by
  rw [mem_linfBall_iff] at hy; change weightedLpNorm ν p _ ≤ weightedLpNorm ν p _
  rw [weightedLpNorm_def, weightedLpNorm_def]
  have hp0 : 0 ≤ p := by linarith
  have hnn : 0 ≤ ∑ sa : S × A, ν sa * |(x - vecTrunc r x) sa| ^ p :=
    Finset.sum_nonneg fun sa _ ↦ mul_nonneg (hν sa) (Real.rpow_nonneg (abs_nonneg _) p)
  refine Real.rpow_le_rpow hnn (Finset.sum_le_sum fun sa _ ↦ ?_) (one_div_nonneg.mpr hp0)
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
    (abs_sub_scalarTrunc_le_abs_sub hr (x sa) ((abs_apply_le_norm y sa).trans hy)) hp0) (hν sa)
theorem isMinOn_norm_linfBall_vecTrunc {r : ℝ} (hr : 0 ≤ r) (x : S × A → ℝ) :
    IsMinOn (fun y ↦ ‖x - y‖) (linfBall r) (vecTrunc r x) := fun y hy ↦ by
  rw [mem_linfBall_iff] at hy
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).mpr fun sa ↦ ?_
  rw [Real.norm_eq_abs, Pi.sub_apply, vecTrunc_apply]
  exact (abs_sub_scalarTrunc_le_abs_sub hr (x sa)
    ((abs_apply_le_norm y sa).trans hy)).trans (abs_apply_le_norm (x - y) sa)
theorem isMinOn_weightedLinfNorm_linfBall_vecTrunc {r : ℝ} (hr : 0 ≤ r)
    {ν : S × A → ℝ} (hν : ∀ sa, 0 ≤ ν sa) (x : S × A → ℝ) :
    IsMinOn (fun y ↦ weightedLinfNorm ν (x - y)) (linfBall r) (vecTrunc r x) := fun y hy ↦ by
  rw [mem_linfBall_iff] at hy; change weightedLinfNorm ν _ ≤ weightedLinfNorm ν _
  rw [weightedLinfNorm_def, weightedLinfNorm_def]; split_ifs with h
  · refine Finset.sup'_le h _ fun sa hsa ↦ (mul_le_mul_of_nonneg_left
      (abs_sub_scalarTrunc_le_abs_sub hr (x sa) ((abs_apply_le_norm y sa).trans hy))
      (hν sa)).trans (Finset.le_sup' (fun sa' ↦ ν sa' * |(x - y) sa'|) hsa)
  · exact le_rfl
end VecTruncNorm

/-! ### Part 4: Non-Uniqueness of $\ell_\infty$ Projection onto $B_1$ -/
/-- Target point $(0, 2) \in \mathbb{R}^2$ for $\ell_\infty$ projection onto $B_1 = [-1, 1]^2$. -/
def remarkTargetVec : Fin 2 → ℝ := ![0, 2]
theorem remarkTargetVec_def : remarkTargetVec = ![0, 2] := by rfl
/-- Continuum family $(u, 1)$ of $\ell_\infty$-projections of $(0, 2)$ onto $B_1 = [-1, 1]^2$. -/
def remarkProjFamily (u : ℝ) : Fin 2 → ℝ := ![u, 1]
theorem remarkProjFamily_def (u : ℝ) : remarkProjFamily u = ![u, 1] := by rfl
theorem norm_remarkProjFamily_le_one {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    ‖remarkProjFamily u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  fin_cases i
  · simpa [remarkProjFamily_def] using abs_le.mpr hu
  · simp [remarkProjFamily_def]
theorem isMinOn_norm_remarkProjFamily {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    IsMinOn (fun y : Fin 2 → ℝ ↦ ‖remarkTargetVec - y‖)
      {y : Fin 2 → ℝ | ‖y‖ ≤ 1} (remarkProjFamily u) := fun y hy ↦ by
  have hd : ‖remarkTargetVec - remarkProjFamily u‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i
      · simpa [remarkTargetVec_def, remarkProjFamily_def] using abs_le.mpr hu
      · norm_num [remarkTargetVec_def, remarkProjFamily_def]
  have hy1 : |y 1| ≤ 1 := (abs_apply_le_norm y 1).trans hy
  have hlow : 1 ≤ |(remarkTargetVec - y) 1| := by
    simp only [Pi.sub_apply, remarkTargetVec_def, Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [(abs_le.mp hy1).2, le_abs_self (2 - y 1)]
  exact hd.trans (hlow.trans (abs_apply_le_norm (remarkTargetVec - y) 1))
theorem remarkProjFamily_ne_of_ne {u₁ u₂ : ℝ} (h : u₁ ≠ u₂) :
    remarkProjFamily u₁ ≠ remarkProjFamily u₂ := fun heq ↦ by
  have h0 := congr_fun heq 0; simp only [remarkProjFamily_def, Matrix.cons_val_zero] at h0
  exact h h0
end Papers.arxiv_2203_02628
