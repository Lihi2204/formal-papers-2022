module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, John Paul Clarke, Siva Theja
   Maguluri, "Target Network and Truncation Overcome The Deadly Triad in $Q$-Learning",
   arXiv:2203.02628 (v2), https://arxiv.org/abs/2203.02628. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2203_02628.Projection
public import Papers.arxiv_2203_02628.MarkovSA
import Mathlib.Tactic

/-!
# Target-Network and Truncated $Q$-Learning Algorithms, Triple Chain, and Outer-Loop Analysis

Triple Markov chain $Y_k = (S_k, A_k, S_{k+1})$, trajectory block conditioning ($S_0 = S_K$),
Algorithms 1–5, semi-gradient QLFA, empirical FQI, Proposition 4.2, and rational errata
counterexample for *Target Network and Truncation Overcome the Deadly Triad in $Q$-learning*
(`arXiv:2203.02628v2`, Zaiwei Chen, John-Paul Clarke, Siva Theja Maguluri), under standard Lean
axioms. Source erratum: Proposition 4.2 bounds the outer-loop error
via `subspaceApproxError` over $\mathcal{W} \cap B_r$ even though $\hat{Q}_t$ can exit
$\mathcal{W}$ (`outerLoopRecurrence_subspaceApproxError_counterexample`, and see
`SubspaceApproxCounterexample.lean` for full `alg1TruncQ` counterexamples); repaired via
`approxError`.
-/
public section
open scoped BigOperators Matrix Topology
noncomputable section
namespace Papers.arxiv_2203_02628
open ProbabilityTheory
local notation "E" d:max => EuclideanSpace ℝ (Fin d)
variable {S A : Type*}
local notation "Y_tr" => S × A × S

/-! ### Part 1: Triple Markov Chain $Y_k = (S_k, A_k, S_{k+1})$ and Trajectory Conditioning -/
/-- Transition matrix of the triple Markov chain $Y_k = (S_k, A_k, S_{k+1})$. -/
def tripleTransitionMatrix (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) [DecidableEq S] :
    Matrix Y_tr Y_tr ℝ :=
  Matrix.of fun y y' ↦ if y'.1 = y.2.2 then π_b y'.1 y'.2.1 * P y'.2.1 y'.1 y'.2.2 else 0
theorem tripleTransitionMatrix_def (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ)
    [DecidableEq S] : tripleTransitionMatrix P π_b = Matrix.of fun y y' ↦
      if y'.1 = y.2.2 then π_b y'.1 y'.2.1 * P y'.2.1 y'.1 y'.2.2 else 0 := by rfl
@[simp, grind =] theorem tripleTransitionMatrix_apply (P : A → Matrix S S ℝ)
    (π_b : Matrix S A ℝ) [DecidableEq S] (y y' : Y_tr) : tripleTransitionMatrix P π_b y y' =
      if y'.1 = y.2.2 then π_b y'.1 y'.2.1 * P y'.2.1 y'.1 y'.2.2 else 0 := by rfl
/-- Initial triple distribution $(s, a, s') \mapsto \mu_0(s) \pi_b(a \mid s) P_a(s, s')$. -/
def tripleInitialDist (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) (μ₀ : S → ℝ) (y : Y_tr) : ℝ :=
  μ₀ y.1 * π_b y.1 y.2.1 * P y.2.1 y.1 y.2.2
theorem tripleInitialDist_def (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) (μ₀ : S → ℝ) :
    tripleInitialDist P π_b μ₀ = fun y ↦ μ₀ y.1 * π_b y.1 y.2.1 * P y.2.1 y.1 y.2.2 := by rfl
@[simp, grind =] theorem tripleInitialDist_apply (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ)
    (μ₀ : S → ℝ) (y : Y_tr) :
    tripleInitialDist P π_b μ₀ y = μ₀ y.1 * π_b y.1 y.2.1 * P y.2.1 y.1 y.2.2 := by rfl
private theorem sum_policy_transition [Fintype S] [Fintype A] {P : A → Matrix S S ℝ}
    {π_b : Matrix S A ℝ} (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π_b) (s : S)
    (c : ℝ) : (∑ a : A, ∑ s' : S, c * π_b s a * P a s s') = c := by
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one, ← Finset.mul_sum, hπ.row_sum, mul_one]
theorem isProbDist_tripleInitialDist [Fintype S] [Fintype A] {P : A → Matrix S S ℝ}
    {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π_b)
    (hμ₀ : IsProbDist μ₀) : IsProbDist (tripleInitialDist P π_b μ₀) :=
  isProbDist_iff.mpr ⟨fun _ ↦ mul_nonneg (mul_nonneg (hμ₀.nonneg _) (hπ.nonneg _ _))
    (hP.nonneg _ _ _), by simp only [tripleInitialDist_apply, Fintype.sum_prod_type]; exact
      (Finset.sum_congr rfl fun s _ ↦ sum_policy_transition hP hπ s _).trans hμ₀.sum_eq_one⟩
section TripleChain
variable [Fintype S] [DecidableEq S] [Fintype A]
private theorem sum_mul_ite_eq (f : S → ℝ) (s₀ : S) (g : ℝ) :
    (∑ s' : S, f s' * if s₀ = s' then g else 0) = f s₀ * g := by
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]
theorem isStochasticMatrix_tripleTransitionMatrix {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π_b) :
    IsStochasticMatrix (tripleTransitionMatrix P π_b) := (isStochasticMatrix_iff _).mpr
  ⟨fun y y' ↦ by rw [tripleTransitionMatrix_apply]; split_ifs <;>
    [exact mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _); exact le_rfl], fun y ↦ by
    simp only [tripleTransitionMatrix_apply, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl (g := fun s' ↦ if s' = y.2.2 then 1 else 0)
      fun s' _ ↦ ?_).trans (by simp)
    split_ifs <;> [simpa only [one_mul] using sum_policy_transition hP hπ s' 1; simp]⟩
theorem isStationaryMeasure_tripleTransitionMatrix_tripleInitialDist {P : A → Matrix S S ℝ}
    {π_b : Matrix S A ℝ} {μ : S → ℝ} (hμ : IsStationaryMeasure (inducedStateMatrix P π_b) μ) :
    IsStationaryMeasure (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ) := by
  rw [isStationaryMeasure_iff]; ext ⟨s₀, a₀, s₁⟩
  simp only [Matrix.vecMul, dotProduct, tripleInitialDist_apply, tripleTransitionMatrix_apply,
    Fintype.sum_prod_type, sum_mul_ite_eq, ← Finset.sum_mul]
  rw [show ∑ s : S, ∑ a : A, μ s * π_b s a * P a s s₀ = μ s₀ by
    simpa only [Matrix.vecMul, dotProduct, inducedStateMatrix_apply, Finset.mul_sum, mul_assoc]
      using congr_fun ((isStationaryMeasure_iff _ _).mp hμ) s₀, mul_assoc]
section TripleStationary
variable [Nonempty S]
/-- Stationary distribution $\nu(s, a, s') = \mu(s) \pi_b(a \mid s) P_a(s, s')$ of $Y_k$. -/
def tripleStationaryDist (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) : Y_tr → ℝ :=
  tripleInitialDist P π_b (stationaryDist P π_b hP hMC)
theorem tripleStationaryDist_def (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ)
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) : tripleStationaryDist P π_b hP hMC
      = tripleInitialDist P π_b (stationaryDist P π_b hP hMC) := by rfl
@[simp, grind =] theorem tripleStationaryDist_apply (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ)
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) (y : Y_tr) : tripleStationaryDist P
      π_b hP hMC y = stationaryDist P π_b hP hMC y.1 * π_b y.1 y.2.1 * P y.2.1 y.1 y.2.2 := by rfl
theorem isProbDist_tripleStationaryDist {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) :
    IsProbDist (tripleStationaryDist P π_b hP hMC) :=
  isProbDist_tripleInitialDist hP hMC.isStochasticMatrix (isProbDist_stationaryDist hP hMC)
theorem isStationaryMeasure_tripleStationaryDist {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) :
    IsStationaryMeasure (tripleTransitionMatrix P π_b) (tripleStationaryDist P π_b hP hMC) :=
  isStationaryMeasure_tripleTransitionMatrix_tripleInitialDist
    (isStationaryMeasure_stationaryDist hP hMC)
theorem eq_tripleStationaryDist {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) {ν' : Y_tr → ℝ} (hν'_prob :
    IsProbDist ν') (hν'_stat : IsStationaryMeasure (tripleTransitionMatrix P π_b) ν') :
    ν' = tripleStationaryDist P π_b hP hMC := by
  let μ' : S → ℝ := fun s ↦ ∑ a : A, ∑ s' : S, ν' (s, a, s')
  have hμ'_prob : IsProbDist μ' := isProbDist_iff.mpr ⟨fun _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ hν'_prob.nonneg _,
    by simpa only [μ', Fintype.sum_prod_type] using hν'_prob.sum_eq_one⟩
  have hfac (s₀ : S) (a₀ : A) (s₁ : S) :
      ν' (s₀, a₀, s₁) = (∑ s : S, ∑ a : A, ν' (s, a, s₀)) * π_b s₀ a₀ * P a₀ s₀ s₁ := by
    have hs := (congr_fun ((isStationaryMeasure_iff _ _).mp hν'_stat) (s₀, a₀, s₁)).symm
    simp only [Matrix.vecMul, dotProduct, tripleTransitionMatrix_apply, Fintype.sum_prod_type,
      sum_mul_ite_eq, ← Finset.sum_mul] at hs; rw [hs, mul_assoc]
  have hmarg (s₀ : S) : μ' s₀ = ∑ s : S, ∑ a : A, ν' (s, a, s₀) :=
    (Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ hfac s₀ a₀ s₁).trans
      (sum_policy_transition hP hMC.isStochasticMatrix s₀ _)
  have hμ'_stat : IsStationaryMeasure (inducedStateMatrix P π_b) μ' := (isStationaryMeasure_iff
    _ _).mpr (funext fun s₁ ↦ by
      rw [hmarg s₁]; simp only [Matrix.vecMul, dotProduct, inducedStateMatrix_apply]
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl
        fun a _ ↦ by rw [hfac s a s₁, ← hmarg s, mul_assoc])
  ext ⟨s₀, a₀, s₁⟩; rw [hfac s₀ a₀ s₁, ← hmarg s₀, eq_stationaryDist hP hMC hμ'_prob hμ'_stat,
    tripleStationaryDist_apply]
theorem tripleStationaryDist_pos_iff {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hMC : IsBehaviorPolicyMC P π_b) (y : Y_tr) :
    0 < tripleStationaryDist P π_b hP hMC y ↔ 0 < π_b y.1 y.2.1 ∧ 0 < P y.2.1 y.1 y.2.2 := by
  rw [tripleStationaryDist_apply]; have hμ := stationaryDist_pos hP hMC y.1
  exact ⟨fun h ↦ ⟨hMC.pos _ _, pos_of_mul_pos_right h (mul_nonneg hμ.le
    (hMC.isStochasticMatrix.nonneg _ _))⟩, fun ⟨h1, h2⟩ ↦ mul_pos (mul_pos hμ h1) h2⟩
end TripleStationary
section TripleMixing
variable [DecidableEq A]
theorem tripleTransitionMatrix_pow_succ_apply (P : A → Matrix S S ℝ) (π_b : Matrix S A ℝ) (m : ℕ)
    (y y' : Y_tr) : ((tripleTransitionMatrix P π_b) ^ (m + 1)) y y' =
      ((inducedStateMatrix P π_b) ^ m) y.2.2 y'.1 * π_b y'.1 y'.2.1 * P y'.2.1 y'.1 y'.2.2 := by
  induction m generalizing y' with
  | zero => simp only [zero_add, pow_one, pow_zero, Matrix.one_apply,
              tripleTransitionMatrix_apply]
            by_cases h : y'.1 = y.2.2 <;> simp [h, Ne.symm]
  | succ m ih =>
    rw [pow_succ (tripleTransitionMatrix P π_b) (m + 1), Matrix.mul_apply]
    simp only [ih, tripleTransitionMatrix_apply, Fintype.sum_prod_type, sum_mul_ite_eq,
      ← Finset.sum_mul]
    rw [show (∑ s : S, ∑ a : A, ((inducedStateMatrix P π_b) ^ m) y.2.2 s * π_b s a * P a s y'.1) =
        ((inducedStateMatrix P π_b) ^ (m + 1)) y.2.2 y'.1 by
      rw [pow_succ, Matrix.mul_apply]; simp only [inducedStateMatrix_apply, Finset.mul_sum,
      mul_assoc], mul_assoc]
theorem tvDistVec_tripleTransitionMatrix_pow_succ {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
    (hP : IsMDPTransition P) (hπ : IsStochasticMatrix π_b) (μ : S → ℝ) (m : ℕ) (y : Y_tr) :
    tvDistVec (((tripleTransitionMatrix P π_b) ^ (m + 1)) y) (tripleInitialDist P π_b μ) =
      tvDistVec (((inducedStateMatrix P π_b) ^ m) y.2.2) μ := by
  simp only [tvDistVec_apply, tripleTransitionMatrix_pow_succ_apply, tripleInitialDist_apply,
    Fintype.sum_prod_type]; congr 1; refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
  refine (Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_).trans
    (sum_policy_transition hP hπ s₀ |((inducedStateMatrix P π_b) ^ m) y.2.2 s₀ - μ s₀|)
  rw [show ((inducedStateMatrix P π_b) ^ m) y.2.2 s₀ * π_b s₀ a₀ * P a₀ s₀ s₁ - μ s₀ * π_b s₀ a₀ *
      P a₀ s₀ s₁ = (((inducedStateMatrix P π_b) ^ m) y.2.2 s₀ - μ s₀) * (π_b s₀ a₀ * P a₀ s₀ s₁)
      by ring, abs_mul, abs_of_nonneg (mul_nonneg (hπ.nonneg _ _) (hP.nonneg _ _ _)), mul_assoc]
section NonemptyMixing
variable [Nonempty S] [Nonempty A] {P : A → Matrix S S ℝ} {π_b : Matrix S A ℝ}
theorem maxTvDist_tripleTransitionMatrix_succ (hP : IsMDPTransition P)
    (hπ : IsStochasticMatrix π_b) (μ : S → ℝ) (m : ℕ) :
    (tripleTransitionMatrix P π_b).maxTvDist (tripleInitialDist P π_b μ) (m + 1) =
      (inducedStateMatrix P π_b).maxTvDist μ m := by
  rw [Matrix.maxTvDist_eq_sup', Matrix.maxTvDist_eq_sup']
  simp_rw [tvDistVec_tripleTransitionMatrix_pow_succ hP hπ μ m]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ Finset.le_sup'
    (fun s : S ↦ tvDistVec (((inducedStateMatrix P π_b) ^ m) s) μ) (Finset.mem_univ y.2.2)) ?_
  obtain ⟨a₀⟩ := ‹Nonempty A›; exact Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦
    Finset.le_sup' (fun y : Y_tr ↦ tvDistVec (((inducedStateMatrix P π_b) ^ m) y.2.2) μ)
      (Finset.mem_univ (s, a₀, s))
theorem maxTvDist_tripleTransitionMatrix_stateMixingTime_succ_le (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) {α : ℝ} (hα : 0 < α) :
    (tripleTransitionMatrix P π_b).maxTvDist (tripleStationaryDist P π_b hP hMC)
      (stateMixingTime P π_b hP hMC α + 1) ≤ α := by
  rw [tripleStationaryDist_def, maxTvDist_tripleTransitionMatrix_succ hP hMC.isStochasticMatrix]
  exact maxTvDist_stateMixingTime_le hP hMC hα
theorem exists_geometric_mixing_tripleTransitionMatrix (hP : IsMDPTransition P)
    (hMC : IsBehaviorPolicyMC P π_b) : ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      (tripleTransitionMatrix P π_b).maxTvDist (tripleStationaryDist P π_b hP hMC) k ≤
        C * ρ ^ k := by
  obtain ⟨C₀, _, ρ, hρ, hbound⟩ := exists_geometric_mixing_of_isBehaviorPolicyMC hP hMC
  refine ⟨max 1 (C₀ / ρ), lt_of_lt_of_le one_pos (le_max_left _ _), ρ, hρ, fun k ↦ ?_⟩
  cases k with
  | zero => rw [pow_zero, mul_one, Matrix.maxTvDist_eq_sup']
            have hM := isStochasticMatrix_tripleTransitionMatrix hP hMC.isStochasticMatrix
            exact (Finset.sup'_le Finset.univ_nonempty _ fun y _ ↦ tvDistVec_le_one
              (isProbDist_iff.mpr ⟨(hM.pow 0).nonneg y, (hM.pow 0).row_sum y⟩)
              (isProbDist_tripleStationaryDist hP hMC)).trans (le_max_left _ _)
  | succ m =>
    rw [tripleStationaryDist_def, maxTvDist_tripleTransitionMatrix_succ hP hMC.isStochasticMatrix]
    have hne := ne_of_gt hρ.1
    exact (hbound m).trans ((by rw [pow_succ]; field_simp : C₀ * ρ ^ m = (C₀ / ρ) * ρ ^ (m + 1)) ▸
      mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hρ.1.le _))
end NonemptyMixing
end TripleMixing
end TripleChain

/-- Suffix extraction taking the last `K` steps of a trajectory of length `n + K`. -/
def dropPrefix {Y : Type*} {n K : ℕ} (h : Fin (n + K) → Y) : Fin K → Y :=
  fun k ↦ h (Fin.natAdd n k)
theorem dropPrefix_def {Y : Type*} {n K : ℕ} (h : Fin (n + K) → Y) :
    dropPrefix h = fun k ↦ h (Fin.natAdd n k) := by rfl
@[simp, grind =] theorem dropPrefix_apply {Y : Type*} {n K : ℕ} (h : Fin (n + K) → Y)
    (k : Fin K) : dropPrefix h k = h (Fin.natAdd n k) := by rfl
@[simp, grind =] theorem dropPrefix_snoc {Y : Type*} {n K : ℕ} (h : Fin (n + K) → Y) (y : Y) :
    dropPrefix (n := n) (K := K + 1) (Fin.snoc h y) = Fin.snoc (dropPrefix h) y := by
  ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [dropPrefix_apply, show Fin.natAdd n (Fin.last K) = Fin.last (n + K) from Fin.ext
      (by simp), @Fin.snoc_last (n + K) (fun _ ↦ Y) y h, @Fin.snoc_last K (fun _ ↦ Y) y]
  · rw [dropPrefix_apply, show Fin.natAdd n j.castSucc = (Fin.natAdd n j).castSucc from
      Fin.ext (by simp), @Fin.snoc_castSucc (n + K) (fun _ ↦ Y) y h,
      @Fin.snoc_castSucc K (fun _ ↦ Y) y (dropPrefix h), dropPrefix_apply]
theorem isProbDist_single {Y : Type*} [Fintype Y] [DecidableEq Y] (y : Y) :
    IsProbDist (Pi.single y (1 : ℝ)) := isProbDist_pi_single y
theorem markovChainExpect_split {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℝ)
    (ν₀ : Y → ℝ) (n : ℕ) : ∀ (K : ℕ) (Ψ : (Fin n → Y) → (Fin K → Y) → Y → ℝ),
      markovChainExpect P ν₀ (n + K) (fun h y ↦ Ψ (takePrefix h) (dropPrefix h) y) =
        markovChainExpect P ν₀ n (fun h₀ y_n ↦
          markovChainExpect P (Pi.single y_n 1) K (fun h₁ y ↦ Ψ h₀ h₁ y))
  | 0, Ψ => by
    change markovChainExpect P ν₀ n (fun h y ↦
      Ψ (takePrefix (τ := 0) h) (dropPrefix (n := n) (K := 0) h) y) = _
    congr 1; ext h₀ y_n; rw [markovChainExpect_zero, takePrefix_zero,
      show dropPrefix (n := n) (K := 0) h₀ = Fin.elim0 from Subsingleton.elim _ _]
    simp [Pi.single_apply]
  | K + 1, Ψ => by
    change markovChainExpect P ν₀ ((n + K) + 1) (fun h y ↦
      Ψ (takePrefix (n := n) (τ := K + 1) h) (dropPrefix (n := n) (K := K + 1) h) y) = _
    rw [markovChainExpect_succ]; simp only [takePrefix_snoc, dropPrefix_snoc]
    rw [markovChainExpect_split P ν₀ n K (fun h₀ h₁ yk ↦
      ∑ y' : Y, P yk y' * Ψ h₀ (Fin.snoc h₁ yk) y')]
    congr 1; ext h₀ y_n
    exact (markovChainExpect_succ P (Pi.single y_n 1) K (fun h₁ y' ↦ Ψ h₀ h₁ y')).symm
theorem markovHistoryExpect_split {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℝ)
    (ν₀ : Y → ℝ) (n K : ℕ) (Φ : (Fin n → Y) → (Fin K → Y) → ℝ) :
    markovHistoryExpect P ν₀ (n + K) (fun h ↦ Φ (takePrefix h) (dropPrefix h)) =
      markovChainExpect P ν₀ n (fun h₀ y_n ↦
        markovHistoryExpect P (Pi.single y_n 1) K (fun h₁ ↦ Φ h₀ h₁)) := by
  simp only [markovHistoryExpect_apply]
  exact markovChainExpect_split P ν₀ n K fun h₀ h₁ _ ↦ Φ h₀ h₁
theorem markovHistoryExpect_le_sqrt_sq {Y : Type*} [Fintype Y] {P : Matrix Y Y ℝ} {μ₀ : Y → ℝ}
    (hP : IsStochasticMatrix P) (hμ₀ : IsProbDist μ₀) (k : ℕ) (φ : (Fin k → Y) → ℝ) :
    markovHistoryExpect P μ₀ k φ ≤ √(markovHistoryExpect P μ₀ k (fun h ↦ (φ h) ^ 2)) := by
  let m := markovHistoryExpect P μ₀ k φ
  have hvar : 0 ≤ markovHistoryExpect P μ₀ k (fun h ↦ (φ h - m) ^ 2) :=
    (markovHistoryExpect_const hP hμ₀ 0 k).symm.trans_le
      (markovHistoryExpect_mono hP hμ₀ fun h ↦ sq_nonneg (φ h - m))
  have hexp : markovHistoryExpect P μ₀ k (fun h ↦ (φ h - m) ^ 2) =
      markovHistoryExpect P μ₀ k (fun h ↦ (φ h) ^ 2) - m ^ 2 := by
    rw [show (fun h : Fin k → Y ↦ (φ h - m) ^ 2) = fun h ↦ ((φ h) ^ 2 + (-2 * m) * φ h) + m ^ 2
      from funext fun _ ↦ by ring, markovHistoryExpect_add, markovHistoryExpect_add,
      markovHistoryExpect_const_mul, markovHistoryExpect_const hP hμ₀ (m ^ 2) k]; dsimp [m]; ring
  exact (le_abs_self m).trans
    ((Real.sqrt_sq_eq_abs m).symm.trans_le (Real.sqrt_le_sqrt (by linarith)))

/-! ### Part 2: Semi-Gradient QLFA, Algorithms 1–5, and Empirical FQI -/
private def stepSAIter {Y : Type*} {d : ℕ} (F : E d → Y → E d) (α : ℕ → ℝ) (x₀ : E d) :
    ∀ (k : ℕ), (Fin k → Y) → E d
  | 0, _ => x₀
  | k + 1, h => let xk := stepSAIter F α x₀ k (Fin.init h); xk + α k • F xk (h (Fin.last k))
private theorem stepSAIter_const_eq_markovSAIter {Y : Type*} {d : ℕ} (F : E d → Y → E d)
    (α : ℝ) (x₀ : E d) : ∀ (k : ℕ) (h : Fin k → Y),
      stepSAIter F (fun _ ↦ α) x₀ k h = markovSAIter F α x₀ k h
  | 0, h => (markovSAIter_zero F α x₀ h).symm
  | k + 1, h => by
    rw [markovSAIter_succ]; dsimp [stepSAIter]; rw [stepSAIter_const_eq_markovSAIter]
section Algorithms
variable [Fintype A] [Nonempty A] {d : ℕ}
private theorem meanSAOperator_tdStep [Fintype S] {P : A → Matrix S S ℝ} (hP : IsMDPTransition P)
    (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    (QTarget QCurr : S × A → ℝ) : ∑ y : Y_tr, tripleInitialDist P π_b μ y •
      ((R (y.1, y.2.1) + γ * maxActionQ QTarget y.2.2 - QCurr (y.1, y.2.1)) •
        featureVec Φ (y.1, y.2.1)) = gramRhs Φ μ π_b (bellmanOp P R γ QTarget - QCurr) := by
  apply WithLp.ofLp_injective 2; ext i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    featureVec_ofLp, tripleInitialDist_apply, gramRhs_ofLp, Pi.sub_apply, bellmanOp_apply,
    saStationaryWeight_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : ∑ s' : S, (μ s * π_b s a * P a s s') * ((R (s, a) + γ * maxActionQ QTarget s' -
      QCurr (s, a)) * Φ (s, a) i) = μ s * π_b s a * Φ (s, a) i * ((R (s, a) - QCurr (s, a)) *
      (∑ s' : S, P a s s') + γ * ∑ s' : S, P a s s' * maxActionQ QTarget s') := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, hP.row_sum a s, mul_one]; ring
section LinearAlgs
variable (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ)
/-- Step operator of classical semi-gradient $Q$-learning with linear function approximation. -/
def semiGradStepOp (θ : E d) (y : Y_tr) : E d := (R (y.1, y.2.1) + γ *
  maxActionQ (linApprox Φ θ) y.2.2 - linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1)
theorem semiGradStepOp_def : semiGradStepOp R γ Φ = fun θ y ↦ (R (y.1, y.2.1) + γ *
  maxActionQ (linApprox Φ θ) y.2.2 - linApprox Φ θ (y.1, y.2.1)) •
    featureVec Φ (y.1, y.2.1) := by rfl
@[simp, grind =] theorem semiGradStepOp_apply (θ : E d) (y : Y_tr) : semiGradStepOp R γ Φ θ y =
  (R (y.1, y.2.1) + γ * maxActionQ (linApprox Φ θ) y.2.2 - linApprox Φ θ (y.1, y.2.1)) •
    featureVec Φ (y.1, y.2.1) := by rfl
/-- Parameter trajectory of classical semi-gradient $Q$-learning with stepsize sequence `α`. -/
def semiGradQIter (α : ℕ → ℝ) (θ₀ : E d) : ∀ (k : ℕ), (Fin k → Y_tr) → E d :=
  stepSAIter (semiGradStepOp R γ Φ) α θ₀
@[simp] theorem semiGradQIter_const_eq_markovSAIter (α : ℝ) (θ₀ : E d) (k : ℕ)
    (h : Fin k → Y_tr) : semiGradQIter R γ Φ (fun _ ↦ α) θ₀ k h =
      markovSAIter (semiGradStepOp R γ Φ) α θ₀ k h :=
  stepSAIter_const_eq_markovSAIter (semiGradStepOp R γ Φ) α θ₀ k h
/-- Inner-loop step operator with truncated target network $\lceil \Phi \hat{\theta} \rceil_r$. -/
def innerLoopStepOp (θHat θ : E d) (y : Y_tr) : E d := (R (y.1, y.2.1) + γ *
  maxActionQ (vecTrunc (truncRadius γ) (linApprox Φ θHat)) y.2.2 - linApprox Φ θ (y.1, y.2.1)) •
    featureVec Φ (y.1, y.2.1)
theorem innerLoopStepOp_def (θHat : E d) : innerLoopStepOp R γ Φ θHat = fun θ y ↦ (R (y.1, y.2.1)
  + γ * maxActionQ (vecTrunc (truncRadius γ) (linApprox Φ θHat)) y.2.2 -
    linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1) := by rfl
@[simp, grind =] theorem innerLoopStepOp_apply (θHat θ : E d) (y : Y_tr) : innerLoopStepOp R γ Φ
    θHat θ y = (R (y.1, y.2.1) + γ * maxActionQ (vecTrunc (truncRadius γ) (linApprox Φ θHat))
      y.2.2 - linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1) := by rfl
/-- Inner-loop parameter trajectory $\theta_k$ with fixed truncated target network `θHat`. -/
def alg4InnerIter (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d) : ∀ (k : ℕ), (Fin k → Y_tr) → E d :=
  stepSAIter (innerLoopStepOp R γ Φ θHat) α θ₀
@[simp, grind =] theorem alg4InnerIter_zero (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d)
    (h : Fin 0 → Y_tr) : alg4InnerIter R γ Φ θHat α θ₀ 0 h = θ₀ := by rfl
@[simp] theorem alg4InnerIter_const_eq_markovSAIter (θHat : E d) (α : ℝ) (θ₀ : E d) (k : ℕ)
    (h : Fin k → Y_tr) : alg4InnerIter R γ Φ θHat (fun _ ↦ α) θ₀ k h =
      markovSAIter (innerLoopStepOp R γ Φ θHat) α θ₀ k h :=
  stepSAIter_const_eq_markovSAIter (innerLoopStepOp R γ Φ θHat) α θ₀ k h
/-- Outer-loop target parameter $\hat{\theta}_T$ along a trajectory of length `K * T`. -/
def alg1TargetIter (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) : ∀ (T : ℕ), (Fin (K * T) → Y_tr) → E d
  | 0, _ => θHat₀
  | t + 1, h =>
    alg4InnerIter R γ Φ (alg1TargetIter α θHat₀ K t (takePrefix h)) α 0 K (dropPrefix h)
@[simp, grind =] theorem alg1TargetIter_zero (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ)
    (h : Fin (K * 0) → Y_tr) : alg1TargetIter R γ Φ α θHat₀ K 0 h = θHat₀ := by rfl
@[simp, grind =] theorem alg1TargetIter_succ (α : ℕ → ℝ) (θHat₀ : E d) (K t : ℕ)
    (h : Fin (K * (t + 1)) → Y_tr) : alg1TargetIter R γ Φ α θHat₀ K (t + 1) h =
      alg4InnerIter R γ Φ (alg1TargetIter R γ Φ α θHat₀ K t (takePrefix h)) α 0 K
        (dropPrefix h) := by rfl
/-- Truncated target $Q$-function estimate $\hat{Q}_T = \lceil \Phi \hat{\theta}_T \rceil_r$. -/
def alg1TruncQ (α : ℕ → ℝ) (θHat₀ : E d) (K T : ℕ) (h : Fin (K * T) → Y_tr) : S × A → ℝ :=
  vecTrunc (truncRadius γ) (linApprox Φ (alg1TargetIter R γ Φ α θHat₀ K T h))
theorem alg1TruncQ_def (α : ℕ → ℝ) (θHat₀ : E d) (K T : ℕ) (h : Fin (K * T) → Y_tr) : alg1TruncQ R
    γ Φ α θHat₀ K T h = vecTrunc (truncRadius γ)
      (linApprox Φ (alg1TargetIter R γ Φ α θHat₀ K T h)) := by rfl
@[simp, grind =] theorem alg1TruncQ_zero (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ)
    (h : Fin (K * 0) → Y_tr) :
    alg1TruncQ R γ Φ α θHat₀ K 0 h = vecTrunc (truncRadius γ) (linApprox Φ θHat₀) := by rfl
/-- Inner-loop step operator of target-network $Q$-learning without truncation. -/
def untruncInnerStepOp (θHat θ : E d) (y : Y_tr) : E d := (R (y.1, y.2.1) + γ *
  maxActionQ (linApprox Φ θHat) y.2.2 - linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1)
theorem untruncInnerStepOp_def (θHat : E d) : untruncInnerStepOp R γ Φ θHat = fun θ y ↦
  (R (y.1, y.2.1) + γ * maxActionQ (linApprox Φ θHat) y.2.2 - linApprox Φ θ (y.1, y.2.1)) •
    featureVec Φ (y.1, y.2.1) := by rfl
@[simp, grind =] theorem untruncInnerStepOp_apply (θHat θ : E d) (y : Y_tr) :
    untruncInnerStepOp R γ Φ θHat θ y = (R (y.1, y.2.1) + γ * maxActionQ (linApprox Φ θHat) y.2.2
      - linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1) := by rfl
/-- Inner-loop parameter trajectory of untruncated target-network $Q$-learning. -/
def alg2InnerIter (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d) : ∀ (k : ℕ), (Fin k → Y_tr) → E d :=
  stepSAIter (untruncInnerStepOp R γ Φ θHat) α θ₀
@[simp] theorem alg2InnerIter_const_eq_markovSAIter (θHat : E d) (α : ℝ) (θ₀ : E d) (k : ℕ)
    (h : Fin k → Y_tr) : alg2InnerIter R γ Φ θHat (fun _ ↦ α) θ₀ k h =
      markovSAIter (untruncInnerStepOp R γ Φ θHat) α θ₀ k h :=
  stepSAIter_const_eq_markovSAIter (untruncInnerStepOp R γ Φ θHat) α θ₀ k h
/-- Outer-loop target parameter $\hat{\theta}_T$ of untruncated target-network $Q$-learning. -/
def alg2TargetIter (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) : ∀ (T : ℕ), (Fin (K * T) → Y_tr) → E d
  | 0, _ => θHat₀
  | t + 1, h =>
    alg2InnerIter R γ Φ (alg2TargetIter α θHat₀ K t (takePrefix h)) α 0 K (dropPrefix h)
@[simp, grind =] theorem alg2TargetIter_zero (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ)
    (h : Fin (K * 0) → Y_tr) : alg2TargetIter R γ Φ α θHat₀ K 0 h = θHat₀ := by rfl
@[simp, grind =] theorem alg2TargetIter_succ (α : ℕ → ℝ) (θHat₀ : E d) (K t : ℕ)
    (h : Fin (K * (t + 1)) → Y_tr) : alg2TargetIter R γ Φ α θHat₀ K (t + 1) h =
      alg2InnerIter R γ Φ (alg2TargetIter R γ Φ α θHat₀ K t (takePrefix h)) α 0 K
        (dropPrefix h) := by rfl
/-- Empirical Fitted $Q$-Iteration squared temporal-difference objective on a finite batch. -/
def empiricalFQILoss {ι : Type*} [Fintype ι] (θHat : E d) (batch : ι → Y_tr) (θ : E d) : ℝ :=
  (1 / (Fintype.card ι : ℝ)) * ∑ i : ι, (linApprox Φ θ ((batch i).1, (batch i).2.1) -
    R ((batch i).1, (batch i).2.1) - γ * maxActionQ (linApprox Φ θHat) (batch i).2.2) ^ 2
theorem empiricalFQILoss_def {ι : Type*} [Fintype ι] (θHat : E d) (batch : ι → Y_tr) (θ : E d) :
    empiricalFQILoss R γ Φ θHat batch θ = (1 / (Fintype.card ι : ℝ)) * ∑ i : ι,
      (linApprox Φ θ ((batch i).1, (batch i).2.1) - R ((batch i).1, (batch i).2.1) -
        γ * maxActionQ (linApprox Φ θHat) (batch i).2.2) ^ 2 := by rfl
/-- Inner-loop trajectory using an explicit projected target value function `Qtilde`. -/
def alg3InnerIter (Qtilde : S × A → ℝ) (α : ℕ → ℝ) (θ₀ : E d) : ∀ (k : ℕ), (Fin k → Y_tr) → E d :=
  stepSAIter (fun θ y ↦ (R (y.1, y.2.1) + γ * maxActionQ Qtilde y.2.2 -
    linApprox Φ θ (y.1, y.2.1)) • featureVec Φ (y.1, y.2.1)) α θ₀
@[simp, grind =] theorem alg3InnerIter_vecTrunc_eq_alg4 (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d)
    (k : ℕ) (h : Fin k → Y_tr) :
    alg3InnerIter R γ Φ (vecTrunc (truncRadius γ) (linApprox Φ θHat)) α θ₀ k h =
      alg4InnerIter R γ Φ θHat α θ₀ k h := by rfl
end LinearAlgs
section MeanOperators
variable [Fintype S] {P : A → Matrix S S ℝ} (hP : IsMDPTransition P)
variable (R : S × A → ℝ) (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
include hP
theorem meanSAOperator_semiGradStepOp (θ : E d) :
    meanSAOperator (tripleInitialDist P π_b μ) (semiGradStepOp R γ Φ) θ =
      gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ θ) - linApprox Φ θ) := by
  rw [meanSAOperator_apply]; exact meanSAOperator_tdStep hP R γ Φ μ π_b _ _
theorem meanSAOperator_innerLoopStepOp (θHat θ : E d) : meanSAOperator (tripleInitialDist P π_b μ)
    (innerLoopStepOp R γ Φ θHat) θ = -gramOp Φ μ π_b θ +
      gramRhs Φ μ π_b (bellmanOp P R γ (vecTrunc (truncRadius γ) (linApprox Φ θHat))) := by
  rw [meanSAOperator_apply]; exact (meanSAOperator_tdStep hP R γ Φ μ π_b _ _).trans
    (by rw [gramRhs_sub, gramRhs_linApprox]; abel)
theorem meanSAOperator_untruncInnerStepOp (θHat θ : E d) :
    meanSAOperator (tripleInitialDist P π_b μ) (untruncInnerStepOp R γ Φ θHat) θ =
      -gramOp Φ μ π_b θ + gramRhs Φ μ π_b (bellmanOp P R γ (linApprox Φ θHat)) := by
  rw [meanSAOperator_apply]; exact (meanSAOperator_tdStep hP R γ Φ μ π_b _ _).trans
    (by rw [gramRhs_sub, gramRhs_linApprox]; abel)
theorem expect_sq_td_residual_sub_bellman_eq (QTarget : S × A → ℝ) (θ : E d) :
    ∑ y : Y_tr, tripleInitialDist P π_b μ y *
        (linApprox Φ θ (y.1, y.2.1) - R (y.1, y.2.1) - γ * maxActionQ QTarget y.2.2) ^ 2 =
      weightedDNormSq μ π_b (linApprox Φ θ - bellmanOp P R γ QTarget) +
        ∑ y : Y_tr, tripleInitialDist P π_b μ y * (bellmanOp P R γ QTarget (y.1, y.2.1) -
          R (y.1, y.2.1) - γ * maxActionQ QTarget y.2.2) ^ 2 := by
  simp only [tripleInitialDist_apply, weightedDNormSq_def, saStationaryWeight_apply, Pi.sub_apply,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  let u := linApprox Φ θ (s, a) - bellmanOp P R γ QTarget (s, a)
  let v (s' : S) := bellmanOp P R γ QTarget (s, a) - R (s, a) - γ * maxActionQ QTarget s'
  have hzero : ∑ s' : S, P a s s' * v s' = 0 := by
    have hsum : ∑ s' : S, P a s s' * (γ * maxActionQ QTarget s') =
        γ * ∑ s' : S, P a s s' * maxActionQ QTarget s' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [v, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.row_sum a s, one_mul,
      hsum, bellmanOp_apply]; ring
  rw [show (∑ s' : S, μ s * π_b s a * P a s s' * (linApprox Φ θ (s, a) - R (s, a) - γ *
      maxActionQ QTarget s') ^ 2) = (μ s * π_b s a * u ^ 2) * (∑ s' : S, P a s s') +
      (2 * (μ s * π_b s a) * u) * (∑ s' : S, P a s s' * v s') +
      ∑ s' : S, μ s * π_b s a * P a s s' * (v s') ^ 2 by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [u, v]; ring,
    hP.row_sum a s, hzero, mul_one, mul_zero, add_zero]
end MeanOperators
/-- Coupled outer-loop sequence $(\hat{\theta}_T, \tilde{Q}_T)$ with projection `projBall`. -/
def alg3TargetAndQIter (projBall : (S × A → ℝ) → (S × A → ℝ)) (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) :
    ∀ (T : ℕ), (Fin (K * T) → Y_tr) → E d × (S × A → ℝ)
  | 0, _ => (θHat₀, projBall (linApprox Φ θHat₀))
  | t + 1, h => let prev := alg3TargetAndQIter projBall R γ Φ α θHat₀ K t (takePrefix h)
      (alg3InnerIter R γ Φ prev.2 α 0 K (dropPrefix h),
        projBall (linApprox Φ (alg3InnerIter R γ Φ prev.2 α 0 K (dropPrefix h))))
theorem alg3TargetAndQIter_vecTrunc_eq_alg1 (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) :
    ∀ (T : ℕ) (h : Fin (K * T) → Y_tr),
      alg3TargetAndQIter (vecTrunc (truncRadius γ)) R γ Φ α θHat₀ K T h =
        (alg1TargetIter R γ Φ α θHat₀ K T h, alg1TruncQ R γ Φ α θHat₀ K T h)
  | 0, _ => rfl
  | t + 1, h => by
    dsimp only [alg3TargetAndQIter]; rw [alg3TargetAndQIter_vecTrunc_eq_alg1 R γ Φ α θHat₀ K t]
    simp [alg1TruncQ_def]
section NonlinearAlgs
variable (f : E d → S × A → ℝ) (gradF : E d → S × A → E d) (R : S × A → ℝ) (γ : ℝ)
/-- Inner-loop trajectory for parametric nonlinear approximation $(f_\theta, \nabla f)$. -/
def alg5NonlinearInnerIter (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d) :
    ∀ (k : ℕ), (Fin k → Y_tr) → E d :=
  stepSAIter (fun θ y ↦ (R (y.1, y.2.1) + γ * maxActionQ (vecTrunc (truncRadius γ) (f θHat))
    y.2.2 - f θ (y.1, y.2.1)) • gradF θ (y.1, y.2.1)) α θ₀
/-- Outer-loop target parameter $\hat{\theta}_T$ for general parametric function approximation. -/
def alg5NonlinearTargetIter (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) :
    ∀ (T : ℕ), (Fin (K * T) → Y_tr) → E d
  | 0, _ => θHat₀
  | t + 1, h => alg5NonlinearInnerIter f gradF R γ
      (alg5NonlinearTargetIter α θHat₀ K t (takePrefix h)) α 0 K (dropPrefix h)
end NonlinearAlgs
@[simp, grind =] theorem alg5NonlinearInnerIter_linApprox_eq_alg4 (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (θHat : E d) (α : ℕ → ℝ) (θ₀ : E d) (k : ℕ)
    (h : Fin k → Y_tr) : alg5NonlinearInnerIter (linApprox Φ) (fun _ sa ↦ featureVec Φ sa) R γ
      θHat α θ₀ k h = alg4InnerIter R γ Φ θHat α θ₀ k h := by rfl
@[simp, grind =] theorem alg5NonlinearTargetIter_linApprox_eq_alg1 (R : S × A → ℝ) (γ : ℝ)
    (Φ : Matrix (S × A) (Fin d) ℝ) (α : ℕ → ℝ) (θHat₀ : E d) (K : ℕ) :
    ∀ (T : ℕ) (h : Fin (K * T) → Y_tr),
      alg5NonlinearTargetIter (linApprox Φ) (fun _ sa ↦ featureVec Φ sa) R γ α θHat₀ K T h =
        alg1TargetIter R γ Φ α θHat₀ K T h
  | 0, _ => rfl
  | t + 1, h => by dsimp only [alg5NonlinearTargetIter]; rw [alg1TargetIter_succ,
      alg5NonlinearTargetIter_linApprox_eq_alg1 R γ Φ α θHat₀ K t,
      alg5NonlinearInnerIter_linApprox_eq_alg4]
end Algorithms

/-! ### Part 3: Outer-Loop Error Propagation and Rational Counterexample -/
section OuterLoop
variable [Fintype S] [Fintype A] [Nonempty A] {d : ℕ}
theorem norm_trunc_sub_optimalQ_step_le {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    (hP : IsMDPTransition P) (hR : IsBoundedReward R) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ)
    {Q_prev : S × A → ℝ} (hQ_prev : ‖Q_prev‖ ≤ truncRadius γ) (Q_next : S × A → ℝ) :
    ‖Q_next - optimalQ P R γ hP hγ₀ hγ₁‖ ≤ γ * ‖Q_prev - optimalQ P R γ hP hγ₀ hγ₁‖ +
      ‖Q_next - truncProjBellmanOp P R γ Φ μ π_b Q_prev‖ + approxError P R γ Φ μ π_b := by
  let Qstar := optimalQ P R γ hP hγ₀ hγ₁; let TP := truncProjBellmanOp P R γ Φ μ π_b Q_prev
  have hdec : Q_next - Qstar = (bellmanOp P R γ Q_prev - bellmanOp P R γ Qstar) +
      (Q_next - TP) + (TP - bellmanOp P R γ Q_prev) := by rw [bellmanOp_optimalQ hP hγ₀ hγ₁]; abel
  have htri : ‖Q_next - Qstar‖ ≤ ‖bellmanOp P R γ Q_prev - bellmanOp P R γ Qstar‖ +
      ‖Q_next - TP‖ + ‖TP - bellmanOp P R γ Q_prev‖ := by
    rw [hdec]; exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  linarith [norm_bellmanOp_sub_le (R := R) hP hγ₀ Q_prev Qstar,
    norm_truncProjBellmanOp_sub_bellmanOp_le_approxError (Φ := Φ) (μ := μ) (π_b := π_b)
      hP hR hγ₀ hγ₁ hQ_prev]
theorem prop_outer_loop [DecidableEq S] {P : A → Matrix S S ℝ} {R : S × A → ℝ} {γ : ℝ}
    {π_b : Matrix S A ℝ} {μ₀ : S → ℝ} (hP : IsMDPTransition P) (hR : IsBoundedReward R)
    (hπ : IsStochasticMatrix π_b) (hμ₀ : IsProbDist μ₀) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (α : ℕ → ℝ) (θHat₀ : E d) (K T : ℕ) :
    markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀) (K * T)
        (fun h ↦ ‖alg1TruncQ R γ Φ α θHat₀ K T h - optimalQ P R γ hP hγ₀ hγ₁‖) ≤
      γ ^ T * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - optimalQ P R γ hP hγ₀ hγ₁‖ +
        approxError P R γ Φ μ π_b / (1 - γ) +
        ∑ i ∈ Finset.range T, γ ^ (T - 1 - i) *
          markovHistoryExpect (tripleTransitionMatrix P π_b) (tripleInitialDist P π_b μ₀)
            (K * (i + 1)) (fun h ↦ ‖alg1TruncQ R γ Φ α θHat₀ K (i + 1) h -
              truncProjBellmanOp P R γ Φ μ π_b
                (alg1TruncQ R γ Φ α θHat₀ K i (takePrefix h))‖) := by
  let P_tr := tripleTransitionMatrix P π_b; let ν₀ := tripleInitialDist P π_b μ₀
  let Qstar := optimalQ P R γ hP hγ₀ hγ₁; let errApprox := approxError P R γ Φ μ π_b
  let hP_tr := isStochasticMatrix_tripleTransitionMatrix hP hπ
  let hν₀ := isProbDist_tripleInitialDist hP hπ hμ₀
  let E_err (t : ℕ) :=
    markovHistoryExpect P_tr ν₀ (K * t) (fun h ↦ ‖alg1TruncQ R γ Φ α θHat₀ K t h - Qstar‖)
  let δ_err (i : ℕ) := markovHistoryExpect P_tr ν₀ (K * (i + 1)) (fun h ↦
    ‖alg1TruncQ R γ Φ α θHat₀ K (i + 1) h -
      truncProjBellmanOp P R γ Φ μ π_b (alg1TruncQ R γ Φ α θHat₀ K i (takePrefix h))‖)
  have hQ_le (t : ℕ) (ht : Fin (K * t) → Y_tr) :
      ‖alg1TruncQ R γ Φ α θHat₀ K t ht‖ ≤ truncRadius γ :=
    alg1TruncQ_def R γ Φ α θHat₀ K t ht ▸ norm_vecTrunc_le (truncRadius_nonneg hγ₁) _
  have hgeom (t : ℕ) : E_err t ≤ γ ^ t * ‖vecTrunc (truncRadius γ) (linApprox Φ θHat₀) - Qstar‖ +
      (∑ i ∈ Finset.range t, γ ^ i) * errApprox +
      ∑ i ∈ Finset.range t, γ ^ (t - 1 - i) * δ_err i := by
    induction t with
    | zero => dsimp [E_err]; rw [markovHistoryExpect_zero hν₀]; simp
    | succ t ih =>
      have hstep : E_err (t + 1) ≤ γ * E_err t + δ_err t + errApprox := by
        refine (markovHistoryExpect_mono hP_tr hν₀ (k := K * t + K) (φ₂ := fun h ↦
          γ * ‖alg1TruncQ R γ Φ α θHat₀ K t (takePrefix h) - Qstar‖ +
          ‖alg1TruncQ R γ Φ α θHat₀ K (t + 1) h - truncProjBellmanOp P R γ Φ μ π_b
            (alg1TruncQ R γ Φ α θHat₀ K t (takePrefix h))‖ + errApprox) fun h ↦
          norm_trunc_sub_optimalQ_step_le hP hR hγ₀ hγ₁ Φ μ π_b (hQ_le t (takePrefix h))
            (alg1TruncQ R γ Φ α θHat₀ K (t + 1) h)).trans_eq ?_
        dsimp [E_err, δ_err, P_tr, ν₀]
        rw [markovHistoryExpect_add, markovHistoryExpect_add, markovHistoryExpect_const_mul,
          markovHistoryExpect_takePrefix hP_tr (tripleInitialDist P π_b μ₀) (K * t) K
            (fun h₀ ↦ ‖alg1TruncQ R γ Φ α θHat₀ K t h₀ - Qstar‖),
          markovHistoryExpect_const hP_tr hν₀ errApprox]; rfl
      have hsum_δ : ∑ i ∈ Finset.range (t + 1), γ ^ (t - i) * δ_err i =
          γ * (∑ i ∈ Finset.range t, γ ^ (t - 1 - i) * δ_err i) + δ_err t := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]; congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_; have := Finset.mem_range.mp hi
        rw [show t - i = (t - 1 - i) + 1 by omega, pow_succ', mul_assoc]
      have hsum_γ : ∑ i ∈ Finset.range (t + 1), γ ^ i =
          γ * (∑ i ∈ Finset.range t, γ ^ i) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        exact congrArg (· + 1) (Finset.sum_congr rfl fun _ _ ↦ pow_succ' _ _)
      simp only [Nat.add_sub_cancel]; have hmul := mul_le_mul_of_nonneg_left ih hγ₀
      rw [hsum_γ, hsum_δ, pow_succ']; linarith
  have h1 : (∑ i ∈ Finset.range T, γ ^ i) ≤ 1 / (1 - γ) := by
    rw [le_div_iff₀' (sub_pos.mpr hγ₁)]
    have hid : (1 - γ) * ∑ i ∈ Finset.range T, γ ^ i = 1 - γ ^ T := by
      induction T with | zero => simp | succ t ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    linarith [pow_nonneg hγ₀ T]
  linarith [hgeom T, (mul_le_mul_of_nonneg_right h1 (approxError_nonneg (Φ := Φ) (μ := μ)
    (π_b := π_b) hP hR hγ₀ hγ₁)).trans_eq (one_div_mul_eq_div _ _)]
theorem norm_alg1TruncQ_succ_sub_truncProjBellmanOp_le (P : A → Matrix S S ℝ) (R : S × A → ℝ)
    (γ : ℝ) (Φ : Matrix (S × A) (Fin d) ℝ) (μ : S → ℝ) (π_b : Matrix S A ℝ) (α : ℕ → ℝ)
    (θHat₀ : E d) (K i : ℕ) (h : Fin (K * (i + 1)) → Y_tr) :
    ‖alg1TruncQ R γ Φ α θHat₀ K (i + 1) h -
        truncProjBellmanOp P R γ Φ μ π_b (alg1TruncQ R γ Φ α θHat₀ K i (takePrefix h))‖ ≤
      ‖linApprox Φ (alg4InnerIter R γ Φ (alg1TargetIter R γ Φ α θHat₀ K i (takePrefix h))
          α 0 K (dropPrefix h)) -
        projW Φ μ π_b (bellmanOp P R γ (alg1TruncQ R γ Φ α θHat₀ K i (takePrefix h)))‖ := by
  rw [alg1TruncQ_def, alg1TargetIter_succ, truncProjBellmanOp_def]
  exact norm_vecTrunc_sub_vecTrunc_le (truncRadius γ) _ _
end OuterLoop

/-- Three-state kernel $P_0(i, i) = 9/10$, $P_0(i, j) = 1/20$ ($i \ne j$) on `Fin 3`. -/
def outerErrataP : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ :=
  fun _ ↦ Matrix.of fun i j ↦ if i = j then (9 / 10 : ℝ) else (1 / 20 : ℝ)
@[simp, grind =] theorem outerErrataP_apply (a : Fin 1) (i j : Fin 3) :
    outerErrataP a i j = if i = j then (9 / 10 : ℝ) else (1 / 20 : ℝ) := by rfl
/-- Single-action deterministic behavior policy $\pi_b \equiv 1$ on `Fin 3 × Fin 1`. -/
def outerErrataPi : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
@[simp, grind =] theorem outerErrataPi_apply (s : Fin 3) (a : Fin 1) :
    outerErrataPi s a = 1 := by rfl
/-- Affine state reward $(1, 1/2, 0)$ on `Fin 3 × Fin 1`. -/
def outerErrataR : Fin 3 × Fin 1 → ℝ := fun sa ↦ match sa.1 with | 0 => 1 | 1 => 1 / 2 | 2 => 0
@[simp, grind =] theorem outerErrataR_apply (sa : Fin 3 × Fin 1) :
    outerErrataR sa = match sa.1 with | 0 => 1 | 1 => 1 / 2 | 2 => 0 := by rfl
/-- Normalized 2D affine feature matrix on `Fin 3 × Fin 1`. -/
def outerErrataPhi : Matrix (Fin 3 × Fin 1) (Fin 2) ℝ := Matrix.of fun sa j ↦ match sa.1, j with
  | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | 2, 0 => 0 | 2, 1 => 1
@[simp, grind =] theorem outerErrataPhi_apply (sa : Fin 3 × Fin 1) (j : Fin 2) :
    outerErrataPhi sa j = match sa.1, j with
      | 0, 0 => 1 | 0, 1 => 0 | 1, 0 => 1 / 2 | 1, 1 => 1 / 2 | 2, 0 => 0 | 2, 1 => 1 := by rfl
theorem isMDPTransition_outerErrataP : IsMDPTransition outerErrataP :=
  isMDPTransition_iff.mpr fun _ ↦ (isStochasticMatrix_iff _).mpr ⟨fun i j ↦ by
    rw [outerErrataP_apply]; split_ifs <;> norm_num, fun i ↦ by fin_cases i <;>
      simp [Fin.sum_univ_three] <;> norm_num⟩
theorem isBoundedReward_outerErrataR : IsBoundedReward outerErrataR :=
  isBoundedReward_iff.mpr fun ⟨s, _⟩ ↦ by fin_cases s <;> norm_num [outerErrataR_apply]
theorem hasFullColumnRank_outerErrataPhi : HasFullColumnRank outerErrataPhi := by
  rw [hasFullColumnRank_iff_injective_linApprox]; intro θ₁ θ₂ h
  have h0 := congr_fun h (0, 0); have h2 := congr_fun h (2, 0)
  simp only [linApprox_apply, Fin.sum_univ_two, outerErrataPhi_apply] at h0 h2
  apply WithLp.ofLp_injective 2; ext j; fin_cases j <;> simp at h0 h2 ⊢ <;> linarith
theorem isNormalizedFeature_outerErrataPhi : IsNormalizedFeature outerErrataPhi :=
  isNormalizedFeature_iff.mpr fun ⟨s, _⟩ ↦ by
    fin_cases s <;> norm_num [Fin.sum_univ_two, outerErrataPhi_apply]
theorem isBehaviorPolicyMC_outerErrata : IsBehaviorPolicyMC outerErrataP outerErrataPi := by
  rw [isBehaviorPolicyMC_iff]
  have hpos (i j : Fin 3) : 0 < inducedStateMatrix outerErrataP outerErrataPi i j := by
    simp only [inducedStateMatrix_apply, Fin.sum_univ_one, outerErrataPi_apply, one_mul,
      outerErrataP_apply]; split_ifs <;> norm_num
  rcases (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp ⟨fun i j ↦ (hpos i j).le, 1,
    Nat.one_pos, fun i j ↦ by simpa only [pow_one] using hpos i j⟩ with ⟨hirr, haper⟩
  exact ⟨(isStochasticMatrix_iff _).mpr ⟨fun _ _ ↦ by norm_num, fun _ ↦ by simp⟩,
    fun _ _ ↦ by simp, hirr, haper⟩
theorem stationaryDist_outerErrata : stationaryDist outerErrataP outerErrataPi
    isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata = fun _ ↦ (1 / 3 : ℝ) := by
  symm; refine eq_stationaryDist isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata
    (isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by simp⟩) ((isStationaryMeasure_iff _ _).mpr ?_)
  ext j; fin_cases j <;>
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, inducedStateMatrix_apply] <;> norm_num
private theorem maxActionQ_fin_one {S : Type*} (Q : S × Fin 1 → ℝ) (s : S) :
    maxActionQ Q s = Q (s, 0) :=
  le_antisymm (maxActionQ_le_iff.mpr fun a ↦ by fin_cases a; exact le_rfl)
    (apply_le_maxActionQ Q s 0)
theorem optimalQ_outerErrata : optimalQ outerErrataP outerErrataR (4 / 5)
    isMDPTransition_outerErrataP (by norm_num) (by norm_num) =
    fun sa ↦ match sa.1 with | 0 => 65 / 16 | 1 => 5 / 2 | 2 => 15 / 16 := by
  symm
  refine eq_optimalQ_of_bellmanOp_eq isMDPTransition_outerErrataP (by norm_num) (by norm_num) ?_
  ext ⟨s, a⟩; fin_cases a; simp only [bellmanOp_apply, maxActionQ_fin_one, Fin.sum_univ_three,
    outerErrataP_apply, outerErrataR_apply]; fin_cases s <;> norm_num
theorem subspaceApproxError_outerErrata_eq_zero :
    subspaceApproxError outerErrataP outerErrataR (4 / 5) outerErrataPhi
      (fun _ ↦ 1 / 3) outerErrataPi = 0 := by
  refine subspaceApproxError_eq_zero_of_bellman_complete isMDPTransition_outerErrataP
    isBoundedReward_outerErrataR (by norm_num) (by norm_num) hasFullColumnRank_outerErrataPhi
    (fun _ ↦ by simp [saStationaryWeight_apply]) fun Q hQ ↦ ?_
  obtain ⟨θ, rfl⟩ := mem_featureSubspace_iff.mp hQ
  refine mem_featureSubspace_iff.mpr ⟨WithLp.toLp 2 ![1 + (37 / 50 : ℝ) * θ.ofLp 0 +
      (3 / 50 : ℝ) * θ.ofLp 1, (3 / 50 : ℝ) * θ.ofLp 0 + (37 / 50 : ℝ) * θ.ofLp 1], ?_⟩
  ext ⟨s, a⟩; fin_cases a; simp only [bellmanOp_apply, maxActionQ_fin_one, linApprox_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, outerErrataP_apply, outerErrataR_apply,
    outerErrataPhi_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases s <;> norm_num <;> ring
private theorem pi_norm_fin3_fin1 (f : Fin 3 × Fin 1 → ℝ) :
    ‖f‖ = max (max |f (0, 0)| |f (1, 0)|) |f (2, 0)| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun ⟨s, a⟩ ↦ by
    fin_cases a; fin_cases s <;> simp [le_max_iff])
    (by simp only [max_le_iff, ← Real.norm_eq_abs]; exact
      ⟨⟨norm_le_pi_norm f (0, 0), norm_le_pi_norm f (1, 0)⟩, norm_le_pi_norm f (2, 0)⟩)
/-- Counterexample to the arbitrary-sequence deterministic outer-loop recurrence when
`approxError` is replaced by `subspaceApproxError`. For genuine
`alg1TruncQ` counterexamples with $\hat{\theta}_0 = 0$ and nonzero $\hat{\theta}_0$, see
`SubspaceApproxCounterexample.lean`. -/
theorem outerLoopRecurrence_subspaceApproxError_counterexample :
    let γ : ℝ := 4 / 5
    let μ : Fin 3 → ℝ := stationaryDist outerErrataP outerErrataPi
      isMDPTransition_outerErrataP isBehaviorPolicyMC_outerErrata
    let Qstar : Fin 3 × Fin 1 → ℝ := optimalQ outerErrataP outerErrataR γ
      isMDPTransition_outerErrataP (by norm_num) (by norm_num)
    let θHat₀ : E 2 := 0
    let QHat₀ : Fin 3 × Fin 1 → ℝ := vecTrunc (truncRadius γ) (linApprox outerErrataPhi θHat₀)
    let θHat₁ : E 2 := WithLp.toLp 2 ![-20, 0]
    let QHat₁ : Fin 3 × Fin 1 → ℝ := vecTrunc (truncRadius γ) (linApprox outerErrataPhi θHat₁)
    let θHat₂ : E 2 := projParam outerErrataPhi μ outerErrataPi
      (bellmanOp outerErrataP outerErrataR γ QHat₁)
    let QHat₂ : Fin 3 × Fin 1 → ℝ := vecTrunc (truncRadius γ) (linApprox outerErrataPhi θHat₂)
    γ ^ 2 * ‖QHat₀ - Qstar‖ +
        subspaceApproxError outerErrataP outerErrataR γ outerErrataPhi μ outerErrataPi / (1 - γ) +
        (γ * ‖QHat₁ - truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ
            outerErrataPi QHat₀‖ +
          ‖QHat₂ - truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ
            outerErrataPi QHat₁‖) < ‖QHat₂ - Qstar‖ := by
  intro γ μ Qstar θHat₀ QHat₀ θHat₁ QHat₁ θHat₂ QHat₂
  have hμ : μ = fun _ ↦ (1 / 3 : ℝ) := stationaryDist_outerErrata
  have hQs : Qstar = fun sa ↦ match sa.1 with | 0 => 65 / 16 | 1 => 5 / 2 | 2 => 15 / 16 :=
    optimalQ_outerErrata
  have hW : ∀ sa : Fin 3 × Fin 1, 0 < saStationaryWeight μ outerErrataPi sa :=
    fun sa ↦ by simp [hμ, saStationaryWeight_apply]
  have hr : truncRadius γ = 5 := by dsimp [γ]; rw [truncRadius_def]; norm_num
  have hQ₀ : QHat₀ = 0 := by ext sa; simp [QHat₀, θHat₀, hr, scalarTrunc_def]
  have hQ₁ : QHat₁ = fun sa ↦ match sa.1 with | 0 => -5 | 1 => -5 | 2 => 0 := by
    ext ⟨s, a⟩; fin_cases a; simp only [QHat₁, θHat₁, hr, vecTrunc_apply, scalarTrunc_def,
      linApprox_apply, Fin.sum_univ_two, outerErrataPhi_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; fin_cases s <;> norm_num
  have hTP₀ : truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ outerErrataPi QHat₀
      = outerErrataR := by
    have hB₀ : bellmanOp outerErrataP outerErrataR γ QHat₀ = outerErrataR := by
      ext sa; simp [hQ₀, bellmanOp_apply]
    have hmem : outerErrataR ∈ featureSubspace outerErrataPhi :=
      mem_featureSubspace_iff.mpr ⟨WithLp.toLp 2 ![1, 0], by
        ext ⟨s, a⟩; fin_cases a; simp only [linApprox_apply, Fin.sum_univ_two,
          outerErrataPhi_apply, outerErrataR_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        fin_cases s <;> norm_num⟩
    rw [truncProjBellmanOp_def, hB₀,
      projW_eq_self_of_mem hasFullColumnRank_outerErrataPhi hW hmem]
    exact (vecTrunc_eq_self_iff (by linarith)).mpr
      ((norm_le_one_of_isBoundedReward isBoundedReward_outerErrataR).trans (by linarith))
  have hθ₂ : θHat₂ = WithLp.toLp 2 ![-101 / 30, -29 / 30] := by
    symm; refine (eq_projParam_iff hasFullColumnRank_outerErrataPhi hW).mpr ?_
    apply WithLp.ofLp_injective 2; ext j; simp only [gramOp_ofLp, gramRhs_ofLp, Matrix.mulVec,
      dotProduct, gramMatrix_apply, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
      Fin.sum_univ_two, hμ, saStationaryWeight_apply, outerErrataPi_apply, outerErrataPhi_apply,
      bellmanOp_apply, maxActionQ_fin_one, hQ₁, outerErrataP_apply, outerErrataR_apply, γ,
      Matrix.cons_val_zero, Matrix.cons_val_one]; fin_cases j <;> norm_num
  have hdiff₂ : ‖QHat₂ - truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ
      outerErrataPi QHat₁‖ = 0 := by
    dsimp [QHat₂, θHat₂]; rw [truncProjBellmanOp_def, projW_def, sub_self, norm_zero]
  have hnorm₂ : (1783 / 240 : ℝ) ≤ ‖QHat₂ - Qstar‖ := by
    have hval : QHat₂ (0, 0) = -101 / 30 := by dsimp only [QHat₂]; rw [hθ₂, hr, vecTrunc_apply,
      scalarTrunc_def, linApprox_apply, Fin.sum_univ_two]; norm_num [outerErrataPhi_apply]
    have h := norm_le_pi_norm (QHat₂ - Qstar) (0, 0)
    rw [Real.norm_eq_abs, Pi.sub_apply, hval, show Qstar (0, 0) = 65 / 16 by rw [hQs]] at h
    exact (by norm_num : (1783 / 240 : ℝ) = |(-101 / 30 : ℝ) - 65 / 16|).trans_le h
  rw [show ‖QHat₀ - Qstar‖ = 65 / 16 by rw [pi_norm_fin3_fin1, hQ₀, hQs]; norm_num,
    show subspaceApproxError outerErrataP outerErrataR γ outerErrataPhi μ outerErrataPi = 0 by
      rw [hμ]; exact subspaceApproxError_outerErrata_eq_zero,
    show ‖QHat₁ - truncProjBellmanOp outerErrataP outerErrataR γ outerErrataPhi μ outerErrataPi
      QHat₀‖ = 6 by rw [hTP₀, pi_norm_fin3_fin1, hQ₁]; norm_num [outerErrataR_apply], hdiff₂]
  dsimp [γ]; norm_num at hnorm₂ ⊢; linarith
end Papers.arxiv_2203_02628
