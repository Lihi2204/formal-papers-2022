module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien Mai, The Viet Bui, Quoc Phong Nguyen,
   Tho V. Le, "Estimation of Recursive Route Choice Models with Incomplete Trip Observations",
   arXiv:2204.12992 (v1), https://arxiv.org/abs/2204.12992. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2204_12992.RecursiveModels

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Direct Reaching-Probability System, Value-Function Jacobians, and Sign Discrepancy

This module formalizes Section 4.1 (`\label{sec:DC}`, subsection 4.1, Equations (13)–(14),
Proposition 2 `\label{theor:invertible-IQ}`, lines 550–600) together with the value-function
Jacobian linear system remarks (lines 599 and 767) of Tien Mai, The Viet Bui, Quoc Phong Nguyen,
and Tho V. Le, *"Estimation of Recursive Route Choice Models with Incomplete Trip Observations"*
(`arXiv:2204.12992v1`) under standard Lean axioms, building on `Defs.lean` and
`RecursiveModels.lean`:

1. **Substochastic no-recurrent-class invertibility and `RouteNetwork` bridge**:
   `exists_pow_rowSum_lt_one_of_hasNoRecurrentClass`, `perronRoot_lt_one_of_hasNoRecurrentClass`,
   `isUnit_one_sub_of_hasNoRecurrentClass`, `inv_one_sub_nonneg_of_hasNoRecurrentClass`, and the
   network reachability bridge `RouteNetwork.hasNoRecurrentClass_of_reaches_dest` yielding
   `hasNoRecurrentClass` and `IsUnit` for `rlTransitionMatrix`, `nrlTransitionMatrix`, and their
   target-absorbed matrices.
2. **Direct reaching-probability linear system and Proposition 2**:
   row-sum, substochasticity, and no-recurrent-class results for `absorbedTransitionMatrix`,
   equivalence of `SatisfiesReachingRecursion` with $(\mathbf{I} - \mathbf{Q}^a)\boldsymbol{\pi}^a
   = \mathbf{h}^a$ (`satisfiesReachingRecursion_iff_linear_system`), invertibility
   (`isUnit_one_sub_absorbedTransitionMatrix`), existence and uniqueness
   (`existsUnique_satisfiesReachingRecursion`), and probability bounds (`reachingProb_self`,
   `reachingProb_nonneg`, `reachingProb_le_one`).
3. **Genuine `HasDerivAt` calculus for `(1 - Q t)⁻¹`, `reachingProb`, and value functions**:
   entrywise `HasDerivAt` differentiation of $(1 - \mathbf{Q}(t))^{-1}$ and `reachingProb`
   (`hasDerivAt_inv_one_sub_apply`, `hasDerivAt_reachingProb`, `hasDerivAt_reachingProbVec`) via
   Fréchet inversion calculus, algebraic Jacobian characterization (`reachingProbJacobian_eq_iff`),
   and value-function Jacobian linear systems for `rlExpValue`
   (`hasDerivAt_rlExpValue_linear_system`), RL Bellman (`hasDerivAt_rlBellman_linear_system`),
   closed-form DAG RL value (`hasDerivAt_rlDAGValue`, `hasDerivAt_rlDAGValue_linear_system`), and
   NRL Bellman (`hasDerivAt_nrlBellman_linear_system`, `hasDerivAt_nrlBellman_eq`,
   `hasDerivAt_nrlBellman_eq_inv_mulVec`).
4. **Concrete sign-discrepancy witnesses**:
   both the minimal `Fin 2` transition family (`fin2ParamTransition`,
   `jacobian_sign_discrepancy_fin2`) and a full 3-link RL branching network witness
   (`threeLinkBranchNet`, `threeLinkBranchUtility`, `threeLinkBranchValue`,
   `jacobian_sign_discrepancy_rl_fin3`) verifying via `hasDerivAt_reachingProb` that the true
   derivative of $\boldsymbol{\pi}^a$ has a plus sign $+(\mathbf{I} - \mathbf{Q}^a)^{-1}
   (\partial_\theta \mathbf{Q}^a)\boldsymbol{\pi}^a$.

## Source correspondence

- Section 4.1, Equations (13)–(14) and Proposition 2 (`\label{eq:recursive-pi}`,
  `\label{eq:pi-linear-system}`, `\label{theor:invertible-IQ}`, lines 550–593):
  `HasNoRecurrentClass`, `exists_pow_rowSum_lt_one_of_hasNoRecurrentClass`,
  `perronRoot_lt_one_of_hasNoRecurrentClass`, `isUnit_one_sub_of_hasNoRecurrentClass`,
  `inv_one_sub_nonneg_of_hasNoRecurrentClass`, `RouteNetwork.hasNoRecurrentClass_of_reaches_dest`,
  `hasNoRecurrentClass_rlTransitionMatrix`, `hasNoRecurrentClass_nrlTransitionMatrix`,
  `isRowSubstochastic_absorbedTransitionMatrix`, `satisfiesReachingRecursion_iff_linear_system`,
  `isUnit_one_sub_absorbedTransitionMatrix`, `existsUnique_satisfiesReachingRecursion`,
  `reachingProb_self`, `reachingProb_nonneg`, `reachingProb_le_one`.
- Section 4.1, Jacobian display and value-function Jacobian remarks (lines 594–600 and 767):
  `hasDerivAt_inv_one_sub_apply`, `hasDerivAt_reachingProb`, `hasDerivAt_reachingProbVec`,
  `reachingProbJacobian_eq_iff`, `hasDerivAt_rlExpValue_linear_system`,
  `hasDerivAt_rlBellman_linear_system`, `hasDerivAt_rlDAGValue`,
  `hasDerivAt_rlDAGValue_linear_system`, `hasDerivAt_nrlBellman_linear_system`,
  `hasDerivAt_nrlBellman_eq`, `hasDerivAt_nrlBellman_eq_inv_mulVec`,
  `jacobian_sign_discrepancy_fin2`, `threeLinkBranchNet`, `jacobian_sign_discrepancy_rl_fin3`.
-/

open scoped Matrix

namespace Papers.arxiv_2204_12992

public section

variable {L : Type*}

private theorem mul_inv_of_isUnit [Fintype L] [DecidableEq L] {A : Matrix L L ℝ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

private theorem inv_mul_of_isUnit [Fintype L] [DecidableEq L] {A : Matrix L L ℝ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)

/-! ### 1. Substochastic No-Recurrent-Class and RouteNetwork Reachability Bridge -/

/-- If `A` is row-substochastic and has no recurrent class, then for every state `i : L` there
exists a positive power `p > 0` such that the `i`-th row sum of `A ^ p` is strictly less than
`1`. -/
theorem exists_pow_rowSum_lt_one_of_hasNoRecurrentClass [Fintype L] [DecidableEq L]
    {A : Matrix L L ℝ} (hA : A.IsRowSubstochastic) (hnr : HasNoRecurrentClass A) (i : L) :
    ∃ p : ℕ, 0 < p ∧ ∑ l : L, (A ^ p) i l < 1 := by
  obtain ⟨j, hrt, hj_lt⟩ := hasNoRecurrentClass_iff.mp hnr i
  obtain ⟨k, hk_pos⟩ :=
    (Matrix.reflTransGen_supportDigraph_iff_exists_pow_pos hA.nonneg i j).mp hrt
  refine ⟨k + 1, Nat.succ_pos k, ?_⟩
  have hsum_eq : ∑ l : L, (A ^ (k + 1)) i l = ∑ m : L, (A ^ k) i m * ∑ l : L, A m l := by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum_eq]
  have hlt : ∑ m : L, (A ^ k) i m * ∑ l : L, A m l < ∑ m : L, (A ^ k) i m * 1 :=
    Finset.sum_lt_sum
      (fun m _ ↦ mul_le_mul_of_nonneg_left (hA.rowSum_le_one m) ((hA.pow k).nonneg i m))
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hj_lt hk_pos⟩
  simp only [mul_one] at hlt
  exact hlt.trans_le ((hA.pow k).rowSum_le_one i)

/-- If `A` is row-substochastic and has no recurrent class, its Perron root is strictly less than
`1`. -/
theorem perronRoot_lt_one_of_hasNoRecurrentClass [Fintype L] {A : Matrix L L ℝ}
    (hA : A.IsRowSubstochastic) (hnr : HasNoRecurrentClass A) : Matrix.perronRoot A < 1 := by
  classical
  exact Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hA
    (exists_pow_rowSum_lt_one_of_hasNoRecurrentClass hA hnr)

/-- If `A` is row-substochastic and has no recurrent class, then `1 - A` is invertible. -/
theorem isUnit_one_sub_of_hasNoRecurrentClass [Fintype L] [DecidableEq L] {A : Matrix L L ℝ}
    (hA : A.IsRowSubstochastic) (hnr : HasNoRecurrentClass A) : IsUnit (1 - A) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one (perronRoot_lt_one_of_hasNoRecurrentClass hA hnr)

/-- If `A` is row-substochastic and has no recurrent class, every entry of `(1 - A)⁻¹` is
nonnegative. -/
theorem inv_one_sub_nonneg_of_hasNoRecurrentClass [Fintype L] [DecidableEq L] {A : Matrix L L ℝ}
    (hA : A.IsRowSubstochastic) (hnr : HasNoRecurrentClass A) (i j : L) : 0 ≤ (1 - A)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hA.nonneg
    (perronRoot_lt_one_of_hasNoRecurrentClass hA hnr) i j

/-- **RouteNetwork reachability bridge**: if `P` is supported on `net.outgoing`, strictly positive
on every outgoing link, and every link in `net` reaches `net.dest` along `net.toDigraph`, then `P`
has no recurrent class. -/
theorem RouteNetwork.hasNoRecurrentClass_of_reaches_dest [Fintype L] (net : RouteNetwork L)
    {P : Matrix L L ℝ} (hsupp : net.SupportsMatrix (fun k a ↦ P k a))
    (hpos : ∀ k a, a ∈ net.outgoing k → 0 < P k a)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    HasNoRecurrentClass P := by
  rw [hasNoRecurrentClass_iff]
  intro s
  refine ⟨net.dest, ?_, ?_⟩
  · have hmono : ∀ t, Relation.ReflTransGen net.toDigraph.Adj s t →
        Relation.ReflTransGen P.supportDigraph.Adj s t := by
      intro t hst
      induction hst with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        refine ih.tail ?_
        rw [Matrix.supportDigraph_adj]
        exact hpos b c ((net.toDigraph_adj b c).mp hbc)
    exact hmono net.dest (hreach s)
  · have hrow : ∀ a : L, P net.dest a = 0 := fun a ↦
      RouteNetwork.supportsMatrix_iff.mp hsupp net.dest a (by simp)
    simp [hrow]

/-- If every link in `net` reaches `net.dest`, then `rlTransitionMatrix net v μ V` has no recurrent
class. -/
theorem hasNoRecurrentClass_rlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) (μ : ℝ) (V : L → ℝ)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    HasNoRecurrentClass (rlTransitionMatrix net v μ V) :=
  net.hasNoRecurrentClass_of_reaches_dest
    (by simpa [rlTransitionMatrix_apply] using supportsMatrix_rlLinkProb net v μ V)
    (fun k a ha ↦ by
      rw [rlTransitionMatrix_apply]; exact rlLinkProb_pos_of_mem net v μ V ha)
    hreach

/-- If every link in `net` reaches `net.dest`, then `nrlTransitionMatrix net v μ V` has no
recurrent class. -/
theorem hasNoRecurrentClass_nrlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    HasNoRecurrentClass (nrlTransitionMatrix net v μ V) :=
  net.hasNoRecurrentClass_of_reaches_dest
    (by simpa [nrlTransitionMatrix_apply] using supportsMatrix_nrlLinkProb net v μ V)
    (fun k a ha ↦ by
      rw [nrlTransitionMatrix_apply]; exact nrlLinkProb_pos_of_mem net v μ V ha)
    hreach

/-- For an RL Bellman solution with `μ ≠ 0` on a network where every link reaches `net.dest`,
`1 - rlTransitionMatrix net v μ V` is invertible. -/
theorem isUnit_one_sub_rlTransitionMatrix [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    IsUnit (1 - rlTransitionMatrix net v μ V) :=
  isUnit_one_sub_of_hasNoRecurrentClass
    (isRowSubstochastic_rlTransitionMatrix net v hμ V hV)
    (hasNoRecurrentClass_rlTransitionMatrix net v μ V hreach)

/-- For an NRL Bellman solution with `μ k ≠ 0` away from `net.dest` on a network where every link
reaches `net.dest`, `1 - nrlTransitionMatrix net v μ V` is invertible. -/
theorem isUnit_one_sub_nrlTransitionMatrix [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) (hμ : ∀ k ≠ net.dest, μ k ≠ 0)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) :
    IsUnit (1 - nrlTransitionMatrix net v μ V) :=
  isUnit_one_sub_of_hasNoRecurrentClass
    (isRowSubstochastic_nrlTransitionMatrix net v μ V hV hμ)
    (hasNoRecurrentClass_nrlTransitionMatrix net v μ V hreach)

/-! ### 2. Direct Reaching-Probability Linear System -/

/-- `targetIndicator a` evaluates to `1` at `a`. -/
theorem targetIndicator_self [DecidableEq L] (a : L) : targetIndicator a a = 1 := by
  simp [targetIndicator_apply]

/-- `targetIndicator a` evaluates to `0` at any `s ≠ a`. -/
theorem targetIndicator_of_ne [DecidableEq L] {a s : L} (hs : s ≠ a) :
    targetIndicator a s = 0 := by
  simp [targetIndicator_apply, hs]

/-- Every entry of `targetIndicator a` is nonnegative. -/
theorem targetIndicator_nonneg [DecidableEq L] (a s : L) : 0 ≤ targetIndicator a s := by
  simp only [targetIndicator_apply]; split_ifs <;> norm_num

/-- Matrix-vector product `(M *ᵥ targetIndicator a) k` extracts the `(k, a)` entry of `M`. -/
@[simp, grind =]
theorem mulVec_targetIndicator [Fintype L] [DecidableEq L] (M : Matrix L L ℝ) (a k : L) :
    (M *ᵥ targetIndicator a) k = M k a := by
  simp [Matrix.mulVec, dotProduct, targetIndicator_apply]

/-- Row `a` of `absorbedTransitionMatrix P a` is identically zero. -/
theorem absorbedTransitionMatrix_self [DecidableEq L] (P : Matrix L L ℝ) (a s' : L) :
    absorbedTransitionMatrix P a a s' = 0 := by
  simp [absorbedTransitionMatrix_apply]

/-- For `s ≠ a`, row `s` of `absorbedTransitionMatrix P a` agrees with row `s` of `P`. -/
theorem absorbedTransitionMatrix_of_ne [DecidableEq L] (P : Matrix L L ℝ) {a s : L} (hs : s ≠ a)
    (s' : L) : absorbedTransitionMatrix P a s s' = P s s' := by
  simp [absorbedTransitionMatrix_apply, hs]

/-- For `s ≠ a`, the `s`-th row sum of `absorbedTransitionMatrix P a` equals that of `P`. -/
theorem sum_absorbedTransitionMatrix_row_of_ne [Fintype L] [DecidableEq L] (P : Matrix L L ℝ)
    (a : L) {s : L} (hs : s ≠ a) :
    ∑ s' : L, absorbedTransitionMatrix P a s s' = ∑ s' : L, P s s' := by
  simp [absorbedTransitionMatrix_apply, hs]

/-- At `s = a`, the row sum of `absorbedTransitionMatrix P a` is `0`. -/
theorem sum_absorbedTransitionMatrix_row_self [Fintype L] [DecidableEq L] (P : Matrix L L ℝ)
    (a : L) : ∑ s' : L, absorbedTransitionMatrix P a a s' = 0 := by
  simp [absorbedTransitionMatrix_apply]

/-- If `P` is row-substochastic, then `absorbedTransitionMatrix P a` is row-substochastic. -/
theorem isRowSubstochastic_absorbedTransitionMatrix [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} (hP : P.IsRowSubstochastic) (a : L) :
    (absorbedTransitionMatrix P a).IsRowSubstochastic := by
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · simp only [absorbedTransitionMatrix_apply]
    split_ifs
    · exact le_rfl
    · exact hP.nonneg s s'
  · by_cases hs : s = a
    · subst hs; simp
    · rw [sum_absorbedTransitionMatrix_row_of_ne P a hs]; exact hP.rowSum_le_one s

/-- Any directed walk in `P.supportDigraph` from `s` to `t` either avoids outgoing edges from `a`
or reaches `a` in `(absorbedTransitionMatrix P a).supportDigraph`. -/
theorem reflTransGen_absorbedTransitionMatrix_of_reflTransGen [DecidableEq L] (P : Matrix L L ℝ)
    (a : L) {s t : L} (h : Relation.ReflTransGen P.supportDigraph.Adj s t) :
    Relation.ReflTransGen (absorbedTransitionMatrix P a).supportDigraph.Adj s t ∨
      Relation.ReflTransGen (absorbedTransitionMatrix P a).supportDigraph.Adj s a := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    rcases ih with hsb | hsa
    · by_cases hba : b = a
      · subst hba; exact Or.inr hsb
      · refine Or.inl (hsb.tail ?_)
        change 0 < absorbedTransitionMatrix P a b c
        rwa [absorbedTransitionMatrix_of_ne P hba]
    · exact Or.inr hsa

/-- If every state `s : L` can reach the target link `a` in `P.supportDigraph`, then
`absorbedTransitionMatrix P a` has no recurrent class. -/
theorem hasNoRecurrentClass_absorbedTransitionMatrix_of_reaches_target [Fintype L] [DecidableEq L]
    (P : Matrix L L ℝ) (a : L)
    (hreach : ∀ s : L, Relation.ReflTransGen P.supportDigraph.Adj s a) :
    HasNoRecurrentClass (absorbedTransitionMatrix P a) := by
  rw [hasNoRecurrentClass_iff]
  intro s
  refine ⟨a, ?_, by simp⟩
  rcases reflTransGen_absorbedTransitionMatrix_of_reflTransGen P a (hreach s) with hsa | hsa <;>
    exact hsa

/-- If `P` has no recurrent class, then `absorbedTransitionMatrix P a` has no recurrent class. -/
theorem hasNoRecurrentClass_absorbedTransitionMatrix_of_hasNoRecurrentClass [Fintype L]
    [DecidableEq L] {P : Matrix L L ℝ} (hnr : HasNoRecurrentClass P) (a : L) :
    HasNoRecurrentClass (absorbedTransitionMatrix P a) := by
  rw [hasNoRecurrentClass_iff] at hnr ⊢
  intro s
  obtain ⟨j, hrt, hj_lt⟩ := hnr s
  rcases reflTransGen_absorbedTransitionMatrix_of_reflTransGen P a hrt with hsj | hsa
  · refine ⟨j, hsj, ?_⟩
    by_cases hja : j = a
    · subst hja; simp
    · rwa [sum_absorbedTransitionMatrix_row_of_ne P a hja]
  · exact ⟨a, hsa, by simp⟩

/-- `SatisfiesReachingRecursion P a π` holds iff $\boldsymbol{\pi} = \mathbf{Q}^a \boldsymbol{\pi}
+ \mathbf{h}^a$. -/
theorem satisfiesReachingRecursion_iff_eq_mulVec_add [Fintype L] [DecidableEq L]
    (P : Matrix L L ℝ) (a : L) (π : L → ℝ) :
    SatisfiesReachingRecursion P a π ↔
      π = absorbedTransitionMatrix P a *ᵥ π + targetIndicator a := by
  rw [satisfiesReachingRecursion_iff, funext_iff]
  constructor
  · rintro ⟨hne, ha⟩ s
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, absorbedTransitionMatrix_apply,
      targetIndicator_apply]
    by_cases hs : s = a
    · subst hs; simp [ha]
    · simp [hs, hne s hs]
  · intro h
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, absorbedTransitionMatrix_apply,
        targetIndicator_apply, hs, ↓reduceIte, add_zero] using h s
    · simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, absorbedTransitionMatrix_apply,
        targetIndicator_apply, ↓reduceIte, zero_mul, Finset.sum_const_zero, zero_add] using h a

/-- `SatisfiesReachingRecursion P a π` holds iff $(\mathbf{I} - \mathbf{Q}^a)\boldsymbol{\pi} =
\mathbf{h}^a$. -/
theorem satisfiesReachingRecursion_iff_linear_system [Fintype L] [DecidableEq L]
    (P : Matrix L L ℝ) (a : L) (π : L → ℝ) :
    SatisfiesReachingRecursion P a π ↔
      (1 - absorbedTransitionMatrix P a) *ᵥ π = targetIndicator a := by
  rw [satisfiesReachingRecursion_iff_eq_mulVec_add, Matrix.sub_mulVec, Matrix.one_mulVec,
    sub_eq_iff_eq_add, add_comm]

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class, the
matrix $\mathbf{I} - \mathbf{Q}^a$ is invertible (`IsUnit`). -/
theorem isUnit_one_sub_absorbedTransitionMatrix [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    {a : L} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) :
    IsUnit (1 - absorbedTransitionMatrix P a) :=
  isUnit_one_sub_of_hasNoRecurrentClass (isRowSubstochastic_absorbedTransitionMatrix hP a) hnr

/-- When `P` is row-substochastic and has no recurrent class, $\mathbf{I} - \mathbf{Q}^a$ is
invertible for every target link `a : L`. -/
theorem isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass P) (a : L) :
    IsUnit (1 - absorbedTransitionMatrix P a) :=
  isUnit_one_sub_absorbedTransitionMatrix hP
    (hasNoRecurrentClass_absorbedTransitionMatrix_of_hasNoRecurrentClass hnr a)

/-- For an RL Bellman solution with `μ ≠ 0` on a network where every link reaches `net.dest`, the
target-absorbed matrix `1 - absorbedTransitionMatrix (rlTransitionMatrix net v μ V) a` is
invertible for every `a : L`. -/
theorem isUnit_one_sub_absorbedTransitionMatrix_rlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = rlBellmanRHS net v μ V k)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) (a : L) :
    IsUnit (1 - absorbedTransitionMatrix (rlTransitionMatrix net v μ V) a) :=
  isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass
    (isRowSubstochastic_rlTransitionMatrix net v hμ V hV)
    (hasNoRecurrentClass_rlTransitionMatrix net v μ V hreach) a

/-- For an NRL Bellman solution with `μ k ≠ 0` away from `net.dest` on a network where every link
reaches `net.dest`, `1 - absorbedTransitionMatrix (nrlTransitionMatrix net v μ V) a` is invertible
for every `a : L`. -/
theorem isUnit_one_sub_absorbedTransitionMatrix_nrlTransitionMatrix [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) (v : L → L → ℝ) (μ : L → ℝ) (V : L → ℝ)
    (hV : ∀ k ≠ net.dest, V k = nrlBellmanRHS net v μ V k) (hμ : ∀ k ≠ net.dest, μ k ≠ 0)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest) (a : L) :
    IsUnit (1 - absorbedTransitionMatrix (nrlTransitionMatrix net v μ V) a) :=
  isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass
    (isRowSubstochastic_nrlTransitionMatrix net v μ V hV hμ)
    (hasNoRecurrentClass_nrlTransitionMatrix net v μ V hreach) a

/-- `reachingProbVec P a k` equals the `(k, a)` entry of `(1 - absorbedTransitionMatrix P a)⁻¹`. -/
@[simp, grind =]
theorem reachingProbVec_apply_eq_inv_apply [Fintype L] [DecidableEq L] (P : Matrix L L ℝ)
    (a k : L) : reachingProbVec P a k = (1 - absorbedTransitionMatrix P a)⁻¹ k a := by
  rw [reachingProbVec_def, mulVec_targetIndicator]

/-- Explicit matrix-inverse entry formula for `reachingProb P k a`. -/
theorem reachingProb_eq_inv_apply [Fintype L] [DecidableEq L] (P : Matrix L L ℝ) (k a : L) :
    reachingProb P k a = (1 - absorbedTransitionMatrix P a)⁻¹ k a := by
  rw [reachingProb_def, reachingProbVec_apply_eq_inv_apply]

/-- When `1 - absorbedTransitionMatrix P a` is invertible, `reachingProbVec P a` satisfies
`SatisfiesReachingRecursion P a`. -/
theorem satisfiesReachingRecursion_reachingProbVec_of_isUnit [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} {a : L} (hU : IsUnit (1 - absorbedTransitionMatrix P a)) :
    SatisfiesReachingRecursion P a (reachingProbVec P a) := by
  rw [satisfiesReachingRecursion_iff_linear_system, reachingProbVec_def, Matrix.mulVec_mulVec,
    mul_inv_of_isUnit hU, Matrix.one_mulVec]

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class,
`reachingProbVec P a` satisfies `SatisfiesReachingRecursion P a`. -/
theorem satisfiesReachingRecursion_reachingProbVec [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    {a : L} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) :
    SatisfiesReachingRecursion P a (reachingProbVec P a) :=
  satisfiesReachingRecursion_reachingProbVec_of_isUnit
    (isUnit_one_sub_absorbedTransitionMatrix hP hnr)

/-- When `1 - absorbedTransitionMatrix P a` is invertible, `SatisfiesReachingRecursion P a π` holds
if and only if `π = reachingProbVec P a`. -/
theorem satisfiesReachingRecursion_iff_eq_reachingProbVec [Fintype L] [DecidableEq L]
    {P : Matrix L L ℝ} {a : L} (hU : IsUnit (1 - absorbedTransitionMatrix P a)) (π : L → ℝ) :
    SatisfiesReachingRecursion P a π ↔ π = reachingProbVec P a := by
  rw [satisfiesReachingRecursion_iff_linear_system, reachingProbVec_def]
  constructor
  · intro h
    calc π = (1 - absorbedTransitionMatrix P a)⁻¹ *ᵥ
          ((1 - absorbedTransitionMatrix P a) *ᵥ π) := by
          rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hU, Matrix.one_mulVec]
      _ = (1 - absorbedTransitionMatrix P a)⁻¹ *ᵥ targetIndicator a := by rw [h]
  · rintro rfl
    rw [Matrix.mulVec_mulVec, mul_inv_of_isUnit hU, Matrix.one_mulVec]

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class, there
exists a unique solution to `SatisfiesReachingRecursion P a`, namely `reachingProbVec P a`. -/
theorem existsUnique_satisfiesReachingRecursion [Fintype L] [DecidableEq L] {P : Matrix L L ℝ}
    {a : L} (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) :
    ∃! π : L → ℝ, SatisfiesReachingRecursion P a π := by
  have hU := isUnit_one_sub_absorbedTransitionMatrix hP hnr
  exact ⟨reachingProbVec P a, satisfiesReachingRecursion_reachingProbVec_of_isUnit hU,
    fun π hπ ↦ (satisfiesReachingRecursion_iff_eq_reachingProbVec hU π).mp hπ⟩

/-- When `1 - absorbedTransitionMatrix P a` is invertible, `reachingProb P a a = 1`. -/
theorem reachingProb_self_of_isUnit [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hU : IsUnit (1 - absorbedTransitionMatrix P a)) : reachingProb P a a = 1 := by
  rw [reachingProb_def]
  exact (satisfiesReachingRecursion_iff.mp
    (satisfiesReachingRecursion_reachingProbVec_of_isUnit hU)).2

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class,
`reachingProb P a a = 1`. -/
theorem reachingProb_self [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) :
    reachingProb P a a = 1 :=
  reachingProb_self_of_isUnit (isUnit_one_sub_absorbedTransitionMatrix hP hnr)

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class, every
reaching probability `reachingProb P k a` is nonnegative. -/
theorem reachingProb_nonneg [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) (k : L) :
    0 ≤ reachingProb P k a := by
  rw [reachingProb_eq_inv_apply]
  exact inv_one_sub_nonneg_of_hasNoRecurrentClass
    (isRowSubstochastic_absorbedTransitionMatrix hP a) hnr k a

/-- When `P` is row-substochastic and `absorbedTransitionMatrix P a` has no recurrent class, every
reaching probability `reachingProb P k a` is at most `1`. -/
theorem reachingProb_le_one [Fintype L] [DecidableEq L] {P : Matrix L L ℝ} {a : L}
    (hP : P.IsRowSubstochastic) (hnr : HasNoRecurrentClass (absorbedTransitionMatrix P a)) (k : L) :
    reachingProb P k a ≤ 1 := by
  have hQ := isRowSubstochastic_absorbedTransitionMatrix hP a
  have hU := isUnit_one_sub_absorbedTransitionMatrix hP hnr
  have hle_rhs : ∀ s : L,
      targetIndicator a s ≤ ((1 - absorbedTransitionMatrix P a) *ᵥ (fun _ : L ↦ (1 : ℝ))) s := by
    intro s
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec, dotProduct]
    simp only [targetIndicator_apply, mul_one]
    by_cases hs : s = a
    · subst hs; simp
    · simp only [hs, ↓reduceIte, sub_nonneg, sum_absorbedTransitionMatrix_row_of_ne P a hs]
      exact hP.rowSum_le_one s
  calc reachingProb P k a
      = ∑ s : L, (1 - absorbedTransitionMatrix P a)⁻¹ k s * targetIndicator a s := by
          rw [reachingProb_def, reachingProbVec_def, Matrix.mulVec, dotProduct]
    _ ≤ ∑ s : L, (1 - absorbedTransitionMatrix P a)⁻¹ k s *
          ((1 - absorbedTransitionMatrix P a) *ᵥ (fun _ : L ↦ (1 : ℝ))) s :=
          Finset.sum_le_sum fun s _ ↦
            mul_le_mul_of_nonneg_left (hle_rhs s)
              (inv_one_sub_nonneg_of_hasNoRecurrentClass hQ hnr k s)
    _ = (((1 - absorbedTransitionMatrix P a)⁻¹ * (1 - absorbedTransitionMatrix P a)) *ᵥ
          (fun _ : L ↦ (1 : ℝ))) k := by rw [← Matrix.mulVec_mulVec]; rfl
    _ = 1 := by rw [inv_mul_of_isUnit hU, Matrix.one_mulVec]

/-! ### 3. Derivatives (`HasDerivAt`) for `(1 - Q t)⁻¹`, `reachingProb`, and Value Functions -/

section MatrixCalculusHelpers

open scoped Matrix.Norms.Operator

private noncomputable def matrixEntryCLM [Fintype L] (i j : L) :
    Matrix L L ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun M ↦ (Matrix.norm_apply_le_linfty_opNorm M i j).trans_eq (one_mul _).symm

private theorem linftyOp_topologicalSpace_eq [Fintype L] :
    (@Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _
      _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      instTopologicalSpaceMatrix := by
  classical
  let R := @Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _ _
  let τ₁ : TopologicalSpace (Matrix L L ℝ) :=
    R.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let τ₂ : TopologicalSpace (Matrix L L ℝ) := instTopologicalSpaceMatrix
  refine le_antisymm ?_ ?_
  · have hentry (i j : L) :
        @Continuous (Matrix L L ℝ) ℝ τ₁ _ (fun M ↦ M i j) := by
      refine (@Metric.continuous_iff (Matrix L L ℝ) ℝ
          R.toPseudoMetricSpace _ _).mpr fun A ε hε ↦ ⟨ε, hε, fun B hB ↦ ?_⟩
      refine lt_of_le_of_lt ?_ hB
      change ‖(B - A) i j‖ ≤ ‖B - A‖
      exact Matrix.norm_apply_le_linfty_opNorm (B - A) i j
    exact continuous_id_iff_le.mp
      (@continuous_pi (Matrix L L ℝ) L (fun _ ↦ L → ℝ) τ₁ _ (f := id) fun i ↦
        @continuous_pi (Matrix L L ℝ) L (fun _ ↦ ℝ) τ₁ _ (f := fun M ↦ M i) fun j ↦ hentry i j)
  · refine continuous_id_iff_le.mp ((@continuous_iff_continuousAt _ _ τ₂ τ₁).mpr fun A ↦ ?_)
    refine (@Metric.tendsto_nhds (Matrix L L ℝ) (Matrix L L ℝ) R.toPseudoMetricSpace
        (f := @nhds _ τ₂ A) (u := id) (a := A)).mpr fun ε hε ↦ ?_
    have hcard : (0 : ℝ) < (Fintype.card L : ℝ) + 1 := by positivity
    have hδ : 0 < ε / ((Fintype.card L : ℝ) + 1) := div_pos hε hcard
    have hentry_cont (i j : L) :
        @Continuous (Matrix L L ℝ) ℝ τ₂ _ (fun M ↦ M i j) :=
      (@continuous_apply L (fun _ ↦ ℝ) _ j).comp
        (@continuous_apply L (fun _ ↦ L → ℝ) _ i)
    have hev : ∀ i j : L, ∀ᶠ B in @nhds (Matrix L L ℝ) τ₂ A,
        dist (B i j) (A i j) < ε / ((Fintype.card L : ℝ) + 1) := fun i j ↦
      (hentry_cont i j).continuousAt.tendsto (Metric.ball_mem_nhds (A i j) hδ)
    have hall : ∀ᶠ B in @nhds (Matrix L L ℝ) τ₂ A,
        ∀ i j : L, dist (B i j) (A i j) < ε / ((Fintype.card L : ℝ) + 1) :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ hev i j
    filter_upwards [hall] with B hB
    change ‖B - A‖ < ε
    rw [Matrix.linfty_opNorm_def]
    let εnn : NNReal := ⟨ε, hε.le⟩
    have hεnn : (0 : NNReal) < εnn := hε
    change ((Finset.univ.sup fun i ↦ ∑ j : L, ‖(B - A) i j‖₊ : NNReal) : ℝ) < (εnn : ℝ)
    rw [NNReal.coe_lt_coe, Finset.sup_lt_iff hεnn]
    intro i _
    rw [← NNReal.coe_lt_coe]
    push_cast
    have hrow : ∑ j : L, ‖(B - A) i j‖ ≤
        ∑ _j : L, (ε / ((Fintype.card L : ℝ) + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa [Real.dist_eq, Matrix.sub_apply] using (hB i j).le
    have hsum_lt : ∑ _j : L, (ε / ((Fintype.card L : ℝ) + 1)) < ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : (Fintype.card L : ℝ) < (Fintype.card L : ℝ) + 1 := lt_add_one _
      calc (Fintype.card L : ℝ) * (ε / ((Fintype.card L : ℝ) + 1))
          < ((Fintype.card L : ℝ) + 1) * (ε / ((Fintype.card L : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right h1 hδ
        _ = ε := mul_div_cancel₀ ε hcard.ne'
    exact lt_of_le_of_lt hrow hsum_lt

private theorem hasDerivAt_matrix_of_entrywise [Finite L]
    {A : ℝ → Matrix L L ℝ} {dA : Matrix L L ℝ} {θ : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (dA i j) θ) :
    HasDerivAt A dA θ := by
  have : Fintype L := Fintype.ofFinite L
  classical
  have hsum :
      HasDerivAt (fun t ↦ ∑ i : L, ∑ j : L, A t i j • Matrix.single i j (1 : ℝ))
        (∑ i : L, ∑ j : L, dA i j • Matrix.single i j (1 : ℝ)) θ :=
    HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (hA i j).smul_const (Matrix.single i j (1 : ℝ))
  have hfun :
      (fun t ↦ ∑ i : L, ∑ j : L, A t i j • Matrix.single i j (1 : ℝ)) = A := by
    ext t i j
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]
  have hd : (∑ i : L, ∑ j : L, dA i j • Matrix.single i j (1 : ℝ)) = dA := by
    simp_rw [Matrix.smul_single, smul_eq_mul, mul_one, ← Matrix.matrix_eq_sum_single]
  rw [hfun, hd] at hsum
  convert hsum

private theorem hasDerivAt_entrywise_of_matrix [Finite L]
    {A : ℝ → Matrix L L ℝ} {dA : Matrix L L ℝ} {θ : ℝ} (hA : HasDerivAt A dA θ) :
    ∀ i j, HasDerivAt (fun t ↦ A t i j) (dA i j) θ := fun i j ↦ by
  have : Fintype L := Fintype.ofFinite L
  have htop := linftyOp_topologicalSpace_eq (L := L)
  have hA' : @HasDerivAt ℝ _ (Matrix L L ℝ) _ _
      (@Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _
        _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ A dA θ := by
    convert hA
  exact (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt θ hA'

private theorem hasDerivAt_inv_one_sub [Fintype L] [DecidableEq L]
    {Q : ℝ → Matrix L L ℝ} {dQ : Matrix L L ℝ} {θ : ℝ}
    (hQ : HasDerivAt Q dQ θ) (hU : IsUnit (1 - Q θ)) :
    HasDerivAt (fun t ↦ (1 - Q t)⁻¹) ((1 - Q θ)⁻¹ * dQ * (1 - Q θ)⁻¹) θ := by
  have htop := linftyOp_topologicalSpace_eq (L := L)
  have hQ' : @HasDerivAt ℝ _ (Matrix L L ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      (@Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _
        _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ Q dQ θ := by
    convert hQ
  have hsub : @HasDerivAt ℝ _ (Matrix L L ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup
      Matrix.linftyOpNormedSpace.toModule
      (@Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _
        _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ (fun t ↦ (1 : Matrix L L ℝ) - Q t) (-dQ) θ := by
    convert (hasDerivAt_const θ (1 : Matrix L L ℝ)).sub hQ' using 1
    simp
  have hinv := (Matrix.hasFDerivAt_inv_of_isUnit hU).comp_hasDerivAt θ hsub
  have hinv' : @HasDerivAt ℝ _ (Matrix L L ℝ) _ _
      (@Matrix.linftyOpNonUnitalSemiNormedRing L ℝ _
        _).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ (fun t ↦ (1 - Q t)⁻¹) ((1 - Q θ)⁻¹ * dQ * (1 - Q θ)⁻¹) θ := by
    refine hinv.congr_deriv ?_
    simp [ContinuousLinearMap.mulLeftRight_apply, mul_assoc]
  convert hinv'
  exact htop.symm

end MatrixCalculusHelpers

/-- **Entrywise derivative of `(1 - Q t)⁻¹`**: if `Q` is entrywise differentiable at `θ` with
derivative `dQ` and `1 - Q θ` is invertible, then `(1 - Q t)⁻¹` is entrywise differentiable at
`θ` with derivative `+((1 - Q θ)⁻¹ * dQ * (1 - Q θ)⁻¹)`. -/
theorem hasDerivAt_inv_one_sub_apply [Fintype L] [DecidableEq L]
    {Q : ℝ → Matrix L L ℝ} {dQ : Matrix L L ℝ} {θ : ℝ}
    (hQ : ∀ i j, HasDerivAt (fun t ↦ Q t i j) (dQ i j) θ)
    (hU : IsUnit (1 - Q θ)) (k a : L) :
    HasDerivAt (fun t ↦ (1 - Q t)⁻¹ k a) (((1 - Q θ)⁻¹ * dQ * (1 - Q θ)⁻¹) k a) θ :=
  hasDerivAt_entrywise_of_matrix (hasDerivAt_inv_one_sub (hasDerivAt_matrix_of_entrywise hQ) hU) k a

/-- **Genuine calculus derivative of `reachingProb`**: if `P` is entrywise differentiable at `θ`
with derivative `dP` and `1 - Q^a(θ)` is invertible, then `t ↦ reachingProb (P t) k a` has
derivative `+((1 - Q^a(θ))⁻¹ *ᵥ (dQ^a *ᵥ π^a(θ))) k` at `θ`. -/
theorem hasDerivAt_reachingProb [Fintype L] [DecidableEq L]
    {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ} {a : L}
    (hP : ∀ i j, HasDerivAt (fun t ↦ P t i j) (dP i j) θ)
    (hU : IsUnit (1 - absorbedTransitionMatrix (P θ) a)) (k : L) :
    HasDerivAt (fun t ↦ reachingProb (P t) k a)
      (((1 - absorbedTransitionMatrix (P θ) a)⁻¹ *ᵥ
        (absorbedTransitionMatrix dP a *ᵥ reachingProbVec (P θ) a)) k) θ := by
  have hQ : ∀ i j,
      HasDerivAt (fun t ↦ absorbedTransitionMatrix (P t) a i j)
        (absorbedTransitionMatrix dP a i j) θ := fun i j ↦ by
    by_cases hi : i = a
    · simp only [absorbedTransitionMatrix_apply, hi, ↓reduceIte]
      exact hasDerivAt_const θ 0
    · simp only [absorbedTransitionMatrix_apply, hi, ↓reduceIte]
      exact hP i j
  have hinv := hasDerivAt_inv_one_sub_apply hQ hU k a
  have hfun : (fun t ↦ reachingProb (P t) k a) =
      fun t ↦ (1 - absorbedTransitionMatrix (P t) a)⁻¹ k a := by
    ext t; exact reachingProb_eq_inv_apply (P t) k a
  rw [hfun]
  refine hinv.congr_deriv ?_
  rw [reachingProbVec_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mulVec_targetIndicator]

/-- Vector-valued (`L → ℝ`) form of `hasDerivAt_reachingProb`. -/
theorem hasDerivAt_reachingProbVec [Fintype L] [DecidableEq L]
    {P : ℝ → Matrix L L ℝ} {dP : Matrix L L ℝ} {θ : ℝ} {a : L}
    (hP : ∀ i j, HasDerivAt (fun t ↦ P t i j) (dP i j) θ)
    (hU : IsUnit (1 - absorbedTransitionMatrix (P θ) a)) :
    HasDerivAt (fun t ↦ reachingProbVec (P t) a)
      ((1 - absorbedTransitionMatrix (P θ) a)⁻¹ *ᵥ
        (absorbedTransitionMatrix dP a *ᵥ reachingProbVec (P θ) a)) θ :=
  hasDerivAt_pi.mpr fun k ↦ by
    simpa only [reachingProb_def] using hasDerivAt_reachingProb hP hU k

/-- Exact differentiated balance equation for the Jacobian of
$\boldsymbol{\pi}^a = (\mathbf{I} - \mathbf{Q}^a)^{-1}\mathbf{h}^a$: when $\mathbf{I} - \mathbf{Q}$
is invertible and $\boldsymbol{\pi} = (\mathbf{I} - \mathbf{Q})^{-1}\mathbf{h}$, a derivative vector
$\partial\boldsymbol{\pi}$ satisfies $(\mathbf{I} - \mathbf{Q})\,\partial\boldsymbol{\pi} -
(\partial\mathbf{Q})\boldsymbol{\pi} = 0$ iff $\partial\boldsymbol{\pi} =
+(\mathbf{I} - \mathbf{Q})^{-1}(\partial\mathbf{Q})\boldsymbol{\pi} =
+(\mathbf{I} - \mathbf{Q})^{-1}(\partial\mathbf{Q})(\mathbf{I} - \mathbf{Q})^{-1}\mathbf{h}$. -/
theorem reachingProbJacobian_eq_iff [Fintype L] [DecidableEq L] {Q dQ : Matrix L L ℝ}
    {h dπ : L → ℝ} (hU : IsUnit (1 - Q)) :
    let π := (1 - Q)⁻¹ *ᵥ h
    (1 - Q) *ᵥ dπ - dQ *ᵥ π = 0 ↔
      dπ = (1 - Q)⁻¹ *ᵥ (dQ *ᵥ π) ∧
        dπ = (1 - Q)⁻¹ *ᵥ (dQ *ᵥ ((1 - Q)⁻¹ *ᵥ h)) := by
  intro π; rw [sub_eq_zero]
  constructor
  · intro h_eq
    have hdπ : dπ = (1 - Q)⁻¹ *ᵥ (dQ *ᵥ π) := by
      calc dπ = (1 - Q)⁻¹ *ᵥ ((1 - Q) *ᵥ dπ) := by
            rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hU, Matrix.one_mulVec]
        _ = (1 - Q)⁻¹ *ᵥ (dQ *ᵥ π) := by rw [h_eq]
    exact ⟨hdπ, hdπ⟩
  · rintro ⟨hdπ, _⟩
    rw [hdπ, Matrix.mulVec_mulVec, mul_inv_of_isUnit hU, Matrix.one_mulVec]

/-- **Jacobian linear system for `Z = M *ᵥ Z + b`**: if `Z t = M t *ᵥ Z t + b` for all `t`, with
`M` entrywise differentiable (`dM`) and `Z` componentwise differentiable (`dZ`) at `θ`, then
`(1 - M θ) *ᵥ dZ = dM *ᵥ Z θ`. -/
theorem hasDerivAt_rlExpValue_linear_system [Fintype L] [DecidableEq L]
    {M : ℝ → Matrix L L ℝ} {dM : Matrix L L ℝ} {Z : ℝ → L → ℝ} {dZ b : L → ℝ} {θ : ℝ}
    (hsys : ∀ t, Z t = M t *ᵥ Z t + b)
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (dM i j) θ)
    (hZ : ∀ i, HasDerivAt (fun t ↦ Z t i) (dZ i) θ) :
    (1 - M θ) *ᵥ dZ = dM *ᵥ Z θ := by
  ext k
  have hprod (j : L) :
      HasDerivAt (fun t ↦ M t k j * Z t j) (dM k j * Z θ j + M θ k j * dZ j) θ :=
    (hM k j).mul (hZ j)
  have hrhs :
      HasDerivAt (fun t ↦ (∑ j : L, M t k j * Z t j) + b k)
        ((∑ j : L, (dM k j * Z θ j + M θ k j * dZ j)) + 0) θ :=
    (HasDerivAt.fun_sum fun j _ ↦ hprod j).add (hasDerivAt_const θ (b k))
  have hfun : (fun t ↦ Z t k) = fun t ↦ (∑ j : L, M t k j * Z t j) + b k := by
    ext t; exact congrFun (hsys t) k
  have hd_eq : dZ k = (∑ j : L, (dM k j * Z θ j + M θ k j * dZ j)) + 0 :=
    (hfun ▸ hZ k).unique hrhs
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  rw [Finset.sum_add_distrib, add_zero] at hd_eq
  have hmz : (M θ *ᵥ dZ) k = ∑ j : L, M θ k j * dZ j := rfl
  have hdmz : (dM *ᵥ Z θ) k = ∑ j : L, dM k j * Z θ j := rfl
  linarith

/-- Unique inverse solution to `hasDerivAt_rlExpValue_linear_system` when `1 - M θ` is
invertible. -/
theorem hasDerivAt_rlExpValue_eq_inv_mulVec [Fintype L] [DecidableEq L]
    {M : ℝ → Matrix L L ℝ} {dM : Matrix L L ℝ} {Z : ℝ → L → ℝ} {dZ b : L → ℝ} {θ : ℝ}
    (hsys : ∀ t, Z t = M t *ᵥ Z t + b)
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (dM i j) θ)
    (hZ : ∀ i, HasDerivAt (fun t ↦ Z t i) (dZ i) θ)
    (hU : IsUnit (1 - M θ)) :
    dZ = (1 - M θ)⁻¹ *ᵥ (dM *ᵥ Z θ) := by
  calc dZ = (1 - M θ)⁻¹ *ᵥ ((1 - M θ) *ᵥ dZ) := by
        rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hU, Matrix.one_mulVec]
    _ = (1 - M θ)⁻¹ *ᵥ (dM *ᵥ Z θ) := by
        rw [hasDerivAt_rlExpValue_linear_system hsys hM hZ]

/-- **RL value-function Jacobian linear system**: when `μ ≠ 0`, `V t` satisfies `SatisfiesRLBellman`
for every `t`, and `v`, `V` have derivatives `dv`, `dV` at `θ`, we have `dV net.dest = 0` and
`(1 - P) *ᵥ dV = fun k ↦ ∑ a ∈ net.outgoing k, P k a * dv k a` for `P = rlTransitionMatrix net
(v θ) μ (V θ)`. -/
theorem hasDerivAt_rlBellman_linear_system [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    {v : ℝ → L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dV : L → ℝ} {θ : ℝ}
    (hV : ∀ t, SatisfiesRLBellman net (v t) μ (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ) :
    dV net.dest = 0 ∧
      (1 - rlTransitionMatrix net (v θ) μ (V θ)) *ᵥ dV =
        fun k ↦ ∑ a ∈ net.outgoing k,
          rlTransitionMatrix net (v θ) μ (V θ) k a * dv k a := by
  have hdest : dV net.dest = 0 := by
    have hfun : (fun t ↦ V t net.dest) = fun _ ↦ (0 : ℝ) := by
      ext t; exact (satisfiesRLBellman_iff.mp (hV t)).2
    exact (hfun ▸ hVd net.dest).unique (hasDerivAt_const θ 0)
  refine ⟨hdest, ?_⟩
  ext k
  by_cases hk : k = net.dest
  · subst hk
    have hrow : (rlTransitionMatrix net (v θ) μ (V θ) *ᵥ dV) net.dest = 0 := by
      simp [Matrix.mulVec, dotProduct]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hdest, hrow, sub_zero,
      RouteNetwork.outgoing_dest, Finset.sum_empty]
  · rcases (net.outgoing k).eq_empty_or_nonempty with hemp | hne
    · have hfun : (fun t ↦ V t k) = fun _ ↦ (0 : ℝ) := by
        ext t
        rw [(satisfiesRLBellman_iff.mp (hV t)).1 k hk, rlBellmanRHS_def, hemp,
          Finset.logSumExp_empty, mul_zero]
      have hdVk : dV k = 0 := (hfun ▸ hVd k).unique (hasDerivAt_const θ 0)
      have hrow : (rlTransitionMatrix net (v θ) μ (V θ) *ᵥ dV) k = 0 := by
        simp [Matrix.mulVec, dotProduct, rlTransitionMatrix_apply, rlLinkProb_def, hemp]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hdVk, hrow, sub_zero, hemp,
        Finset.sum_empty]
    · have hexp (a : L) :
          HasDerivAt (fun t ↦ Real.exp ((v t k a + V t a) / μ))
            (Real.exp ((v θ k a + V θ a) / μ) * ((dv k a + dV a) / μ)) θ :=
        (Real.hasDerivAt_exp _).comp θ (((hv k a).add (hVd a)).div_const μ)
      have hsum :
          HasDerivAt (fun t ↦ ∑ a ∈ net.outgoing k, Real.exp ((v t k a + V t a) / μ))
            (∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ) * ((dv k a + dV a) / μ)) θ :=
        HasDerivAt.fun_sum fun a _ ↦ hexp a
      have hpos : ∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ) ≠ 0 :=
        (Finset.sum_exp_pos hne _).ne'
      have hlog :
          HasDerivAt
            (fun t ↦ μ * Real.log (∑ a ∈ net.outgoing k, Real.exp ((v t k a + V t a) / μ)))
            (μ * ((∑ a ∈ net.outgoing k,
              Real.exp ((v θ k a + V θ a) / μ) * ((dv k a + dV a) / μ)) /
                ∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ))) θ :=
        (hsum.log hpos).const_mul μ
      have hfun :
          (fun t ↦ V t k) =
            fun t ↦ μ * Real.log (∑ a ∈ net.outgoing k, Real.exp ((v t k a + V t a) / μ)) := by
        ext t
        rw [(satisfiesRLBellman_iff.mp (hV t)).1 k hk, rlBellmanRHS_eq_mul_log_sum_exp]
      have hd_eq :
          dV k =
            μ * ((∑ a ∈ net.outgoing k,
              Real.exp ((v θ k a + V θ a) / μ) * ((dv k a + dV a) / μ)) /
                ∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ)) :=
        (hfun ▸ hVd k).unique hlog
      have hsoftmax :
          dV k = ∑ a ∈ net.outgoing k,
            rlTransitionMatrix net (v θ) μ (V θ) k a * (dv k a + dV a) := by
        rw [hd_eq, Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hP := rlLinkProb_eq_softmax_of_mem net (v θ) μ (V θ)
          ((satisfiesRLBellman_iff.mp (hV θ)).1 k hk) hμ ha
        rw [rlTransitionMatrix_apply, hP, Finset.softmax_apply]
        have hmu : μ * (Real.exp ((v θ k a + V θ a) / μ) * ((dv k a + dV a) / μ) /
            ∑ a' ∈ net.outgoing k, Real.exp ((v θ k a' + V θ a') / μ)) =
            (Real.exp ((v θ k a + V θ a) / μ) /
              ∑ a' ∈ net.outgoing k, Real.exp ((v θ k a' + V θ a') / μ)) * (dv k a + dV a) := by
          field_simp [hμ]
        exact hmu
      have hmulVec :
          (rlTransitionMatrix net (v θ) μ (V θ) *ᵥ dV) k =
            ∑ a ∈ net.outgoing k, rlTransitionMatrix net (v θ) μ (V θ) k a * dV a := by
        simp only [Matrix.mulVec, dotProduct, rlTransitionMatrix_apply, rlLinkProb_def,
          ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.inter_self]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, hsoftmax, hmulVec]
      simp_rw [mul_add, Finset.sum_add_distrib]
      ring

/-- Unique inverse solution for `dV` in `hasDerivAt_rlBellman_linear_system` when
`1 - rlTransitionMatrix net (v θ) μ (V θ)` is invertible. -/
theorem hasDerivAt_rlBellman_eq_inv_mulVec_of_isUnit [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) {v : ℝ → L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dV : L → ℝ} {θ : ℝ}
    (hV : ∀ t, SatisfiesRLBellman net (v t) μ (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ)
    (hU : IsUnit (1 - rlTransitionMatrix net (v θ) μ (V θ))) :
    dV = (1 - rlTransitionMatrix net (v θ) μ (V θ))⁻¹ *ᵥ
      (fun k ↦ ∑ a ∈ net.outgoing k, rlTransitionMatrix net (v θ) μ (V θ) k a * dv k a) := by
  have hsys := (hasDerivAt_rlBellman_linear_system net hμ hV hv hVd).2
  calc dV = (1 - rlTransitionMatrix net (v θ) μ (V θ))⁻¹ *ᵥ
          ((1 - rlTransitionMatrix net (v θ) μ (V θ)) *ᵥ dV) := by
        rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hU, Matrix.one_mulVec]
    _ = _ := by rw [hsys]

/-- Unique inverse solution for `dV` in `hasDerivAt_rlBellman_linear_system` when every link
reaches `net.dest`. -/
theorem hasDerivAt_rlBellman_eq_inv_mulVec [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest)
    {v : ℝ → L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dV : L → ℝ} {θ : ℝ}
    (hV : ∀ t, SatisfiesRLBellman net (v t) μ (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ) :
    dV = (1 - rlTransitionMatrix net (v θ) μ (V θ))⁻¹ *ᵥ
      (fun k ↦ ∑ a ∈ net.outgoing k, rlTransitionMatrix net (v θ) μ (V θ) k a * dv k a) :=
  hasDerivAt_rlBellman_eq_inv_mulVec_of_isUnit net hμ hV hv hVd
    (isUnit_one_sub_rlTransitionMatrix net (v θ) hμ (V θ)
      (satisfiesRLBellman_iff.mp (hV θ)).1 hreach)

/-- Path-utility differentiation: if `v` is entrywise differentiable at `θ` with derivative `dv`,
then for every path `τ : List L`, `t ↦ pathUtility (v t) τ` has derivative `pathUtility dv τ` at
`θ`. -/
theorem hasDerivAt_pathUtility {v : ℝ → L → L → ℝ} {dv : L → L → ℝ} {θ : ℝ}
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ) :
    ∀ τ : List L, HasDerivAt (fun t ↦ pathUtility (v t) τ) (pathUtility dv τ) θ
  | [] => by
    simp only [pathUtility_nil]
    exact hasDerivAt_const θ 0
  | [k] => by
    simp only [pathUtility_singleton]
    exact hasDerivAt_const θ 0
  | k₀ :: k₁ :: rest => by
    have hfun : (fun t ↦ pathUtility (v t) (k₀ :: k₁ :: rest)) =
        fun t ↦ v t k₀ k₁ + pathUtility (v t) (k₁ :: rest) := by
      ext t; exact pathUtility_cons_cons (v t) k₀ k₁ rest
    rw [hfun, pathUtility_cons_cons]
    exact (hv k₀ k₁).add (hasDerivAt_pathUtility hv (k₁ :: rest))

/-- **Explicit calculus derivative of `rlDAGValue`**: on a finite acyclic route network where every
link reaches `net.dest` and `μ ≠ 0`, if `v` is entrywise differentiable at `θ`, then `t ↦
rlDAGValue net (v t) μ k` is differentiable at `θ` with derivative equal to the softmax-weighted
path utility derivative over `completePathsToDest net k`. -/
theorem hasDerivAt_rlDAGValue [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    {v : ℝ → L → L → ℝ} {dv : L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {θ : ℝ}
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ) (k : L) :
    HasDerivAt (fun t ↦ rlDAGValue net (v t) μ k)
      (∑ τ ∈ completePathsToDest net k,
        (completePathsToDest net k).softmax (fun τ' ↦ pathUtility (v θ) τ' / μ) τ *
          pathUtility dv τ) θ := by
  have hne : (completePathsToDest net k).Nonempty :=
    completePathsToDest_nonempty net hacyc (hreach k)
  have hexp (τ : List L) :
      HasDerivAt (fun t ↦ Real.exp (pathUtility (v t) τ / μ))
        (Real.exp (pathUtility (v θ) τ / μ) * (pathUtility dv τ / μ)) θ :=
    (Real.hasDerivAt_exp _).comp θ ((hasDerivAt_pathUtility hv τ).div_const μ)
  have hsum :
      HasDerivAt (fun t ↦ ∑ τ ∈ completePathsToDest net k, Real.exp (pathUtility (v t) τ / μ))
        (∑ τ ∈ completePathsToDest net k,
          Real.exp (pathUtility (v θ) τ / μ) * (pathUtility dv τ / μ)) θ :=
    HasDerivAt.fun_sum fun τ _ ↦ hexp τ
  have hpos : ∑ τ ∈ completePathsToDest net k, Real.exp (pathUtility (v θ) τ / μ) ≠ 0 :=
    (Finset.sum_exp_pos hne _).ne'
  have hlog :
      HasDerivAt
        (fun t ↦ μ * Real.log (∑ τ ∈ completePathsToDest net k,
          Real.exp (pathUtility (v t) τ / μ)))
        (μ * ((∑ τ ∈ completePathsToDest net k,
          Real.exp (pathUtility (v θ) τ / μ) * (pathUtility dv τ / μ)) /
            ∑ τ ∈ completePathsToDest net k, Real.exp (pathUtility (v θ) τ / μ))) θ :=
    (hsum.log hpos).const_mul μ
  have hfun :
      (fun t ↦ rlDAGValue net (v t) μ k) =
        fun t ↦ μ * Real.log (∑ τ ∈ completePathsToDest net k,
          Real.exp (pathUtility (v t) τ / μ)) := by
    ext t; rw [rlDAGValue_def, Finset.logSumExp_def]
  rw [hfun]
  refine hlog.congr_deriv ?_
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finset.softmax_apply]
  field_simp [hμ]

/-- On a finite acyclic route network where every link reaches `net.dest` and `μ ≠ 0`,
`t ↦ rlDAGValue net (v t) μ k` is differentiable at `θ`. -/
theorem differentiableAt_rlDAGValue [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    {v : ℝ → L → L → ℝ} {dv : L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {θ : ℝ}
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ) (k : L) :
    DifferentiableAt ℝ (fun t ↦ rlDAGValue net (v t) μ k) θ :=
  (hasDerivAt_rlDAGValue net hacyc hreach hμ hv k).differentiableAt

/-- Combining `hasDerivAt_rlDAGValue` with `hasDerivAt_rlBellman_linear_system` gives the unique
linear-system derivative formula for `t ↦ rlDAGValue net (v t) μ`. -/
theorem hasDerivAt_rlDAGValue_linear_system [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    (hacyc : net.toDigraph.IsAcyclic)
    (hreach : ∀ k, Relation.ReflTransGen net.toDigraph.Adj k net.dest)
    {v : ℝ → L → L → ℝ} {dv : L → L → ℝ} {μ : ℝ} (hμ : μ ≠ 0) {θ : ℝ}
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ) :
    HasDerivAt (fun t ↦ rlDAGValue net (v t) μ)
      ((1 - rlTransitionMatrix net (v θ) μ (rlDAGValue net (v θ) μ))⁻¹ *ᵥ
        (fun k ↦ ∑ a ∈ net.outgoing k,
          rlTransitionMatrix net (v θ) μ (rlDAGValue net (v θ) μ) k a * dv k a)) θ := by
  have hVd := hasDerivAt_rlDAGValue net hacyc hreach hμ hv
  have hdV_eq := hasDerivAt_rlBellman_eq_inv_mulVec net hreach hμ
    (fun t ↦ satisfiesRLBellman_rlDAGValue net hacyc hreach (v t) hμ) hv hVd
  exact hasDerivAt_pi.mpr fun k ↦ (hVd k).congr_deriv (congrFun hdV_eq k)

/-- Componentwise fixed-point Jacobian identity for the NRL Bellman system: for every `k : L`,
`dV k = ∑ a ∈ net.outgoing k, P k a * (dv k a + dV a - (dμ k / μ θ k) *
(v θ k a + V θ a - V θ k))`. -/
theorem hasDerivAt_nrlBellman_eq [DecidableEq L] (net : RouteNetwork L)
    {v : ℝ → L → L → ℝ} {μ V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dμ dV : L → ℝ} {θ : ℝ}
    (hμ : ∀ k ≠ net.dest, μ θ k ≠ 0)
    (hV : ∀ t, SatisfiesNRLBellman net (v t) (μ t) (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hμd : ∀ k, HasDerivAt (fun t ↦ μ t k) (dμ k) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ) (k : L) :
    dV k = ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a *
      (dv k a + dV a - (dμ k / μ θ k) * (v θ k a + V θ a - V θ k)) := by
  by_cases hk : k = net.dest
  · subst hk
    have hfun : (fun t ↦ V t net.dest) = fun _ ↦ (0 : ℝ) := by
      ext t; exact (satisfiesNRLBellman_iff.mp (hV t)).2
    have hdest : dV net.dest = 0 := (hfun ▸ hVd net.dest).unique (hasDerivAt_const θ 0)
    rw [hdest, RouteNetwork.outgoing_dest, Finset.sum_empty]
  · have hμk : μ θ k ≠ 0 := hμ k hk
    rcases (net.outgoing k).eq_empty_or_nonempty with hemp | hne
    · have hfun : (fun t ↦ V t k) = fun _ ↦ (0 : ℝ) := by
        ext t
        rw [(satisfiesNRLBellman_iff.mp (hV t)).1 k hk, nrlBellmanRHS_def, hemp,
          Finset.logSumExp_empty, mul_zero]
      have hdVk : dV k = 0 := (hfun ▸ hVd k).unique (hasDerivAt_const θ 0)
      rw [hdVk, hemp, Finset.sum_empty]
    · have hexp (a : L) :
          HasDerivAt (fun t ↦ Real.exp ((v t k a + V t a) / μ t k))
            (Real.exp ((v θ k a + V θ a) / μ θ k) *
              (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2)) θ :=
        (Real.hasDerivAt_exp _).comp θ (((hv k a).add (hVd a)).div (hμd k) hμk)
      have hsum :
          HasDerivAt (fun t ↦ ∑ a ∈ net.outgoing k, Real.exp ((v t k a + V t a) / μ t k))
            (∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ θ k) *
              (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2)) θ :=
        HasDerivAt.fun_sum fun a _ ↦ hexp a
      let S : ℝ := ∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ θ k)
      have hS_pos : 0 < S := Finset.sum_exp_pos hne _
      have hlog :
          HasDerivAt
            (fun t ↦ μ t k * Real.log (∑ a ∈ net.outgoing k,
              Real.exp ((v t k a + V t a) / μ t k)))
            (dμ k * Real.log S + μ θ k *
              ((∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ θ k) *
                (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2)) / S)) θ :=
        (hμd k).mul (hsum.log hS_pos.ne')
      have hfun :
          (fun t ↦ V t k) =
            fun t ↦ μ t k * Real.log (∑ a ∈ net.outgoing k,
              Real.exp ((v t k a + V t a) / μ t k)) := by
        ext t
        rw [(satisfiesNRLBellman_iff.mp (hV t)).1 k hk, nrlBellmanRHS_def, Finset.logSumExp_def]
      have hd_eq :
          dV k = dμ k * Real.log S + μ θ k *
            ((∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ θ k) *
              (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2)) / S) :=
        (hfun ▸ hVd k).unique hlog
      have hVk : V θ k = nrlBellmanRHS net (v θ) (μ θ) (V θ) k :=
        (satisfiesNRLBellman_iff.mp (hV θ)).1 k hk
      have hlogS : Real.log S = V θ k / μ θ k := by
        have hVeq : V θ k = μ θ k * Real.log S := by
          rw [hVk, nrlBellmanRHS_def, Finset.logSumExp_def]
        rw [hVeq, mul_div_cancel_left₀ _ hμk]
      have hsumP :
          ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a = 1 := by
        simp only [nrlTransitionMatrix_apply]
        exact sum_nrlLinkProb_outgoing net (v θ) (μ θ) (V θ) hVk hμk hne
      have hterm1 :
          dμ k * Real.log S =
            ∑ a ∈ net.outgoing k,
              nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a * ((dμ k / μ θ k) * V θ k) := by
        rw [← Finset.sum_mul, hsumP, one_mul, hlogS]
        ring
      have hterm2 :
          μ θ k *
            ((∑ a ∈ net.outgoing k, Real.exp ((v θ k a + V θ a) / μ θ k) *
              (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2)) / S) =
            ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a *
              (dv k a + dV a - (dμ k / μ θ k) * (v θ k a + V θ a)) := by
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hP := nrlLinkProb_eq_softmax_of_mem net (v θ) (μ θ) (V θ) hVk hμk ha
        rw [nrlTransitionMatrix_apply, hP, Finset.softmax_apply]
        change μ θ k * (Real.exp ((v θ k a + V θ a) / μ θ k) *
            (((dv k a + dV a) * μ θ k - (v θ k a + V θ a) * dμ k) / (μ θ k) ^ 2) / S) =
          (Real.exp ((v θ k a + V θ a) / μ θ k) / S) *
            (dv k a + dV a - (dμ k / μ θ k) * (v θ k a + V θ a))
        field_simp [hμk, hS_pos.ne']
      rw [hd_eq, hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring

/-- **NRL value-function Jacobian linear system**: when `μ θ k ≠ 0` away from `net.dest`, `V t`
satisfies `SatisfiesNRLBellman net (v t) (μ t) (V t)` for all `t`, and `v`, `μ`, `V` have
derivatives `dv`, `dμ`, `dV` at `θ`, we have `dV net.dest = 0` and `(1 - P) *ᵥ dV =
fun k ↦ ∑ a ∈ net.outgoing k, P k a * (dv k a - (dμ k / μ θ k) * (v θ k a + V θ a - V θ k))`
for `P = nrlTransitionMatrix net (v θ) (μ θ) (V θ)`. -/
theorem hasDerivAt_nrlBellman_linear_system [Fintype L] [DecidableEq L] (net : RouteNetwork L)
    {v : ℝ → L → L → ℝ} {μ V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dμ dV : L → ℝ} {θ : ℝ}
    (hμ : ∀ k ≠ net.dest, μ θ k ≠ 0)
    (hV : ∀ t, SatisfiesNRLBellman net (v t) (μ t) (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hμd : ∀ k, HasDerivAt (fun t ↦ μ t k) (dμ k) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ) :
    dV net.dest = 0 ∧
      (1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ)) *ᵥ dV =
        fun k ↦ ∑ a ∈ net.outgoing k,
          nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a *
            (dv k a - (dμ k / μ θ k) * (v θ k a + V θ a - V θ k)) := by
  have hdest : dV net.dest = 0 := by
    have hfun : (fun t ↦ V t net.dest) = fun _ ↦ (0 : ℝ) := by
      ext t; exact (satisfiesNRLBellman_iff.mp (hV t)).2
    exact (hfun ▸ hVd net.dest).unique (hasDerivAt_const θ 0)
  refine ⟨hdest, ?_⟩
  ext k
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    hasDerivAt_nrlBellman_eq net hμ hV hv hμd hVd k]
  have hmulVec :
      (nrlTransitionMatrix net (v θ) (μ θ) (V θ) *ᵥ dV) k =
        ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a * dV a := by
    simp only [Matrix.mulVec, dotProduct, nrlTransitionMatrix_apply, nrlLinkProb_def,
      ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.inter_self]
  rw [hmulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

/-- Unique inverse solution for `dV` in `hasDerivAt_nrlBellman_linear_system` when
`1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ)` is invertible. -/
theorem hasDerivAt_nrlBellman_eq_inv_mulVec_of_isUnit [Fintype L] [DecidableEq L]
    (net : RouteNetwork L) {v : ℝ → L → L → ℝ} {μ V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dμ dV : L → ℝ} {θ : ℝ}
    (hμ : ∀ k ≠ net.dest, μ θ k ≠ 0)
    (hV : ∀ t, SatisfiesNRLBellman net (v t) (μ t) (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hμd : ∀ k, HasDerivAt (fun t ↦ μ t k) (dμ k) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ)
    (hU : IsUnit (1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ))) :
    dV = (1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ))⁻¹ *ᵥ
      (fun k ↦ ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a *
        (dv k a - (dμ k / μ θ k) * (v θ k a + V θ a - V θ k))) := by
  have hsys := (hasDerivAt_nrlBellman_linear_system net hμ hV hv hμd hVd).2
  calc dV = (1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ))⁻¹ *ᵥ
          ((1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ)) *ᵥ dV) := by
        rw [Matrix.mulVec_mulVec, inv_mul_of_isUnit hU, Matrix.one_mulVec]
    _ = _ := by rw [hsys]

/-- Unique inverse solution for `dV` in `hasDerivAt_nrlBellman_linear_system` when every link
reaches `net.dest`. -/
theorem hasDerivAt_nrlBellman_eq_inv_mulVec [Fintype L] [DecidableEq L]
    (net : RouteNetwork L)
    (hreach : ∀ s : L, Relation.ReflTransGen net.toDigraph.Adj s net.dest)
    {v : ℝ → L → L → ℝ} {μ V : ℝ → L → ℝ}
    {dv : L → L → ℝ} {dμ dV : L → ℝ} {θ : ℝ}
    (hμ : ∀ k ≠ net.dest, μ θ k ≠ 0)
    (hV : ∀ t, SatisfiesNRLBellman net (v t) (μ t) (V t))
    (hv : ∀ k a, HasDerivAt (fun t ↦ v t k a) (dv k a) θ)
    (hμd : ∀ k, HasDerivAt (fun t ↦ μ t k) (dμ k) θ)
    (hVd : ∀ k, HasDerivAt (fun t ↦ V t k) (dV k) θ) :
    dV = (1 - nrlTransitionMatrix net (v θ) (μ θ) (V θ))⁻¹ *ᵥ
      (fun k ↦ ∑ a ∈ net.outgoing k, nrlTransitionMatrix net (v θ) (μ θ) (V θ) k a *
        (dv k a - (dμ k / μ θ k) * (v θ k a + V θ a - V θ k))) :=
  hasDerivAt_nrlBellman_eq_inv_mulVec_of_isUnit net hμ hV hv hμd hVd
    (isUnit_one_sub_nrlTransitionMatrix net (v θ) (μ θ) (V θ)
      (satisfiesNRLBellman_iff.mp (hV θ)).1 hμ hreach)

/-! ### 4. Concrete Sign-Discrepancy Witnesses (`Fin 2` and Full RL `Fin 3`) -/

/-- One-parameter transition matrix family on `Fin 2` where state `0` transitions to target state
`1` with weight `θ` and all other entries are `0`. -/
def fin2ParamTransition (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun s s' ↦ if s = 0 ∧ s' = 1 then θ else 0

/-- Definitional expansion of `fin2ParamTransition`. -/
theorem fin2ParamTransition_def (θ : ℝ) :
    fin2ParamTransition θ = Matrix.of fun s s' ↦ if s = 0 ∧ s' = 1 then θ else 0 := by rfl

/-- Entrywise evaluation of `fin2ParamTransition`. -/
@[simp, grind =]
theorem fin2ParamTransition_apply (θ : ℝ) (s s' : Fin 2) :
    fin2ParamTransition θ s s' = if s = 0 ∧ s' = 1 then θ else 0 := by rfl

/-- The parameter derivative matrix $\partial_\theta \mathbf{Q}^1$ on `Fin 2`. -/
def fin2ParamTransitionDeriv : Matrix (Fin 2) (Fin 2) ℝ := fin2ParamTransition 1

/-- Definitional expansion of `fin2ParamTransitionDeriv`. -/
theorem fin2ParamTransitionDeriv_def :
    fin2ParamTransitionDeriv = fin2ParamTransition 1 := by rfl

/-- Entrywise evaluation of `fin2ParamTransitionDeriv`. -/
@[simp, grind =]
theorem fin2ParamTransitionDeriv_apply (s s' : Fin 2) :
    fin2ParamTransitionDeriv s s' = if s = 0 ∧ s' = 1 then 1 else 0 := by rfl

/-- Absorbing `fin2ParamTransition θ` at target `1` leaves the matrix unchanged. -/
@[simp, grind =]
theorem absorbedTransitionMatrix_fin2ParamTransition (θ : ℝ) :
    absorbedTransitionMatrix (fin2ParamTransition θ) 1 = fin2ParamTransition θ := by
  ext s s'; fin_cases s <;> fin_cases s' <;> simp [absorbedTransitionMatrix_apply]

/-- For `θ ∈ (0, 1)`, `fin2ParamTransition θ` is row-substochastic and has no recurrent class. -/
theorem hasNoRecurrentClass_fin2ParamTransition_of_mem_Ioo {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (fin2ParamTransition θ).IsRowSubstochastic ∧ HasNoRecurrentClass (fin2ParamTransition θ) := by
  refine ⟨⟨fun s s' ↦ ?_, fun s ↦ ?_⟩, ?_⟩
  · simp only [fin2ParamTransition_apply]; split_ifs <;> linarith
  · fin_cases s <;> simp [fin2ParamTransition_apply, h1.le]
  · rw [hasNoRecurrentClass_iff]
    intro s
    refine ⟨1, ?_, ?_⟩
    · fin_cases s
      · exact Relation.ReflTransGen.single (by
          rw [Matrix.supportDigraph_adj, fin2ParamTransition_apply]; simpa using h0)
      · exact Relation.ReflTransGen.refl
    · simp [fin2ParamTransition_apply]

/-- The square of `fin2ParamTransition θ` is zero. -/
@[simp, grind =]
theorem fin2ParamTransition_mul_self (θ : ℝ) :
    fin2ParamTransition θ * fin2ParamTransition θ = 0 := by
  ext s s'; fin_cases s <;> fin_cases s' <;> simp [Matrix.mul_apply, fin2ParamTransition_apply]

/-- Exact inverse formula `(1 - fin2ParamTransition θ)⁻¹ = 1 + fin2ParamTransition θ`. -/
@[simp, grind =]
theorem inv_one_sub_fin2ParamTransition (θ : ℝ) :
    (1 - fin2ParamTransition θ)⁻¹ = 1 + fin2ParamTransition θ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (1 - fin2ParamTransition θ) * (1 + fin2ParamTransition θ)
      = 1 - fin2ParamTransition θ * fin2ParamTransition θ := by
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    _ = 1 := by rw [fin2ParamTransition_mul_self, sub_zero]

/-- For every `θ : ℝ`, `reachingProb (fin2ParamTransition θ) 0 1 = θ`. -/
@[simp, grind =]
theorem reachingProb_fin2ParamTransition_zero_one (θ : ℝ) :
    reachingProb (fin2ParamTransition θ) 0 1 = θ := by
  rw [reachingProb_eq_inv_apply, absorbedTransitionMatrix_fin2ParamTransition,
    inv_one_sub_fin2ParamTransition]
  simp [fin2ParamTransition_apply]

/-- Concrete `Fin 2` counterexample showing via `hasDerivAt_reachingProb` that for
`fin2ParamTransition θ` at `θ = 1 / 2`, the true derivative of `reachingProb (fin2ParamTransition
θ) 0 1` is `+1`, matching `+((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π)) 0 = 1` and refuting the printed minus sign
`-((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π)) 0 = -1`. -/
theorem jacobian_sign_discrepancy_fin2 :
    let Q := absorbedTransitionMatrix (fin2ParamTransition (1 / 2)) 1
    let dQ := fin2ParamTransitionDeriv
    let π := reachingProbVec (fin2ParamTransition (1 / 2)) 1
    HasDerivAt (fun θ : ℝ ↦ reachingProb (fin2ParamTransition θ) 0 1) 1 (1 / 2) ∧
      ((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π)) 0 = 1 ∧
      (-((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π))) 0 = -1 ∧
      ((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π)) 0 ≠ (-((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π))) 0 := by
  intro Q dQ π
  have hP : ∀ i j,
      HasDerivAt (fun t ↦ fin2ParamTransition t i j) (fin2ParamTransitionDeriv i j) (1 / 2) := by
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 1
    · simp only [fin2ParamTransition_apply, fin2ParamTransitionDeriv_apply, hi, hj, and_self,
        ↓reduceIte]
      exact hasDerivAt_id' (1 / 2 : ℝ)
    · simp only [fin2ParamTransition_apply, fin2ParamTransitionDeriv_apply, hi, hj, and_false,
        ↓reduceIte]
      exact hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
    · simp only [fin2ParamTransition_apply, fin2ParamTransitionDeriv_apply, hi, hj, false_and,
        ↓reduceIte]
      exact hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
    · simp only [fin2ParamTransition_apply, fin2ParamTransitionDeriv_apply, hi, hj, and_self,
        ↓reduceIte]
      exact hasDerivAt_const (1 / 2 : ℝ) (0 : ℝ)
  have hU : IsUnit (1 - absorbedTransitionMatrix (fin2ParamTransition (1 / 2)) 1) := by
    have hsub := hasNoRecurrentClass_fin2ParamTransition_of_mem_Ioo
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass hsub.1 hsub.2 1
  have hcalc := hasDerivAt_reachingProb hP hU 0
  have hdQ_abs : absorbedTransitionMatrix dQ 1 = dQ := by
    dsimp [dQ, fin2ParamTransitionDeriv]; exact absorbedTransitionMatrix_fin2ParamTransition 1
  have hpos : ((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π)) 0 = 1 := by
    dsimp [Q, dQ, π]
    rw [reachingProbVec_def, absorbedTransitionMatrix_fin2ParamTransition,
      inv_one_sub_fin2ParamTransition]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fin2ParamTransitionDeriv_apply,
      fin2ParamTransition_apply, targetIndicator_apply]
  have hderiv : HasDerivAt (fun θ : ℝ ↦ reachingProb (fin2ParamTransition θ) 0 1) 1 (1 / 2) := by
    refine hcalc.congr_deriv ?_
    rw [hdQ_abs]
    exact hpos
  have hneg : (-((1 - Q)⁻¹ *ᵥ (dQ *ᵥ π))) 0 = -1 := by rw [Pi.neg_apply, hpos]
  refine ⟨hderiv, hpos, hneg, ?_⟩
  rw [hpos, hneg]; norm_num

/-- Three-link branching network on `Fin 3` with `outgoing 0 = {1, 2}`, `outgoing 1 = {2}`, and
absorbing destination `dest = 2`. -/
def threeLinkBranchNet : RouteNetwork (Fin 3) where
  outgoing k := if k = 0 then {1, 2} else if k = 1 then {2} else ∅
  dest := 2
  outgoing_dest := by decide

/-- Outgoing neighborhoods of `threeLinkBranchNet`. -/
theorem threeLinkBranchNet_outgoing (k : Fin 3) :
    threeLinkBranchNet.outgoing k = if k = 0 then {1, 2} else if k = 1 then {2} else ∅ := by rfl

/-- The destination link of `threeLinkBranchNet` is `2`. -/
@[simp, grind =]
theorem threeLinkBranchNet_dest : threeLinkBranchNet.dest = 2 := by rfl

/-- Every link in `threeLinkBranchNet` reaches `threeLinkBranchNet.dest`. -/
theorem threeLinkBranchNet_reaches_dest (s : Fin 3) :
    Relation.ReflTransGen threeLinkBranchNet.toDigraph.Adj s threeLinkBranchNet.dest := by
  fin_cases s
  · exact Relation.ReflTransGen.single (by simp [threeLinkBranchNet_outgoing])
  · exact Relation.ReflTransGen.single (by simp [threeLinkBranchNet_outgoing])
  · exact Relation.ReflTransGen.refl

/-- Parametric utility family on `threeLinkBranchNet`: `t - 1` on `(0, 1)` and `-1` otherwise. -/
def threeLinkBranchUtility (t : ℝ) (k b : Fin 3) : ℝ :=
  if k = 0 ∧ b = 1 then t - 1 else -1

/-- Definitional expansion of `threeLinkBranchUtility`. -/
theorem threeLinkBranchUtility_def (t : ℝ) :
    threeLinkBranchUtility t = fun k b ↦ if k = 0 ∧ b = 1 then t - 1 else -1 := by rfl

/-- Entrywise evaluation of `threeLinkBranchUtility`. -/
@[simp, grind =]
theorem threeLinkBranchUtility_apply (t : ℝ) (k b : Fin 3) :
    threeLinkBranchUtility t k b = if k = 0 ∧ b = 1 then t - 1 else -1 := by rfl

/-- At `t = 0`, `threeLinkBranchUtility 0` satisfies `HasNegativeUtilities` on `threeLinkBranchNet`.
-/
theorem threeLinkBranchUtility_hasNegativeUtilities :
    threeLinkBranchNet.HasNegativeUtilities (threeLinkBranchUtility 0) := by
  rw [RouteNetwork.hasNegativeUtilities_iff]
  intro k a _
  rw [threeLinkBranchUtility_apply]
  split_ifs <;> norm_num

/-- Exact RL Bellman value function on `threeLinkBranchNet` for utility `threeLinkBranchUtility t`
and scale `μ = 1`. -/
noncomputable def threeLinkBranchValue (t : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then Real.log (Real.exp (t - 2) + Real.exp (-1))
  else if k = 1 then -1
  else 0

/-- Definitional expansion of `threeLinkBranchValue`. -/
theorem threeLinkBranchValue_def (t : ℝ) :
    threeLinkBranchValue t =
      fun k ↦ if k = 0 then Real.log (Real.exp (t - 2) + Real.exp (-1))
      else if k = 1 then -1 else 0 := by rfl

/-- Pointwise evaluation of `threeLinkBranchValue`. -/
@[simp, grind =]
theorem threeLinkBranchValue_apply (t : ℝ) (k : Fin 3) :
    threeLinkBranchValue t k =
      if k = 0 then Real.log (Real.exp (t - 2) + Real.exp (-1))
      else if k = 1 then -1 else 0 := by rfl

/-- For every `t : ℝ`, `threeLinkBranchValue t` satisfies `SatisfiesRLBellman` on
`threeLinkBranchNet` with utility `threeLinkBranchUtility t` and scale `1`. -/
theorem satisfiesRLBellman_threeLinkBranchValue (t : ℝ) :
    SatisfiesRLBellman threeLinkBranchNet (threeLinkBranchUtility t) 1
      (threeLinkBranchValue t) := by
  rw [satisfiesRLBellman_iff]
  refine ⟨fun k hk ↦ ?_, by simp⟩
  fin_cases k
  · simp [threeLinkBranchValue_apply, rlBellmanRHS_eq_mul_log_sum_exp,
      threeLinkBranchNet_outgoing, threeLinkBranchUtility_apply]
    ring_nf
  · simp [threeLinkBranchValue_apply, rlBellmanRHS_eq_mul_log_sum_exp,
      threeLinkBranchNet_outgoing, threeLinkBranchUtility_apply]
  · exact (hk rfl).elim

/-- The RL link transition matrix on `threeLinkBranchNet` at parameter `t`. -/
noncomputable def threeLinkBranchTransition (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rlTransitionMatrix threeLinkBranchNet (threeLinkBranchUtility t) 1 (threeLinkBranchValue t)

/-- Definitional expansion of `threeLinkBranchTransition`. -/
theorem threeLinkBranchTransition_def (t : ℝ) :
    threeLinkBranchTransition t =
      rlTransitionMatrix threeLinkBranchNet (threeLinkBranchUtility t) 1
        (threeLinkBranchValue t) := by rfl

/-- Explicit entrywise formula for `threeLinkBranchTransition t`. -/
@[simp, grind =]
theorem threeLinkBranchTransition_apply (t : ℝ) (k a : Fin 3) :
    threeLinkBranchTransition t k a =
      if k = 0 ∧ a = 1 then Real.exp (t - 2) / (Real.exp (t - 2) + Real.exp (-1))
      else if k = 0 ∧ a = 2 then Real.exp (-1) / (Real.exp (t - 2) + Real.exp (-1))
      else if k = 1 ∧ a = 2 then 1
      else 0 := by
  rw [threeLinkBranchTransition_def, rlTransitionMatrix_apply, rlLinkProb_def]
  have hden : 0 < Real.exp (t - 2) + Real.exp (-1) := by positivity
  fin_cases k <;> fin_cases a
  · simp [threeLinkBranchNet_outgoing]
  · suffices Real.exp ((t - 1 + -1 - Real.log (Real.exp (t - 2) + Real.exp (-1))) / 1) =
        Real.exp (t - 2) / (Real.exp (t - 2) + Real.exp (-1)) by
      simpa [threeLinkBranchNet_outgoing, threeLinkBranchUtility_apply, threeLinkBranchValue_apply]
    rw [div_one, show t - 1 + -1 - Real.log (Real.exp (t - 2) + Real.exp (-1)) =
        (t - 2) - Real.log (Real.exp (t - 2) + Real.exp (-1)) by ring,
      Real.exp_sub, Real.exp_log hden]
  · suffices Real.exp ((-1 - Real.log (Real.exp (t - 2) + Real.exp (-1))) / 1) =
        Real.exp (-1) / (Real.exp (t - 2) + Real.exp (-1)) by
      simpa [threeLinkBranchNet_outgoing, threeLinkBranchUtility_apply, threeLinkBranchValue_apply]
    rw [div_one, Real.exp_sub, Real.exp_log hden]
  · simp [threeLinkBranchNet_outgoing]
  · simp [threeLinkBranchNet_outgoing]
  · simp [threeLinkBranchNet_outgoing, threeLinkBranchUtility_apply, threeLinkBranchValue_apply]
  · simp [threeLinkBranchNet_outgoing]
  · simp [threeLinkBranchNet_outgoing]
  · simp [threeLinkBranchNet_outgoing]

/-- `threeLinkBranchTransition t` is row-substochastic and has no recurrent class for all `t`. -/
theorem hasNoRecurrentClass_threeLinkBranchTransition (t : ℝ) :
    (threeLinkBranchTransition t).IsRowSubstochastic ∧
      HasNoRecurrentClass (threeLinkBranchTransition t) := by
  rw [threeLinkBranchTransition_def]
  exact ⟨isRowSubstochastic_rlTransitionMatrix threeLinkBranchNet (threeLinkBranchUtility t)
      one_ne_zero (threeLinkBranchValue t)
      (satisfiesRLBellman_iff.mp (satisfiesRLBellman_threeLinkBranchValue t)).1,
    hasNoRecurrentClass_rlTransitionMatrix threeLinkBranchNet (threeLinkBranchUtility t) 1
      (threeLinkBranchValue t) threeLinkBranchNet_reaches_dest⟩

/-- Exact derivative of `threeLinkBranchTransition t` at `t = 0`. -/
noncomputable def threeLinkBranchTransitionDeriv : Matrix (Fin 3) (Fin 3) ℝ :=
  let c : ℝ :=
    Real.exp (-2) * Real.exp (-1) / (Real.exp (-2) + Real.exp (-1)) ^ 2
  Matrix.of fun k a : Fin 3 ↦
    if k = 0 ∧ a = 1 then c else if k = 0 ∧ a = 2 then -c else 0

/-- Definitional expansion of `threeLinkBranchTransitionDeriv`. -/
theorem threeLinkBranchTransitionDeriv_def :
    threeLinkBranchTransitionDeriv =
      Matrix.of fun k a : Fin 3 ↦
        let c : ℝ := Real.exp (-2) * Real.exp (-1) / (Real.exp (-2) + Real.exp (-1)) ^ 2
        if k = 0 ∧ a = 1 then c else if k = 0 ∧ a = 2 then -c else 0 := by rfl

/-- Entrywise evaluation of `threeLinkBranchTransitionDeriv`. -/
@[simp, grind =]
theorem threeLinkBranchTransitionDeriv_apply (k a : Fin 3) :
    threeLinkBranchTransitionDeriv k a =
      let c : ℝ := Real.exp (-2) * Real.exp (-1) / (Real.exp (-2) + Real.exp (-1)) ^ 2
      if k = 0 ∧ a = 1 then c else if k = 0 ∧ a = 2 then -c else 0 := by rfl

private theorem sq_absorbed_threeLinkBranchTransition (t : ℝ) :
    absorbedTransitionMatrix (threeLinkBranchTransition t) 1 *
      absorbedTransitionMatrix (threeLinkBranchTransition t) 1 = 0 := by
  ext k a
  fin_cases k <;> fin_cases a <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, absorbedTransitionMatrix_apply,
      threeLinkBranchTransition_apply]

private theorem inv_one_sub_absorbed_threeLinkBranchTransition (t : ℝ) :
    (1 - absorbedTransitionMatrix (threeLinkBranchTransition t) 1)⁻¹ =
      1 + absorbedTransitionMatrix (threeLinkBranchTransition t) 1 := by
  refine Matrix.inv_eq_right_inv ?_
  calc (1 - absorbedTransitionMatrix (threeLinkBranchTransition t) 1) *
          (1 + absorbedTransitionMatrix (threeLinkBranchTransition t) 1)
      = 1 - absorbedTransitionMatrix (threeLinkBranchTransition t) 1 *
          absorbedTransitionMatrix (threeLinkBranchTransition t) 1 := by
          simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
    _ = 1 := by rw [sq_absorbed_threeLinkBranchTransition, sub_zero]

/-- **Full RL `Fin 3` sign-discrepancy witness**: on `threeLinkBranchNet` with negative utility
`threeLinkBranchUtility 0` and exact RL Bellman solution `threeLinkBranchValue t`, the genuine
calculus derivative of `t ↦ reachingProb (threeLinkBranchTransition t) 0 1` at `t = 0` via
`hasDerivAt_reachingProb` equals `+((1 - Q¹)⁻¹ *ᵥ (dQ¹ *ᵥ π¹)) 0 > 0` and strictly disagrees
with `-((1 - Q¹)⁻¹ *ᵥ (dQ¹ *ᵥ π¹)) 0 < 0`. -/
theorem jacobian_sign_discrepancy_rl_fin3 :
    let P₀ := threeLinkBranchTransition 0
    let Q₁ := absorbedTransitionMatrix P₀ 1
    let dQ₁ := absorbedTransitionMatrix threeLinkBranchTransitionDeriv 1
    let π₁ := reachingProbVec P₀ 1
    let dπ₀ := ((1 - Q₁)⁻¹ *ᵥ (dQ₁ *ᵥ π₁)) 0
    threeLinkBranchNet.HasNegativeUtilities (threeLinkBranchUtility 0) ∧
      (∀ t, SatisfiesRLBellman threeLinkBranchNet (threeLinkBranchUtility t) 1
        (threeLinkBranchValue t)) ∧
      HasNoRecurrentClass P₀ ∧
      HasDerivAt (fun t : ℝ ↦ reachingProb (threeLinkBranchTransition t) 0 1) dπ₀ 0 ∧
      0 < dπ₀ ∧ -dπ₀ < 0 ∧ dπ₀ ≠ -dπ₀ := by
  intro P₀ Q₁ dQ₁ π₁ dπ₀
  have hsub := hasNoRecurrentClass_threeLinkBranchTransition 0
  have hU : IsUnit (1 - Q₁) :=
    isUnit_one_sub_absorbedTransitionMatrix_of_hasNoRecurrentClass hsub.1 hsub.2 1
  have hP : ∀ i j,
      HasDerivAt (fun t ↦ threeLinkBranchTransition t i j)
        (threeLinkBranchTransitionDeriv i j) 0 := by
    intro i j
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 2)) (Real.exp (-2)) 0 := by
      have hsub0 : HasDerivAt (fun t : ℝ ↦ t - 2) 1 0 := (hasDerivAt_id' (0 : ℝ)).sub_const 2
      convert (Real.hasDerivAt_exp ((0 : ℝ) - 2)).comp (0 : ℝ) hsub0
      · rfl
      · rw [zero_sub, mul_one]
    have hden : HasDerivAt (fun t : ℝ ↦ Real.exp (t - 2) + Real.exp (-1)) (Real.exp (-2)) 0 :=
      hnum.add_const _
    have hden_ne : Real.exp ((0 : ℝ) - 2) + Real.exp (-1) ≠ 0 := by positivity
    have h01 :
        HasDerivAt (fun t : ℝ ↦ Real.exp (t - 2) / (Real.exp (t - 2) + Real.exp (-1)))
          (Real.exp (-2) * Real.exp (-1) / (Real.exp (-2) + Real.exp (-1)) ^ 2) 0 := by
      refine (hnum.div hden hden_ne).congr_deriv ?_
      norm_num; ring_nf
    have h02 :
        HasDerivAt (fun t : ℝ ↦ Real.exp (-1) / (Real.exp (t - 2) + Real.exp (-1)))
          (-(Real.exp (-2) * Real.exp (-1) / (Real.exp (-2) + Real.exp (-1)) ^ 2)) 0 := by
      refine ((hasDerivAt_const (0 : ℝ) (Real.exp (-1))).div hden hden_ne).congr_deriv ?_
      norm_num; ring_nf
    fin_cases i <;> fin_cases j <;> first
      | simpa [threeLinkBranchTransition_apply, threeLinkBranchTransitionDeriv_apply] using h01
      | simpa [threeLinkBranchTransition_apply, threeLinkBranchTransitionDeriv_apply] using h02
      | simpa [threeLinkBranchTransition_apply, threeLinkBranchTransitionDeriv_apply] using
          hasDerivAt_const (0 : ℝ) (1 : ℝ)
      | simpa [threeLinkBranchTransition_apply, threeLinkBranchTransitionDeriv_apply] using
          hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hderiv : HasDerivAt (fun t ↦ reachingProb (threeLinkBranchTransition t) 0 1) dπ₀ 0 :=
    hasDerivAt_reachingProb hP hU 0
  have hdπ₀_eq : dπ₀ = threeLinkBranchTransitionDeriv 0 1 := by
    dsimp [dπ₀, Q₁, dQ₁, π₁, P₀]
    rw [reachingProbVec_def, inv_one_sub_absorbed_threeLinkBranchTransition]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, absorbedTransitionMatrix_apply,
      targetIndicator_apply, threeLinkBranchTransitionDeriv_apply]
  have hc_pos : 0 < dπ₀ := by
    rw [hdπ₀_eq, threeLinkBranchTransitionDeriv_apply]
    simp only [true_and, ↓reduceIte]
    positivity
  refine ⟨threeLinkBranchUtility_hasNegativeUtilities, satisfiesRLBellman_threeLinkBranchValue,
    hsub.2, hderiv, hc_pos, neg_lt_zero.mpr hc_pos, ?_⟩
  linarith

end

end Papers.arxiv_2204_12992
