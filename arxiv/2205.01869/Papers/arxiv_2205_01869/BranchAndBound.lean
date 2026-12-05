module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Kapur, Sung-Pil Hong, "The College
   Application Problem", arXiv:2205.01869, https://arxiv.org/abs/2205.01869. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01869.LPRelaxation

/-!
# Branch-and-Bound Algorithm for Heterogeneous Application Costs (Section 4.2)

Formalizes branch-and-bound nodes, node subproblems, Algorithm 2, termination within `2 ^ (m + 1)`
iterations (`O(2^m)` nodes explored, matching Table 4 of `paper.tex`), full popped-history
no-revisit invariance, optimality validity, and the Section 4.2 Example of Max Kapur and Sung-Pil
Hong, *The College Application Problem* (`arXiv:2205.01869`, 2022-05-03). All declarations live in
`namespace Papers.arxiv_2205_01869`.

## Main declarations

* `BnBNode`, `nodeSubproblemVal`, `nodeLPVal`, `IsNodeLPFeasible`, `nodeLPRelaxBound`,
  `portfolioVal_le_nodeLPRelaxBound`, `nodeLPRelaxBound_child_le`: branch-and-bound nodes & bounds.
* `bnbChildren`, `bnbStep`, `ellisBnBLoop`, `ellisBnB`, `bnb_no_duplicate_partition`,
  `ellisBnB_terminates`, `bnbStepWithHistory`, `ellisBnBLoopWithHistory`,
  `ellisBnBLoopWithHistory_fst`, `ellisBnB_no_revisit_history`, `bnb_no_revisit`,
  `ellisBnB_isFeasiblePortfolio`, `ellisBnB_isOptimalPortfolio`, `ellisBnB_isOptimalPortfolioRV`:
  Algorithm 2, `O(2^m)` node-expansion bound, popped-node no-revisit invariant, and Validity
  Theorem.
* `section42Example_*`, `section41Market_ellisBnB_budget_{two,three}`: concrete benchmarks.

## Source correspondence

* , : `BnBNode`, `nodeResidualBudget`,
  `nodeSubproblemVal`, `nodeLPVal`, `IsNodeLPFeasible`, `nodeLPRelaxBound`,
  `nodeLPVal_le_nodeLPRelaxBound`, `portfolioVal_le_nodeLPRelaxBound`.
* , Table 4 (`O(2^m)` bound), Validity: `bnbPivot`, `bnbChildren`, `bnbStep`,
  `ellisBnBLoop`, `ellisBnB`, `ellisBnBVal`, `bnb_no_duplicate_partition`,
  `ellisBnB_terminates` (bounds iterations/node expansions by `2 ^ (m + 1)`, i.e. `O(2^m)` nodes),
  `bnbStepWithHistory`, `ellisBnBLoopWithHistory`, `ellisBnB_no_revisit_history`, `bnb_no_revisit`,
  `ellisBnB_isFeasiblePortfolio`, `ellisBnB_isOptimalPortfolio`, `ellisBnB_isOptimalPortfolioRV`.
* Examples: `section42Example_subproblem`, `section42Example_children`,
  `section42Example_erratum_witness`, `section41Market_ellisBnB_budget_two`,
  `section41Market_ellisBnB_budget_three`.

## Formalization Notes

In the Section 4.2 Example (`paper.tex`, lines 1156–1170), for
`t = (20,40,60,80,100)`, `f = 0.5`, `g = (3,2,3,2,3)`, `H = 8`, `n = ({2,5},{1},{3,4})` (0-indexed
`({1,4},{0},{2,3})`), the text reverses Eq. (8): eliminating `c_2` uses `(1-f_2)t_j` to give
`(30,40,50)` instead of `(40,60,80)`, and `c_5` then gives `(\bar t_3,\bar t_4) = (5,15)`,
`\gamma = 35` (`20 + 0.5*50 = 45`). Under Eq. (8), `\gamma = 60`, `\bar t_3 = 20`, `\bar t_4 = 30`,
preserving pivot `c_4` and `n_1 = ({2,4,5},{1},{3})`, `n_2 = ({2,5},{1,4},{3})`.
See `section42Example_*`.
-/

@[expose] public section

namespace Papers.arxiv_2205_01869

open MeasureTheory ProbabilityTheory

/-! ### 4. Branch-and-Bound Nodes, Subproblems, and LP Bounds -/
section BnBNodes
variable {m : ℕ}

/-- A branch-and-bound search node: a three-way partition `(\mathcal{I}, \mathcal{O},
\mathcal{N})` of `Finset.univ` satisfying `\sum_{j ∈ \mathcal{I}} g_j ≤ H`. -/
@[ext] structure BnBNode {m : ℕ} (g : Fin m → ℝ) (H : ℝ) where
  /-- Schools forced into the portfolio (`x_j = 1`). -/
  I : Finset (Fin m)
  /-- Schools excluded from the portfolio (`x_j = 0`). -/
  O : Finset (Fin m)
  /-- Negotiable (unfixed) schools. -/
  N : Finset (Fin m)
  /-- `I` and `O` are disjoint. -/
  disjoint_IO : Disjoint I O
  /-- `I` and `N` are disjoint. -/
  disjoint_IN : Disjoint I N
  /-- `O` and `N` are disjoint. -/
  disjoint_ON : Disjoint O N
  /-- `(I, O, N)` covers all schools. -/
  union_eq : I ∪ O ∪ N = Finset.univ
  /-- Budget feasibility of `I`. -/
  cost_le : ∑ j ∈ I, g j ≤ H

instance instDecidableEqBnBNode (g : Fin m → ℝ) (H : ℝ) : DecidableEq (BnBNode g H) :=
  fun a b ↦ decidable_of_iff (a.I = b.I ∧ a.O = b.O ∧ a.N = b.N)
    ⟨fun ⟨h1, h2, h3⟩ ↦ BnBNode.ext h1 h2 h3, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩
/-- Root node `n_0 = (∅, ∅, \mathcal{C})` when `0 ≤ H`. -/
def rootNode (g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : BnBNode g H where
  I := ∅; O := ∅; N := Finset.univ
  disjoint_IO := Finset.disjoint_empty_left _; disjoint_IN := Finset.disjoint_empty_left _
  disjoint_ON := Finset.disjoint_empty_left _; union_eq := by simp
  cost_le := by simpa using hH
/-- A node is a leaf iff its negotiable set `N` is empty. -/
def BnBNode.isLeaf {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H) : Prop := n.N = ∅
@[simp, grind =] theorem BnBNode.isLeaf_iff {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H) :
    n.isLeaf ↔ n.N = ∅ := Iff.rfl
instance instDecidablePredBnBNodeIsLeaf (g : Fin m → ℝ) (H : ℝ) :
    DecidablePred (BnBNode.isLeaf (g := g) (H := H)) :=
  fun n ↦ decidable_of_iff (n.N = ∅) (BnBNode.isLeaf_iff n).symm
/-- Residual budget `\bar H = H - \sum_{j ∈ \mathcal{I}} g_j`. -/
noncomputable def nodeResidualBudget (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) : ℝ :=
  H - ∑ j ∈ n.I, g j
theorem nodeResidualBudget_def (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    nodeResidualBudget g H n = H - ∑ j ∈ n.I, g j := rfl
theorem nodeResidualBudget_nonneg (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    0 ≤ nodeResidualBudget g H n := sub_nonneg.mpr n.cost_le
/-- Effective linear weights `f_j \bar t_j` restricted to negotiable schools `n.N`. -/
noncomputable def nodeLPWeights (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (j : Fin m) : ℝ := if j ∈ n.N then f j * elimSetUtility t f n.I j else 0
theorem nodeLPWeights_def (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (j : Fin m) : nodeLPWeights t f n j =
      if j ∈ n.N then f j * elimSetUtility t f n.I j else 0 := rfl
/-- Node integer NLP subproblem objective . -/
noncomputable def nodeSubproblemVal (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (x : Fin m → ℝ) : ℝ := elimGamma t f n.I +
  portfolioValVec (elimSetUtility t f n.I) f (fun j ↦ if j ∈ n.N then x j else 0)
theorem nodeSubproblemVal_def (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (x : Fin m → ℝ) : nodeSubproblemVal t f n x = elimGamma t f n.I +
      portfolioValVec (elimSetUtility t f n.I) f (fun j ↦ if j ∈ n.N then x j else 0) := rfl
/-- For `X ⊆ n.N` and `∀ j, f j ≤ 1`, `nodeSubproblemVal` at `1_X` equals `v(n.I ∪ X)`. -/
theorem nodeSubproblemVal_indicator_eq (t : Fin m → ℝ) {f : Fin m → ℝ} (hf : ∀ j, f j ≤ 1)
    {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H) {X : Finset (Fin m)} (hXN : X ⊆ n.N) :
    nodeSubproblemVal t f n (fun j ↦ if j ∈ X then 1 else 0) = portfolioVal 0 t f (n.I ∪ X) := by
  have hind : (fun j ↦ if j ∈ n.N then (if j ∈ X then (1 : ℝ) else 0) else 0) =
      fun j ↦ if j ∈ X then 1 else 0 := by
    ext j; by_cases hj : j ∈ X
    · simp [hj, hXN hj]
    · simp [hj]
  rw [nodeSubproblemVal_def, hind, portfolioValVec_indicator_eq, elimGamma_def,
    portfolioVal_union_elimSetUtility t hf (n.disjoint_IN.mono_right hXN)]
/-- Node LP relaxation objective `\gamma + \sum_{j ∈ \mathcal{N}} f_j \bar t_j x_j`. -/
noncomputable def nodeLPVal (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (x : Fin m → ℝ) : ℝ :=
  elimGamma t f n.I + ∑ j ∈ n.N, f j * elimSetUtility t f n.I j * x j
theorem nodeLPVal_def (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H)
    (x : Fin m → ℝ) : nodeLPVal t f n x =
      elimGamma t f n.I + ∑ j ∈ n.N, f j * elimSetUtility t f n.I j * x j := rfl
/-- Feasibility for : `x_j ∈ [0, 1]` on `n.N` and `∑ g_j x_j ≤ \bar H`. -/
def IsNodeLPFeasible (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (x : Fin m → ℝ) : Prop :=
  (∀ j ∈ n.N, 0 ≤ x j ∧ x j ≤ 1) ∧ ∑ j ∈ n.N, g j * x j ≤ nodeResidualBudget g H n
theorem isNodeLPFeasible_def (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (x : Fin m → ℝ) :
    IsNodeLPFeasible g H n x = ((∀ j ∈ n.N, 0 ≤ x j ∧ x j ≤ 1) ∧
      ∑ j ∈ n.N, g j * x j ≤ nodeResidualBudget g H n) := rfl
@[simp, grind =] theorem isNodeLPFeasible_iff (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H)
    (x : Fin m → ℝ) : IsNodeLPFeasible g H n x ↔ (∀ j ∈ n.N, 0 ≤ x j ∧ x j ≤ 1) ∧
      ∑ j ∈ n.N, g j * x j ≤ nodeResidualBudget g H n := Iff.rfl
/-- Optimal solution vector for , supported on `n.N`. -/
noncomputable def nodeLPOptVec (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (j : Fin m) : ℝ :=
  if j ∈ n.N then
    continuousKnapsackOpt (nodeLPWeights t f n) g (nodeResidualBudget g H n) j else 0
theorem nodeLPOptVec_def (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (j : Fin m) :
    nodeLPOptVec t f g H n j = if j ∈ n.N then
      continuousKnapsackOpt (nodeLPWeights t f n) g (nodeResidualBudget g H n) j else 0 := rfl
/-- Optimal objective value `v_{\mathrm{LP}}^*[n]` of . -/
noncomputable def nodeLPRelaxBound (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) : ℝ :=
  elimGamma t f n.I + lpObj (nodeLPWeights t f n)
    (continuousKnapsackOpt (nodeLPWeights t f n) g (nodeResidualBudget g H n))
theorem nodeLPRelaxBound_def (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    nodeLPRelaxBound t f g H n = elimGamma t f n.I + lpObj (nodeLPWeights t f n)
      (continuousKnapsackOpt (nodeLPWeights t f n) g (nodeResidualBudget g H n)) := rfl
/-- `nodeLPOptVec` is feasible for  when `∀ j, 0 < g j`. -/
theorem nodeLPOptVec_isNodeLPFeasible (t f : Fin m → ℝ) {g : Fin m → ℝ} (hg : ∀ j, 0 < g j)
    (H : ℝ) (n : BnBNode g H) : IsNodeLPFeasible g H n (nodeLPOptVec t f g H n) := by
  have hfeas := continuousKnapsackOpt_isLPFeasible (nodeLPWeights t f n) hg
    (nodeResidualBudget_nonneg g H n)
  refine ⟨fun j hj ↦ by simpa [nodeLPOptVec_def, hj] using hfeas.1 j, ?_⟩
  have heq : ∑ j ∈ n.N, g j * nodeLPOptVec t f g H n j =
      ∑ j ∈ n.N, g j * continuousKnapsackOpt (nodeLPWeights t f n) g
        (nodeResidualBudget g H n) j :=
    Finset.sum_congr rfl fun j hj ↦ by simp [nodeLPOptVec_def, hj]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ n.N) fun j _ _ ↦
    mul_nonneg (hg j).le (hfeas.1 j).1
  linarith [heq, hsub, hfeas.2]
/-- `nodeLPOptVec` achieves `nodeLPRelaxBound`. -/
theorem nodeLPVal_nodeLPOptVec (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    nodeLPVal t f n (nodeLPOptVec t f g H n) = nodeLPRelaxBound t f g H n := by
  rw [nodeLPVal_def, nodeLPRelaxBound_def, lpObj_def]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ n.N) (fun j _ hj ↦ by simp [nodeLPWeights_def, hj])]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [nodeLPWeights_def, nodeLPOptVec_def, hj]
/-- Exact LP optimality of `nodeLPRelaxBound` for . -/
theorem nodeLPVal_le_nodeLPRelaxBound {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (H : ℝ) (n : BnBNode g H)
    {x : Fin m → ℝ} (hx : IsNodeLPFeasible g H n x) :
    nodeLPVal t f n x ≤ nodeLPRelaxBound t f g H n := by
  let x' : Fin m → ℝ := fun j ↦ if j ∈ n.N then x j else 0
  have hx'_feas : IsLPFeasible g (nodeResidualBudget g H n) x' := ⟨fun j ↦
    if hj : j ∈ n.N then by simpa [x', hj] using hx.1 j hj else by simp [x', hj], by
      have hsum : ∑ j : Fin m, g j * x' j = ∑ j ∈ n.N, g j * x j := by
        rw [← Finset.sum_subset (Finset.subset_univ n.N) (fun j _ hj ↦ by simp [x', hj])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [x', hj]
      exact hsum.symm ▸ hx.2⟩
  have hw_nn : ∀ j, 0 ≤ nodeLPWeights t f n j := fun j ↦ by
    rw [nodeLPWeights_def]; split_ifs
    exacts [mul_nonneg (hf j).1 (elimSetUtility_nonneg ht (fun i ↦ (hf i).2) n.I j), le_rfl]
  have hopt := (continuousKnapsackOpt_isLPOptimal hw_nn hg (nodeResidualBudget_nonneg g H n)).2
    x' hx'_feas
  have heq : ∑ j ∈ n.N, f j * elimSetUtility t f n.I j * x j = lpObj (nodeLPWeights t f n) x' := by
    rw [lpObj_def, ← Finset.sum_subset (Finset.subset_univ n.N) (fun j _ hj ↦ by simp [x', hj])]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [x', nodeLPWeights_def, hj]
  rw [nodeLPVal_def, nodeLPRelaxBound_def, heq]; linarith
/-- Upper bound `portfolioVal 0 t f Y ≤ nodeLPRelaxBound t f g H n` on branch `n`. -/
theorem portfolioVal_le_nodeLPRelaxBound {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (H : ℝ) (n : BnBNode g H)
    {Y : Finset (Fin m)} (hIY : n.I ⊆ Y) (hYIN : Y ⊆ n.I ∪ n.N)
    (hY_feas : IsFeasiblePortfolio g H Y) : portfolioVal 0 t f Y ≤ nodeLPRelaxBound t f g H n := by
  let X := Y \ n.I; have hdisj : Disjoint n.I X := Finset.disjoint_sdiff
  have hun : n.I ∪ X = Y := Finset.union_sdiff_of_subset hIY
  have hXN : X ⊆ n.N := fun j hj ↦ (Finset.mem_union.mp (hYIN (Finset.mem_sdiff.mp hj).1)).elim
    (fun hI ↦ absurd hI (Finset.mem_sdiff.mp hj).2) id
  let x : Fin m → ℝ := fun j ↦ if j ∈ X then 1 else 0
  have hx_feas : IsNodeLPFeasible g H n x :=
    ⟨fun j _ ↦ by dsimp only [x]; split_ifs <;> norm_num, by
      have hsum_X : ∑ j ∈ n.N, g j * x j = ∑ j ∈ X, g j := by
        rw [← Finset.sum_subset hXN (fun j _ hj ↦ by simp [x, hj])]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [x, hj]
      have hsum_Y : ∑ j ∈ n.I, g j + ∑ j ∈ X, g j = ∑ j ∈ Y, g j := by
        rw [← Finset.sum_union hdisj, hun]
      rw [isFeasiblePortfolio_iff] at hY_feas; rw [hsum_X, nodeResidualBudget_def]; linarith⟩
  have hbound : portfolioVal 0 (elimSetUtility t f n.I) f X ≤
      ∑ j ∈ n.N, f j * elimSetUtility t f n.I j * x j :=
    (portfolioVal_le_sum hf (elimSetUtility_nonneg ht (fun j ↦ (hf j).2) n.I) X).trans_eq (by
      rw [← Finset.sum_subset hXN (fun j _ hj ↦ by simp [x, hj])]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [x, hj])
  rw [← hun, portfolioVal_union_elimSetUtility t (fun j ↦ (hf j).2) hdisj]
  linarith [nodeLPVal_le_nodeLPRelaxBound ht hf hg H n hx_feas, nodeLPVal_def t f n x,
    elimGamma_def t f n.I]
end BnBNodes

/-! ### 5. Branching, Algorithm 2, and Validity Theorem -/
section Algorithm2
variable {m : ℕ}

private lemma cand_sort_ne_nil {α : Type*} [LinearOrder α] {s : Finset α}
    (hs : s.Nonempty) : s.sort (· ≤ ·) ≠ [] := fun h ↦
  hs.ne_empty (Finset.card_eq_zero.mp (by rw [← s.length_sort (· ≤ ·), h]; rfl))
/-- Greedy branching pivot on `n`: school `j ∈ n.N` with `g j ≤ \bar H` maximizing
`f j * \bar t_j / g j`, breaking ties by index order via `Finset.sort`. -/
noncomputable def bnbPivot (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H)
    (hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty) : Fin m :=
  let cand := n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)
  let ratio : Fin m → ℝ := fun j ↦ f j * elimSetUtility t f n.I j / g j
  let hne : cand.sort (· ≤ ·) ≠ [] := fun h ↦
    hc.ne_empty (Finset.card_eq_zero.mp (by rw [← cand.length_sort (· ≤ ·), h]; rfl))
  (cand.sort (· ≤ ·)).tail.foldl (fun best j ↦ if ratio best < ratio j then j else best)
    ((cand.sort (· ≤ ·)).head hne)
private lemma foldl_max_spec {α : Type*} (score : α → ℝ) (init : α) (xs : List α) :
    let res := xs.foldl (fun best x ↦ if score best < score x then x else best) init
    (res = init ∨ res ∈ xs) ∧ score init ≤ score res ∧ ∀ x ∈ xs, score x ≤ score res := by
  induction xs generalizing init with
  | nil => simp
  | @cons y ys ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨hmem, hle_next, hforall⟩ := ih (if score init < score y then y else init)
    have hinit : score init ≤ score (if score init < score y then y else init) := by
      split_ifs <;> linarith
    refine ⟨hmem.elim (fun h ↦ by rw [h]; split_ifs; exacts [Or.inr List.mem_cons_self, Or.inl rfl])
      (fun h ↦ Or.inr (List.mem_cons_of_mem y h)), hinit.trans hle_next, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxs
    · by_cases hlt : score init < score x
      · simp only [hlt, ↓reduceIte] at hle_next ⊢; exact hle_next
      · simp only [hlt, ↓reduceIte] at hle_next ⊢; exact (not_lt.mp hlt).trans hle_next
    · exact hforall x hxs
/-- `bnbPivot` belongs to `n.N.filter (fun j ↦ g j ≤ \bar H)`. -/
theorem bnbPivot_mem (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H)
    (hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty) :
    bnbPivot t f g H n hc ∈ n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n) := by
  rw [bnbPivot]; dsimp only; set cand := n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)
  have hne := cand_sort_ne_nil hc
  have hmem := (foldl_max_spec (fun j ↦ f j * elimSetUtility t f n.I j / g j)
    ((cand.sort (· ≤ ·)).head hne) (cand.sort (· ≤ ·)).tail).1.elim
    (fun h ↦ by rw [h]; exact List.mem_cons_self) (List.mem_cons_of_mem _)
  rw [List.cons_head_tail hne] at hmem; simpa [cand] using hmem
/-- `bnbPivot` maximizes `f j * \bar t_j / g j` among all `j ∈ n.N` with `g j ≤ \bar H`. -/
theorem bnbPivot_ratio_max (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H)
    (hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty) {j : Fin m}
    (hj : j ∈ n.N.filter (fun i ↦ g i ≤ nodeResidualBudget g H n)) :
    f j * elimSetUtility t f n.I j / g j ≤
      f (bnbPivot t f g H n hc) * elimSetUtility t f n.I (bnbPivot t f g H n hc) /
        g (bnbPivot t f g H n hc) := by
  rw [bnbPivot]; dsimp only; set cand := n.N.filter (fun i ↦ g i ≤ nodeResidualBudget g H n)
  have hne := cand_sort_ne_nil hc
  have hspec := foldl_max_spec (fun i ↦ f i * elimSetUtility t f n.I i / g i)
    ((cand.sort (· ≤ ·)).head hne) (cand.sort (· ≤ ·)).tail
  have hj_sort : j ∈ (cand.sort (· ≤ ·)).head hne :: (cand.sort (· ≤ ·)).tail := by
    rw [List.cons_head_tail hne]; simpa [cand] using hj
  exact (List.mem_cons.mp hj_sort).elim (· ▸ hspec.2.1) (hspec.2.2 j)
/-- Left branch child moving `j ∈ n.N` (with `g j ≤ \bar H`) into `n.I`. -/
def bnbChildIn (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (j : Fin m)
    (hjN : j ∈ n.N) (hjg : g j ≤ nodeResidualBudget g H n) : BnBNode g H where
  I := insert j n.I; O := n.O; N := n.N.erase j
  disjoint_IO := Finset.disjoint_insert_left.mpr
    ⟨fun hjO ↦ Finset.disjoint_right.mp n.disjoint_ON hjN hjO, n.disjoint_IO⟩
  disjoint_IN := Finset.disjoint_insert_left.mpr
    ⟨Finset.notMem_erase _ _, n.disjoint_IN.mono_right (Finset.erase_subset _ _)⟩
  disjoint_ON := n.disjoint_ON.mono_right (Finset.erase_subset _ _)
  union_eq := by
    have heq := n.union_eq; ext i; simp only [Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_univ, iff_true]; exact if hij : i = j then
      Or.inl (Or.inl (Or.inl hij)) else (Finset.mem_union.mp (heq ▸ Finset.mem_univ i)).elim
        (fun h ↦ Or.inl ((Finset.mem_union.mp h).elim (Or.inl ∘ Or.inr) Or.inr))
        (fun h ↦ Or.inr ⟨hij, h⟩)
  cost_le := by
    rw [Finset.sum_insert (fun hjI ↦ Finset.disjoint_left.mp n.disjoint_IN hjI hjN)]
    linarith [nodeResidualBudget_def g H n]
/-- Right branch child moving `j ∈ n.N` into `n.O`. -/
def bnbChildOut (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) (j : Fin m)
    (hjN : j ∈ n.N) : BnBNode g H where
  I := n.I; O := insert j n.O; N := n.N.erase j
  disjoint_IO := Finset.disjoint_insert_right.mpr
    ⟨fun hjI ↦ Finset.disjoint_left.mp n.disjoint_IN hjI hjN, n.disjoint_IO⟩
  disjoint_IN := n.disjoint_IN.mono_right (Finset.erase_subset _ _)
  disjoint_ON := Finset.disjoint_insert_left.mpr
    ⟨Finset.notMem_erase _ _, n.disjoint_ON.mono_right (Finset.erase_subset _ _)⟩
  union_eq := by
    have heq := n.union_eq; ext i; simp only [Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase, Finset.mem_univ, iff_true]; exact if hij : i = j then
      Or.inl (Or.inr (Or.inl hij)) else (Finset.mem_union.mp (heq ▸ Finset.mem_univ i)).elim
        (fun h ↦ Or.inl ((Finset.mem_union.mp h).elim Or.inl (Or.inr ∘ Or.inr)))
        (fun h ↦ Or.inr ⟨hij, h⟩)
  cost_le := n.cost_le
/-- Sole leaf child when every `j ∈ n.N` exceeds `\bar H`, moving `n.N` to `n.O`. -/
def bnbChildFathomAll (g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) : BnBNode g H where
  I := n.I; O := n.O ∪ n.N; N := ∅; disjoint_IO := Finset.disjoint_union_right.mpr
    ⟨n.disjoint_IO, n.disjoint_IN⟩; disjoint_IN := Finset.disjoint_empty_right _
  disjoint_ON := Finset.disjoint_empty_right _
  union_eq := by rw [Finset.union_empty, ← Finset.union_assoc, n.union_eq]
  cost_le := n.cost_le
/-- Children generated from node `n` in Algorithm 2: `[]` if `n.N = ∅`; `[n_in, n_out]`
branching on `bnbPivot` if some `j ∈ n.N` has `g j ≤ \bar H`; `[n_leaf]` otherwise. -/
noncomputable def bnbChildren (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    List (BnBNode g H) :=
  if n.N = ∅ then []
  else if hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty then
    let j := bnbPivot t f g H n hc; have hj := Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)
    [bnbChildIn g H n j hj.1 hj.2, bnbChildOut g H n j hj.1]
  else [bnbChildFathomAll g H n]
theorem bnbChildren_def (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    bnbChildren t f g H n = if n.N = ∅ then []
      else if hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty then
        let j := bnbPivot t f g H n hc; have hj := Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)
        [bnbChildIn g H n j hj.1 hj.2, bnbChildOut g H n j hj.1]
      else [bnbChildFathomAll g H n] := rfl
/-- Every node has at most two children. -/
theorem bnbChildren_length_le_two (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    (bnbChildren t f g H n).length ≤ 2 := by rw [bnbChildren_def]; split_ifs <;> simp
private lemma bnbChild_subsets {t f g : Fin m → ℝ} {H : ℝ} {n n' : BnBNode g H}
    (hn' : n' ∈ bnbChildren t f g H n) :
    n.I ⊆ n'.I ∧ n.O ⊆ n'.O ∧ n'.N ⊆ n.N ∧ n'.N.card < n.N.card := by
  rw [bnbChildren_def] at hn'; split_ifs at hn' with hN hc
  · simp at hn'
  · have hj := (Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)).1
    rcases List.mem_cons.mp hn' with rfl | hrest
    · exact ⟨Finset.subset_insert _ _, le_rfl, Finset.erase_subset _ _,
        Finset.card_erase_lt_of_mem hj⟩
    · rcases List.mem_singleton.mp hrest with rfl
      exact ⟨le_rfl, Finset.subset_insert _ _, Finset.erase_subset _ _,
        Finset.card_erase_lt_of_mem hj⟩
  · rcases List.mem_singleton.mp hn' with rfl
    exact ⟨le_rfl, Finset.subset_union_left, Finset.empty_subset _,
      Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN)⟩
/-- Monotonicity of `nodeLPRelaxBound`: every child's LP bound is at most its parent's. -/
theorem nodeLPRelaxBound_child_le {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (H : ℝ) {n n' : BnBNode g H}
    (hn' : n' ∈ bnbChildren t f g H n) :
    nodeLPRelaxBound t f g H n' ≤ nodeLPRelaxBound t f g H n := by
  rw [← nodeLPVal_nodeLPOptVec t f g H n']
  let x' := nodeLPOptVec t f g H n'; have hx'_feas := nodeLPOptVec_isNodeLPFeasible t f hg H n'
  rw [bnbChildren_def] at hn'; split_ifs at hn' with hN hc
  · simp at hn'
  · set j := bnbPivot t f g H n hc; have hj := Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)
    have hsplit : n.N = insert j (n.N.erase j) := (Finset.insert_erase hj.1).symm
    rcases List.mem_cons.mp hn' with rfl | hrest
    · let y : Fin m → ℝ := fun i ↦ if i = j then 1 else x' i
      have hjI : j ∉ n.I := fun h ↦ Finset.disjoint_left.mp n.disjoint_IN h hj.1
      have hsum_er : ∑ i ∈ n.N.erase j, g i * y i = ∑ i ∈ n.N.erase j, g i * x' i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [y, (Finset.mem_erase.mp hi).1]
      have hy_feas : IsNodeLPFeasible g H n y := ⟨fun i hi ↦ if hij : i = j then by simp [y, hij]
        else by simpa [y, hij] using hx'_feas.1 i (Finset.mem_erase.mpr ⟨hij, hi⟩), by
        rw [hsplit, Finset.sum_insert (Finset.notMem_erase j n.N), hsum_er]
        have hbud : nodeResidualBudget g H (bnbChildIn g H n j hj.1 hj.2) =
            nodeResidualBudget g H n - g j := by
          simp [nodeResidualBudget_def, bnbChildIn, Finset.sum_insert hjI]; ring
        have h1 : ∑ i ∈ n.N.erase j, g i * x' i ≤ nodeResidualBudget g H n - g j :=
          hbud ▸ hx'_feas.2
        simp only [y, ↓reduceIte, mul_one]; linarith⟩
      have hle_sum : ∑ i ∈ n.N.erase j, f i * elimSetUtility t f (insert j n.I) i * x' i ≤
          ∑ i ∈ n.N.erase j, f i * elimSetUtility t f n.I i * y i := Finset.sum_le_sum fun i hi ↦ by
        have hutil : elimSetUtility t f (insert j n.I) i ≤ elimSetUtility t f n.I i := by
          rw [elimSetUtility_insert t (fun a ↦ (hf a).2) hjI i]
          exact elimUtility_le_self (elimSetUtility_nonneg ht (fun a ↦ (hf a).2) n.I j)
            (hf j).1 (elimSetUtility_nonneg ht (fun a ↦ (hf a).2) n.I i)
        simp only [y, (Finset.mem_erase.mp hi).1, ↓reduceIte]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hutil (hf i).1)
          (hx'_feas.1 i hi).1
      have hnode_le : nodeLPVal t f (bnbChildIn g H n j hj.1 hj.2) x' ≤ nodeLPVal t f n y := by
        rw [nodeLPVal_def]; change elimGamma t f (insert j n.I) +
          ∑ i ∈ n.N.erase j, f i * elimSetUtility t f (insert j n.I) i * x' i ≤ nodeLPVal t f n y
        rw [elimGamma_insert t (fun i ↦ (hf i).2) hjI, nodeLPVal_def]; conv_rhs => rw [hsplit]
        rw [Finset.sum_insert (Finset.notMem_erase j n.N)]; simp only [y, ↓reduceIte, mul_one]
        linarith
      exact hnode_le.trans (nodeLPVal_le_nodeLPRelaxBound ht hf hg H n hy_feas)
    · rcases List.mem_singleton.mp hrest with rfl
      let y : Fin m → ℝ := fun i ↦ if i ∈ n.N.erase j then x' i else 0
      have hsub : n.N.erase j ⊆ n.N := Finset.erase_subset _ _
      have hy_feas : IsNodeLPFeasible g H n y := ⟨fun i _ ↦
        if hi' : i ∈ n.N.erase j then by simp only [y, hi', ↓reduceIte]; exact hx'_feas.1 i hi'
        else by simp only [y, hi', ↓reduceIte]; exact ⟨le_rfl, zero_le_one⟩, by
        have hsum_er : ∑ i ∈ n.N, g i * y i = ∑ i ∈ n.N.erase j, g i * x' i := by
          rw [← Finset.sum_subset hsub (fun i _ hi ↦ by simp only [y, hi, ↓reduceIte, mul_zero])]
          exact Finset.sum_congr rfl fun i hi ↦ by simp only [y, hi, ↓reduceIte]
        exact hsum_er ▸ hx'_feas.2⟩
      have heq_val : nodeLPVal t f (bnbChildOut g H n j hj.1) x' = nodeLPVal t f n y := by
        rw [nodeLPVal_def, nodeLPVal_def,
          ← Finset.sum_subset hsub (fun i _ hi ↦ by simp only [y, hi, ↓reduceIte, mul_zero])]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by simp only [bnbChildOut, y, hi, ↓reduceIte]
      exact heq_val ▸ nodeLPVal_le_nodeLPRelaxBound ht hf hg H n hy_feas
  · rcases List.mem_singleton.mp hn' with rfl
    exact (by simp [nodeLPVal_def, bnbChildFathomAll] :
      nodeLPVal t f (bnbChildFathomAll g H n) x' = nodeLPVal t f n 0) ▸
      nodeLPVal_le_nodeLPRelaxBound ht hf hg H n ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
        by simp [nodeResidualBudget_nonneg]⟩
/-- Path trace `n →* dst` in the branch-and-bound tree. -/
inductive BnBTrace {m : ℕ} (t f g : Fin m → ℝ) (H : ℝ) :
    BnBNode g H → BnBNode g H → List (BnBNode g H) → Prop
  | refl (n : BnBNode g H) : BnBTrace t f g H n n [n]
  | step {n mid dst : BnBNode g H} {p : List (BnBNode g H)} :
      mid ∈ bnbChildren t f g H n → BnBTrace t f g H mid dst p → BnBTrace t f g H n dst (n :: p)
private lemma bnbTrace_monotone {t f g : Fin m → ℝ} {H : ℝ} {src dst : BnBNode g H}
    {p : List (BnBNode g H)} (htr : BnBTrace t f g H src dst p) :
    src.I ⊆ dst.I ∧ src.O ⊆ dst.O ∧ dst.N ⊆ src.N ∧ dst.N.card ≤ src.N.card := by
  induction htr with
  | refl _ => exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | step hmid _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := bnbChild_subsets hmid
    exact ⟨h1.trans ih.1, h2.trans ih.2.1, ih.2.2.1.trans h3, ih.2.2.2.trans h4.le⟩
private lemma bnbNode_N_eq {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H) :
    n.N = Finset.univ \ (n.I ∪ n.O) := by
  ext i; have hu := n.union_eq ▸ Finset.mem_univ i
  have hd1 := Finset.disjoint_left.mp n.disjoint_IN
  have hd2 := Finset.disjoint_left.mp n.disjoint_ON
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
  exact ⟨fun hi ↦ ⟨fun h ↦ hd1 h hi, fun h ↦ hd2 h hi⟩, fun ⟨h1, h2⟩ ↦
    (Finset.mem_union.mp hu).elim (fun hIO ↦ absurd hIO (by simp [h1, h2])) id⟩
private lemma bnbChildren_disjoint_diff {t f g : Fin m → ℝ} {H : ℝ} {n c₁ c₂ : BnBNode g H}
    (hc₁ : c₁ ∈ bnbChildren t f g H n) (hc₂ : c₂ ∈ bnbChildren t f g H n) (hne : c₁ ≠ c₂) :
    ∃ j : Fin m, (j ∈ c₁.I ∧ j ∈ c₂.O) ∨ (j ∈ c₂.I ∧ j ∈ c₁.O) := by
  rw [bnbChildren_def] at hc₁ hc₂; split_ifs at hc₁ hc₂ with hN hc
  · simp at hc₁
  · set j := bnbPivot t f g H n hc
    rcases List.mem_cons.mp hc₁ with rfl | h1 <;> rcases List.mem_cons.mp hc₂ with rfl | h2
    · exact absurd rfl hne
    · exact List.mem_singleton.mp h2 ▸ ⟨j, Or.inl ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_self _ _⟩⟩
    · exact List.mem_singleton.mp h1 ▸ ⟨j, Or.inr ⟨Finset.mem_insert_self _ _,
        Finset.mem_insert_self _ _⟩⟩
    · rcases List.mem_singleton.mp h1 with rfl; rcases List.mem_singleton.mp h2 with rfl
      exact absurd rfl hne
  · rcases List.mem_singleton.mp hc₁ with rfl; rcases List.mem_singleton.mp hc₂ with rfl
    exact absurd rfl hne
private lemma bnbTrace_unique_from {t f g : Fin m → ℝ} {H : ℝ} {src dst₁ dst₂ : BnBNode g H}
    {p₁ p₂ : List (BnBNode g H)} (htr₁ : BnBTrace t f g H src dst₁ p₁)
    (htr₂ : BnBTrace t f g H src dst₂ p₂) (hI : dst₁.I = dst₂.I) (hO : dst₁.O = dst₂.O) :
    p₁ = p₂ := by
  induction htr₁ generalizing dst₂ p₂ with
  | refl n => cases htr₂ with
    | refl => rfl
    | step hmid htr' =>
      have hcard := (bnbTrace_monotone htr').2.2.2.trans_lt (bnbChild_subsets hmid).2.2.2
      rw [show dst₂.N = n.N from by rw [bnbNode_N_eq dst₂, bnbNode_N_eq n, hI, hO]] at hcard; omega
  | @step n mid₁ dst₁ q₁ hmid₁ htr₁' ih => cases htr₂ with
    | refl =>
      have hcard := (bnbTrace_monotone htr₁').2.2.2.trans_lt (bnbChild_subsets hmid₁).2.2.2
      rw [show dst₁.N = n.N from by rw [bnbNode_N_eq dst₁, bnbNode_N_eq n, ← hI, ← hO]] at hcard
      omega
    | @step _ mid₂ _ q₂ hmid₂ htr₂' =>
      by_cases heq : mid₁ = mid₂
      · subst heq; congr 1; exact ih htr₂' hI hO
      · obtain ⟨j, hj⟩ := bnbChildren_disjoint_diff hmid₁ hmid₂ heq
        have hm₁ := bnbTrace_monotone htr₁'; have hm₂ := bnbTrace_monotone htr₂'
        rcases hj with ⟨hjI, hjO⟩ | ⟨hjI, hjO⟩
        · exact absurd (hO ▸ hm₂.2.1 hjO) (Finset.disjoint_left.mp dst₁.disjoint_IO (hm₁.1 hjI))
        · exact absurd (hI ▸ hm₂.1 hjI) (Finset.disjoint_right.mp dst₁.disjoint_IO (hm₁.2.1 hjO))
/-- **Distinct-node / no-duplicate-partition theorem (LCA proof)**: two lineages from the root
reaching the same partition `(I, O, N)` must be the identical path. -/
theorem bnb_no_duplicate_partition (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H)
    {n₁ n₂ : BnBNode g H} {p₁ p₂ : List (BnBNode g H)}
    (htr₁ : BnBTrace t f g H (rootNode g H hH) n₁ p₁)
    (htr₂ : BnBTrace t f g H (rootNode g H hH) n₂ p₂) (hpart : n₁.I = n₂.I ∧ n₁.O = n₂.O) :
    p₁ = p₂ := bnbTrace_unique_from htr₁ htr₂ hpart.1 hpart.2
/-- State of Algorithm 2: candidate list `\mathfrak{T}`, lower bound `L`,
and best incumbent portfolio `\mathcal{X}`. -/
structure BnBState {m : ℕ} (g : Fin m → ℝ) (H : ℝ) where
  /-- Active candidate nodes `\mathfrak{T}`. -/
  candidates : List (BnBNode g H)
  /-- Best portfolio value `L` found so far. -/
  lowerBound : ℝ
  /-- Best feasible portfolio `\mathcal{X}` found so far. -/
  bestPortfolio : Finset (Fin m)
/-- Selects `n ∈ c :: cs` maximizing `score n`. -/
noncomputable def selectBestNode {α : Type*} (score : α → ℝ) (c : α) (cs : List α) : α :=
  cs.foldl (fun best n ↦ if score best < score n then n else best) c
private lemma selectBestNode_mem {α : Type*} (score : α → ℝ) (c : α) (cs : List α) :
    selectBestNode score c cs ∈ c :: cs := by
  rw [selectBestNode]
  exact (foldl_max_spec score c cs).1.elim (fun h ↦ by rw [h]; exact List.mem_cons_self)
    (List.mem_cons_of_mem _)
/-- Child-processing step in Algorithm 2. -/
noncomputable def bnbStepChild (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ} (boundN : ℝ)
    (acc : List (BnBNode g H) × ℝ × Finset (Fin m)) (n' : BnBNode g H) :
    List (BnBNode g H) × ℝ × Finset (Fin m) :=
  let valI := portfolioVal 0 t f n'.I
  let L' := if acc.2.1 < valI then valI else acc.2.1
  let X' := if acc.2.1 < valI then n'.I else acc.2.2
  (if boundN > L' ∧ ¬ n'.isLeaf then acc.1 ++ [n'] else acc.1, L', X')
/-- Single iteration of Algorithm 2. -/
noncomputable def bnbStep (t f g : Fin m → ℝ) (H : ℝ) (st : BnBState g H) : BnBState g H :=
  match st.candidates with
  | [] => st
  | c :: cs =>
    let n := selectBestNode (nodeLPRelaxBound t f g H) c cs
    let res := (bnbChildren t f g H n).foldl (bnbStepChild t f (nodeLPRelaxBound t f g H n))
      ((c :: cs).erase n, st.lowerBound, st.bestPortfolio)
    ⟨res.1.filter (fun n'' ↦ ¬ (res.2.1 > nodeLPRelaxBound t f g H n'')), res.2.1, res.2.2⟩
/-- Initial state of Algorithm 2. -/
def ellisBnBInit (g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : BnBState g H := ⟨[rootNode g H hH], 0, ∅⟩
/-- Bounded loop executing at most `fuel` iterations of `bnbStep`. -/
noncomputable def ellisBnBLoop (t f g : Fin m → ℝ) (H : ℝ) : ℕ → BnBState g H → BnBState g H
  | 0, st => st
  | fuel + 1, st =>
    if st.candidates = [] then st else ellisBnBLoop t f g H fuel (bnbStep t f g H st)
/-- **Algorithm 2**: runs `ellisBnBLoop` with fuel `2 ^ (m + 1)` from
`ellisBnBInit` and returns the optimal portfolio `\mathcal{X}`. -/
noncomputable def ellisBnB (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : Finset (Fin m) :=
  (ellisBnBLoop t f g H (2 ^ (m + 1)) (ellisBnBInit g H hH)).bestPortfolio
theorem ellisBnB_def (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : ellisBnB t f g H hH =
    (ellisBnBLoop t f g H (2 ^ (m + 1)) (ellisBnBInit g H hH)).bestPortfolio := rfl
/-- Objective value `L` returned by Algorithm 2. -/
noncomputable def ellisBnBVal (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : ℝ :=
  (ellisBnBLoop t f g H (2 ^ (m + 1)) (ellisBnBInit g H hH)).lowerBound
theorem ellisBnBVal_def (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) : ellisBnBVal t f g H hH =
    (ellisBnBLoop t f g H (2 ^ (m + 1)) (ellisBnBInit g H hH)).lowerBound := rfl
/-- Potential function `\sum_{n ∈ \mathfrak{T}} (2^{|n.N| + 1} - 1)` for `O(2^m)` termination. -/
def bnbStateWeight {g : Fin m → ℝ} {H : ℝ} (st : BnBState g H) : ℕ :=
  (st.candidates.map (fun n ↦ 2 ^ (n.N.card + 1) - 1)).sum
private lemma nodeWeight_pos {g : Fin m → ℝ} {H : ℝ} (n : BnBNode g H) :
    1 ≤ 2 ^ (n.N.card + 1) - 1 := by
  have h : 2 ≤ 2 ^ (n.N.card + 1) :=
    (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _)
  omega
private lemma foldl_bnbStepChild_weight_le (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ}
    (boundN : ℝ) (cs : List (BnBNode g H)) (acc : List (BnBNode g H) × ℝ × Finset (Fin m)) :
    ((cs.foldl (bnbStepChild t f boundN) acc).1.map (fun u ↦ 2 ^ (u.N.card + 1) - 1)).sum ≤
      (acc.1.map (fun u ↦ 2 ^ (u.N.card + 1) - 1)).sum +
        (cs.map (fun u ↦ 2 ^ (u.N.card + 1) - 1)).sum := by
  induction cs generalizing acc with
  | nil => simp
  | @cons n' rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]; refine (ih _).trans ?_
    dsimp only [bnbStepChild]; by_cases hL : acc.2.1 < portfolioVal 0 t f n'.I <;>
      simp only [hL, ↓reduceIte] <;> split_ifs <;> simp <;> omega
private lemma list_sum_map_filter_le {α : Type*} (w : α → ℕ) (p : α → Bool) (l : List α) :
    ((l.filter p).map w).sum ≤ (l.map w).sum := by
  induction l with
  | nil => simp
  | @cons a as ih =>
    simp only [List.filter_cons]; cases p a
    exacts [by simpa using ih.trans (Nat.le_add_left _ (w a)),
      by simpa using Nat.add_le_add_left ih (w a)]
private lemma list_sum_map_erase_add {α : Type*} [DecidableEq α] (w : α → ℕ) {a : α}
    {l : List α} (ha : a ∈ l) : ((l.erase a).map w).sum + w a = (l.map w).sum := by
  induction l with
  | nil => simp at ha
  | @cons x xs ih =>
    rw [List.erase_cons]; by_cases hxa : x = a
    · subst hxa; simp [Nat.add_comm]
    · simp only [beq_iff_eq, hxa, ↓reduceIte, List.map_cons, List.sum_cons]
      have := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hxa)); omega
private lemma bnbChildren_weight_lt (t f g : Fin m → ℝ) (H : ℝ) (n : BnBNode g H) :
    ((bnbChildren t f g H n).map (fun u ↦ 2 ^ (u.N.card + 1) - 1)).sum + 1 ≤
      2 ^ (n.N.card + 1) - 1 := by
  rw [bnbChildren_def]; split_ifs with hN hc
  · simpa using nodeWeight_pos n
  · set j := bnbPivot t f g H n hc
    have hcard : (n.N.erase j).card + 1 = n.N.card :=
      Finset.card_erase_add_one (Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)).1
    have hpow : 1 ≤ 2 ^ (n.N.erase j).card := Nat.one_le_pow _ _ (by norm_num)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (2 ^ ((n.N.erase j).card + 1) - 1) + (2 ^ ((n.N.erase j).card + 1) - 1) + 1 ≤ _
    rw [← hcard, Nat.pow_succ]; omega
  · have hpos : 1 ≤ n.N.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hN)
    have hpow : 4 ≤ 2 ^ (n.N.card + 1) :=
      (show 4 = 2 ^ 2 from rfl) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    change (2 ^ (0 + 1) - 1) + 1 ≤ 2 ^ (n.N.card + 1) - 1; omega
private lemma bnbStep_weight_lt (t f g : Fin m → ℝ) (H : ℝ) {st : BnBState g H}
    (hne : st.candidates ≠ []) : bnbStateWeight (bnbStep t f g H st) + 1 ≤ bnbStateWeight st := by
  cases hcand : st.candidates with
  | nil => exact absurd hcand hne
  | cons c cs =>
    rw [bnbStateWeight, bnbStep, hcand]; dsimp only
    let w : BnBNode g H → ℕ := fun u ↦ 2 ^ (u.N.card + 1) - 1
    let n := selectBestNode (nodeLPRelaxBound t f g H) c cs
    let res := (bnbChildren t f g H n).foldl (bnbStepChild t f (nodeLPRelaxBound t f g H n))
      ((c :: cs).erase n, st.lowerBound, st.bestPortfolio)
    have hfilt := list_sum_map_filter_le w
      (fun n'' ↦ decide (¬ (res.2.1 > nodeLPRelaxBound t f g H n''))) res.1
    have hproc := foldl_bnbStepChild_weight_le t f (nodeLPRelaxBound t f g H n)
      (bnbChildren t f g H n) ((c :: cs).erase n, st.lowerBound, st.bestPortfolio)
    have hchild := bnbChildren_weight_lt t f g H n
    have herase := list_sum_map_erase_add w (selectBestNode_mem (nodeLPRelaxBound t f g H) c cs)
    calc (List.map w (res.1.filter (fun n'' ↦ decide ¬res.2.1 >
            nodeLPRelaxBound t f g H n''))).sum + 1
        ≤ (res.1.map w).sum + 1 := Nat.add_le_add_right hfilt 1
      _ ≤ (((c :: cs).erase n).map w).sum + ((bnbChildren t f g H n).map w).sum + 1 :=
          Nat.add_le_add_right hproc 1
      _ ≤ (((c :: cs).erase n).map w).sum + w n := by dsimp only [w] at *; omega
      _ = bnbStateWeight st := by rw [bnbStateWeight, hcand]; exact herase
/-- **Termination within `≤ 2^(m + 1)` iterations (`O(2^m)` bound)**: `ellisBnBLoop`
exhausts the candidate list `\mathfrak{T}` within `2^(m + 1)` steps. -/
theorem ellisBnB_terminates (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) :
    (ellisBnBLoop t f g H (2 ^ (m + 1)) (ellisBnBInit g H hH)).candidates = [] := by
  have hgen : ∀ (k : ℕ) (st : BnBState g H), bnbStateWeight st ≤ k →
      (ellisBnBLoop t f g H k st).candidates = [] := fun k ↦ by
    induction k with
    | zero => intro st hw; by_contra hne; cases hc : st.candidates with
      | nil => exact hne hc
      | cons a _ =>
        have hpos : 1 ≤ bnbStateWeight st := (nodeWeight_pos a).trans (by simp [bnbStateWeight, hc])
        omega
    | succ k ih =>
      intro st hw; rw [ellisBnBLoop]; split_ifs with hc
      · exact hc
      · exact ih _ (by have := bnbStep_weight_lt t f g H hc; omega)
  exact hgen _ _ (by simp [bnbStateWeight, ellisBnBInit, rootNode])
private def IsBnBHistory (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (T seen : List (BnBNode g H)) : Prop :=
  T.Nodup ∧ seen.Nodup ∧ (∀ x ∈ T, x ∉ seen) ∧
    (∀ u ∈ T ++ seen, ∃ p, BnBTrace t f g H (rootNode g H hH) u p) ∧
    (∀ u ∈ T ++ seen, u = rootNode g H hH ∨
      ∃ par ∈ seen, ∃ q, BnBTrace t f g H (rootNode g H hH) par q ∧ u ∈ bnbChildren t f g H par)
private lemma bnbTrace_append_step {t f g : Fin m → ℝ} {H : ℝ} {src n n' : BnBNode g H}
    {p : List (BnBNode g H)} (htr : BnBTrace t f g H src n p) (hstep : n' ∈ bnbChildren t f g H n) :
    BnBTrace t f g H src n' (p ++ [n']) := by
  induction htr with
  | refl _ => exact BnBTrace.step hstep (BnBTrace.refl _)
  | step hmid _ ih => exact BnBTrace.step hmid (ih hstep)
private lemma bnbTrace_getLast {t f g : Fin m → ℝ} {H : ℝ} {a b : BnBNode g H}
    {l : List (BnBNode g H)} (hl : BnBTrace t f g H a b l) : l.getLast? = some b := by
  induction hl with
  | refl => simp
  | step _ hl' ih =>
    have hne : ∀ {x y : BnBNode g H} {q : List (BnBNode g H)}, BnBTrace t f g H x y q → q ≠ [] :=
      fun h ↦ by cases h <;> simp
    simp [List.getLast?_cons_of_ne_nil (hne hl'), ih]
private lemma nodup_notMem_erase {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hl : l.Nodup) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | @cons x xs ih =>
    rw [List.erase_cons]; by_cases hxa : x = a
    · subst hxa; simpa using (List.nodup_cons.mp hl).1
    · simp only [beq_iff_eq, hxa, ↓reduceIte, List.mem_cons]
      exact fun h ↦ h.elim (Ne.symm hxa) (ih (List.nodup_cons.mp hl).2)
private lemma foldl_bnbStepChild_mem_and_nodup (t f : Fin m → ℝ) {g : Fin m → ℝ} {H : ℝ}
    (boundN : ℝ) (cs : List (BnBNode g H)) (acc : List (BnBNode g H) × ℝ × Finset (Fin m))
    (hT : acc.1.Nodup) (hcs : cs.Nodup) (hfresh : ∀ c ∈ cs, c ∉ acc.1) :
    let res := cs.foldl (bnbStepChild t f boundN) acc
    res.1.Nodup ∧ (∀ u ∈ res.1, u ∈ acc.1 ∨ u ∈ cs) ∧ (∀ u ∈ acc.1, u ∈ res.1) := by
  induction cs generalizing acc with
  | nil => exact ⟨hT, fun _ h ↦ Or.inl h, fun _ h ↦ h⟩
  | @cons c rest ih =>
    simp only [List.foldl_cons, bnbStepChild]
    have hrest_nd := (List.nodup_cons.mp hcs).2; have hc_not := (List.nodup_cons.mp hcs).1
    set L' := if acc.2.1 < portfolioVal 0 t f c.I then portfolioVal 0 t f c.I else acc.2.1
    set X' := if acc.2.1 < portfolioVal 0 t f c.I then c.I else acc.2.2
    by_cases hpush : boundN > L' ∧ ¬ c.isLeaf
    · simp only [hpush]
      have hnd' : (acc.1 ++ [c]).Nodup := List.nodup_append.mpr ⟨hT, List.nodup_singleton _,
        fun x hx y hy hxy ↦ (hfresh c List.mem_cons_self)
          (by simp only [List.mem_singleton] at hy; subst hy hxy; exact hx)⟩
      obtain ⟨hnd, hsub, hkeep⟩ := ih (acc.1 ++ [c], L', X') hnd' hrest_nd fun d hd hm ↦
        (List.mem_append.mp hm).elim (fun hdT ↦ hfresh d (List.mem_cons_of_mem c hd) hdT)
          (fun hdc ↦ hc_not (List.mem_singleton.mp hdc ▸ hd))
      exact ⟨hnd, fun u hu ↦ (hsub u hu).elim (fun h ↦ (List.mem_append.mp h).elim Or.inl
        (fun h1 ↦ Or.inr (List.mem_singleton.mp h1 ▸ List.mem_cons_self)))
        (fun h ↦ Or.inr (List.mem_cons_of_mem c h)),
        fun u hu ↦ hkeep u (List.mem_append_left [c] hu)⟩
    · simp only [hpush]
      obtain ⟨hnd, hsub, hkeep⟩ := ih (acc.1, L', X') hT hrest_nd
        fun d hd ↦ hfresh d (List.mem_cons_of_mem c hd)
      exact ⟨hnd, fun u hu ↦ (hsub u hu).imp id (List.mem_cons_of_mem c), hkeep⟩
private lemma bnbStep_preserves_history (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H)
    {st : BnBState g H} {seen : List (BnBNode g H)}
    (hhist : IsBnBHistory t f g H hH st.candidates seen) {c : BnBNode g H}
    {cs : List (BnBNode g H)} (hcand : st.candidates = c :: cs) :
    let n := selectBestNode (nodeLPRelaxBound t f g H) c cs
    IsBnBHistory t f g H hH (bnbStep t f g H st).candidates (n :: seen) := by
  rcases hhist with ⟨hT_nd, hseen_nd, hdisj, htrs, hpars⟩
  rw [hcand] at hT_nd hdisj htrs hpars; rw [bnbStep, hcand]; dsimp only
  set n := selectBestNode (nodeLPRelaxBound t f g H) c cs
  have hn_mem := selectBestNode_mem (nodeLPRelaxBound t f g H) c cs
  have hn_not_seen : n ∉ seen := hdisj n hn_mem
  have hmem_old : ∀ u ∈ (c :: cs).erase n ++ (n :: seen), u ∈ (c :: cs) ++ seen := fun u hu ↦
    (List.mem_append.mp hu).elim (fun h ↦ List.mem_append_left seen (List.mem_of_mem_erase h))
      (fun h ↦ (List.mem_cons.mp h).elim (· ▸ List.mem_append_left seen hn_mem)
        (List.mem_append_right (c :: cs)))
  obtain ⟨pn, hpn_tr⟩ := htrs n (List.mem_append_left seen hn_mem)
  have hcs_nd : (bnbChildren t f g H n).Nodup := by
    rw [bnbChildren_def]; split_ifs with hN hc
    · simp
    · refine List.nodup_cons.mpr ⟨fun hmem ↦ ?_, List.nodup_singleton _⟩
      simp only [List.mem_singleton] at hmem
      have hj := Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)
      exact Finset.disjoint_left.mp (bnbChildOut g H n _ hj.1).disjoint_IO (hmem ▸
        (Finset.mem_insert_self _ _ : bnbPivot t f g H n hc ∈ (bnbChildIn g H n _ hj.1 hj.2).I))
        (Finset.mem_insert_self _ _)
    · exact List.nodup_singleton _
  have hcs_fresh : ∀ ch ∈ bnbChildren t f g H n,
      ch ∉ (c :: cs).erase n ∧ ch ∉ n :: seen := fun ch hch ↦ by
    have hcard_lt : ch.N.card < n.N.card := (bnbChild_subsets hch).2.2.2
    have hch_ne : ∀ u ∈ (c :: cs).erase n ++ (n :: seen), ch ≠ u := fun u hu hcu ↦ by
      subst hcu; rcases hpars ch (hmem_old ch hu) with rfl | ⟨par, hpar_seen, q, hq_tr, hch_par⟩
      · have hle := (bnbTrace_monotone hpn_tr).2.2.2; omega
      · have hpeq := bnb_no_duplicate_partition t f g H hH (bnbTrace_append_step hq_tr hch_par)
          (bnbTrace_append_step hpn_tr hch) ⟨rfl, rfl⟩
        have h1 := congrArg List.getLast? (List.append_inj_left' hpeq rfl)
        rw [bnbTrace_getLast hq_tr, bnbTrace_getLast hpn_tr] at h1
        exact hn_not_seen (Option.some.inj h1 ▸ hpar_seen)
    exact ⟨fun h ↦ hch_ne ch (List.mem_append_left _ h) rfl,
      fun h ↦ hch_ne ch (List.mem_append_right _ h) rfl⟩
  set res := (bnbChildren t f g H n).foldl (bnbStepChild t f (nodeLPRelaxBound t f g H n))
    ((c :: cs).erase n, st.lowerBound, st.bestPortfolio)
  obtain ⟨hres_nd, hres_sub, _⟩ := foldl_bnbStepChild_mem_and_nodup t f
    (nodeLPRelaxBound t f g H n) (bnbChildren t f g H n)
    ((c :: cs).erase n, st.lowerBound, st.bestPortfolio) (hT_nd.erase n) hcs_nd
    (fun ch hch ↦ (hcs_fresh ch hch).1)
  have hlift : ∀ {u}, u ∈ (c :: cs).erase n ++ (n :: seen) →
      (∃ p, BnBTrace t f g H (rootNode g H hH) u p) ∧ (u = rootNode g H hH ∨
        ∃ par ∈ n :: seen, ∃ q, BnBTrace t f g H (rootNode g H hH) par q ∧
          u ∈ bnbChildren t f g H par) := fun {u} hu ↦
    ⟨htrs u (hmem_old u hu), (hpars u (hmem_old u hu)).imp id
      fun ⟨par, hs, q, hq, hch⟩ ↦ ⟨par, List.mem_cons_of_mem n hs, q, hq, hch⟩⟩
  refine ⟨hres_nd.filter _, List.nodup_cons.mpr ⟨hn_not_seen, hseen_nd⟩, fun x hx ↦
    (hres_sub x (List.mem_of_mem_filter hx)).elim (fun hx0 hxm ↦ (List.mem_cons.mp hxm).elim
      (fun h ↦ nodup_notMem_erase hT_nd (h ▸ hx0)) (hdisj x (List.mem_of_mem_erase hx0)))
      (fun hxch ↦ (hcs_fresh x hxch).2), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases List.mem_append.mp hu with hu1 | hu2
    exacts [(hres_sub u (List.mem_of_mem_filter hu1)).elim
        (fun h ↦ (hlift (List.mem_append_left _ h)).1)
        (fun h ↦ ⟨pn ++ [u], bnbTrace_append_step hpn_tr h⟩),
      (hlift (List.mem_append_right _ hu2)).1]
  · rcases List.mem_append.mp hu with hu1 | hu2
    exacts [(hres_sub u (List.mem_of_mem_filter hu1)).elim
        (fun h ↦ (hlift (List.mem_append_left _ h)).2)
        (fun h ↦ Or.inr ⟨n, List.mem_cons_self, pn, hpn_tr, h⟩),
      (hlift (List.mem_append_right _ hu2)).2]
/-- Single iteration of `bnbStep` recording the popped node onto the visited history `seen`. -/
noncomputable def bnbStepWithHistory (t f g : Fin m → ℝ) (H : ℝ)
    (st : BnBState g H) (seen : List (BnBNode g H)) : BnBState g H × List (BnBNode g H) :=
  match st.candidates with
  | [] => (st, seen)
  | c :: cs =>
    let n := selectBestNode (nodeLPRelaxBound t f g H) c cs
    (bnbStep t f g H st, n :: seen)
/-- Definitional formula for `bnbStepWithHistory`. -/
theorem bnbStepWithHistory_def (t f g : Fin m → ℝ) (H : ℝ)
    (st : BnBState g H) (seen : List (BnBNode g H)) :
    bnbStepWithHistory t f g H st seen =
      match st.candidates with
      | [] => (st, seen)
      | c :: cs =>
        (bnbStep t f g H st, selectBestNode (nodeLPRelaxBound t f g H) c cs :: seen) := rfl
/-- Bounded loop executing `ellisBnBLoop` while recording all popped nodes in `seen`. -/
noncomputable def ellisBnBLoopWithHistory (t f g : Fin m → ℝ) (H : ℝ) :
    ℕ → BnBState g H → List (BnBNode g H) → BnBState g H × List (BnBNode g H)
  | 0, st, seen => (st, seen)
  | fuel + 1, st, seen =>
    if st.candidates = [] then (st, seen)
    else
      let next := bnbStepWithHistory t f g H st seen
      ellisBnBLoopWithHistory t f g H fuel next.1 next.2
/-- The state component of `ellisBnBLoopWithHistory` agrees identically with `ellisBnBLoop`. -/
theorem ellisBnBLoopWithHistory_fst (t f g : Fin m → ℝ) (H : ℝ) (fuel : ℕ)
    (st : BnBState g H) (seen : List (BnBNode g H)) :
    (ellisBnBLoopWithHistory t f g H fuel st seen).1 = ellisBnBLoop t f g H fuel st := by
  induction fuel generalizing st seen with
  | zero => rfl
  | succ k ih =>
    rw [ellisBnBLoopWithHistory, ellisBnBLoop]; split_ifs with hc
    · rfl
    · cases hcand : st.candidates with
      | nil => exact absurd hcand hc
      | cons c cs => dsimp only; rw [bnbStepWithHistory_def, hcand]; exact ih _ _
private lemma ellisBnBLoopWithHistory_preserves (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H)
    (fuel : ℕ) (st : BnBState g H) (seen : List (BnBNode g H))
    (hhist : IsBnBHistory t f g H hH st.candidates seen) :
    let res := ellisBnBLoopWithHistory t f g H fuel st seen
    IsBnBHistory t f g H hH res.1.candidates res.2 := by
  induction fuel generalizing st seen with
  | zero => exact hhist
  | succ k ih =>
    rw [ellisBnBLoopWithHistory]; split_ifs with hc
    · exact hhist
    · cases hcand : st.candidates with
      | nil => exact absurd hcand hc
      | cons c cs =>
        dsimp only; rw [bnbStepWithHistory_def, hcand]
        exact ih _ _ (bnbStep_preserves_history t f g H hH hhist hcand)
/-- **Full no-revisit invariant for Algorithm 2 (`ellisBnB_no_revisit_history`)**: after any `fuel`
iterations of `ellisBnBLoopWithHistory` from `ellisBnBInit`, the popped-node list `seen` has no
duplicates (no popped node is ever re-expanded), the active candidate list `\mathfrak{T}` has no
duplicate partitions, and `\mathfrak{T}` and `seen` are disjoint (no popped node re-enters
`\mathfrak{T}`). -/
theorem ellisBnB_no_revisit_history (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) (fuel : ℕ) :
    let res := ellisBnBLoopWithHistory t f g H fuel (ellisBnBInit g H hH) []
    res.1 = ellisBnBLoop t f g H fuel (ellisBnBInit g H hH) ∧
      res.2.Nodup ∧
      (ellisBnBLoop t f g H fuel (ellisBnBInit g H hH)).candidates.Nodup ∧
      ∀ n ∈ (ellisBnBLoop t f g H fuel (ellisBnBInit g H hH)).candidates, n ∉ res.2 := by
  have hinit : IsBnBHistory t f g H hH (ellisBnBInit g H hH).candidates ([] : List (BnBNode g H)) :=
    ⟨List.nodup_singleton _, List.nodup_nil, fun _ _ ↦ by simp, fun u hu ↦ by
      simp only [ellisBnBInit, List.append_nil, List.mem_singleton] at hu; subst hu
      exact ⟨[rootNode g H hH], BnBTrace.refl _⟩, fun u hu ↦ by
      simp only [ellisBnBInit, List.append_nil, List.mem_singleton] at hu; exact Or.inl hu⟩
  have hhist := ellisBnBLoopWithHistory_preserves t f g H hH fuel (ellisBnBInit g H hH) [] hinit
  have hfst := ellisBnBLoopWithHistory_fst t f g H fuel (ellisBnBInit g H hH) []
  refine ⟨hfst, hhist.2.1, hfst ▸ hhist.1, fun n hn ↦ hhist.2.2.1 n (hfst ▸ hn)⟩
/-- **Candidate-list deduplication invariant (`bnb_no_revisit`)**: after any `fuel` iterations of
`ellisBnBLoop`, `\mathfrak{T}` has no duplicate partitions (see `ellisBnB_no_revisit_history` for
the full popped-history no-revisit and disjointness theorem). -/
theorem bnb_no_revisit (t f g : Fin m → ℝ) (H : ℝ) (hH : 0 ≤ H) (fuel : ℕ) :
    (ellisBnBLoop t f g H fuel (ellisBnBInit g H hH)).candidates.Nodup :=
  (ellisBnB_no_revisit_history t f g H hH fuel).2.2.1
/-- Invariant capturing soundness of incumbent `L, X` and branch-covering of `\mathfrak{T}`. -/
private def BnBStateInvariant (t f g : Fin m → ℝ) (H : ℝ) (st : BnBState g H) : Prop :=
  IsFeasiblePortfolio g H st.bestPortfolio ∧ st.lowerBound = portfolioVal 0 t f st.bestPortfolio ∧
    (∀ n ∈ st.candidates, portfolioVal 0 t f n.I ≤ st.lowerBound) ∧
    ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
      portfolioVal 0 t f Y ≤ st.lowerBound ∨ ∃ n ∈ st.candidates, n.I ⊆ Y ∧ Y ⊆ n.I ∪ n.N
private lemma bnbStateInvariant_init (t f g : Fin m → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    BnBStateInvariant t f g H (ellisBnBInit g H hH) :=
  ⟨isFeasiblePortfolio_empty g hH, by simp [ellisBnBInit], fun n hn ↦ by
      simp only [ellisBnBInit, List.mem_singleton] at hn; subst hn; simp [ellisBnBInit, rootNode],
    fun _ _ ↦ Or.inr ⟨rootNode g H hH, by simp [ellisBnBInit], Finset.empty_subset _, by
      simp [rootNode]⟩⟩
private lemma foldl_bnbStepChild_valid {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) {H : ℝ}
    {n : BnBNode g H} (boundN : ℝ) (hbound : boundN = nodeLPRelaxBound t f g H n)
    {cs : List (BnBNode g H)} (hcs_sub : ∀ c ∈ cs, c ∈ bnbChildren t f g H n)
    (acc : List (BnBNode g H) × ℝ × Finset (Fin m))
    (hfeas : IsFeasiblePortfolio g H acc.2.2) (hL : acc.2.1 = portfolioVal 0 t f acc.2.2)
    (hT_val : ∀ u ∈ acc.1, portfolioVal 0 t f u.I ≤ acc.2.1) :
    let res := cs.foldl (bnbStepChild t f boundN) acc
    IsFeasiblePortfolio g H res.2.2 ∧ res.2.1 = portfolioVal 0 t f res.2.2 ∧ acc.2.1 ≤ res.2.1 ∧
      (∀ u ∈ acc.1, u ∈ res.1) ∧ (∀ u ∈ res.1, portfolioVal 0 t f u.I ≤ res.2.1) ∧
      (∀ c ∈ cs, ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y → c.I ⊆ Y → Y ⊆ c.I ∪ c.N →
        portfolioVal 0 t f Y ≤ res.2.1 ∨ c ∈ res.1) := by
  induction cs generalizing acc with
  | nil => exact ⟨hfeas, hL, le_rfl, fun _ hu ↦ hu, hT_val, fun c hc ↦ by simp at hc⟩
  | @cons c rest ih =>
    simp only [List.foldl_cons, bnbStepChild]; set valI := portfolioVal 0 t f c.I
    set L' := if acc.2.1 < valI then valI else acc.2.1
    set X' := if acc.2.1 < valI then c.I else acc.2.2
    set T' := if boundN > L' ∧ ¬ c.isLeaf then acc.1 ++ [c] else acc.1
    have hfeas' : IsFeasiblePortfolio g H X' := by
      dsimp only [X']; split_ifs; exacts [c.cost_le, hfeas]
    have hL' : L' = portfolioVal 0 t f X' := by dsimp only [L', X']; split_ifs <;> simp [valI, hL]
    have hL_le' : acc.2.1 ≤ L' := by dsimp only [L']; split_ifs with h; exacts [h.le, le_rfl]
    have hvalI_le' : valI ≤ L' := by dsimp only [L']; split_ifs with h; exacts [le_rfl, not_lt.mp h]
    have hT'_val : ∀ u ∈ T', portfolioVal 0 t f u.I ≤ L' := fun u hu ↦ by
      dsimp only [T'] at hu; split_ifs at hu
      · exact (List.mem_append.mp hu).elim (fun h ↦ (hT_val u h).trans hL_le')
          (fun h ↦ List.mem_singleton.mp h ▸ hvalI_le')
      · exact (hT_val u hu).trans hL_le'
    obtain ⟨ih_feas, ih_L, ih_L_le, ih_keep, ih_val, ih_cover⟩ :=
      ih (fun u hu ↦ hcs_sub u (List.mem_cons_of_mem _ hu)) (T', L', X') hfeas' hL' hT'_val
    refine ⟨ih_feas, ih_L, hL_le'.trans ih_L_le, fun u hu ↦ ih_keep u (by
        dsimp only [T']; split_ifs; exacts [List.mem_append_left [c] hu, hu]),
      ih_val, fun d hd Y hY_feas hdI hdIN ↦ ?_⟩
    rcases List.mem_cons.mp hd with rfl | hdrest
    · by_cases hleaf : d.isLeaf
      · rw [BnBNode.isLeaf_iff] at hleaf; exact Or.inl ((Finset.Subset.antisymm
          (by simpa [hleaf] using hdIN) hdI) ▸ hvalI_le'.trans ih_L_le)
      · by_cases hpush : boundN > L'
        · refine Or.inr (ih_keep d ?_); dsimp only [T']; split_ifs with h
          exacts [List.mem_append_right _ (List.mem_singleton.mpr rfl), absurd ⟨hpush, hleaf⟩ h]
        · exact Or.inl (((portfolioVal_le_nodeLPRelaxBound ht hf hg H d hdI hdIN hY_feas).trans
            (nodeLPRelaxBound_child_le ht hf hg H (hcs_sub d List.mem_cons_self))).trans
            ((hbound ▸ not_lt.mp hpush).trans ih_L_le))
    · exact ih_cover d hdrest Y hY_feas hdI hdIN
private lemma bnbStep_fathom_or_keep {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) {H L : ℝ}
    {T : List (BnBNode g H)} {ch : BnBNode g H} (hch : ch ∈ T) {Y : Finset (Fin m)}
    (hY : IsFeasiblePortfolio g H Y) (hI : ch.I ⊆ Y) (hIN : Y ⊆ ch.I ∪ ch.N) :
    portfolioVal 0 t f Y ≤ L ∨ ∃ n ∈ T.filter (fun n'' ↦ ¬ (L > nodeLPRelaxBound t f g H n'')),
      n.I ⊆ Y ∧ Y ⊆ n.I ∪ n.N := by
  by_cases hfath : L > nodeLPRelaxBound t f g H ch
  · exact Or.inl ((portfolioVal_le_nodeLPRelaxBound ht hf hg H ch hI hIN hY).trans hfath.le)
  · exact Or.inr ⟨ch, List.mem_filter.mpr ⟨hch, by simpa using hfath⟩, hI, hIN⟩
private lemma bnbStep_valid {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (H : ℝ) {st : BnBState g H}
    (hst : BnBStateInvariant t f g H st) : BnBStateInvariant t f g H (bnbStep t f g H st) := by
  cases hcand : st.candidates with
  | nil => simpa [bnbStep, hcand] using hst
  | cons c cs =>
    rcases hst with ⟨hfeas, hL, hT_val, hcover⟩; rw [bnbStep, hcand]; dsimp only
    set n := selectBestNode (nodeLPRelaxBound t f g H) c cs
    have hn_val := hT_val n (hcand ▸ selectBestNode_mem _ c cs)
    obtain ⟨hres_feas, hres_L, hL_le, hres_keep, hres_val, hres_cover⟩ :=
      foldl_bnbStepChild_valid ht hf hg (nodeLPRelaxBound t f g H n) rfl (fun _ h ↦ h)
        ((c :: cs).erase n, st.lowerBound, st.bestPortfolio) hfeas hL
        (fun u hu ↦ hT_val u (hcand ▸ List.mem_of_mem_erase hu))
    refine ⟨hres_feas, hres_L, fun u hu ↦ hres_val u (List.mem_of_mem_filter hu), fun Y hY ↦ ?_⟩
    rcases hcover Y hY with hle | ⟨u, hu, huI, huN⟩
    · exact Or.inl (hle.trans hL_le)
    · by_cases hun : u = n
      · subst hun; by_cases hN : n.N = ∅
        · exact Or.inl ((Finset.Subset.antisymm (by simpa [hN] using huN) huI) ▸
            hn_val.trans hL_le)
        · by_cases hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g H n)).Nonempty
          · set j := bnbPivot t f g H n hc
            have hj := Finset.mem_filter.mp (bnbPivot_mem t f g H n hc)
            by_cases hjY : j ∈ Y
            · let ch := bnbChildIn g H n j hj.1 hj.2
              have hchI : ch.I ⊆ Y := Finset.insert_subset hjY huI
              have hchIN : Y ⊆ ch.I ∪ ch.N := fun i hi ↦ (Finset.mem_union.mp (huN hi)).elim
                (fun hI ↦ Finset.mem_union_left _ (Finset.mem_insert_of_mem hI))
                (fun hN' ↦ if hij : i = j then Finset.mem_union_left _
                    (hij ▸ Finset.mem_insert_self _ _)
                  else Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hij, hN'⟩))
              exact (hres_cover ch (by rw [bnbChildren_def]; simp only [hN, ↓reduceIte, hc,
                  ↓reduceDIte, List.mem_cons]; exact Or.inl rfl) Y hY hchI hchIN).elim Or.inl
                fun hr ↦ bnbStep_fathom_or_keep ht hf hg hr hY hchI hchIN
            · let ch := bnbChildOut g H n j hj.1
              have hchIN : Y ⊆ ch.I ∪ ch.N := fun i hi ↦ (Finset.mem_union.mp (huN hi)).elim
                (Finset.mem_union_left _) (fun hN' ↦ Finset.mem_union_right _
                  (Finset.mem_erase.mpr ⟨fun hij ↦ hjY (hij ▸ hi), hN'⟩))
              exact (hres_cover ch (by rw [bnbChildren_def]; simp only [hN, ↓reduceIte, hc,
                  ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr rfl)
                Y hY huI hchIN).elim Or.inl fun hr ↦ bnbStep_fathom_or_keep ht hf hg hr hY huI hchIN
          · have hYu : Y = n.I := Finset.Subset.antisymm (fun j hj ↦
              (Finset.mem_union.mp (huN hj)).elim id fun hN' ↦ by
                have hj_not : j ∉ n.I := fun h ↦ Finset.disjoint_left.mp n.disjoint_IN h hN'
                have hgt : nodeResidualBudget g H n < g j := by
                  by_contra hle_g; exact hc ⟨j, Finset.mem_filter.mpr ⟨hN', not_lt.mp hle_g⟩⟩
                have hsum_sdiff : g j ≤ ∑ i ∈ Y \ n.I, g i :=
                  Finset.single_le_sum (fun i _ ↦ (hg i).le) (Finset.mem_sdiff.mpr ⟨hj, hj_not⟩)
                have hsum_eq : ∑ i ∈ n.I, g i + ∑ i ∈ Y \ n.I, g i = ∑ i ∈ Y, g i := by
                  rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset huI]
                rw [isFeasiblePortfolio_iff] at hY; rw [nodeResidualBudget_def] at hgt
                linarith) huI
            let ch := bnbChildFathomAll g H n
            have hchI : ch.I ⊆ Y := hYu ▸ le_rfl
            have hchIN : Y ⊆ ch.I ∪ ch.N := by simp [ch, bnbChildFathomAll, hYu]
            exact (hres_cover ch (by rw [bnbChildren_def]; simp only [hN, ↓reduceIte, hc,
                ↓reduceDIte, List.mem_singleton]; rfl) Y hY hchI hchIN).elim Or.inl fun hr ↦
              bnbStep_fathom_or_keep ht hf hg hr hY hchI hchIN
      · exact bnbStep_fathom_or_keep ht hf hg
          (hres_keep u ((List.mem_erase_of_ne hun).mpr (hcand ▸ hu))) hY huI huN
private lemma ellisBnBLoop_valid {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) (H : ℝ) (fuel : ℕ) {st : BnBState g H}
    (hst : BnBStateInvariant t f g H st) :
    BnBStateInvariant t f g H (ellisBnBLoop t f g H fuel st) := by
  induction fuel generalizing st with
  | zero => exact hst
  | succ k ih =>
    rw [ellisBnBLoop]; split_ifs with hc; exacts [hst, ih (bnbStep_valid ht hf hg H hst)]
/-- Valuation of the portfolio returned by Algorithm 2 equals `ellisBnBVal`. -/
theorem ellisBnB_val_eq {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) :
    portfolioVal 0 t f (ellisBnB t f g H hH) = ellisBnBVal t f g H hH :=
  (ellisBnBLoop_valid ht hf hg H (2 ^ (m + 1)) (bnbStateInvariant_init t f g hH)).2.1.symm
/-- Feasibility of the portfolio returned by Algorithm 2. -/
theorem ellisBnB_isFeasiblePortfolio {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) :
    IsFeasiblePortfolio g H (ellisBnB t f g H hH) :=
  (ellisBnBLoop_valid ht hf hg H (2 ^ (m + 1)) (bnbStateInvariant_init t f g hH)).1
/-- **Theorem (Validity of Algorithm 2, closed-form)**: for `0 ≤ t j`, `0 ≤ f j ≤ 1`, `0 < g j`,
and `0 ≤ H`, `ellisBnB` produces an optimal application portfolio for `(0, t, f, g, H)`. -/
theorem ellisBnB_isOptimalPortfolio {t f g : Fin m → ℝ} (ht : ∀ j, 0 ≤ t j)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) :
    IsOptimalPortfolio 0 t f g H (ellisBnB t f g H hH) := by
  have hv := ellisBnBLoop_valid ht hf hg H (2 ^ (m + 1)) (bnbStateInvariant_init t f g hH)
  have hterm := ellisBnB_terminates t f g H hH; rw [isOptimalPortfolio_iff]
  refine ⟨hv.1, fun Y hY ↦ ?_⟩; rcases hv.2.2.2 Y hY with hle | ⟨n, hn, _⟩
  · rw [ellisBnB_def]; linarith [hv.2.1]
  · rw [hterm] at hn; simp at hn
/-- **Theorem (Validity of Algorithm 2, probabilistic form)**: for independent Bernoulli admissions
`Z j ~ Ber(1, 0, f j)`, `0 ≤ t j`, `0 < g j`, and `0 ≤ H`, `ellisBnB` produces a feasible portfolio
maximizing `portfolioValRV P 0 t Z`. -/
theorem ellisBnB_isOptimalPortfolioRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {t : Fin m → ℝ} {f : Fin m → Set.Icc (0 : ℝ) 1} {Z : Fin m → Ω → ℝ}
    (hind : iIndepFun Z P) (hlaw : ∀ j, HasLaw (Z j) Ber((1 : ℝ), 0, f j) P)
    (ht : ∀ j, 0 ≤ t j) {g : Fin m → ℝ} (hg : ∀ j, 0 < g j) {H : ℝ} (hH : 0 ≤ H) :
    IsFeasiblePortfolio g H (ellisBnB t (fun j ↦ (f j : ℝ)) g H hH) ∧
      ∀ Y : Finset (Fin m), IsFeasiblePortfolio g H Y →
        portfolioValRV P 0 t Z Y ≤
          portfolioValRV P 0 t Z (ellisBnB t (fun j ↦ (f j : ℝ)) g H hH) := by
  have hopt := ellisBnB_isOptimalPortfolio ht (fun j ↦ ⟨(f j).2.1, (f j).2.2⟩) hg hH
  rw [isOptimalPortfolio_iff] at hopt; refine ⟨hopt.1, fun Y hY ↦ ?_⟩
  rw [portfolioValRV_eq_portfolioVal hind hlaw le_rfl ht Y, portfolioValRV_eq_portfolioVal hind hlaw
    le_rfl ht (ellisBnB t (fun j ↦ (f j : ℝ)) g H hH)]; exact hopt.2 Y hY
end Algorithm2
/-! ### 6. Concrete Non-Vacuity Benchmarks -/
section Benchmarks
/-- **Section 4.2 Example (subproblem parameters)**: for `t = ![20, 40, 60, 80, 100]`,
`f = fun _ ↦ 1/2`, `g = ![3, 2, 3, 2, 3]`, `H = 8`, and node `n = ({1, 4}, {0}, {2, 3})`,
we have `\gamma = 60`, `\bar t_2 = 20`, `\bar t_3 = 30`, and `\bar H = 3`. -/
theorem section42Example_subproblem :
    let t : Fin 5 → ℝ := ![20, 40, 60, 80, 100]; let f : Fin 5 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 5 → ℝ := ![3, 2, 3, 2, 3]
    let n : BnBNode g 8 := ⟨{1, 4}, {0}, {2, 3},
      by decide, by decide, by decide, by decide, by simp [g]; norm_num⟩
    elimGamma t f n.I = 60 ∧ elimSetUtility t f n.I 2 = 20 ∧ elimSetUtility t f n.I 3 = 30 ∧
      nodeResidualBudget g 8 n = 3 := by
  intro t f g n; have hI_eq : n.I = insert 4 ({1} : Finset (Fin 5)) := by decide
  have hf : ∀ j : Fin 5, f j ≤ 1 := fun _ ↦ by norm_num [f]
  have hg1 : elimGamma t f {1} = 20 := by
    rw [elimGamma_def, portfolioVal_singleton]; norm_num [t, f]
  have h1 : elimSetUtility t f {1} 2 = 40 ∧ elimSetUtility t f {1} 3 = 60 ∧
      elimSetUtility t f {1} 4 = 80 := by
    rw [show ({1} : Finset (Fin 5)) = insert 1 ∅ from by simp]
    refine ⟨?_, ?_, ?_⟩ <;> rw [elimSetUtility_insert t hf (by simp), elimSetUtility_empty] <;>
      norm_num [elimUtility_def, t, f]
  refine ⟨by rw [hI_eq, elimGamma_insert t hf (by decide), hg1, h1.2.2]; norm_num [f],
    by rw [hI_eq, elimSetUtility_insert t hf (by decide) 2, h1.1, h1.2.2]
       norm_num [elimUtility_def, f],
    by rw [hI_eq, elimSetUtility_insert t hf (by decide) 3, h1.2.1, h1.2.2]
       norm_num [elimUtility_def, f], by simp [nodeResidualBudget_def, n, g]; norm_num⟩
/-- **Section 4.2 Example (children)**: for the same market and node `n = ({1, 4}, {0}, {2, 3})`,
`c_4` (0-indexed `3`) has highest `f_j \bar t_j / g_j` ratio (`15/2 > 10/3`), so `bnbChildren`
produces `n₁ = ({1, 3, 4}, {0}, {2})` and `n₂ = ({1, 4}, {0, 3}, {2})`. -/
theorem section42Example_children :
    let t : Fin 5 → ℝ := ![20, 40, 60, 80, 100]; let f : Fin 5 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 5 → ℝ := ![3, 2, 3, 2, 3]
    let n : BnBNode g 8 := ⟨{1, 4}, {0}, {2, 3},
      by decide, by decide, by decide, by decide, by simp [g]; norm_num⟩
    (bnbChildren t f g 8 n).map (fun c ↦ (c.I, c.O, c.N)) =
      [({1, 3, 4}, {0}, {2}), ({1, 4}, {0, 3}, {2})] := by
  intro t f g n; obtain ⟨_, ht2, ht3, hHbar⟩ := section42Example_subproblem
  have hN : n.N ≠ ∅ := by decide
  have hc : (n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g 8 n)).Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨by decide, by dsimp only [g] at hHbar ⊢; rw [hHbar]; norm_num⟩⟩
  have hcand : n.N.filter (fun j ↦ g j ≤ nodeResidualBudget g 8 n) = {2, 3} := by
    ext i; fin_cases i <;> simp [n, hHbar, g]; norm_num
  have hpivot : bnbPivot t f g 8 n hc = 3 := by
    have hmem := bnbPivot_mem t f g 8 n hc
    rw [hcand, Finset.mem_insert, Finset.mem_singleton] at hmem; rcases hmem with hp2 | hp3
    · have hmax := bnbPivot_ratio_max t f g 8 n hc (j := 3) (by rw [hcand]; simp)
      rw [hp2, ht2, ht3] at hmax; norm_num [f, g] at hmax
    · exact hp3
  simp only [bnbChildren_def, hN, ↓reduceIte, hc, ↓reduceDIte, hpivot, List.map_cons, List.map_nil]
  refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)
  · dsimp only [bnbChildIn]
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> ext i <;> fin_cases i <;> simp [n]
  · dsimp only [bnbChildOut]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp [n]
/-- **Section 4.2 Example erratum witness**: the paper's printed parameters
`\gamma = 35`, `\bar t_3 = 5`, `\bar t_4 = 15` (0-indexed `\bar t_2 = 5`, `\bar t_3 = 15`)
violate `v(I ∪ {2}) = \gamma + v({2}; \bar t)` (`70 ≠ 37.5`), whereas `(60, 20, 30)` satisfy it. -/
theorem section42Example_erratum_witness :
    let t : Fin 5 → ℝ := ![20, 40, 60, 80, 100]; let f : Fin 5 → ℝ := fun _ ↦ 1 / 2
    let paperTbar : Fin 5 → ℝ := ![0, 0, 5, 15, 0]
    portfolioVal 0 t f ({1, 4} ∪ {2}) = 70 ∧ (35 : ℝ) + portfolioVal 0 paperTbar f {2} = 37.5 ∧
      elimGamma t f {1, 4} + portfolioVal 0 (elimSetUtility t f {1, 4}) f {2} = 70 := by
  intro t f paperTbar; obtain ⟨hgam, ht2, _, _⟩ := section42Example_subproblem
  have h70 : portfolioVal 0 t f ({1, 4} ∪ {2}) = 70 := by
    rw [portfolioVal_union_elimSetUtility t (fun _ ↦ by norm_num [f]) (by decide : Disjoint _ _),
      portfolioVal_singleton, ← elimGamma_def, hgam, ht2]; norm_num [f]
  exact ⟨h70, by rw [portfolioVal_singleton]; norm_num [paperTbar, f],
    by rw [portfolioVal_singleton, hgam, ht2]; norm_num [f]⟩
private lemma section41_opt_of_unique {t f g : Fin 3 → ℝ} {H : ℝ} {Xopt X : Finset (Fin 3)}
    (hopt : IsOptimalPortfolio 0 t f g H X) (huniq : ∀ Y : Finset (Fin 3),
      IsFeasiblePortfolio g H Y → Y ≠ Xopt → portfolioVal 0 t f Y < portfolioVal 0 t f Xopt)
    (hfeas_opt : IsFeasiblePortfolio g H Xopt) : X = Xopt := by
  by_contra hne; exact (huniq X hopt.1 hne).not_ge (hopt.2 Xopt hfeas_opt)
private lemma section41_market_props :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 3 → ℝ := ![1, 1, 3]
    (∀ j, 0 ≤ t j) ∧ (∀ j, 0 ≤ f j ∧ f j ≤ 1) ∧ (∀ j, 0 < g j) ∧
      portfolioVal 0 t f {0, 1} = 3 / 4 ∧ portfolioVal 0 t f {2} = 219 / 2 := by
  intro t f g; refine ⟨fun j ↦ by fin_cases j <;> norm_num [t], fun _ ↦ by norm_num [f],
    fun j ↦ by fin_cases j <;> norm_num [g], ?_, ?_⟩
  · rw [show ({0, 1} : Finset (Fin 3)) = insert 1 {0} from by decide,
      portfolioVal_insert_of_le 0 t f (by decide)
        (fun j hj ↦ by simp only [Finset.mem_singleton] at hj; subst hj; norm_num [t]),
      portfolioVal_singleton]; norm_num [t, f]
  · rw [portfolioVal_singleton]; norm_num [t, f]
/-- **Section 4.1 benchmark at `H = 2`**: `ellisBnB` returns `{0, 1}` with valuation `3 / 4` and
is optimal in both closed-form and random-utility `portfolioValRV` forms. -/
theorem section41Market_ellisBnB_budget_two :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 3 → ℝ := ![1, 1, 3]
    ellisBnB t f g 2 (by norm_num) = {0, 1} ∧
      portfolioVal 0 t f (ellisBnB t f g 2 (by norm_num)) = 3 / 4 ∧
      IsOptimalPortfolio 0 t f g 2 (ellisBnB t f g 2 (by norm_num)) ∧
      let fI : Fin 3 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 2 Y →
        portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisBnB t (fun j ↦ (fI j : ℝ)) g 2 (by norm_num)) := by
  intro t f g; obtain ⟨ht, hf, hg, hv01, _⟩ := section41_market_props
  have hopt := ellisBnB_isOptimalPortfolio ht hf hg (by norm_num : (0 : ℝ) ≤ 2)
  have huniq : ∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 2 Y → Y ≠ {0, 1} →
      portfolioVal 0 t f Y < portfolioVal 0 t f {0, 1} := fun Y hY hne ↦ by
    rw [hv01]; have h2n : (2 : Fin 3) ∉ Y := fun h2Y ↦ by
      have hgle := Finset.single_le_sum (fun j _ ↦ (hg j).le) h2Y
      rw [isFeasiblePortfolio_iff] at hY; norm_num [g] at hgle hY; linarith
    have hYsub : Y = ∅ ∨ Y = {0} ∨ Y = {1} := by
      by_cases h0 : (0 : Fin 3) ∈ Y <;> by_cases h1 : (1 : Fin 3) ∈ Y
      exacts [absurd (by ext i; fin_cases i <;> simp_all) hne,
        Or.inr (Or.inl (by ext i; fin_cases i <;> simp_all)),
        Or.inr (Or.inr (by ext i; fin_cases i <;> simp_all)),
        Or.inl (by ext i; fin_cases i <;> simp_all)]
    rcases hYsub with rfl | rfl | rfl <;> simp [portfolioVal_singleton, t, f] <;> norm_num
  have hres := section41_opt_of_unique hopt huniq (by rw [isFeasiblePortfolio_iff]; norm_num [g])
  exact ⟨hres, by rw [hres, hv01], hopt, fun Y hY ↦
    (ellisBnB_isOptimalPortfolioRV (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) ht hg (by norm_num : (0 : ℝ) ≤ 2)).2 Y hY⟩
/-- **Section 4.1 benchmark at `H = 3`**: `ellisBnB` returns `{2}` with valuation `219 / 2` and
is optimal in both closed-form and random-utility `portfolioValRV` forms. -/
theorem section41Market_ellisBnB_budget_three :
    let t : Fin 3 → ℝ := ![1, 1, 219]; let f : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let g : Fin 3 → ℝ := ![1, 1, 3]
    ellisBnB t f g 3 (by norm_num) = {2} ∧
      portfolioVal 0 t f (ellisBnB t f g 3 (by norm_num)) = 219 / 2 ∧
      IsOptimalPortfolio 0 t f g 3 (ellisBnB t f g 3 (by norm_num)) ∧
      let fI : Fin 3 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1 / 2, by norm_num⟩
      ∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 3 Y →
        portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j) Y ≤
          portfolioValRV (canonicalMarketMeasure fI) 0 t (fun j ω ↦ ω j)
            (ellisBnB t (fun j ↦ (fI j : ℝ)) g 3 (by norm_num)) := by
  intro t f g; obtain ⟨ht, hf, hg, hv01, hv2⟩ := section41_market_props
  have hopt := ellisBnB_isOptimalPortfolio ht hf hg (by norm_num : (0 : ℝ) ≤ 3)
  have huniq : ∀ Y : Finset (Fin 3), IsFeasiblePortfolio g 3 Y → Y ≠ {2} →
      portfolioVal 0 t f Y < portfolioVal 0 t f {2} := fun Y hY hne ↦ by
    rw [hv2]; by_cases h2Y : (2 : Fin 3) ∈ Y
    · have hnot (i : Fin 3) (hi : i = 0 ∨ i = 1) (hiY : i ∈ Y) : False := by
        have hsum := Finset.add_le_sum (fun j _ ↦ (hg j).le) hiY h2Y
          (by rcases hi with rfl | rfl <;> decide)
        rw [isFeasiblePortfolio_iff] at hY
        rcases hi with rfl | rfl <;> norm_num [g] at hsum hY <;> linarith
      have h0n := hnot 0 (Or.inl rfl); have h1n := hnot 1 (Or.inr rfl)
      exact absurd (by ext i; fin_cases i <;> simp_all) hne
    · have hYsub : Y ⊆ {0, 1} := fun i hi ↦ by fin_cases i <;> simp_all
      exact (portfolioVal_monotone hf ht hYsub).trans_lt (by rw [hv01]; norm_num)
  have hres := section41_opt_of_unique hopt huniq (by rw [isFeasiblePortfolio_iff]; norm_num [g])
  exact ⟨hres, by rw [hres, hv2], hopt, fun Y hY ↦
    (ellisBnB_isOptimalPortfolioRV (iIndepFun_eval_canonicalMarketMeasure _)
      (hasLaw_eval_canonicalMarketMeasure _) ht hg (by norm_num : (0 : ℝ) ≤ 3)).2 Y hY⟩
end Benchmarks

end Papers.arxiv_2205_01869
