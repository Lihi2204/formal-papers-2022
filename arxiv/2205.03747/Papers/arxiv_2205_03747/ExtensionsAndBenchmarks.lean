module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Kyrillidis, Moshe Y. Vardi,
   Zhiwei Zhang, "DPMS: An ADD-Based Symbolic Approach for Generalized MaxSAT Solving",
   arXiv:2205.03747 (v1), https://arxiv.org/abs/2205.03747. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03747.TreewidthComplexity
public import Papers.arxiv_2205_03747.MaximizerSynthesis
public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Operations
public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Constraints
public import PaperLib.Data.EReal.Lattice

/-!
# Extended-Real ADD Pruning, Chain Benchmarks, and Table 1 Counterexamples

Formalization of extended-real (`EReal`) ADD branch-and-bound pruning (`subsection:pruning`),
Section 5 Experiment 1 chain hybrid formulas with exact tree width calculation, and the Table 1
quadratic lower bound counterexamples for linear pseudo-Boolean constraints from Kyrillidis, Vardi,
and Zhang (`arXiv:2205.03747v1`, `DPMS.tex`):

1. **Extended-Real ADD Bound Pruning (`ADDPruning`)**: `pruneBelowADD` (`⊥` below lower bound `L`),
   `pruneCostAboveADD` (`⊤` above upper bound `U`), reducedness and DAG-size preservation, and
   exact `EReal` supremum/infimum soundness (`pruneBelowADD_iSup_eq_max`,
   `pruneCostAboveADD_iInf_eq_min`, `prunePartialADD_iSup_eq_max`).
2. **Experiment 1 Chain Hybrid Benchmarks (`ChainHybridBenchmark`)**: alternating XOR/cardinality
   chain formulas `chainHybridFormula n k`, project-join trees `chainProjectJoinTree n k`, exact
   tree width `treeWidth_chainProjectJoinTree_eq`, concrete `n = 5, k = 3` witness
   `chainHybrid_width3_witness` (witnessing `dpmsSolve_correct` and
   `dpmsWork_le_of_nonempty_clauses`), and the unit-weight majority counterexamples
   `exists_pbConstraint_dagSize_gt_linear_bound` and `majority_pbConstraint_m4_witness` refuting
   the Table 1 `O(M * l)` claim.

## Source correspondence
- Section 4.6 (`subsection:pruning`): `EReal` branch-and-bound ADD pruning.
- Section 5 (`sec:exp`, Experiment 1) & Section 3.2/4.2 (`table:typesOfConstraints`): chain hybrid
  formulas of exact width `k` and quadratic pseudo-Boolean ADD lower bound counterexamples.

## Formalization Notes
- Table 1 (`DPMS.tex:314`, ) claims an `O(M * l)` ADD size bound
  for linear pseudo-Boolean constraints; `exists_pbConstraint_dagSize_gt_linear_bound` and
  `majority_pbConstraint_m4_witness` give explicit unit-weight (`M = 1`) counterexamples whose
  reduced ADDs have `Ω(l^2)` subdiagrams. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

open PaperLib

/-! ### 1. Pruning ADDs by Pre-Computed Bounds (`EReal`) -/

section ADDPruning

/-- Prune all terminal values strictly below lower bound `L` to `⊥ : EReal`. -/
noncomputable def pruneBelowADD {V : Type*} [DecidableEq V] (L : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) : AlgebraicDecisionDiagram V EReal :=
  D.map fun val ↦ if val < L then (⊥ : EReal) else (val : EReal)

/-- Prune all terminal costs strictly above upper bound `U` to `⊤ : EReal`. -/
noncomputable def pruneCostAboveADD {V : Type*} [DecidableEq V] (U : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) : AlgebraicDecisionDiagram V EReal :=
  D.map fun cost ↦ if U < cost then (⊤ : EReal) else (cost : EReal)

/-- Evaluating `pruneBelowADD L D` replaces terminals `< L` by `⊥`. -/
@[simp, grind =]
theorem eval_pruneBelowADD {V : Type*} [DecidableEq V] (L : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) (b : Assign V) :
    (pruneBelowADD L D).eval b = if D.eval b < L then (⊥ : EReal) else (D.eval b : EReal) :=
  AlgebraicDecisionDiagram.eval_map _ D b

/-- Evaluating `pruneCostAboveADD U D` replaces terminals `> U` by `⊤`. -/
@[simp, grind =]
theorem eval_pruneCostAboveADD {V : Type*} [DecidableEq V] (U : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) (b : Assign V) :
    (pruneCostAboveADD U D).eval b =
      if U < D.eval b then (⊤ : EReal) else (D.eval b : EReal) :=
  AlgebraicDecisionDiagram.eval_map _ D b

/-- Lower-bound pruning preserves reducedness of an ordered ADD. -/
theorem isReduced_pruneBelowADD {V : Type*} [LinearOrder V] (L : ℝ)
    {D : AlgebraicDecisionDiagram V ℝ} (hD : D.IsOrdered) : (pruneBelowADD L D).IsReduced :=
  AlgebraicDecisionDiagram.isReduced_map _ hD

/-- Lower-bound pruning does not increase reduced DAG size. -/
theorem dagSize_pruneBelowADD_le {V : Type*} [DecidableEq V] (L : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) : (pruneBelowADD L D).dagSize ≤ D.dagSize :=
  AlgebraicDecisionDiagram.dagSize_map_le _ D

/-- Upper-bound cost pruning preserves reducedness of an ordered ADD. -/
theorem isReduced_pruneCostAboveADD {V : Type*} [LinearOrder V] (U : ℝ)
    {D : AlgebraicDecisionDiagram V ℝ} (hD : D.IsOrdered) :
    (pruneCostAboveADD U D).IsReduced :=
  AlgebraicDecisionDiagram.isReduced_map _ hD

/-- Upper-bound cost pruning does not increase reduced DAG size. -/
theorem dagSize_pruneCostAboveADD_le {V : Type*} [DecidableEq V] (U : ℝ)
    (D : AlgebraicDecisionDiagram V ℝ) : (pruneCostAboveADD U D).dagSize ≤ D.dagSize :=
  AlgebraicDecisionDiagram.dagSize_map_le _ D

/-- Soundness of lower-bound ADD pruning for maximization. -/
theorem pruneBelowADD_iSup_eq_max {V : Type*} [DecidableEq V] (S : Finset V) (F : PbFun V)
    (b : Assign V) (L : ℝ) (D : AlgebraicDecisionDiagram V ℝ)
    (hD : ∀ b' : SubAssign S, D.eval (overrideAssign S b b'.1) = F (overrideAssign S b b'.1))
    (hL : L ≤ pbElimMaxSet S F b) :
    (⨆ b' : SubAssign S, (pruneBelowADD L D).eval (overrideAssign S b b'.1)) =
      (pbElimMaxSet S F b : EReal) := by
  obtain ⟨bStar, _, hbStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b' : SubAssign S ↦ F (overrideAssign S b b'.1))
  have hmax_eq : F (overrideAssign S b bStar.1) = pbElimMaxSet S F b := by
    rw [pbElimMaxSet_apply, hbStar]
  refine le_antisymm (iSup_le fun b' ↦ ?_) (le_trans ?_ (le_iSup _ bStar))
  · rw [eval_pruneBelowADD, hD b']; split_ifs
    · exact bot_le
    · exact EReal.coe_le_coe_iff.mpr (pbElimMaxSet_apply S F b ▸
        Finset.le_sup' (fun b'' : SubAssign S ↦ F (overrideAssign S b b''.1)) (Finset.mem_univ b'))
  · rw [eval_pruneBelowADD, hD bStar, hmax_eq,
      ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hL h).elim]

/-- Soundness of upper-bound ADD pruning for minimization. -/
theorem pruneCostAboveADD_iInf_eq_min {V : Type*} [DecidableEq V] (S : Finset V) (F : PbFun V)
    (b : Assign V) (U : ℝ) (D : AlgebraicDecisionDiagram V ℝ)
    (hD : ∀ b' : SubAssign S, D.eval (overrideAssign S b b'.1) = F (overrideAssign S b b'.1))
    (hU : pbElimMinSet S F b ≤ U) :
    (⨅ b' : SubAssign S, (pruneCostAboveADD U D).eval (overrideAssign S b b'.1)) =
      (pbElimMinSet S F b : EReal) := by
  obtain ⟨bStar, _, hbStar⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun b' : SubAssign S ↦ F (overrideAssign S b b'.1))
  have hmin_eq : F (overrideAssign S b bStar.1) = pbElimMinSet S F b := by
    rw [pbElimMinSet_apply, hbStar]
  refine le_antisymm (le_trans (iInf_le _ bStar) ?_) (le_iInf fun b' ↦ ?_)
  · rw [eval_pruneCostAboveADD, hD bStar, hmin_eq,
      ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hU h).elim]
  · rw [eval_pruneCostAboveADD, hD b']; split_ifs
    · exact le_top
    · exact EReal.coe_le_coe_iff.mpr (pbElimMinSet_apply S F b ▸
        Finset.inf'_le (fun b'' : SubAssign S ↦ F (overrideAssign S b b''.1)) (Finset.mem_univ b'))

/-- Soundness of pruning an individual ADD `A` to `⊥` where `A + M_G < L`. -/
theorem prunePartialADD_iSup_eq_max {V : Type*} [DecidableEq V] (S : Finset V)
    (A : AlgebraicDecisionDiagram V ℝ) (G : PbFun V) (b : Assign V) (L M_G : ℝ)
    (hG : ∀ b' : SubAssign S, G (overrideAssign S b b'.1) ≤ M_G)
    (hL : L ≤ pbElimMaxSet S (fun a ↦ A.eval a + G a) b) :
    (⨆ b' : SubAssign S,
      ((pruneBelowADD (L - M_G) A).eval (overrideAssign S b b'.1) +
        (G (overrideAssign S b b'.1) : EReal))) =
      (pbElimMaxSet S (fun a ↦ A.eval a + G a) b : EReal) := by
  obtain ⟨bStar, _, hbStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b' : SubAssign S ↦ A.eval (overrideAssign S b b'.1) + G (overrideAssign S b b'.1))
  have hmax_eq : A.eval (overrideAssign S b bStar.1) + G (overrideAssign S b bStar.1) =
      pbElimMaxSet S (fun a ↦ A.eval a + G a) b := by
    rw [pbElimMaxSet_apply, hbStar]
  refine le_antisymm (iSup_le fun b' ↦ ?_) (le_trans ?_ (le_iSup _ bStar))
  · rw [eval_pruneBelowADD]; split_ifs
    · rw [EReal.bot_add]; exact bot_le
    · rw [← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr (pbElimMaxSet_apply S (fun a ↦ A.eval a + G a) b ▸
        Finset.le_sup' (fun b'' : SubAssign S ↦
          A.eval (overrideAssign S b b''.1) + G (overrideAssign S b b''.1)) (Finset.mem_univ b'))
  · have hA_ge : L - M_G ≤ A.eval (overrideAssign S b bStar.1) := by
      have h1 : L ≤ A.eval (overrideAssign S b bStar.1) + G (overrideAssign S b bStar.1) :=
        hmax_eq ▸ hL
      linarith [hG bStar]
    rw [eval_pruneBelowADD, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hA_ge h).elim,
      ← EReal.coe_add, hmax_eq]

end ADDPruning

/-! ### 2. Section 5 Experiment 1: Chain Hybrid Formulas & Table 1 Counterexamples -/

section ChainHybridBenchmark

/-- Variable scope `{v ∈ Finset.range n | i ≤ v ∧ v < i + k}` of the `i`-th chain constraint. -/
def chainConstraintScope (n k : ℕ) (i : Fin (n - k + 1)) : Finset (Finset.range n) :=
  (Finset.range n).attach.filter fun v ↦ i.1 ≤ v.1 ∧ v.1 < i.1 + k

/-- The `i`-th constraint in the Experiment 1 chain hybrid formula: either XOR parity or
cardinality threshold over `chainConstraintScope n k i`. -/
def chainConstraint (n k : ℕ) (isXor rhsXor : Fin (n - k + 1) → Bool)
    (cardK : Fin (n - k + 1) → ℕ) (i : Fin (n - k + 1)) : ConstraintOn (Finset.range n) :=
  if isXor i then ConstraintOn.ofXor (chainConstraintScope n k i) (rhsXor i) 1
  else ConstraintOn.ofCard (chainConstraintScope n k i) (cardK i) 1

/-- Experiment 1 chain hybrid formula on `Finset.range n` with window width `k`. -/
@[reducible] noncomputable def chainHybridFormula (n k : ℕ)
    (isXor rhsXor : Fin (n - k + 1) → Bool) (cardK : Fin (n - k + 1) → ℕ) :
    ConjunctiveFormula ℕ where
  vars := Finset.range n
  clauses := @Finset.image (Fin (n - k + 1)) (ConstraintOn (Finset.range n))
    (Classical.decEq _) (chainConstraint n k isXor rhsXor cardK) Finset.univ

private lemma vars_chainConstraint {n k : ℕ} (hkn : k ≤ n)
    (isXor rhsXor : Fin (n - k + 1) → Bool) (cardK : Fin (n - k + 1) → ℕ)
    (i : Fin (n - k + 1)) :
    (chainConstraint n k isXor rhsXor cardK i).vars = Finset.Ico i.1 (i.1 + k) := by
  have hsc : (chainConstraintScope n k i).image Subtype.val = Finset.Ico i.1 (i.1 + k) := by
    ext v; simp only [chainConstraintScope, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
      true_and, Subtype.exists, Finset.mem_range, Finset.mem_Ico]
    have hik : i.1 + k ≤ n := by omega
    exact ⟨fun ⟨_, _, ⟨h1, h2⟩, rfl⟩ ↦ ⟨h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨v, lt_of_lt_of_le h2 hik, ⟨h1, h2⟩, rfl⟩⟩
  rw [chainConstraint]; split_ifs <;> simp [hsc]

private lemma chainConstraint_inj {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (isXor rhsXor : Fin (n - k + 1) → Bool) (cardK : Fin (n - k + 1) → ℕ) :
    Function.Injective (chainConstraint n k isXor rhsXor cardK) := by
  intro i₁ i₂ heq
  have hv := congrArg ConstraintOn.vars heq
  rw [vars_chainConstraint hkn, vars_chainConstraint hkn] at hv
  have h1 : i₁.1 ∈ Finset.Ico i₂.1 (i₂.1 + k) := hv ▸ Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have h2 : i₂.1 ∈ Finset.Ico i₁.1 (i₁.1 + k) := hv.symm ▸ Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  exact Fin.ext (le_antisymm (Finset.mem_Ico.mp h2).1 (Finset.mem_Ico.mp h1).1)

/-- Symmetric adjacency relation on `Fin (m + 1) ⊕ Fin (m + 1)` attaching a leaf `Sum.inr i`
to each spine vertex `Sum.inl i` of `pathGraph (m + 1)`. -/
def chainTreeAdj (m : ℕ) : Fin (m + 1) ⊕ Fin (m + 1) → Fin (m + 1) ⊕ Fin (m + 1) → Prop
  | Sum.inl i, Sum.inl j => (SimpleGraph.pathGraph (m + 1)).Adj i j
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i = j
  | Sum.inr _, Sum.inr _ => False

/-- Comb tree graph `chainTreeGraph m` underlying the Experiment 1 project-join tree. -/
def chainTreeGraph (m : ℕ) : SimpleGraph (Fin (m + 1) ⊕ Fin (m + 1)) where
  Adj := chainTreeAdj m
  symm := ⟨fun u v h ↦ by
    rcases u with i | i <;> rcases v with j | j
    exacts [(SimpleGraph.pathGraph (m + 1)).symm.symm i j h, h.symm, h.symm, h]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | i
    exacts [(SimpleGraph.pathGraph (m + 1)).loopless.irrefl i h, h]⟩

@[simp] private lemma chainTreeGraph_adj (m : ℕ) (u v : Fin (m + 1) ⊕ Fin (m + 1)) :
    (chainTreeGraph m).Adj u v ↔ chainTreeAdj m u v := Iff.rfl

/-- Canonical linear project-join tree `chainProjectJoinTree` for `chainHybridFormula`. -/
def chainProjectJoinTree (n k : ℕ) (isXor rhsXor : Fin (n - k + 1) → Bool)
    (cardK : Fin (n - k + 1) → ℕ) :
    ProjectJoinTree ℕ (ConstraintOn (Finset.range n)) (Fin (n - k + 1) ⊕ Fin (n - k + 1)) where
  T := chainTreeGraph (n - k)
  root := Sum.inl ⟨n - k, Nat.lt_succ_self (n - k)⟩
  gamma v := match v with
    | Sum.inl i => chainConstraint n k isXor rhsXor cardK i
    | Sum.inr i => chainConstraint n k isXor rhsXor cardK i
  pi v := match v with
    | Sum.inl i => if i.1 < n - k then {i.1} else Finset.Ico (n - k) n
    | Sum.inr _ => ∅

private def walkCastStart {V : Type*} {G : SimpleGraph V} {u u' w : V}
    (h : u = u') (p : G.Walk u' w) : G.Walk u w :=
  h ▸ p

private lemma walkCastStart_length {V : Type*} {G : SimpleGraph V} {u u' w : V}
    (h : u = u') (p : G.Walk u' w) : (walkCastStart h p).length = p.length := by
  subst h; rfl

private def projectChainWalk {m : ℕ} :
    ∀ {u w : Fin (m + 1) ⊕ Fin (m + 1)}, (chainTreeGraph m).Walk u w →
      (SimpleGraph.pathGraph (m + 1)).Walk (Sum.elim id id u) (Sum.elim id id w)
  | _, _, .nil => .nil
  | Sum.inl _, _, .cons (v := Sum.inl _) h q =>
    SimpleGraph.Walk.cons (show (SimpleGraph.pathGraph (m + 1)).Adj _ _ from h)
      (projectChainWalk q)
  | Sum.inl i, _, .cons (v := Sum.inr j) h q =>
    walkCastStart (show Sum.elim id id (Sum.inl i) = Sum.elim id id (Sum.inr j) from h)
      (projectChainWalk q)
  | Sum.inr i, _, .cons (v := Sum.inl j) h q =>
    walkCastStart (show Sum.elim id id (Sum.inr i) = Sum.elim id id (Sum.inl j) from h)
      (projectChainWalk q)
  | Sum.inr _, _, .cons (v := Sum.inr _) h _ => False.elim h

private lemma projectChainWalk_length {m : ℕ} :
    ∀ {u w : Fin (m + 1) ⊕ Fin (m + 1)} (p : (chainTreeGraph m).Walk u w),
      (projectChainWalk p).length ≤ p.length
  | _, _, .nil => le_rfl
  | Sum.inl _, _, .cons (v := Sum.inl _) _ q => Nat.succ_le_succ (projectChainWalk_length q)
  | Sum.inl _, _, .cons (v := Sum.inr _) _ q => by
    dsimp only [projectChainWalk]; rw [walkCastStart_length]
    exact (projectChainWalk_length q).trans (Nat.le_succ _)
  | Sum.inr _, _, .cons (v := Sum.inl _) _ q => by
    dsimp only [projectChainWalk]; rw [walkCastStart_length]
    exact (projectChainWalk_length q).trans (Nat.le_succ _)
  | Sum.inr _, _, .cons (v := Sum.inr _) h _ => False.elim h

private def liftChainWalk {m : ℕ} :
    ∀ {i j : Fin (m + 1)},
      (SimpleGraph.pathGraph (m + 1)).Walk i j →
        (chainTreeGraph m).Walk (Sum.inl i) (Sum.inl j)
  | _, _, .nil => .nil
  | _, _, .cons h q =>
    SimpleGraph.Walk.cons (show (chainTreeGraph m).Adj (Sum.inl _) (Sum.inl _) from h)
      (liftChainWalk q)

private def projectChainDeleteWalk_clean {m : ℕ} (i₀ j₀ : Fin (m + 1)) :
    ∀ {u w : Fin (m + 1) ⊕ Fin (m + 1)},
      ((chainTreeGraph m).deleteEdges {s(Sum.inl i₀, Sum.inl j₀)}).Walk u w →
        ((SimpleGraph.pathGraph (m + 1)).deleteEdges {s(i₀, j₀)}).Walk
          (Sum.elim id id u) (Sum.elim id id w)
  | _, _, .nil => .nil
  | Sum.inl _, _, .cons (v := Sum.inl _) h q => by
    rw [SimpleGraph.deleteEdges_adj] at h
    refine SimpleGraph.Walk.cons (SimpleGraph.deleteEdges_adj.mpr ⟨h.1, fun heq ↦ h.2 ?_⟩)
      (projectChainDeleteWalk_clean i₀ j₀ q)
    simp only [Set.mem_singleton_iff, Sym2.eq_iff] at heq ⊢
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | Sum.inl i, _, .cons (v := Sum.inr j) h q =>
    walkCastStart (show i = j from h.1) (projectChainDeleteWalk_clean i₀ j₀ q)
  | Sum.inr i, _, .cons (v := Sum.inl j) h q =>
    walkCastStart (show i = j from h.1) (projectChainDeleteWalk_clean i₀ j₀ q)
  | Sum.inr _, _, .cons (v := Sum.inr _) h _ => False.elim h.1

private lemma isBridge_chainTree_leaf (m : ℕ) (i : Fin (m + 1)) :
    (chainTreeGraph m).IsBridge s(Sum.inl i, Sum.inr i) := by
  rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
  have hadj := p.reverse.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  rw [SimpleGraph.deleteEdges_adj] at hadj
  rcases h : p.reverse.snd with w | w
  · rw [h] at hadj
    obtain rfl : i = w := hadj.1
    exact hadj.2 (by simp [Sym2.eq_swap])
  · rw [h] at hadj; exact hadj.1

/-- `chainTreeGraph m` is a tree for every `m : ℕ`. -/
theorem isTree_chainTreeGraph (m : ℕ) : (chainTreeGraph m).IsTree := by
  have hpath := SimpleGraph.isTree_pathGraph_add_one m
  have hreach : ∀ u : Fin (m + 1) ⊕ Fin (m + 1),
      (chainTreeGraph m).Reachable (Sum.inl 0) u := by
    rintro (i | i)
    · obtain ⟨p⟩ := hpath.connected 0 i; exact ⟨liftChainWalk p⟩
    · obtain ⟨p⟩ := hpath.connected 0 i
      exact ⟨(liftChainWalk p).concat
        (show (chainTreeGraph m).Adj (Sum.inl i) (Sum.inr i) from rfl)⟩
  refine ⟨⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩,
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv ↦ ?_⟩
  rcases u with i | i <;> rcases v with j | j
  · rw [SimpleGraph.isBridge_iff]; rintro ⟨p⟩
    exact (SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hpath.isAcyclic huv))
      ⟨projectChainDeleteWalk_clean i j p⟩
  · obtain rfl : i = j := huv; exact isBridge_chainTree_leaf m i
  · obtain rfl : i = j := huv; rw [Sym2.eq_swap]; exact isBridge_chainTree_leaf m i
  · exact huv.elim

private lemma pathGraph_walk_diff_le {n : ℕ} :
    ∀ {i j : Fin n} (p : (SimpleGraph.pathGraph n).Walk i j),
      i.1 ≤ j.1 + p.length ∧ j.1 ≤ i.1 + p.length
  | _, _, .nil => ⟨le_rfl, le_rfl⟩
  | i, _, .cons (v := k) h q => by
    rw [SimpleGraph.pathGraph_adj] at h
    have ih := pathGraph_walk_diff_le q
    rw [SimpleGraph.Walk.length_cons]
    rcases h with h1 | h2 <;> omega

private lemma chainTreeGraph_diff_le_dist {m : ℕ} (u v : Fin (m + 1) ⊕ Fin (m + 1)) :
    (Sum.elim id id u).1 ≤ (Sum.elim id id v).1 + (chainTreeGraph m).dist u v ∧
    (Sum.elim id id v).1 ≤ (Sum.elim id id u).1 + (chainTreeGraph m).dist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨q, _, hq⟩ := (isTree_chainTreeGraph m).connected.exists_path_of_dist u v
    have hd := pathGraph_walk_diff_le (projectChainWalk q)
    have hl := projectChainWalk_length q
    omega

private lemma chainTreeGraph_walk_down {m : ℕ} :
    ∀ (d : ℕ) (a b : Fin (m + 1)), a.1 - b.1 = d → b.1 ≤ a.1 →
      (chainTreeGraph m).dist (Sum.inl a) (Sum.inl b) ≤ d
  | 0, a, b, hab, hba => by obtain rfl : a = b := Fin.ext (by omega); simp
  | d + 1, a, b, hab, hba => by
    have ha1 : a.1 - 1 < m + 1 := by omega
    obtain ⟨q, _, hq⟩ := (isTree_chainTreeGraph m).connected.exists_path_of_dist
      (Sum.inl ⟨a.1 - 1, ha1⟩) (Sum.inl b)
    have h1 : q.length ≤ d :=
      hq ▸ chainTreeGraph_walk_down d ⟨a.1 - 1, ha1⟩ b (by dsimp; omega) (by dsimp; omega)
    have hadj : (chainTreeGraph m).Adj (Sum.inl a) (Sum.inl ⟨a.1 - 1, ha1⟩) := by
      change (SimpleGraph.pathGraph (m + 1)).Adj a ⟨a.1 - 1, ha1⟩
      rw [SimpleGraph.pathGraph_adj]; right; dsimp; omega
    exact (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj q)).trans (by simp; omega)

private lemma chainTreeGraph_dist_inl {m : ℕ} (i : Fin (m + 1)) :
    (chainTreeGraph m).dist (Sum.inl ⟨m, Nat.lt_succ_self m⟩) (Sum.inl i) = m - i.1 := by
  have hle := chainTreeGraph_walk_down (m - i.1) ⟨m, Nat.lt_succ_self m⟩ i rfl
    (Nat.lt_succ_iff.mp i.2)
  have hge := (chainTreeGraph_diff_le_dist (Sum.inl ⟨m, Nat.lt_succ_self m⟩) (Sum.inl i)).1
  simp only [Sum.elim_inl, id_eq] at hge; omega

private lemma chainTreeGraph_dist_inr {m : ℕ} (i : Fin (m + 1)) :
    (chainTreeGraph m).dist (Sum.inl ⟨m, Nat.lt_succ_self m⟩) (Sum.inr i) = (m - i.1) + 1 := by
  let r : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hadj : (chainTreeGraph m).Adj (Sum.inl i) (Sum.inr i) := rfl
  obtain ⟨p, _, hp⟩ :=
    (isTree_chainTreeGraph m).connected.exists_path_of_dist (Sum.inl r) (Sum.inl i)
  have hle : (chainTreeGraph m).dist (Sum.inl r) (Sum.inr i) ≤ (m - i.1) + 1 :=
    (SimpleGraph.dist_le (p.concat hadj)).trans
      (by rw [SimpleGraph.Walk.length_concat, hp, chainTreeGraph_dist_inl])
  have hge : (m - i.1) + 1 ≤ (chainTreeGraph m).dist (Sum.inl r) (Sum.inr i) := by
    obtain ⟨q, _, hq⟩ :=
      (isTree_chainTreeGraph m).connected.exists_path_of_dist (Sum.inl r) (Sum.inr i)
    have hq_ne : ¬q.reverse.Nil := SimpleGraph.Walk.not_nil_of_ne (by simp)
    have hadj_rev := q.reverse.adj_snd hq_ne
    have hlen : (SimpleGraph.Walk.cons hadj_rev q.reverse.tail).length = q.reverse.length :=
      congrArg SimpleGraph.Walk.length (SimpleGraph.Walk.cons_tail_eq q.reverse hq_ne)
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_reverse] at hlen
    rcases hw : q.reverse.snd with j | j
    · rw [hw] at hadj_rev
      obtain rfl : i = j := hadj_rev
      have hj : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
      have hd := (pathGraph_walk_diff_le (projectChainWalk q.reverse.tail)).2
      have hl := projectChainWalk_length q.reverse.tail
      have hsnd : (Sum.elim id id q.reverse.snd).1 = i.1 := by rw [hw]; rfl
      have hr : (Sum.elim id id (Sum.inl r)).1 = m := rfl
      rw [hsnd, hr] at hd
      omega
    · rw [hw] at hadj_rev; exact False.elim hadj_rev
  exact le_antisymm hle hge

private lemma chainTreeGraph_isChild_iff {m : ℕ} :
    let hT := isTree_chainTreeGraph m
    let root : Fin (m + 1) ⊕ Fin (m + 1) := Sum.inl ⟨m, Nat.lt_succ_self m⟩
    ∀ u v, hT.IsChild root u v ↔
      (∃ i j : Fin (m + 1), u = Sum.inl i ∧ v = Sum.inl j ∧ j.1 + 1 = i.1) ∨
      (∃ i : Fin (m + 1), u = Sum.inl i ∧ v = Sum.inr i) := by
  intro hT root u v; rw [hT.isChild_iff_adj_and_dist_eq]
  rcases u with i | i <;> rcases v with j | j
  · simp only [chainTreeGraph_adj, chainTreeAdj, SimpleGraph.pathGraph_adj]
    rw [chainTreeGraph_dist_inl i, chainTreeGraph_dist_inl j]
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2; have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    refine ⟨fun ⟨h, hd⟩ ↦ Or.inl ⟨i, j, rfl, rfl, by omega⟩, ?_⟩
    rintro (⟨_, _, ha, hb, hij⟩ | ⟨_, _, h⟩)
    · obtain rfl : i = _ := Sum.inl.inj ha; obtain rfl : j = _ := Sum.inl.inj hb
      exact ⟨Or.inr (by omega), by omega⟩
    · cases h
  · simp only [chainTreeGraph_adj, chainTreeAdj]
    rw [chainTreeGraph_dist_inl i, chainTreeGraph_dist_inr j]
    refine ⟨fun ⟨hij, _⟩ ↦ Or.inr ⟨i, rfl, congrArg Sum.inr hij.symm⟩, ?_⟩
    rintro (⟨_, _, _, h, _⟩ | ⟨_, ha, hb⟩)
    · cases h
    · obtain rfl : i = _ := Sum.inl.inj ha; obtain rfl : j = _ := Sum.inr.inj hb
      exact ⟨rfl, rfl⟩
  · simp only [chainTreeGraph_adj, chainTreeAdj]
    rw [chainTreeGraph_dist_inr i, chainTreeGraph_dist_inl j]
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    refine ⟨fun ⟨hij, hd⟩ ↦ ?_, ?_⟩
    · obtain rfl : i = j := hij; omega
    · rintro (⟨_, _, h, _⟩ | ⟨_, h, _⟩) <;> cases h
  · simp only [chainTreeGraph_adj, chainTreeAdj]
    refine ⟨fun ⟨h, _⟩ ↦ False.elim h, ?_⟩
    rintro (⟨_, _, h, _⟩ | ⟨_, h, _⟩) <;> cases h

private lemma chainTreeGraph_isAncestor_inl {m : ℕ} :
    let hT := isTree_chainTreeGraph m
    let root : Fin (m + 1) ⊕ Fin (m + 1) := Sum.inl ⟨m, Nat.lt_succ_self m⟩
    ∀ (i : Fin (m + 1)) (v : Fin (m + 1) ⊕ Fin (m + 1)),
      hT.IsAncestor root (Sum.inl i) v ↔
        (∃ j : Fin (m + 1), v = Sum.inl j ∧ j.1 ≤ i.1) ∨
        (∃ j : Fin (m + 1), v = Sum.inr j ∧ j.1 ≤ i.1) := by
  intro hT root i v
  have hinl : ∀ j : Fin (m + 1),
      hT.IsAncestor root (Sum.inl i) (Sum.inl j) ↔ j.1 ≤ i.1 := fun j ↦ by
    rw [hT.isAncestor_iff_dist_add_dist_eq, chainTreeGraph_dist_inl, chainTreeGraph_dist_inl]
    have hi : i.1 ≤ m := Nat.lt_succ_iff.mp i.2; have hj : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    refine ⟨fun hd ↦ by omega, fun hji ↦ ?_⟩
    have h1 := chainTreeGraph_walk_down (i.1 - j.1) i j rfl hji
    have h2 := (chainTreeGraph_diff_le_dist (Sum.inl i) (Sum.inl j)).1
    simp only [Sum.elim_inl, id_eq] at h2; omega
  rcases v with j | j
  · simp [hinl]
  · have hchild : hT.IsChild root (Sum.inl j) (Sum.inr j) :=
      (chainTreeGraph_isChild_iff (Sum.inl j) (Sum.inr j)).mpr (Or.inr ⟨j, rfl, rfl⟩)
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root,
      hT.isAncestor_treeParent_of_isChild hchild]
    simp [hinl]

private lemma chainTreeGraph_leaves_and_internals {m : ℕ} :
    let hT := isTree_chainTreeGraph m
    let root : Fin (m + 1) ⊕ Fin (m + 1) := Sum.inl ⟨m, Nat.lt_succ_self m⟩
    (∀ v, v ∈ treeLeaves (chainTreeGraph m) hT root ↔ ∃ i, v = Sum.inr i) ∧
    (∀ v, v ∈ treeInternalNodes (chainTreeGraph m) hT root ↔ ∃ i, v = Sum.inl i) := by
  intro hT root; refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [mem_treeLeaves_iff]; rcases v with i | i
    · simp only [reduceCtorEq, exists_false, iff_false, not_forall, not_not]
      exact ⟨Sum.inr i, (chainTreeGraph_isChild_iff (Sum.inl i) (Sum.inr i)).mpr
        (Or.inr ⟨i, rfl, rfl⟩)⟩
    · simp only [Sum.inr.injEq, exists_eq', iff_true]; intro u hu
      rcases (chainTreeGraph_isChild_iff (Sum.inr i) u).mp hu with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;>
        cases h
  · rw [mem_treeInternalNodes_iff]; rcases v with i | i
    · simp only [Sum.inl.injEq, exists_eq', iff_true]
      exact ⟨Sum.inr i, (chainTreeGraph_isChild_iff (Sum.inl i) (Sum.inr i)).mpr
        (Or.inr ⟨i, rfl, rfl⟩)⟩
    · simp only [reduceCtorEq, exists_false, iff_false, not_exists]; intro u hu
      rcases (chainTreeGraph_isChild_iff (Sum.inr i) u).mp hu with ⟨_, _, h, _⟩ | ⟨_, h, _⟩ <;>
        cases h

/-- **Experiment 1 Project-Join Tree Validity**: For `1 ≤ k` and `k ≤ n`, `chainProjectJoinTree`
is a valid project-join tree for `chainHybridFormula`. -/
theorem isProjectJoinTree_chainProjectJoinTree (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (isXor rhsXor : Fin (n - k + 1) → Bool) (cardK : Fin (n - k + 1) → ℕ) :
    IsProjectJoinTree (chainHybridFormula n k isXor rhsXor cardK)
      (chainProjectJoinTree n k isXor rhsXor cardK) := by
  classical
  obtain ⟨hleaf_iff, hint_iff⟩ := chainTreeGraph_leaves_and_internals (m := n - k)
  refine ⟨isTree_chainTreeGraph (n - k), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv; obtain ⟨i, rfl⟩ := (hleaf_iff v).mp hv
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · intro v₁ hv₁ v₂ hv₂ heq
    obtain ⟨i₁, rfl⟩ := (hleaf_iff v₁).mp hv₁; obtain ⟨i₂, rfl⟩ := (hleaf_iff v₂).mp hv₂
    exact congrArg Sum.inr (chainConstraint_inj hk hkn isXor rhsXor cardK heq)
  · intro c hc; rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    exact ⟨Sum.inr i, (hleaf_iff (Sum.inr i)).mpr ⟨i, rfl⟩, rfl⟩
  · intro v₁ hv₁ v₂ hv₂ hne
    obtain ⟨i₁, rfl⟩ := (hint_iff v₁).mp hv₁; obtain ⟨i₂, rfl⟩ := (hint_iff v₂).mp hv₂
    have hi12 : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    dsimp only [chainProjectJoinTree] at hx₁ hx₂
    split_ifs at hx₁ hx₂ with h1 h2
    · rw [Finset.mem_singleton] at hx₁ hx₂; exact hi12 (Fin.ext (hx₁.symm.trans hx₂))
    · rw [Finset.mem_singleton] at hx₁; rw [Finset.mem_Ico] at hx₂; omega
    · rw [Finset.mem_singleton] at hx₂; rw [Finset.mem_Ico] at hx₁; omega
    · exact hi12 (Fin.ext (by omega))
  · ext x; simp only [Finset.mem_biUnion]; constructor
    · rintro ⟨v, hv, hx⟩; obtain ⟨i, rfl⟩ := (hint_iff v).mp hv
      dsimp only [chainProjectJoinTree] at hx; split_ifs at hx
      · rw [Finset.mem_singleton] at hx; subst hx; exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_Ico] at hx; exact Finset.mem_range.mpr hx.2
    · intro hx; change x ∈ Finset.range n at hx; rw [Finset.mem_range] at hx
      by_cases hlt : x < n - k
      · exact ⟨Sum.inl ⟨x, by omega⟩, (hint_iff _).mpr ⟨⟨x, by omega⟩, rfl⟩,
          by simp [chainProjectJoinTree, hlt]⟩
      · refine ⟨Sum.inl ⟨n - k, Nat.lt_succ_self _⟩,
          (hint_iff _).mpr ⟨⟨n - k, Nat.lt_succ_self _⟩, rfl⟩, ?_⟩
        simp only [chainProjectJoinTree, lt_irrefl, ↓reduceIte, Finset.mem_Ico]
        exact ⟨by omega, hx⟩
  · intro v hv x hxpi l hl hxvars
    obtain ⟨i, rfl⟩ := (hint_iff v).mp hv; obtain ⟨j, rfl⟩ := (hleaf_iff l).mp hl
    dsimp only [chainProjectJoinTree] at hxvars hxpi ⊢
    rw [vars_chainConstraint hkn, Finset.mem_Ico] at hxvars
    rw [SimpleGraph.IsTree.mem_sector_iff, chainTreeGraph_isAncestor_inl]
    refine Or.inr ⟨j, rfl, ?_⟩
    split_ifs at hxpi
    · rw [Finset.mem_singleton] at hxpi; omega
    · rw [Finset.mem_Ico] at hxpi; omega

/-- **Experiment 1 Exact Tree Width**: For `1 ≤ k` and `k ≤ n`, the width of `chainProjectJoinTree`
is exactly `k`. -/
theorem treeWidth_chainProjectJoinTree_eq (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (isXor rhsXor : Fin (n - k + 1) → Bool) (cardK : Fin (n - k + 1) → ℕ)
    (hT : (chainProjectJoinTree n k isXor rhsXor cardK).T.IsTree) :
    treeWidth (f := chainHybridFormula n k isXor rhsXor cardK)
      (chainProjectJoinTree n k isXor rhsXor cardK) hT = k := by
  let f := chainHybridFormula n k isXor rhsXor cardK
  let P : ProjectJoinTree ℕ (ConstraintOn f.vars) (Fin (n - k + 1) ⊕ Fin (n - k + 1)) :=
    chainProjectJoinTree n k isXor rhsXor cardK
  change treeWidth P hT = k
  obtain ⟨hleaf_iff, hint_iff⟩ := chainTreeGraph_leaves_and_internals (m := n - k)
  rw [show isTree_chainTreeGraph (n - k) = hT from Subsingleton.elim _ _] at hleaf_iff hint_iff
  have hisc : ∀ u v, hT.IsChild P.root u v ↔
      (∃ i j : Fin (n - k + 1), u = Sum.inl i ∧ v = Sum.inl j ∧ j.1 + 1 = i.1) ∨
      (∃ i : Fin (n - k + 1), u = Sum.inl i ∧ v = Sum.inr i) :=
    chainTreeGraph_isChild_iff (m := n - k)
  have hnv_inr : ∀ i : Fin (n - k + 1),
      nodeVars P hT (Sum.inr i) = Finset.Ico i.1 (i.1 + k) := fun i ↦ by
    rw [nodeVars_leaf P hT ((hleaf_iff (Sum.inr i)).mpr ⟨i, rfl⟩)]
    exact vars_chainConstraint hkn isXor rhsXor cardK i
  have hnv_inl : ∀ m : ℕ, ∀ i : Fin (n - k + 1), i.1 = m →
      nodeVars P hT (Sum.inl i) =
        if i.1 < n - k then Finset.Ico (i.1 + 1) (i.1 + k) else ∅ := by
    intro m; induction m with
    | zero =>
      intro i hi0
      have hch_eq : nodeChildren P.T hT P.root (Sum.inl i) = {Sum.inr i} := by
        ext u; rw [mem_nodeChildren_iff, Finset.mem_singleton, hisc]
        rcases u with j | j <;> simp
        omega
      rw [nodeVars_internal P hT ((hint_iff (Sum.inl i)).mpr ⟨i, rfl⟩), hch_eq,
        Finset.singleton_biUnion, hnv_inr i]
      dsimp only [P, chainProjectJoinTree]; split_ifs
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
      · exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Ico_subset_Ico (by omega) (by omega))
    | succ m ih =>
      intro i him
      have hm_lt : m < n - k + 1 := by omega
      let iPrev : Fin (n - k + 1) := ⟨m, hm_lt⟩
      have hch_eq : nodeChildren P.T hT P.root (Sum.inl i) = {Sum.inl iPrev, Sum.inr i} := by
        ext u; rw [mem_nodeChildren_iff, Finset.mem_insert, Finset.mem_singleton, hisc]
        rcases u with j | j
        · simp only [Sum.inl.injEq, exists_and_left, ↓existsAndEq, true_and, exists_eq_left',
            reduceCtorEq, and_false, exists_const, or_false]
          rw [Fin.ext_iff]; dsimp [iPrev]; constructor <;> omega
        · simp
      have hih := ih iPrev rfl
      simp only [iPrev, show m < n - k by omega, ↓reduceIte] at hih
      rw [nodeVars_internal P hT ((hint_iff (Sum.inl i)).mpr ⟨i, rfl⟩), hch_eq,
        Finset.biUnion_insert, Finset.singleton_biUnion, hih, hnv_inr i]
      have hunion : Finset.Ico (m + 1) (m + k) ∪ Finset.Ico i.1 (i.1 + k) =
          Finset.Ico i.1 (i.1 + k) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
      rw [hunion]; dsimp only [P, chainProjectJoinTree]; split_ifs
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_singleton]; omega
      · exact Finset.sdiff_eq_empty_iff_subset.mpr (Finset.Ico_subset_Ico (by omega) (by omega))
  have hsz : ∀ v, nodeSize P hT v = k := by
    intro v; rcases v with i | i
    · have hvI : Sum.inl i ∈ treeInternalNodes P.T hT P.root := (hint_iff (Sum.inl i)).mpr ⟨i, rfl⟩
      rw [nodeSize_internal P hT hvI, hnv_inl i.1 i rfl]
      dsimp only [P, chainProjectJoinTree]; split_ifs
      · have heq : Finset.Ico (i.1 + 1) (i.1 + k) ∪ {i.1} = Finset.Ico i.1 (i.1 + k) := by
          ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [heq, Nat.card_Ico]; omega
      · have hnk : n - k = i.1 := by omega
        rw [Finset.empty_union, Nat.card_Ico]; omega
    · rw [nodeSize_leaf P hT ((hleaf_iff (Sum.inr i)).mpr ⟨i, rfl⟩), hnv_inr i, Nat.card_Ico]
      omega
  exact le_antisymm (Finset.sup_le fun v _ ↦ le_of_eq (hsz v))
    (le_trans (le_of_eq (hsz (Sum.inl ⟨n - k, Nat.lt_succ_self (n - k)⟩)).symm)
      (nodeSize_le_treeWidth P hT _))

/-- **Non-Vacuous Benchmark Witness**: Concrete `n = 5, k = 3` alternating XOR/cardinality chain
hybrid formula with valid project-join tree of exact width `3`, incidence-graph treewidth at most
`3`, compiled Algorithm 1 (`dpmsSolve`) correctness, Theorem 3 (`dpmsWork`) complexity bound, and
sound ADD bound pruning. -/
theorem chainHybrid_width3_witness :
    let isXor : Fin 3 → Bool := fun i ↦ i.1 % 2 == 0
    let rhsXor : Fin 3 → Bool := fun _ ↦ true
    let cardK : Fin 3 → ℕ := fun _ ↦ 2
    let f := chainHybridFormula 5 3 isXor rhsXor cardK
    let P : ProjectJoinTree ℕ (ConstraintOn f.vars) (Fin 3 ⊕ Fin 3) :=
      chainProjectJoinTree 5 3 isXor rhsXor cardK
    ∃ hP : IsProjectJoinTree f P,
      treeWidth P hP.isTree = 3 ∧
      (incidenceGraph f).HasTreewidthLe 3 ∧
      (let res := dpmsSolve P hP.isTree
       res.1.IsReduced ∧
         res.1.eval (fun _ ↦ false) = maxSATVal f ∧
         objectiveFun f res.2 = maxSATVal f ∧
         IsMaxSATMaximizer f (restrictAssign f.vars res.2)) ∧
      dpmsWork P hP.isTree ≤ 80 * 3 * 2 ^ 3 * formulaSize f ∧
      ∃ D : AlgebraicDecisionDiagram ℕ ℝ,
        D.IsReduced ∧
        (pruneBelowADD 1 D).IsReduced ∧
        (pruneBelowADD 1 D).dagSize ≤ D.dagSize := by
  intro isXor rhsXor cardK f P
  classical
  have hP := isProjectJoinTree_chainProjectJoinTree 5 3 (by decide) (by decide) isXor rhsXor cardK
  have htw : treeWidth P hP.isTree = 3 :=
    treeWidth_chainProjectJoinTree_eq 5 3 (by decide) (by decide) isXor rhsXor cardK hP.isTree
  have hinc := incidenceGraph_hasTreewidthLe hP
  rw [htw] at hinc
  have hne_cl : f.clauses.Nonempty := ⟨chainConstraint 5 3 isXor rhsXor cardK 0,
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hne_vars : ∀ c ∈ f.clauses, c.vars.Nonempty := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
    refine ⟨i.1, ?_⟩
    rw [vars_chainConstraint (n := 5) (k := 3) (by decide) isXor rhsXor cardK i, Finset.mem_Ico]
    omega
  have hcover : f.vars ⊆ f.clauses.biUnion ConstraintOn.vars := fun x hx ↦ by
    change x ∈ Finset.range 5 at hx
    rw [Finset.mem_range] at hx
    rw [Finset.mem_biUnion]
    by_cases hx3 : x < 3
    · refine ⟨chainConstraint 5 3 isXor rhsXor cardK 0,
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [vars_chainConstraint (n := 5) (k := 3) (by decide) isXor rhsXor cardK 0, Finset.mem_Ico]
      simp; omega
    · refine ⟨chainConstraint 5 3 isXor rhsXor cardK 2,
        Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, ?_⟩
      rw [vars_chainConstraint (n := 5) (k := 3) (by decide) isXor rhsXor cardK 2, Finset.mem_Ico]
      simp; omega
  have hwork := dpmsWork_le_of_nonempty_clauses hP hP.isTree (le_of_eq htw)
    hne_cl hne_vars hcover
  let D : AlgebraicDecisionDiagram ℕ ℝ :=
    AlgebraicDecisionDiagram.branch 0
      (AlgebraicDecisionDiagram.leaf 0) (AlgebraicDecisionDiagram.leaf 2)
  have hD : D.IsReduced := by simp [D]
  exact ⟨hP, htw, hinc, dpmsSolve_correct P hP hP.isTree, hwork,
    D, hD, isReduced_pruneBelowADD 1 hD.isOrdered, dagSize_pruneBelowADD_le 1 D⟩

private lemma dagSize_unitPBConstraint_eq (m : ℕ) :
    let X : Finset ℕ := Finset.range (2 * m)
    let vars : Finset X := Finset.univ
    let coeff : X → ℤ := fun _ ↦ 1
    let c : ConstraintOn X := ConstraintOn.ofPB vars coeff (m : ℤ) 1
    (compileConstraintADD c).dagSize =
      (AlgebraicDecisionDiagram.cardNatADD (1 : ℝ) 0 0 (2 * m) m).dagSize := by
  intro X vars coeff c
  have hl : (vars.image Subtype.val).card = 2 * m := by
    have himg : vars.image Subtype.val = Finset.range (2 * m) := by
      ext x; simp [vars, X]
    rw [himg, Finset.card_range]
  rw [compileConstraintADD_ofPB_eq vars coeff (m : ℤ) 1, AlgebraicDecisionDiagram.pbADD_def]
  have hnat : AlgebraicDecisionDiagram.pbNatADD
      (fun i ↦ if h : i < (vars.image Subtype.val).card then
        pbCoeffOnFin vars coeff ⟨i, h⟩ else 0) (1 : ℝ) 0 0 (vars.image Subtype.val).card (m : ℤ) =
      AlgebraicDecisionDiagram.cardNatADD (1 : ℝ) 0 0 (2 * m) m := by
    refine AlgebraicDecisionDiagram.eq_of_isReduced_of_eval_eq
      (AlgebraicDecisionDiagram.isReduced_pbNatADD _ (1 : ℝ) 0 0 _ (m : ℤ))
      (AlgebraicDecisionDiagram.isReduced_cardNatADD (1 : ℝ) 0 0 (2 * m) m) fun b ↦ ?_
    rw [AlgebraicDecisionDiagram.eval_pbNatADD, AlgebraicDecisionDiagram.eval_cardNatADD]
    have hsum : (∑ j ∈ Finset.range (vars.image Subtype.val).card,
        if b (0 + j) = true then
          (if h : 0 + j < (vars.image Subtype.val).card then
            pbCoeffOnFin vars coeff ⟨0 + j, h⟩ else 0)
        else 0) =
        (((Finset.range (2 * m)).filter (fun j ↦ b (0 + j) = true)).card : ℤ) := by
      rw [← Finset.sum_filter]
      trans (∑ _j ∈ (Finset.range (vars.image Subtype.val).card).filter
          (fun j ↦ b (0 + j) = true), (1 : ℤ))
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj' : j < (vars.image Subtype.val).card :=
          Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        split_ifs with hlt <;> [simp [pbCoeffOnFin, coeff]; omega]
      · rw [Finset.sum_const, nsmul_eq_mul, mul_one, hl]
    rw [hsum]; simp only [Int.ofNat_le]
  rw [hnat]
  exact AlgebraicDecisionDiagram.dagSize_embedFinVars_eq
    (AlgebraicDecisionDiagram.strictMono_finOrderEmb _)
    (by simpa [hl] using AlgebraicDecisionDiagram.vars_cardNatADD_subset (1 : ℝ) 0 0 (2 * m) m)

/-- **Table 1 Counterexample (General Family)**: for every constant `C : ℕ`, there exists a
unit-weight (`M = 1`) linear pseudo-Boolean constraint `c` on `l = 2 * m` variables whose compiled
reduced ADD has `dagSize ≥ m * (m + 1) / 2 + 2 > C * (1 * vars.card)`, refuting the `O(M * l)`
claim in Row 4 of Table 1 (`DPMS.tex:314`). -/
theorem exists_pbConstraint_dagSize_gt_linear_bound :
    ∀ C : ℕ, ∃ m : ℕ, 0 < m ∧
      let X : Finset ℕ := Finset.range (2 * m)
      let vars : Finset X := Finset.univ
      let coeff : X → ℤ := fun _ ↦ 1
      let c : ConstraintOn X := ConstraintOn.ofPB vars coeff (m : ℤ) 1
      vars.card = 2 * m ∧
        (∀ v ∈ vars, Int.natAbs (coeff v) ≤ 1) ∧
        (compileConstraintADD c).dagSize ≥ m * (m + 1) / 2 + 2 ∧
        (compileConstraintADD c).dagSize > C * (1 * vars.card) := by
  intro C; refine ⟨4 * C + 1, Nat.succ_pos (4 * C), ?_⟩
  intro X vars coeff c
  have hcard : vars.card = 2 * (4 * C + 1) := by simp [vars, X]
  have hM : ∀ v ∈ vars, Int.natAbs (coeff v) ≤ 1 := fun _ _ ↦ le_rfl
  have hge := AlgebraicDecisionDiagram.dagSize_cardNatADD_majority_ge
    (one_ne_zero : (1 : ℝ) ≠ 0) (Nat.succ_pos (4 * C))
  have hdag := dagSize_unitPBConstraint_eq (4 * C + 1)
  change (compileConstraintADD c).dagSize =
    (AlgebraicDecisionDiagram.cardNatADD (1 : ℝ) 0 0 (2 * (4 * C + 1)) (4 * C + 1)).dagSize at hdag
  have hmul : (4 * C + 1) * (4 * C + 1 + 1) / 2 = (4 * C + 1) * (2 * C + 1) := by
    rw [show (4 * C + 1) * (4 * C + 1 + 1) = ((4 * C + 1) * (2 * C + 1)) * 2 by ring,
      Nat.mul_div_cancel _ (by decide : 0 < 2)]
  have hlt : C * (1 * (2 * (4 * C + 1))) < (4 * C + 1) * (2 * C + 1) + 2 := by nlinarith
  have hgt : (compileConstraintADD c).dagSize > C * (1 * vars.card) := by
    rw [hcard, hdag]; exact lt_of_lt_of_le (lt_of_lt_of_le hlt (by rw [← hmul])) hge
  exact ⟨hcard, hM, hdag ▸ hge, hgt⟩

/-- **Table 1 Counterexample (`m = 4` Majority Witness)**: explicit `m = 4`, `l = 8`, `M = 1`
unit-weight linear pseudo-Boolean constraint `c` whose compiled reduced ADD is reduced and
satisfies `dagSize ≥ 12 > 8 = 1 * 8` while respecting the repaired bound
`dagSize ≤ 2 + vars.card + 1 * vars.card * (vars.card - 1)`. -/
theorem majority_pbConstraint_m4_witness :
    let X : Finset ℕ := Finset.range 8
    let vars : Finset X := Finset.univ
    let coeff : X → ℤ := fun _ ↦ 1
    let c : ConstraintOn X := ConstraintOn.ofPB vars coeff 4 1
    (compileConstraintADD c).IsReduced ∧
      vars.card = 8 ∧
      (∀ v ∈ vars, Int.natAbs (coeff v) ≤ 1) ∧
      (compileConstraintADD c).dagSize ≥ 12 ∧
      (compileConstraintADD c).dagSize > 1 * vars.card ∧
      (compileConstraintADD c).dagSize ≤
        2 + vars.card + 1 * vars.card * (vars.card - 1) := by
  intro X vars coeff c
  have hcard : vars.card = 8 := by simp [vars, X]
  have hM : ∀ v ∈ vars, Int.natAbs (coeff v) ≤ 1 := fun _ _ ↦ le_rfl
  have hge := AlgebraicDecisionDiagram.dagSize_cardNatADD_majority_ge
    (one_ne_zero : (1 : ℝ) ≠ 0) (by decide : 0 < 4)
  have hdag := dagSize_unitPBConstraint_eq 4
  change (compileConstraintADD c).dagSize =
    (AlgebraicDecisionDiagram.cardNatADD (1 : ℝ) 0 0 (2 * 4) 4).dagSize at hdag
  have h12 : (compileConstraintADD c).dagSize ≥ 12 := by omega
  exact ⟨isReduced_compileConstraintADD c, hcard, hM, h12, by omega,
    dagSize_compileConstraintADD_ofPB_le vars coeff hM 4 1⟩

end ChainHybridBenchmark

end Papers.arxiv_2205_03747
