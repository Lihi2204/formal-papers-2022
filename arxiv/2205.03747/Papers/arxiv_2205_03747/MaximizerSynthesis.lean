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

public import Papers.arxiv_2205_03747.ADDExecution

/-!
# Maximizer Synthesis, End-to-End DPMS Correctness, and Graded Skolem Functions

Formalization of Sections 4.2, 4.3, and 4.4 (`algorithm:algorithm:ADD-Based-MaxSAT-Solving`,
`algo:computeValuationByADDMax`, `algo:maximizer`, `theo:maximizerAlg`, and graded Min-MaxSAT
Skolem synthesis) from Kyrillidis, Vardi, and Zhang (`arXiv:2205.03747v1`, `DPMS.tex`):

1. **Active-ADD & Reverse-Stack Invariants (`IsMaximizerStack`, `activeADDList_sum_invariant`)**:
   proves that along post-order traversal of any valid project-join tree `P`, the active-ADD list
   sum tracks `pbElimMaxSet E (objectiveFun f)` while the stack records Boolean
   `argmax` decision diagrams `(x, (A.deriv x).sgnBool)` supporting `theo:maximizerAlg`.
2. **Maximizer Reconstruction
   (`constructMaximizer_correct`, `constructMaximizer_stack_invariant`)**:
   proves that popping `S` from any initial assignment yields an exact maximizer of `objectiveFun f`
   on `f.vars` (`algo:maximizer`).
3. **End-to-End MaxSAT Solver Correctness (`dpmsSolve_correct`, `dpmsSolveFormula_correct`)**:
   establishes Algorithm 1 (`theo:maximizerAlg`) on both arbitrary project-join trees and canonical
   formula trees.
4. **Graded Min-MaxSAT Execution & Skolem Synthesis (`computeGradedValuationADD`,
   `synthesizeSkolem`, `graded_dpms_minMaxSAT_correct`, `gradedDpmsSolveFormula_correct`)**:
   extends bottom-up ADD valuation and stack synthesis to `(X, Y)`-graded project-join trees.

## Source correspondence
- Section 4.2 & 4.4 (`algorithm:algorithm:ADD-Based-MaxSAT-Solving`,
  `algo:computeValuationByADDMax`, `algo:maximizer`, `theo:maximizerAlg`) and Section 4.3–4.4
  (`DPMS.tex:500–567`): end-to-end MaxSAT solving, maximizer stack reconstruction, and graded
  Min-MaxSAT Skolem synthesis.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

open PaperLib
open PaperLib.AlgebraicDecisionDiagram

/-! ### 1. Section 4.4 Active-ADD, `G_x`, and Stack Invariants & Theorem 2 -/

section ActiveADDAndMaximizerInvariants

/-- Stack invariant (`theo:maximizerAlg` prerequisite): `IsMaximizerStack F E S` holds when `S`
pushes `(x, Gx)` pairs in reverse order of elimination over variable set `E`, with each `Gx`
computing `pbArgmax x (pbElimMaxSet E_prev F)`. -/
inductive IsMaximizerStack {V : Type*} [DecidableEq V] (F : PbFun V) :
    Finset V → List (V × AlgebraicDecisionDiagram V Bool) → Prop
  | nil : IsMaximizerStack F ∅ []
  | cons {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)}
      (hS : IsMaximizerStack F E S) {x : V} (hx : x ∉ E)
      {Gx : AlgebraicDecisionDiagram V Bool}
      (hGx : ∀ b, Gx.eval b = pbArgmax x (pbElimMaxSet E F) b) :
      IsMaximizerStack F (insert x E) ((x, Gx) :: S)

private lemma isMaximizerStack_subset {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)},
      IsMaximizerStack F E S → E = (S.map Prod.fst).toFinset
  | _, _, .nil => rfl
  | _, _, .cons hS _ _ => by simp [isMaximizerStack_subset hS]

private lemma isMaximizerStack_split {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ (S₁ S₂ : List (V × AlgebraicDecisionDiagram V Bool)) {E : Finset V},
      IsMaximizerStack F E (S₁ ++ S₂) →
      ∃ E₂, IsMaximizerStack F E₂ S₂ ∧ E₂ = (S₂.map Prod.fst).toFinset ∧ E₂ ⊆ E ∧
        IsMaximizerStack (pbElimMaxSet E₂ F) (S₁.map Prod.fst).toFinset S₁ ∧
        Disjoint (S₁.map Prod.fst).toFinset E₂
  | [], S₂, E, h =>
    ⟨E, h, isMaximizerStack_subset h, Finset.Subset.rfl, .nil, Finset.disjoint_empty_left _⟩
  | (x, _Gx) :: S₁, S₂, _, .cons (E := E_prev) hS hx hGx => by
    obtain ⟨E₂, hS₂, hE₂, hsub, hS₁', hdisj⟩ := isMaximizerStack_split S₁ S₂ hS
    have hsub₁ : E_prev = ((S₁ ++ S₂).map Prod.fst).toFinset := isMaximizerStack_subset hS
    have hE_eq : E_prev = (S₁.map Prod.fst).toFinset ∪ E₂ := by
      rw [hsub₁, hE₂, List.map_append]; ext y; simp
    have hx₁ : x ∉ (S₁.map Prod.fst).toFinset := fun hm ↦
      hx (hE_eq ▸ Finset.mem_union_left _ hm)
    have hx₂ : x ∉ E₂ := fun hm ↦
      hx (hE_eq ▸ Finset.mem_union_right _ hm)
    have hGx' : ∀ b, _Gx.eval b =
        pbArgmax x (pbElimMaxSet (S₁.map Prod.fst).toFinset (pbElimMaxSet E₂ F)) b :=
      fun b ↦ by rw [hGx b, hE_eq, pbElimMaxSet_union]
    rw [List.map_cons, List.toFinset_cons]
    exact ⟨E₂, hS₂, hE₂, hsub.trans (Finset.subset_insert _ _),
      .cons hS₁' hx₁ hGx', Finset.disjoint_insert_left.mpr ⟨hx₂, hdisj⟩⟩

private lemma constructMaximizer_eval_eq {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)},
      IsMaximizerStack F E S → ∀ b, F (constructMaximizer S b) = pbElimMaxSet E F b
  | _, _, .nil, b => by rw [constructMaximizer_nil, pbElimMaxSet_empty]
  | _, _, .cons hS _ hGx, b => by
    rw [constructMaximizer_cons, constructMaximizer_eval_eq hS, hGx,
      apply_update_pbArgmax _ (pbElimMaxSet _ F) b, pbElimMaxSet_insert]

private lemma constructMaximizer_notMem {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)},
      IsMaximizerStack F E S → ∀ b y, y ∉ E → constructMaximizer S b y = b y
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons hS _ _, b, y, hy => by
    rw [Finset.mem_insert, not_or] at hy
    rw [constructMaximizer_cons, constructMaximizer_notMem hS _ y hy.2,
      Function.update_of_ne hy.1]

/-- Every `(x, Gx)` entry in an `IsMaximizerStack F E S` computes
`decide (x ∈ pbArgmaxSet x (pbElimMaxSet E_prev F) b)` for the preceding eliminated set `E_prev`. -/
theorem gx_eval_eq_argmax {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)},
      IsMaximizerStack F E S →
      ∀ {x : V} {Gx : AlgebraicDecisionDiagram V Bool}, (x, Gx) ∈ S →
        ∃ E_prev ⊆ E, x ∉ E_prev ∧
          (∀ b, Gx.eval b = decide (x ∈ pbArgmaxSet x (pbElimMaxSet E_prev F) b)) ∧
          (∀ b, Gx.eval b = pbArgmax x (pbElimMaxSet E_prev F) b)
  | _, _, .nil, _, _, h => by cases h
  | _, _, .cons hS hy hGy, x, Gx, hmem => by
    rcases List.mem_cons.mp hmem with heq | hmem'
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨_, Finset.subset_insert _ _, hy,
        fun b ↦ by rw [decide_mem_pbArgmaxSet, hGy b], hGy⟩
    · obtain ⟨E_p, hsub, hxE, h1, h2⟩ := gx_eval_eq_argmax hS hmem'
      exact ⟨E_p, hsub.trans (Finset.subset_insert _ _), hxE, h1, h2⟩

/-- Stack-pop maximizer invariant (`algo:maximizer`, inductive step): popping `S` from an
assignment `b` maximizing `pbElimMaxSet E F` on `T \ E` produces a maximizer of `F` on `T`. -/
theorem constructMaximizer_correct {V : Type*} [DecidableEq V] {F : PbFun V} :
    ∀ {E : Finset V} {S : List (V × AlgebraicDecisionDiagram V Bool)},
      IsMaximizerStack F E S →
      ∀ (T : Finset V) (_hET : E ⊆ T) (b b₀ : Assign V),
        pbElimMaxSet E F b = pbElimMaxSet (T \ E) (pbElimMaxSet E F) b₀ →
        (∀ y ∉ T \ E, b y = b₀ y) →
        F (constructMaximizer S b) = pbElimMaxSet T F b₀ ∧
          ∀ y ∉ T, constructMaximizer S b y = b₀ y
  | _, _, .nil, _, _, _, _, hmax, hout => by
    simp only [pbElimMaxSet_empty, Finset.sdiff_empty] at hmax hout ⊢; exact ⟨hmax, hout⟩
  | _, _, .cons (E := E) (x := x) (Gx := Gx) hS hx hGx, T, hET, b, b₀, hmax, hout => by
    have hxT : x ∈ T \ E := Finset.mem_sdiff.mpr ⟨hET (Finset.mem_insert_self x E), hx⟩
    have herase : (T \ E).erase x = T \ insert x E := by
      ext y; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, not_or]; tauto
    have hmax' : pbElimMax x (pbElimMaxSet E F) b =
        pbElimMaxSet ((T \ E).erase x) (pbElimMax x (pbElimMaxSet E F)) b₀ := by
      rw [herase, ← pbElimMaxSet_insert]; exact hmax
    obtain ⟨hstep_max, hstep_out⟩ :=
      pbMaximizer_step hxT (pbElimMaxSet E F) b b₀ hmax' (fun y hy ↦ hout y (herase ▸ hy))
    have hb₁ : Function.update b x (Gx.eval b) =
        Function.update b x (decide (x ∈ pbArgmaxSet x (pbElimMaxSet E F) b)) := by
      rw [decide_mem_pbArgmaxSet, hGx b]
    rw [constructMaximizer_cons, hb₁]
    exact constructMaximizer_correct hS T
      ((Finset.subset_insert x E).trans hET) _ b₀ hstep_max hstep_out

/-- Stack-pop loop invariant (`algo:maximizer`, `theo:maximizerAlg`): after popping any prefix
`S_popped` of `stack` (leaving `S_rem` on the stack with eliminated variables
`E_rem = (S_rem.map Prod.fst).toFinset`), `b_cur := constructMaximizer S_popped b₀` maximizes
`pbElimMaxSet E_rem F` on `T \ E_rem`, and popping `S_rem` completes it to a maximizer of `F` on
`T`. -/
theorem constructMaximizer_stack_invariant {V : Type*} [DecidableEq V] {F : PbFun V}
    {T : Finset V} {S_popped S_rem : List (V × AlgebraicDecisionDiagram V Bool)}
    (hstack : IsMaximizerStack F T (S_popped ++ S_rem)) (b₀ : Assign V) :
    let E_rem := (S_rem.map Prod.fst).toFinset
    let b_cur := constructMaximizer S_popped b₀
    (pbElimMaxSet E_rem F b_cur = pbElimMaxSet (T \ E_rem) (pbElimMaxSet E_rem F) b₀ ∧
      ∀ y ∉ T \ E_rem, b_cur y = b₀ y) ∧
      (F (constructMaximizer (S_popped ++ S_rem) b₀) = pbElimMaxSet T F b₀ ∧
        ∀ y ∉ T, constructMaximizer (S_popped ++ S_rem) b₀ y = b₀ y) := by
  obtain ⟨E_rem, hS_rem, hE_rem, hsub, hS_pop, hdisj⟩ :=
    isMaximizerStack_split S_popped S_rem hstack
  have hfull := constructMaximizer_correct hstack T Finset.Subset.rfl b₀ b₀
    (by rw [Finset.sdiff_self, pbElimMaxSet_empty]) (fun _ _ ↦ rfl)
  rw [constructMaximizer_append] at hfull
  have hout_rem : ∀ y ∉ T \ E_rem, constructMaximizer S_popped b₀ y = b₀ y := by
    intro y hy
    by_cases hyE : y ∈ E_rem
    · exact constructMaximizer_notMem hS_pop b₀ y (Finset.disjoint_right.mp hdisj hyE)
    · have hyT : y ∉ T := fun hyT ↦ hy (Finset.mem_sdiff.mpr ⟨hyT, hyE⟩)
      rw [← hfull.2 y hyT, constructMaximizer_notMem hS_rem _ y hyE]
  have hmax_rem : pbElimMaxSet E_rem F (constructMaximizer S_popped b₀) =
      pbElimMaxSet (T \ E_rem) (pbElimMaxSet E_rem F) b₀ := by
    have hle : pbElimMaxSet E_rem F (constructMaximizer S_popped b₀) ≤
        pbElimMaxSet (T \ E_rem) (pbElimMaxSet E_rem F) b₀ := by
      have hov : overrideAssign (T \ E_rem) b₀
          (restrictAssign (T \ E_rem) (constructMaximizer S_popped b₀)).1 =
          constructMaximizer S_popped b₀ := by
        ext y; by_cases hy : y ∈ T \ E_rem <;> simp [hy, hout_rem]
      rw [pbElimMaxSet_apply, ← hov]
      exact Finset.le_sup' (fun c : SubAssign (T \ E_rem) ↦
          pbElimMaxSet E_rem F (overrideAssign (T \ E_rem) b₀ c.1))
        (Finset.mem_univ (restrictAssign (T \ E_rem) (constructMaximizer S_popped b₀)))
    have hge : pbElimMaxSet (T \ E_rem) (pbElimMaxSet E_rem F) b₀ ≤
        pbElimMaxSet E_rem F (constructMaximizer S_popped b₀) := by
      rw [← constructMaximizer_eval_eq hS_rem, hfull.1, ← pbElimMaxSet_union,
        Finset.sdiff_union_of_subset hsub]
    exact le_antisymm hle hge
  subst hE_rem
  exact ⟨⟨hmax_rem, hout_rem⟩, by rw [constructMaximizer_append]; exact hfull⟩

/-- Variable-elimination transition threading active-ADD list `Q`
(supporting `theo:maximizerAlg`). -/
noncomputable def twistedElimMaxList {V : Type*} [LinearOrder V] :
    List V → AlgebraicDecisionDiagram V ℝ → List (AlgebraicDecisionDiagram V ℝ) →
      List (V × AlgebraicDecisionDiagram V Bool) →
      AlgebraicDecisionDiagram V ℝ × List (AlgebraicDecisionDiagram V ℝ) ×
        List (V × AlgebraicDecisionDiagram V Bool)
  | [], A, Q, S => (A, Q, S)
  | x :: xs, A, Q, S =>
    let Gx := (A.deriv x).sgnBool
    let A' := A.elimMax x
    twistedElimMaxList xs A' (A' :: Q.erase A) ((x, Gx) :: S)

/-- Helper threading active-ADD list `Q` and stack `S` across a list of child subtrees. -/
def runChildren {α A Stack : Type*} [BEq A]
    (stepFn : α → List A → List Stack → A × List A × List Stack) :
    List α → List A → List Stack → List A × List A × List Stack
  | [], Q, S => ([], Q, S)
  | u :: us, Q, S =>
    let res := stepFn u Q S
    let rest := runChildren stepFn us (res.2.1.erase res.1) res.2.2
    (res.1 :: rest.1, rest.2)

/-- Post-order ADD valuation threading active-ADD list `Q` (supporting `theo:maximizerAlg`,
`DPMS.tex:536–565`). -/
noncomputable def twistedComputeValuation {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node)
    (Q : List (AlgebraicDecisionDiagram V ℝ)) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (AlgebraicDecisionDiagram V ℝ) ×
      List (V × AlgebraicDecisionDiagram V Bool) :=
  if _hv : v ∈ treeLeaves P.T hT P.root then
    (compileConstraintADD (P.gamma v), Q, S)
  else
    let step := runChildren
      (fun (u : {u : Node // hT.IsChild P.root v u}) q s ↦
        twistedComputeValuation P hT childrenList elimList u.1 q s)
      (validChildList P.T hT P.root childrenList v) Q S
    let A := addADDList step.1
    twistedElimMaxList (elimList v) A (A :: step.2.1) step.2.2
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild u.2

private lemma twistedElimMaxList_eq {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ) (Q : List (AlgebraicDecisionDiagram V ℝ))
      (S : List (V × AlgebraicDecisionDiagram V Bool)),
      (twistedElimMaxList xs A Q S).1 = (elimMaxList xs A S).1 ∧
        (twistedElimMaxList xs A Q S).2.2 = (elimMaxList xs A S).2
  | [], _, _, _ => ⟨rfl, rfl⟩
  | x :: xs, A, _, S =>
    twistedElimMaxList_eq xs (A.elimMax x) _ ((x, (A.deriv x).sgnBool) :: S)

private lemma runChildren_eq_plain {α A Stack : Type*} [BEq A]
    (step1 : α → List A → List Stack → A × List A × List Stack)
    (step2 : α → List Stack → A × List Stack)
    (h1 : ∀ u q s, (step1 u q s).1 = (step2 u s).1)
    (h2 : ∀ u q s, (step1 u q s).2.2 = (step2 u s).2) :
    ∀ (us : List α) (q : List A) (s : List Stack),
      (runChildren step1 us q s).1 = (runChildrenPlain step2 us s).1 ∧
        (runChildren step1 us q s).2.2 = (runChildrenPlain step2 us s).2
  | [], _, _ => ⟨rfl, rfl⟩
  | u :: us, q, s => by
    rw [runChildren, runChildrenPlain]
    obtain ⟨ih1, ih2⟩ := runChildren_eq_plain step1 step2 h1 h2 us
      ((step1 u q s).2.1.erase (step1 u q s).1) (step1 u q s).2.2
    rw [h1 u q s, h2 u q s] at ih1 ih2 ⊢
    exact ⟨congrArg ((step2 u s).1 :: ·) ih1, ih2⟩

/-- `twistedComputeValuation` produces the exact same `(valADD, stack)` as
`computeValuationADDWithOrder`. -/
theorem twistedComputeValuation_eq {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node)
    (Q : List (AlgebraicDecisionDiagram V ℝ)) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (twistedComputeValuation P hT childrenList elimList v Q S).1 =
        (computeValuationADDWithOrder P hT childrenList elimList v S).1 ∧
      (twistedComputeValuation P hT childrenList elimList v Q S).2.2 =
        (computeValuationADDWithOrder P hT childrenList elimList v S).2 := by
  induction v using treeInduction P.T hT P.root generalizing Q S with
  | hstep v ih =>
    have hcv := computeValuationADDWithOrder_eq P hT childrenList elimList v S
    rw [twistedComputeValuation, hcv]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · set step := runChildren
        (fun (u : {u : Node // hT.IsChild P.root v u}) q s ↦
          twistedComputeValuation P hT childrenList elimList u.1 q s)
        (validChildList P.T hT P.root childrenList v) Q S
      obtain ⟨hA, hS⟩ := runChildren_eq_plain
        (fun (u : {u : Node // hT.IsChild P.root v u}) q s ↦
          twistedComputeValuation P hT childrenList elimList u.1 q s)
        (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
          computeValuationADDWithOrder P hT childrenList elimList u.1 s)
        (fun u q s ↦ (ih u.1 u.2 q s).1) (fun u q s ↦ (ih u.1 u.2 q s).2)
        (validChildList P.T hT P.root childrenList v) Q S
      obtain ⟨h1, h2⟩ := twistedElimMaxList_eq (elimList v)
        (addADDList step.1) (addADDList step.1 :: step.2.1) step.2.2
      dsimp only; rw [h1, h2, hA, hS]; exact ⟨rfl, rfl⟩

private lemma twistedElimMaxList_invariant {V : Type*} [LinearOrder V] (F : PbFun V) :
    ∀ (xs : List V), xs.Nodup →
      ∀ (A : AlgebraicDecisionDiagram V ℝ) (accA Q_rest : List (AlgebraicDecisionDiagram V ℝ))
        (E : Finset V) (S : List (V × AlgebraicDecisionDiagram V Bool)),
        Disjoint E xs.toFinset →
        (∀ D ∈ accA ++ Q_rest, ∀ x ∈ xs.toFinset, x ∉ D.vars) →
        (∀ b, (addADDList (accA ++ A :: Q_rest)).eval b = pbElimMaxSet E F b) →
        IsMaximizerStack F E S →
        let res := twistedElimMaxList xs A (A :: Q_rest) S
        res.2.1 = res.1 :: Q_rest ∧
          (∀ b, (addADDList (accA ++ res.2.1)).eval b = pbElimMaxSet (E ∪ xs.toFinset) F b) ∧
          IsMaximizerStack F (E ∪ xs.toFinset) res.2.2
  | [], _, A, _, Q_rest, E, S, _, _, hsum, hS => by
    rw [twistedElimMaxList, List.toFinset_nil, Finset.union_empty]; exact ⟨rfl, hsum, hS⟩
  | x :: xs, hnodup, A, accA, Q_rest, E, S, hdisj, hQ_vars, hsum, hS => by
    rw [List.nodup_cons] at hnodup
    rw [List.toFinset_cons] at hdisj hQ_vars
    have hxE : x ∉ E := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x _)
    have hdisj' : Disjoint (insert x E) xs.toFinset := by
      rw [Finset.disjoint_insert_left]
      exact ⟨List.mem_toFinset.not.mpr hnodup.1, hdisj.mono_right (Finset.subset_insert x _)⟩
    have hR_irr : IsIrrelevant x (addADDList (accA ++ Q_rest)).eval := by
      rw [isIrrelevant_iff]; intro b
      refine eval_eq_of_eqOn_vars fun y hy ↦ ?_
      obtain ⟨D, hD, hyD⟩ := vars_addADDList_subset (accA ++ Q_rest) y hy
      have hyx : y ≠ x := fun h ↦ hQ_vars D hD x (Finset.mem_insert_self x _) (h ▸ hyD)
      rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    have hperm_head : ∀ D : AlgebraicDecisionDiagram V ℝ,
        List.Perm (accA ++ D :: Q_rest) (D :: (accA ++ Q_rest)) :=
      fun _ ↦ List.perm_middle
    have hGx : ∀ b, (A.deriv x).sgnBool.eval b = pbArgmax x (pbElimMaxSet E F) b := by
      intro b
      rw [eval_sgnBool, eval_deriv, pbArgmax_eq_pbSgn_pbDeriv, pbSgn_def]; congr 2
      have hT := (eval_addADDList_perm (hperm_head A) (Function.update b x true)).symm.trans
        (hsum (Function.update b x true))
      have hF := (eval_addADDList_perm (hperm_head A) (Function.update b x false)).symm.trans
        (hsum (Function.update b x false))
      rw [addADDList_cons, eval_apply] at hT hF
      rw [pbDeriv_apply, ← hT, ← hF, (isIrrelevant_iff x _).mp hR_irr b]
      exact (add_sub_add_right_eq_sub _ _ _).symm
    have hsum' : ∀ b, (addADDList (accA ++ A.elimMax x :: Q_rest)).eval b =
        pbElimMaxSet (insert x E) F b := by
      intro b
      rw [eval_addADDList_perm (hperm_head (A.elimMax x)) b, addADDList_cons, eval_apply,
        eval_elimMax]
      have h1 : max (A.eval (Function.update b x false)) (A.eval (Function.update b x true)) +
          (addADDList (accA ++ Q_rest)).eval b =
          pbElimMax x (fun b' ↦ A.eval b' + (addADDList (accA ++ Q_rest)).eval b') b := by
        rw [pbElimMax_apply, max_comm, hR_irr.update_eq b false, hR_irr.update_eq b true,
          max_add_add_right]
      have hfun : (fun b' ↦ A.eval b' + (addADDList (accA ++ Q_rest)).eval b') =
          pbElimMaxSet E F := by
        ext b'; rw [← eval_apply (· + ·), ← addADDList_cons]
        exact (eval_addADDList_perm (hperm_head A) b').symm.trans (hsum b')
      rw [h1, hfun, ← pbElimMaxSet_insert]
    rw [twistedElimMaxList, List.erase_cons_head]
    have ih := twistedElimMaxList_invariant F xs hnodup.2 (A.elimMax x) accA Q_rest (insert x E)
      ((x, (A.deriv x).sgnBool) :: S) hdisj'
      (fun D hD y hy ↦ hQ_vars D hD y (Finset.mem_insert_of_mem hy)) hsum' (.cons hS hxE hGx)
    have hunion : insert x E ∪ xs.toFinset = E ∪ insert x xs.toFinset := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [List.toFinset_cons, ← hunion]; exact ih

/-- Post-order list of leaf vertices in the subtree of `v`. -/
noncomputable def subtreeLeafList {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node) : List Node :=
  if _hv : v ∈ treeLeaves T hT root then [v]
  else (validChildList T hT root childrenList v).flatMap
    (fun u ↦ subtreeLeafList T hT root childrenList u.1)
termination_by maxRootDist T root - T.dist root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild u.2

private lemma subtreeLeafList_nodup_and_toFinset {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (hch_nodup : ∀ u, (childrenList u).Nodup)
    (hch_set : ∀ u, (childrenList u).toFinset = nodeChildren T hT root u) (v : Node) :
    (subtreeLeafList T hT root childrenList v).Nodup ∧
      ((subtreeLeafList T hT root childrenList v).toFinset : Set Node) =
        (treeLeaves T hT root : Set Node) ∩ hT.sector root v := by
  induction v using treeInduction T hT root with
  | hstep v ih =>
    rw [subtreeLeafList]
    split_ifs with hv
    · refine ⟨List.nodup_singleton v, ?_⟩
      ext w; simp only [List.toFinset_cons, List.toFinset_nil, Finset.coe_insert, Finset.coe_empty,
        Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Set.mem_inter_iff, Finset.mem_coe]
      exact ⟨by rintro rfl; exact ⟨hv, hT.self_mem_sector root _⟩,
        fun ⟨_, hwS⟩ ↦ eq_of_mem_sector_of_leaf T hT root hv hwS⟩
    · have hvc_nodup := validChildList_nodup T hT root childrenList v (hch_nodup v) (hch_set v)
      have hdisj_leaves : List.Pairwise (fun u₁ u₂ : {u : Node // hT.IsChild root v u} ↦
          List.Disjoint (subtreeLeafList T hT root childrenList u₁.1)
            (subtreeLeafList T hT root childrenList u₂.1))
          (validChildList T hT root childrenList v) := by
        refine (List.nodup_iff_pairwise_ne.mp hvc_nodup).imp fun {u₁ u₂} hne w hw₁ hw₂ ↦ ?_
        have hs₁ : w ∈ (treeLeaves T hT root : Set Node) ∩ hT.sector root u₁.1 :=
          (ih u₁.1 u₁.2).2 ▸ List.mem_toFinset.mpr hw₁
        have hs₂ : w ∈ (treeLeaves T hT root : Set Node) ∩ hT.sector root u₂.1 :=
          (ih u₂.1 u₂.2).2 ▸ List.mem_toFinset.mpr hw₂
        exact Set.disjoint_left.mp
          (hT.disjoint_sector_of_isChild_ne u₁.2 u₂.2 (fun h ↦ hne (Subtype.ext h))) hs₁.2 hs₂.2
      refine ⟨List.nodup_flatMap.mpr ⟨fun u _ ↦ (ih u.1 u.2).1, hdisj_leaves⟩, ?_⟩
      ext w; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_flatMap, Set.mem_inter_iff]
      constructor
      · rintro ⟨u, _, hw⟩
        have hmem : w ∈ (treeLeaves T hT root : Set Node) ∩ hT.sector root u.1 :=
          (ih u.1 u.2).2 ▸ List.mem_toFinset.mpr hw
        exact ⟨hmem.1, hT.isAncestor_trans u.2.isAncestor hmem.2⟩
      · rintro ⟨hwL, hwS⟩
        obtain ⟨u, ⟨hchild, hwU⟩, -⟩ :=
          (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hwS, fun h ↦ hv (h ▸ hwL)⟩
        have hu_vc : ⟨u, hchild⟩ ∈ validChildList T hT root childrenList v := by
          have hu_ch : u ∈ (validChildList T hT root childrenList v).map Subtype.val := by
            rw [validChildList_map_val T hT root childrenList v (hch_set v)]
            exact List.mem_toFinset.mp (hch_set v ▸ (mem_nodeChildren_iff T hT root v u).mpr hchild)
          rcases List.mem_map.mp hu_ch with ⟨⟨u', hu'⟩, hmem', rfl⟩; exact hmem'
        exact ⟨⟨u, hchild⟩, hu_vc,
          List.mem_toFinset.mp (Finset.mem_coe.mp ((ih u hchild).2 ▸ ⟨hwL, hwU⟩))⟩

/-- Compiled leaf ADDs in post-order traversal for the subtree of `v`. -/
noncomputable def compiledLeafADDs {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (v : Node) : List (AlgebraicDecisionDiagram V ℝ) :=
  (subtreeLeafList P.T hT P.root childrenList v).map (fun l ↦ compileConstraintADD (P.gamma l))

private lemma vars_compiledLeafADDs_subset {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (hch_nodup : ∀ u, (childrenList u).Nodup)
    (hch_set : ∀ u, (childrenList u).toFinset = nodeChildren P.T hT P.root u)
    (v : Node) {D : AlgebraicDecisionDiagram V ℝ}
    (hD : D ∈ compiledLeafADDs P hT childrenList v) :
    D.vars ⊆ (subtreeClauses P hT v).biUnion ConstraintOn.vars := by
  rw [compiledLeafADDs, List.mem_map] at hD; rcases hD with ⟨l, hl, rfl⟩
  have hl_int : l ∈ (treeLeaves P.T hT P.root : Set Node) ∩ hT.sector P.root v :=
    (subtreeLeafList_nodup_and_toFinset P.T hT P.root childrenList hch_nodup hch_set
      v).2 ▸ List.mem_toFinset.mpr hl
  exact (vars_compileConstraintADD_subset (P.gamma l)).trans
    (Finset.subset_biUnion_of_mem ConstraintOn.vars
      ((mem_subtreeClauses_iff P hT v (P.gamma l)).mpr ⟨l, hl_int.1, hl_int.2, rfl⟩))

private lemma subtreeClauses_child_subset {V C Node : Type*} [Fintype Node] [DecidableEq Node]
    (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) {v u : Node}
    (hu : hT.IsChild P.root v u) : subtreeClauses P hT u ⊆ subtreeClauses P hT v := by
  classical
  rw [subtreeClauses_internal P hT ((mem_treeInternalNodes_iff P.T hT P.root v).mpr ⟨u, hu⟩)]
  exact Finset.subset_biUnion_of_mem (subtreeClauses P hT)
    ((mem_nodeChildren_iff P.T hT P.root v u).mpr hu)

private lemma disjoint_children_biUnion_pi {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) {v : Node} (hvI : v ∈ treeInternalNodes P.T hT P.root) :
    Disjoint ((nodeChildren P.T hT P.root v).biUnion (subtreeElimVars P hT)) (P.pi v) := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  rw [Finset.disjoint_biUnion_left]; intro u hu
  have hu' : hP.isTree.IsChild P.root v u := (mem_nodeChildren_iff P.T hP.isTree P.root v u).mp hu
  rw [Finset.disjoint_left]; intro x hxu hxpi
  obtain ⟨w, hwI, hwS, hxpi'⟩ := (mem_subtreeElimVars_iff P hP.isTree u x).mp hxu
  have hne : w ≠ v := fun h ↦ hP.isTree.notMem_sector_of_isChild hu' (h ▸ hwS)
  exact Finset.disjoint_left.mp (hP.pairwiseDisjoint_pi hwI hvI hne) hxpi' hxpi

private lemma runChildren_invariant {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList) (v : Node)
    (ih : ∀ u : Node, hT.IsChild P.root v u →
      ∀ (accA Q Q_rest : List (AlgebraicDecisionDiagram V ℝ)) (E : Finset V)
        (S : List (V × AlgebraicDecisionDiagram V Bool)),
        List.Perm Q (compiledLeafADDs P hT childrenList u ++ Q_rest) →
        Disjoint E (subtreeElimVars P hT u) →
        (∀ D ∈ accA ++ Q_rest, ∀ x ∈ subtreeElimVars P hT u, x ∉ D.vars) →
        (∀ b, (addADDList (accA ++ Q)).eval b = pbElimMaxSet E (objectiveFun f) b) →
        IsMaximizerStack (objectiveFun f) E S →
        let res := twistedComputeValuation P hT childrenList elimList u Q S
        res.1.IsReduced ∧
          res.1.vars ⊆ (subtreeClauses P hT u).biUnion ConstraintOn.vars \ subtreeElimVars P hT u ∧
          List.Perm res.2.1 (res.1 :: Q_rest) ∧
          (∀ b, (addADDList (accA ++ res.2.1)).eval b =
            pbElimMaxSet (E ∪ subtreeElimVars P hT u) (objectiveFun f) b) ∧
          IsMaximizerStack (objectiveFun f) (E ∪ subtreeElimVars P hT u) res.2.2) :
    ∀ (us : List {u : Node // hT.IsChild P.root v u}), us.Nodup →
      ∀ (accA Q Q_out : List (AlgebraicDecisionDiagram V ℝ)) (E : Finset V)
        (S : List (V × AlgebraicDecisionDiagram V Bool)),
        List.Perm Q ((us.flatMap (fun u ↦ compiledLeafADDs P hT childrenList u.1)) ++ Q_out) →
        Disjoint E (us.toFinset.biUnion fun u ↦ subtreeElimVars P hT u.1) →
        (∀ D ∈ accA ++ Q_out, ∀ x ∈ (us.toFinset.biUnion fun u ↦ subtreeElimVars P hT u.1),
          x ∉ D.vars) →
        (∀ b, (addADDList (accA ++ Q)).eval b = pbElimMaxSet E (objectiveFun f) b) →
        IsMaximizerStack (objectiveFun f) E S →
        let step := runChildren
          (fun (u : {u : Node // hT.IsChild P.root v u}) q s ↦
            twistedComputeValuation P hT childrenList elimList u.1 q s) us Q S
        List.Perm step.2.1 Q_out ∧
          (∀ b, (addADDList (accA ++ step.1 ++ step.2.1)).eval b =
            pbElimMaxSet (E ∪ us.toFinset.biUnion fun u ↦ subtreeElimVars P hT u.1)
              (objectiveFun f) b) ∧
          IsMaximizerStack (objectiveFun f)
            (E ∪ us.toFinset.biUnion fun u ↦ subtreeElimVars P hT u.1) step.2.2
  | [], _, _, _, Q_out, _, _, hQ, _, _, hsum, hS => by
    rw [List.flatMap_nil, List.nil_append] at hQ
    rw [runChildren, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty]
    dsimp only; rw [List.append_nil]
    exact ⟨hQ, hsum, hS⟩
  | u :: us, hus_nodup, accA, Q, Q_out, E, S, hQ, hdisj, hQout_vars, hsum, hS => by
    rw [List.nodup_cons] at hus_nodup
    rw [List.flatMap_cons, List.append_assoc] at hQ
    rw [List.toFinset_cons, Finset.biUnion_insert] at hdisj hQout_vars
    have hQ_vars_u : ∀ D ∈ accA ++
        (us.flatMap (fun w ↦ compiledLeafADDs P hT childrenList w.1) ++ Q_out),
        ∀ x ∈ subtreeElimVars P hT u.1, x ∉ D.vars := by
      intro D hD x hx
      rcases List.mem_append.mp hD with hD_acc | hD_rest
      · exact hQout_vars D (List.mem_append_left _ hD_acc) x (Finset.mem_union_left _ hx)
      · rcases List.mem_append.mp hD_rest with hD_us | hD_out
        · rw [List.mem_flatMap] at hD_us; rcases hD_us with ⟨w, hw_mem, hDw⟩
          have hDw_vars := vars_compiledLeafADDs_subset P hT childrenList hvalid.1 hvalid.2.1
            w.1 hDw
          intro hxD; obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (hDw_vars hxD)
          exact notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne hP hT u.2 w.2
            (fun h ↦ hus_nodup.1 (Subtype.ext h ▸ hw_mem)) hc hx hxc
        · exact hQout_vars D (List.mem_append_right _ hD_out) x (Finset.mem_union_left _ hx)
    obtain ⟨_, hu_vars, hu_Q, hu_sum, hu_S⟩ := ih u.1 u.2 accA Q
      (us.flatMap (fun w ↦ compiledLeafADDs P hT childrenList w.1) ++ Q_out)
      E S hQ (hdisj.mono_right Finset.subset_union_left) hQ_vars_u hsum hS
    set res_u := twistedComputeValuation P hT childrenList elimList u.1 Q S
    have hQ_erased : List.Perm (res_u.2.1.erase res_u.1)
        (us.flatMap (fun w ↦ compiledLeafADDs P hT childrenList w.1) ++ Q_out) := by
      have := hu_Q.erase res_u.1; rwa [List.erase_cons_head] at this
    have hdisj_us : Disjoint (E ∪ subtreeElimVars P hT u.1)
        (us.toFinset.biUnion fun w ↦ subtreeElimVars P hT w.1) := by
      rw [Finset.disjoint_union_left]
      refine ⟨hdisj.mono_right Finset.subset_union_right, ?_⟩
      rw [Finset.disjoint_biUnion_right]; intro w hw
      exact disjoint_subtreeElimVars_of_isChild_ne hP hT u.2 w.2
        (fun h ↦ hus_nodup.1 (Subtype.ext h ▸ List.mem_toFinset.mp hw))
    have hQ_vars_us : ∀ D ∈ (res_u.1 :: accA) ++ Q_out,
        ∀ x ∈ (us.toFinset.biUnion fun w ↦ subtreeElimVars P hT w.1), x ∉ D.vars := by
      intro D hD x hx
      rw [Finset.mem_biUnion] at hx; rcases hx with ⟨w, hw_mem, hx⟩
      have huw : u.1 ≠ w.1 := fun h ↦ hus_nodup.1 (Subtype.ext h ▸ List.mem_toFinset.mp hw_mem)
      rcases List.mem_append.mp hD with hD_acc | hD_out
      · rcases List.mem_cons.mp hD_acc with rfl | hD_acc'
        · intro hx_u
          obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hu_vars hx_u)).1
          exact notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne
            hP hT w.2 u.2 huw.symm hc hx hxc
        · exact hQout_vars D (List.mem_append_left _ hD_acc') x
            (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw_mem, hx⟩))
      · exact hQout_vars D (List.mem_append_right _ hD_out) x
          (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw_mem, hx⟩))
    have hperm_acc : List.Perm ((res_u.1 :: accA) ++ res_u.2.1.erase res_u.1)
        (accA ++ res_u.2.1) :=
      (by rw [List.cons_append]; exact List.perm_middle.symm :
        List.Perm ((res_u.1 :: accA) ++ res_u.2.1.erase res_u.1)
          (accA ++ (res_u.1 :: res_u.2.1.erase res_u.1))).trans
        (List.Perm.append_left accA ((List.Perm.cons res_u.1 hQ_erased).trans hu_Q.symm))
    obtain ⟨ih_Q, ih_sum, ih_S⟩ := runChildren_invariant P hP hT childrenList elimList hvalid v ih
      us hus_nodup.2 (res_u.1 :: accA) (res_u.2.1.erase res_u.1) Q_out
      (E ∪ subtreeElimVars P hT u.1) res_u.2.2 hQ_erased hdisj_us hQ_vars_us
      (fun b ↦ (eval_addADDList_perm hperm_acc b).trans (hu_sum b)) hu_S
    set rest := runChildren
      (fun (w : {w : Node // hT.IsChild P.root v w}) q s ↦
        twistedComputeValuation P hT childrenList elimList w.1 q s)
      us (res_u.2.1.erase res_u.1) res_u.2.2
    rw [runChildren]
    refine ⟨ih_Q, ?_, by
      rw [List.toFinset_cons, Finset.biUnion_insert, ← Finset.union_assoc]; exact ih_S⟩
    intro b
    have hperm_step : List.Perm (accA ++ (res_u.1 :: rest.1) ++ rest.2.1)
        ((res_u.1 :: accA) ++ rest.1 ++ rest.2.1) := by
      refine List.Perm.append_right _ ?_
      rw [List.cons_append]; exact List.perm_middle
    rw [eval_addADDList_perm hperm_step b, ih_sum b, Finset.union_assoc,
      List.toFinset_cons, Finset.biUnion_insert]

/-- Master active-ADD invariant (`DPMS.tex:536–565`, `theo:maximizerAlg`):
along post-order traversal of `P`, the active-ADD list sum represents
`pbElimMaxSet E (objectiveFun f)` and the stack satisfies `IsMaximizerStack (objectiveFun f)`. -/
theorem activeADDList_sum_invariant {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList) (v : Node) :
    ∀ (accA Q Q_rest : List (AlgebraicDecisionDiagram V ℝ)) (E : Finset V)
      (S : List (V × AlgebraicDecisionDiagram V Bool)),
      List.Perm Q (compiledLeafADDs P hT childrenList v ++ Q_rest) →
      Disjoint E (subtreeElimVars P hT v) →
      (∀ D ∈ accA ++ Q_rest, ∀ x ∈ subtreeElimVars P hT v, x ∉ D.vars) →
      (∀ b, (addADDList (accA ++ Q)).eval b = pbElimMaxSet E (objectiveFun f) b) →
      IsMaximizerStack (objectiveFun f) E S →
      let res := twistedComputeValuation P hT childrenList elimList v Q S
      res.1.IsReduced ∧
        res.1.vars ⊆ (subtreeClauses P hT v).biUnion ConstraintOn.vars \ subtreeElimVars P hT v ∧
        List.Perm res.2.1 (res.1 :: Q_rest) ∧
        (∀ b, (addADDList (accA ++ res.2.1)).eval b =
          pbElimMaxSet (E ∪ subtreeElimVars P hT v) (objectiveFun f) b) ∧
        IsMaximizerStack (objectiveFun f) (E ∪ subtreeElimVars P hT v) res.2.2 := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    intro accA Q Q_rest E S hQ hdisj hQ_vars hsum hS
    rw [twistedComputeValuation]
    split_ifs with hv
    · have hleaf : compiledLeafADDs P hT childrenList v = [compileConstraintADD (P.gamma v)] := by
        rw [compiledLeafADDs, subtreeLeafList]; split_ifs; rfl
      rw [hleaf, List.singleton_append] at hQ
      rw [subtreeElimVars_leaf P hT hv, Finset.union_empty]
      exact ⟨isReduced_compileConstraintADD (P.gamma v),
        by rw [subtreeClauses_leaf P hT hv, Finset.singleton_biUnion, Finset.sdiff_empty]
           exact vars_compileConstraintADD_subset (P.gamma v),
        hQ, hsum, hS⟩
    · have hvI := mem_internal_of_not_leaf P.T hT P.root hv
      have hleaf_eq : compiledLeafADDs P hT childrenList v =
          ((validChildList P.T hT P.root childrenList v).flatMap
            (fun u ↦ subtreeLeafList P.T hT P.root childrenList u.1)).map
            (fun l ↦ compileConstraintADD (P.gamma l)) := by
        rw [compiledLeafADDs, subtreeLeafList]; split_ifs; rfl
      rw [hleaf_eq, List.map_flatMap] at hQ
      have hvc_nodup :=
        validChildList_nodup P.T hT P.root childrenList v (hvalid.1 v) (hvalid.2.1 v)
      have hvc_biUnion := validChildList_biUnion P.T hT P.root childrenList v (hvalid.2.1 v)
        (subtreeElimVars P hT)
      obtain ⟨hstep_Q, hstep_sum, hstep_S⟩ :=
        runChildren_invariant P hP hT childrenList elimList hvalid v ih
          (validChildList P.T hT P.root childrenList v) hvc_nodup accA Q Q_rest E S hQ
          (hvc_biUnion ▸ hdisj.mono_right
            (subtreeElimVars_internal P hT hvI ▸ Finset.subset_union_right))
          (fun D hD x hx ↦ hQ_vars D hD x
            (subtreeElimVars_internal P hT hvI ▸ Finset.mem_union_right _ (hvc_biUnion ▸ hx)))
          hsum hS
      set step := runChildren
        (fun (u : {u : Node // hT.IsChild P.root v u}) q s ↦
          twistedComputeValuation P hT childrenList elimList u.1 q s)
        (validChildList P.T hT P.root childrenList v) Q S
      set A := addADDList step.1
      have hdisj_pi : Disjoint (E ∪ (validChildList P.T hT P.root childrenList v).toFinset.biUnion
          fun u ↦ subtreeElimVars P hT u.1) (elimList v).toFinset := by
        rw [hvc_biUnion, hvalid.2.2.2 v, Finset.disjoint_union_left]
        exact ⟨hdisj.mono_right (subtreeElimVars_internal P hT hvI ▸ Finset.subset_union_left),
          disjoint_children_biUnion_pi P hP hT hvI⟩
      have hQ_vars_pi : ∀ D ∈ accA ++ step.2.1, ∀ x ∈ (elimList v).toFinset, x ∉ D.vars := by
        rw [hvalid.2.2.2 v]; intro D hD x hx
        have hx_sub : x ∈ subtreeElimVars P hT v :=
          subtreeElimVars_internal P hT hvI ▸ Finset.mem_union_left _ hx
        rcases List.mem_append.mp hD with hD_acc | hD_st
        · exact hQ_vars D (List.mem_append_left _ hD_acc) x hx_sub
        · exact hQ_vars D (List.mem_append_right _ (hstep_Q.mem_iff.mp hD_st)) x hx_sub
      have hsum_A : ∀ b, (addADDList (accA ++ A :: step.2.1)).eval b =
          pbElimMaxSet (E ∪ (validChildList P.T hT P.root childrenList v).toFinset.biUnion
            fun u ↦ subtreeElimVars P hT u.1) (objectiveFun f) b := by
        intro b
        rw [eval_addADDList_perm List.perm_middle b]
        simp only [eval_addADDList, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
          A]
        have hperm2 : List.Perm (accA ++ step.1 ++ step.2.1) (step.1 ++ (accA ++ step.2.1)) := by
          rw [List.append_assoc]; exact List.perm_append_comm_assoc _ _ _
        simpa [eval_addADDList] using (eval_addADDList_perm hperm2 b).symm.trans (hstep_sum b)
      obtain ⟨hres_Q, hres_sum, hres_S⟩ := twistedElimMaxList_invariant (objectiveFun f)
        (elimList v) (hvalid.2.2.1 v) A accA step.2.1 _ step.2.2 hdisj_pi hQ_vars_pi hsum_A hstep_S
      have hE_eq : (E ∪ (validChildList P.T hT P.root childrenList v).toFinset.biUnion
          fun u ↦ subtreeElimVars P hT u.1) ∪ (elimList v).toFinset =
          E ∪ subtreeElimVars P hT v := by
        rw [hvc_biUnion, hvalid.2.2.2 v, subtreeElimVars_internal P hT hvI]
        ext y; simp only [Finset.mem_union]; tauto
      have heq_plain := twistedComputeValuation_eq P hT childrenList elimList v Q S
      rw [twistedComputeValuation] at heq_plain
      split_ifs at heq_plain
      refine ⟨?_, ?_, hres_Q ▸ List.Perm.cons _ hstep_Q, hE_eq ▸ hres_sum, hE_eq ▸ hres_S⟩
      · rw [heq_plain.1]
        exact isReduced_computeValuationADDWithOrder P hT childrenList elimList v S
      · rw [heq_plain.1]
        exact vars_computeValuationADDWithOrder_subset P hP hT childrenList elimList
          hvalid.2.2.2 v S

private lemma eval_compiledLeafADDs_root {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (childrenList : Node → List Node)
    (hch_nodup : ∀ u, (childrenList u).Nodup)
    (hch_set : ∀ u, (childrenList u).toFinset = nodeChildren P.T hT P.root u) (b : Assign V) :
    (addADDList (compiledLeafADDs P hT childrenList P.root)).eval b = objectiveFun f b := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  rw [compiledLeafADDs, eval_addADDList, List.map_map]
  have hnodup := (subtreeLeafList_nodup_and_toFinset P.T hP.isTree P.root childrenList
    hch_nodup hch_set P.root).1
  have htoFin := (subtreeLeafList_nodup_and_toFinset P.T hP.isTree P.root childrenList
    hch_nodup hch_set P.root).2
  rw [SimpleGraph.IsTree.sector_root, Set.inter_univ, Finset.coe_inj] at htoFin
  have hcomp : ((fun D : AlgebraicDecisionDiagram V ℝ ↦ D.eval b) ∘
      fun l ↦ compileConstraintADD (P.gamma l)) = (fun x ↦ (P.gamma x).eval b) := by
    ext x; exact eval_compileConstraintADD (P.gamma x) b
  rw [hcomp, ← List.sum_toFinset (fun x ↦ (P.gamma x).eval b) hnodup, htoFin, objectiveFun_apply]
  exact Finset.sum_bij (fun l _ ↦ P.gamma l) (fun l hl ↦ hP.bijOn_gamma.mapsTo hl)
    (fun l₁ hl₁ l₂ hl₂ h ↦ hP.bijOn_gamma.injOn hl₁ hl₂ h)
    (fun c hc ↦ by obtain ⟨a, ha, h⟩ := hP.bijOn_gamma.surjOn hc; exact ⟨a, ha, h⟩)
    (fun _ _ ↦ rfl)

/-- **Theorem 2 (`DPMS.tex`, `theo:maximizerAlg`)**: for any valid project-join tree `P` and
traversal lists `(childrenList, elimList)`, `dpmsSolveWithOrder` returns a reduced root ADD
evaluating to `maxSATVal f` at `fun _ ↦ false` and an assignment `bStar` achieving `maxSATVal f`
whose restriction to `f.vars` is a MaxSAT maximizer. -/
theorem dpmsSolveWithOrder_correct {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList) :
    let res := dpmsSolveWithOrder P hT childrenList elimList
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = maxSATVal f ∧
      objectiveFun f res.2 = maxSATVal f ∧
      IsMaxSATMaximizer f (restrictAssign f.vars res.2) := by
  let Q₀ := compiledLeafADDs P hT childrenList P.root
  have hsum0 : ∀ b, (addADDList ([] ++ Q₀)).eval b = pbElimMaxSet ∅ (objectiveFun f) b :=
    fun b ↦ by
      rw [List.nil_append, pbElimMaxSet_empty]
      exact eval_compiledLeafADDs_root P hP hT childrenList hvalid.1 hvalid.2.1 b
  have hinv := activeADDList_sum_invariant P hP hT childrenList elimList
    hvalid P.root [] Q₀ [] (∅ : Finset V) [] (by simp [Q₀]) (Finset.disjoint_empty_left _)
    (fun _ h ↦ by cases h) hsum0 .nil
  dsimp only at hinv
  rcases hinv with ⟨hred, _, _, _, hstack⟩
  rw [Finset.empty_union, subtreeElimVars_root hP hT] at hstack
  have heq := twistedComputeValuation_eq P hT childrenList elimList P.root Q₀ []
  rw [heq.2] at hstack
  obtain ⟨hmax, hout⟩ := constructMaximizer_correct hstack f.vars Finset.Subset.rfl
    (fun _ ↦ false) (fun _ ↦ false) (by rw [Finset.sdiff_self, pbElimMaxSet_empty])
    (fun _ _ ↦ rfl)
  change objectiveFun f (constructMaximizer
    (computeValuationADDWithOrder P hT childrenList elimList P.root []).2 (fun _ ↦ false)) =
    maxSATVal f at hmax
  have heval_root : (computeValuationADDWithOrder P hT childrenList elimList P.root []).1.eval
      (fun _ ↦ false) = maxSATVal f := by
    rw [eval_computeValuationADDWithOrder P hT childrenList elimList hvalid P.root []]
    exact root_nodeValuation_eval_false_eq_maxSATVal hP hT
  have hrest : (restrictAssign f.vars (constructMaximizer
      (computeValuationADDWithOrder P hT childrenList elimList P.root []).2
      (fun _ ↦ false))).1 =
      constructMaximizer
        (computeValuationADDWithOrder P hT childrenList elimList P.root []).2 (fun _ ↦ false) := by
    ext v; by_cases hv : v ∈ f.vars <;> simp [hv, hout]
  refine ⟨by rw [dpmsSolveWithOrder_def, ← heq.1]; exact hred, heval_root, hmax, ?_⟩
  rw [dpmsSolveWithOrder_def]; dsimp only
  rw [isMaxSATMaximizer_iff, hrest]; exact hmax

/-- Canonical Theorem 2 (`dpmsSolve_correct`) using `Finset.toList`. -/
theorem dpmsSolve_correct {V Node : Type*} [LinearOrder V] [Fintype Node] [DecidableEq Node]
    {f : ConjunctiveFormula V} (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hP : IsProjectJoinTree f P) (hT : P.T.IsTree) :
    let res := dpmsSolve P hT
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = maxSATVal f ∧
      objectiveFun f res.2 = maxSATVal f ∧
      IsMaxSATMaximizer f (restrictAssign f.vars res.2) :=
  dpmsSolveWithOrder_correct P hP hT _ _ (isValidTraversal_toList P hT)

/-- Formula-level MaxSAT DPMS solver (`DPMS(f)`): constructs the canonical project-join tree
and returns `(ansADD, bStar)`. -/
noncomputable def dpmsSolveFormula {V : Type*} [LinearOrder V]
    (f : ConjunctiveFormula V) : AlgebraicDecisionDiagram V ℝ × Assign V :=
  if hf : f.clauses.Nonempty then
    dpmsSolve (starProjectJoinTree f hf) (SimpleGraph.isTree_starGraph none)
  else
    (AlgebraicDecisionDiagram.leaf 0, fun _ ↦ false)

/-- **Formula-Level Algorithm 1 Correctness**: for every conjunctive formula `f`,
`dpmsSolveFormula f` returns a reduced ADD evaluating to `maxSATVal f` at `fun _ ↦ false` and an
assignment `bStar` achieving `maxSATVal f` whose restriction to `f.vars` is a MaxSAT maximizer. -/
theorem dpmsSolveFormula_correct {V : Type*} [LinearOrder V]
    (f : ConjunctiveFormula V) :
    let res := dpmsSolveFormula f
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = maxSATVal f ∧
      objectiveFun f res.2 = maxSATVal f ∧
      IsMaxSATMaximizer f (restrictAssign f.vars res.2) := by
  by_cases hf : f.clauses.Nonempty
  · simpa [dpmsSolveFormula, hf] using
      dpmsSolve_correct (starProjectJoinTree f hf)
        (isProjectJoinTree_starProjectJoinTree f hf) (SimpleGraph.isTree_starGraph none)
  · rw [Finset.not_nonempty_iff_eq_empty] at hf
    have hobj : objectiveFun f = fun _ ↦ 0 := funext fun b ↦ by simp [objectiveFun_apply, hf]
    have hmax : maxSATVal f = 0 := by rw [maxSATVal_eq_sup', hobj]; simp
    simp [dpmsSolveFormula, hf, hmax, isMaxSATMaximizer_iff]

end ActiveADDAndMaximizerInvariants

/-! ### 2. Section 4.4 Min-MaxSAT Graded Execution & Skolem Synthesis -/

section GradedExecutionAndSkolem

/-- Sequentially eliminate variables `xs` by `elimMin` without pushing onto the maximizer stack. -/
noncomputable def elimMinList {V : Type*} [LinearOrder V] :
    List V → AlgebraicDecisionDiagram V ℝ → AlgebraicDecisionDiagram V ℝ
  | [], A => A
  | x :: xs, A => elimMinList xs (A.elimMin x)

/-- `elimMinList` preserves reducedness of `A`. -/
theorem isReduced_elimMinList {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ),
      A.IsReduced → (elimMinList xs A).IsReduced
  | [], _, hA => hA
  | x :: xs, A, hA => isReduced_elimMinList xs (A.elimMin x) (isReduced_elimMin x hA.isOrdered)

private lemma pbElimMinSet_pbElimMin_comm {V : Type*} [DecidableEq V]
    (S : Finset V) (x : V) (F : PbFun V) :
    pbElimMinSet S (pbElimMin x F) = pbElimMin x (pbElimMinSet S F) :=
  Finset.induction_on S (by simp) fun y S _ ih ↦ by
    rw [pbElimMinSet_insert, pbElimMinSet_insert, ih, pbElimMin_comm]

/-- Evaluating `elimMinList xs A` equals `pbElimMinSet xs.toFinset A.eval`. -/
@[simp, grind =]
theorem eval_elimMinList {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ) (b : Assign V),
      (elimMinList xs A).eval b = pbElimMinSet xs.toFinset A.eval b
  | [], A, b => by rw [elimMinList, List.toFinset_nil, pbElimMinSet_empty]
  | x :: xs, A, b => by
    rw [elimMinList, eval_elimMinList xs (A.elimMin x) b, List.toFinset_cons, pbElimMinSet_insert]
    have heval : (A.elimMin x).eval = pbElimMin x A.eval := by
      ext b'; rw [eval_elimMin, pbElimMin_apply, min_comm]
    rw [heval, pbElimMinSet_pbElimMin_comm]

/-- Single-node graded elimination step: eliminate `elimVars` via `elimMinList` if `v ∈ IX`
and via `elimMaxList` otherwise. -/
noncomputable def gradedNodeStep {V Node : Type*} [LinearOrder V] [DecidableEq Node]
    (IX : Finset Node) (v : Node) (elimVars : List V)
    (step : List (AlgebraicDecisionDiagram V ℝ) × List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool) :=
  if v ∈ IX then (elimMinList elimVars (addADDList step.1), step.2)
  else elimMaxList elimVars (addADDList step.1) step.2

/-- Bottom-up ADD valuation on an `(X, Y)`-graded project-join tree with internal node partition
`(IX, IY)`: nodes in `IX` eliminate variables by `elimMin` without pushing onto `S`, while nodes
in `IY` eliminate variables by `elimMax` and push `(y, (A.deriv y).sgnBool)` onto `S`. -/
noncomputable def computeGradedValuationADDWithOrder {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (childrenList : Node → List Node) (elimList : Node → List V)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool) :=
  if _hv : v ∈ treeLeaves P.T hT P.root then
    (compileConstraintADD (P.gamma v), S)
  else
    gradedNodeStep IX v (elimList v)
      (runChildrenPlain
        (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
          computeGradedValuationADDWithOrder P hT IX childrenList elimList u.1 s)
        (validChildList P.T hT P.root childrenList v) S)
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild u.2

/-- Canonical graded ADD valuation using `Finset.toList`. -/
noncomputable def computeGradedValuationADD {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool) :=
  computeGradedValuationADDWithOrder P hT IX
    (fun u ↦ (nodeChildren P.T hT P.root u).toList) (fun u ↦ (P.pi u).toList) v S

/-- Synthesize a Skolem response function `SubAssign X → SubAssign Y` for Min-MaxSAT by
running `constructMaximizer stack` initialized with `b₁ : SubAssign X` and restricting to `Y`. -/
def synthesizeSkolem {V : Type*} [DecidableEq V] {X : Finset V} (Y : Finset V)
    (stack : List (V × AlgebraicDecisionDiagram V Bool)) (b₁ : SubAssign X) : SubAssign Y :=
  restrictAssign Y (constructMaximizer stack b₁.1)

/-- Every intermediate and root ADD computed by `computeGradedValuationADDWithOrder` is reduced. -/
theorem isReduced_computeGradedValuationADDWithOrder {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (childrenList : Node → List Node) (elimList : Node → List V)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeGradedValuationADDWithOrder P hT IX childrenList elimList v S).1.IsReduced := by
  induction v using treeInduction P.T hT P.root generalizing S with
  | hstep v ih =>
    rw [computeGradedValuationADDWithOrder]
    split_ifs
    · exact isReduced_compileConstraintADD (P.gamma v)
    · have hred_add : (addADDList (runChildrenPlain
          (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
            computeGradedValuationADDWithOrder P hT IX childrenList elimList u.1 s)
          (validChildList P.T hT P.root childrenList v) S).1).IsReduced := by
        refine isReduced_addADDList _ fun D hD ↦ ?_
        obtain ⟨u, _, s', rfl⟩ := mem_runChildrenPlain_fst _ _ S hD
        exact (ih u.1 u.2 s').isOrdered
      dsimp only [gradedNodeStep]; split_ifs
      · exact isReduced_elimMinList _ _ hred_add
      · exact isReduced_elimMaxList _ _ _ hred_add

/-- Canonical `computeGradedValuationADD` always produces a reduced ADD. -/
theorem isReduced_computeGradedValuationADD {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeGradedValuationADD P hT IX v S).1.IsReduced :=
  isReduced_computeGradedValuationADDWithOrder P hT IX _ _ v S

private lemma computeGradedValuationADDWithOrder_fst_indep {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (IX : Finset Node) (childrenList : Node → List Node) (elimList : Node → List V) (v : Node) :
    ∀ S₁ S₂ : List (V × AlgebraicDecisionDiagram V Bool),
      (computeGradedValuationADDWithOrder P hT IX childrenList elimList v S₁).1 =
        (computeGradedValuationADDWithOrder P hT IX childrenList elimList v S₂).1 := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    intro S₁ S₂
    rw [computeGradedValuationADDWithOrder, computeGradedValuationADDWithOrder]
    split_ifs
    · rfl
    · have hmap := runChildrenPlain_map_fst
        (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
          computeGradedValuationADDWithOrder P hT IX childrenList elimList u.1 s)
        (fun u s₁ s₂ ↦ ih u.1 u.2 s₁ s₂)
      have hlist : (validChildList P.T hT P.root childrenList v).map (fun u ↦
          (computeGradedValuationADDWithOrder P hT IX childrenList elimList u.1 S₁).1) =
          (validChildList P.T hT P.root childrenList v).map (fun u ↦
          (computeGradedValuationADDWithOrder P hT IX childrenList elimList u.1 S₂).1) :=
        List.map_congr_left fun u _ ↦ ih u.1 u.2 S₁ S₂
      dsimp only [gradedNodeStep]; split_ifs
      · rw [hmap _ S₁, hmap _ S₂, hlist]
      · rw [hmap _ S₁, hmap _ S₂, hlist]; exact elimMaxList_fst_indep _ _ _ _

/-- Evaluating `(computeGradedValuationADDWithOrder ... v S).1` agrees everywhere with
`gradedNodeValuation P hT IX IY v`. -/
theorem eval_computeGradedValuationADDWithOrder {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V) :
    (computeGradedValuationADDWithOrder P hT IX childrenList elimList v S).1.eval b =
      gradedNodeValuation P hT IX IY v b := by
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  have hdisj_I := hG.2.2.choose_spec.1
  have hunion_I := hG.2.2.choose_spec.2.1
  induction v using treeInduction P.T hP.isTree P.root generalizing S b with
  | hstep v ih =>
    rw [computeGradedValuationADDWithOrder]
    split_ifs with hv
    · rw [gradedNodeValuation_leaf P hP.isTree IX IY hv, eval_compileConstraintADD]
    · have hvI := mem_internal_of_not_leaf P.T hP.isTree P.root hv
      have hsum_ch : ∀ b', (addADDList (runChildrenPlain
          (fun (u : {u : Node // hP.isTree.IsChild P.root v u}) s ↦
            computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList u.1 s)
          (validChildList P.T hP.isTree P.root childrenList v) S).1).eval b' =
          ∑ u ∈ nodeChildren P.T hP.isTree P.root v, gradedNodeValuation P hP.isTree IX IY u b' :=
        eval_addADDList_validChildren P.T hP.isTree P.root childrenList v (hvalid.1 v)
          (hvalid.2.1 v) _ (fun u s₁ s₂ ↦
            computeGradedValuationADDWithOrder_fst_indep P hP.isTree IX childrenList elimList
              u.1 s₁ s₂)
          (gradedNodeValuation P hP.isTree IX IY) (fun u s b'' ↦ ih u.1 u.2 s b'') S
      dsimp only [gradedNodeStep]; split_ifs with hvX
      · rw [gradedNodeValuation_internal_left P hP.isTree IX IY hvI hvX, eval_elimMinList,
          hvalid.2.2.2 v]
        congr 1; ext b'; rw [Finset.sum_apply]; exact hsum_ch b'
      · have hvY := (Finset.mem_union.mp (hunion_I ▸ hvI)).resolve_left hvX
        rw [gradedNodeValuation_internal_right P hP.isTree IX IY hvI hvY hdisj_I, eval_elimMaxList,
          hvalid.2.2.2 v]
        congr 1; ext b'; rw [Finset.sum_apply]; exact hsum_ch b'

/-- Evaluating the root ADD of `computeGradedValuationADD` at `fun _ ↦ false` yields
`minMaxSATVal f X Y`. -/
theorem eval_computeGradedValuationADD {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeGradedValuationADD P hT IX P.root S).1.eval (fun _ ↦ false) = minMaxSATVal f X Y := by
  rw [computeGradedValuationADD, eval_computeGradedValuationADDWithOrder hG hT _ _
    (isValidTraversal_toList P hT)]
  exact root_gradedNodeValuation_eq_minMaxSATVal hG hT

private noncomputable def subtreeElimY {V C Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (IX : Finset Node)
    (v : Node) : Finset V :=
  if _hv : v ∈ treeLeaves P.T hT P.root then ∅
  else (if v ∈ IX then ∅ else P.pi v) ∪
    (nodeChildren P.T hT P.root v).attach.biUnion fun u ↦ subtreeElimY P hT IX u.1
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild ((mem_nodeChildren_iff P.T hT P.root v u.1).mp u.2)

private lemma subtreeElimY_leaf {V C Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
    (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (IX : Finset Node) {v : Node}
    (hv : v ∈ treeLeaves P.T hT P.root) : subtreeElimY P hT IX v = ∅ := by
  rw [subtreeElimY.eq_def]; split_ifs; rfl

private lemma subtreeElimY_internal {V C Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (IX : Finset Node)
    {v : Node} (hv : v ∈ treeInternalNodes P.T hT P.root) :
    subtreeElimY P hT IX v = (if v ∈ IX then ∅ else P.pi v) ∪
      (nodeChildren P.T hT P.root v).biUnion (subtreeElimY P hT IX) := by
  have hnot := Finset.disjoint_right.mp (disjoint_treeLeaves_treeInternalNodes P.T hT P.root) hv
  rw [subtreeElimY.eq_def]; split_ifs <;> (ext x; simp)

private lemma subtreeElimY_subset {V C Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] (P : ProjectJoinTree V C Node) (hT : P.T.IsTree) (IX : Finset Node)
    (v : Node) : subtreeElimY P hT IX v ⊆ subtreeElimVars P hT v := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hT P.root
    · rw [subtreeElimY_leaf P hT IX hv, subtreeElimVars_leaf P hT hv]
    · have hvI := mem_internal_of_not_leaf P.T hT P.root hv
      rw [subtreeElimY_internal P hT IX hvI, subtreeElimVars_internal P hT hvI]
      refine Finset.union_subset_union
        (by split_ifs <;> [exact Finset.empty_subset _; exact Finset.Subset.rfl])
        (Finset.biUnion_mono fun u hu ↦ ih u ((mem_nodeChildren_iff P.T hT P.root v u).mp hu))

private lemma subtreeElimY_eq_inter {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) (v : Node) :
    subtreeElimY P hT IX v = subtreeElimVars P hT v ∩ Y := by
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  have hunion_I := hG.2.2.choose_spec.2.1
  have hpiX := hG.2.2.choose_spec.2.2.1
  have hpiY := hG.2.2.choose_spec.2.2.2.1
  induction v using treeInduction P.T hP.isTree P.root with
  | hstep v ih =>
    by_cases hv : v ∈ treeLeaves P.T hP.isTree P.root
    · rw [subtreeElimY_leaf P hP.isTree IX hv, subtreeElimVars_leaf P hP.isTree hv,
        Finset.empty_inter]
    · have hvI := mem_internal_of_not_leaf P.T hP.isTree P.root hv
      rw [subtreeElimY_internal P hP.isTree IX hvI, subtreeElimVars_internal P hP.isTree hvI,
        Finset.union_inter_distrib_right, Finset.biUnion_inter]
      congr 1
      · split_ifs with hvX
        · exact (Finset.disjoint_iff_inter_eq_empty.mp
            (Finset.disjoint_of_subset_left (hpiX v hvX) hG.1)).symm
        · have hvY := (Finset.mem_union.mp (hunion_I ▸ hvI)).resolve_left hvX
          exact (Finset.inter_eq_left.mpr (hpiY v hvY)).symm
      · exact Finset.biUnion_congr rfl fun u hu ↦ ih u ((mem_nodeChildren_iff _ _ _ _ _).mp hu)

private lemma subtreeElimY_eq_self_of_IY {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) {v : Node}
    (hv : v ∈ IY) : subtreeElimY P hT IX v = subtreeElimVars P hT v := by
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  have hunion_I := hG.2.2.choose_spec.2.1
  have hpiY := hG.2.2.choose_spec.2.2.2.1
  have hno_desc := hG.2.2.choose_spec.2.2.2.2
  rw [subtreeElimY_eq_inter hG hP.isTree v, Finset.inter_eq_left]
  intro x hx
  obtain ⟨w, hwI, hwS, hxpi⟩ := (mem_subtreeElimVars_iff P hP.isTree v x).mp hx
  exact hpiY w ((Finset.mem_union.mp (hunion_I ▸ hwI)).resolve_left
    (fun hwX ↦ hno_desc w hwX v hv hwS)) hxpi

private lemma subtreeClauses_subset_clauses {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) : subtreeClauses P hT v ⊆ f.clauses := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  intro c hc
  obtain ⟨l, hlL, _, rfl⟩ := (mem_subtreeClauses_iff P hP.isTree v c).mp hc
  exact hP.bijOn_gamma.mapsTo hlL

private lemma notMem_vars_of_notMem_subtreeClauses {V Node : Type*} [DecidableEq V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) {x : V} (hx : x ∈ subtreeElimVars P hT v)
    {c : ConstraintOn f.vars} (hc1 : c ∈ f.clauses) (hc2 : c ∉ subtreeClauses P hT v) :
    x ∉ c.vars := by
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  obtain ⟨l, hlL, rfl⟩ := hP.bijOn_gamma.surjOn hc1
  obtain ⟨w, hwI, hwS, hxpi⟩ := (mem_subtreeElimVars_iff P hP.isTree v x).mp hx
  intro hxc
  exact hc2 ((mem_subtreeClauses_iff P hP.isTree v (P.gamma l)).mpr
    ⟨l, hlL, hP.isTree.isAncestor_trans hwS (hP.descendant_of_mem_pi w hwI x hxpi l hlL hxc), rfl⟩)

private lemma graded_elimMaxList_stack_invariant {V : Type*} [LinearOrder V]
    (F G_in G_out : PbFun V) (hF : ∀ b, F b = G_in b + G_out b) :
    ∀ (xs : List V), xs.Nodup →
      ∀ (A : AlgebraicDecisionDiagram V ℝ) (E_out E_in : Finset V)
        (S : List (V × AlgebraicDecisionDiagram V Bool)),
        Disjoint (E_out ∪ E_in) xs.toFinset →
        (∀ z ∈ E_in, IsIrrelevant z G_out) →
        (∀ z ∈ E_out, IsIrrelevant z G_in) →
        (∀ y ∈ xs.toFinset, IsIrrelevant y G_out) →
        (∀ b, A.eval b = pbElimMaxSet E_in G_in b) →
        IsMaximizerStack F (E_out ∪ E_in) S →
        IsMaximizerStack F (E_out ∪ (E_in ∪ xs.toFinset)) (elimMaxList xs A S).2
  | [], _, _, _, _, S, _, _, _, _, _, hS => by simpa [elimMaxList] using hS
  | x :: xs, hnodup, A, E_out, E_in, S, hdisj, hirr_in, hirr_out, hirr_xs, hA, hS => by
    rw [List.nodup_cons] at hnodup
    rw [List.toFinset_cons] at hdisj hirr_xs
    have hxE : x ∉ E_out ∪ E_in :=
      Finset.disjoint_right.mp hdisj (Finset.mem_insert_self x _)
    have hx_out : IsIrrelevant x G_out := hirr_xs x (Finset.mem_insert_self x _)
    have hsplit : ∀ b', pbElimMaxSet (E_out ∪ E_in) F b' =
        pbElimMaxSet E_in G_in b' + pbElimMaxSet E_out G_out b' := by
      intro b'
      have hF_fun : F = G_in + G_out := funext hF
      have hcomm : pbElimMaxSet E_in G_in + G_out = G_out + pbElimMaxSet E_in G_in := add_comm _ _
      rw [hF_fun, pbElimMaxSet_union, early_maximization_set hirr_in, hcomm,
        early_maximization_set (fun z hz ↦ (hirr_out z hz).elimMaxSet E_in),
        Pi.add_apply, add_comm]
    have hGx : ∀ b, (A.deriv x).sgnBool.eval b = pbArgmax x (pbElimMaxSet (E_out ∪ E_in) F) b := by
      intro b
      rw [eval_sgnBool, eval_deriv, pbArgmax_eq_pbSgn_pbDeriv, pbSgn_def]; congr 2
      rw [pbDeriv_apply, hsplit (Function.update b x true), hsplit (Function.update b x false),
        ← hA (Function.update b x true), ← hA (Function.update b x false),
        (isIrrelevant_iff x _).mp (hx_out.elimMaxSet E_out) b]
      exact (add_sub_add_right_eq_sub _ _ _).symm
    have hS' : IsMaximizerStack F (insert x (E_out ∪ E_in)) ((x, (A.deriv x).sgnBool) :: S) :=
      .cons hS hxE hGx
    have hunion_ins : E_out ∪ insert x E_in = insert x (E_out ∪ E_in) := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hdisj' : Disjoint (E_out ∪ insert x E_in) xs.toFinset := by
      rw [hunion_ins, Finset.disjoint_insert_left]
      exact ⟨List.mem_toFinset.not.mpr hnodup.1, hdisj.mono_right (Finset.subset_insert x _)⟩
    have hirr_in' : ∀ z ∈ insert x E_in, IsIrrelevant z G_out := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hx_out) (hirr_in z)
    have hA' : ∀ b, (A.elimMax x).eval b = pbElimMaxSet (insert x E_in) G_in b := by
      intro b; rw [eval_elimMax, pbElimMaxSet_insert, pbElimMax_apply]
      simp only [hA]; exact max_comm _ _
    have helim := elimMaxList_cons x xs A S
    rw [helim]
    have ih := graded_elimMaxList_stack_invariant F G_in G_out hF xs hnodup.2 (A.elimMax x)
      E_out (insert x E_in) ((x, (A.deriv x).sgnBool) :: S) hdisj' hirr_in' hirr_out
      (fun y hy ↦ hirr_xs y (Finset.mem_insert_of_mem hy)) hA' (hunion_ins ▸ hS')
    have hunion_res : E_out ∪ (insert x E_in ∪ xs.toFinset) =
        E_out ∪ (E_in ∪ insert x xs.toFinset) := by
      ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [List.toFinset_cons, ← hunion_res]; exact ih

private theorem computeGradedValuationADDWithOrder_stack_invariant {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList) (v : Node) :
    ∀ (E_out : Finset V) (S : List (V × AlgebraicDecisionDiagram V Bool)),
      Disjoint E_out (subtreeElimVars P hT v) →
      (∀ z ∈ E_out, ∀ c ∈ subtreeClauses P hT v, z ∉ c.vars) →
      IsMaximizerStack (objectiveFun f) E_out S →
      IsMaximizerStack (objectiveFun f) (E_out ∪ subtreeElimY P hT IX v)
        (computeGradedValuationADDWithOrder P hT IX childrenList elimList v S).2 := by
  classical
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  have hunion_I := hG.2.2.choose_spec.2.1
  have hpiY := hG.2.2.choose_spec.2.2.2.1
  have hno_desc := hG.2.2.choose_spec.2.2.2.2
  induction v using treeInduction P.T hP.isTree P.root with
  | hstep v ih =>
    intro E_out S hdisj hirr_out hS
    rw [computeGradedValuationADDWithOrder]
    split_ifs with hv
    · rw [subtreeElimY_leaf P hP.isTree IX hv, Finset.union_empty]; exact hS
    · have hvI := mem_internal_of_not_leaf P.T hP.isTree P.root hv
      have hvc_nodup :=
        validChildList_nodup P.T hP.isTree P.root childrenList v (hvalid.1 v) (hvalid.2.1 v)
      have hch_stack :
          ∀ (us : List {u : Node // hP.isTree.IsChild P.root v u}),
            us.Nodup →
            ∀ (E_c : Finset V) (S_c : List (V × AlgebraicDecisionDiagram V Bool)),
              Disjoint E_c (us.toFinset.biUnion fun u ↦ subtreeElimVars P hP.isTree u.1) →
              (∀ z ∈ E_c, ∀ u ∈ us, ∀ c ∈ subtreeClauses P hP.isTree u.1, z ∉ c.vars) →
              IsMaximizerStack (objectiveFun f) E_c S_c →
              IsMaximizerStack (objectiveFun f)
                (E_c ∪ us.toFinset.biUnion fun u ↦ subtreeElimY P hP.isTree IX u.1)
                (runChildrenPlain
                  (fun (u : {u : Node // hP.isTree.IsChild P.root v u}) s ↦
                    computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList u.1 s)
                  us S_c).2 := by
        intro us; induction us with
        | nil => intro _ E_c S_c _ _ hSc; simpa [runChildrenPlain_nil] using hSc
        | cons u us ihu =>
          intro hus_nodup E_c S_c hdisjc hirrc hSc
          rw [List.nodup_cons] at hus_nodup
          rw [List.toFinset_cons, Finset.biUnion_insert] at hdisjc ⊢
          have hu_stack := ih u.1 u.2 E_c S_c (hdisjc.mono_right Finset.subset_union_left)
            (fun z hz c hc ↦ hirrc z hz u List.mem_cons_self c hc) hSc
          have hdisj_us : Disjoint (E_c ∪ subtreeElimY P hP.isTree IX u.1)
              (us.toFinset.biUnion fun w ↦ subtreeElimVars P hP.isTree w.1) := by
            rw [Finset.disjoint_union_left]
            refine ⟨hdisjc.mono_right Finset.subset_union_right, ?_⟩
            rw [Finset.disjoint_biUnion_right]; intro w hw
            exact (disjoint_subtreeElimVars_of_isChild_ne hP hP.isTree u.2 w.2
              (fun h ↦ hus_nodup.1 (Subtype.ext h ▸ List.mem_toFinset.mp hw))).mono_left
              (subtreeElimY_subset P hP.isTree IX u.1)
          have hirr_us : ∀ z ∈ E_c ∪ subtreeElimY P hP.isTree IX u.1,
              ∀ w ∈ us, ∀ c ∈ subtreeClauses P hP.isTree w.1, z ∉ c.vars := by
            intro z hz w hw c hc
            rcases Finset.mem_union.mp hz with hzE | hzu
            · exact hirrc z hzE w (List.mem_cons_of_mem u hw) c hc
            · exact notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne
                hP hP.isTree u.2 w.2 (fun h ↦ hus_nodup.1 (Subtype.ext h ▸ hw)) hc
                (subtreeElimY_subset P hP.isTree IX u.1 hzu)
          have hrun := runChildrenPlain_cons
            (fun (w : {w : Node // hP.isTree.IsChild P.root v w}) s ↦
              computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList w.1 s)
            u us S_c
          rw [hrun, ← Finset.union_assoc]
          exact ihu hus_nodup.2 (E_c ∪ subtreeElimY P hP.isTree IX u.1) _ hdisj_us hirr_us hu_stack
      have hvc_biUnion := validChildList_biUnion P.T hP.isTree P.root childrenList v
        (hvalid.2.1 v) (subtreeElimVars P hP.isTree)
      have hvc_biUnion_Y := validChildList_biUnion P.T hP.isTree P.root childrenList v
        (hvalid.2.1 v) (subtreeElimY P hP.isTree IX)
      have hstep_stack := hch_stack (validChildList P.T hP.isTree P.root childrenList v)
        hvc_nodup E_out S (hvc_biUnion ▸ hdisj.mono_right
          (subtreeElimVars_internal P hP.isTree hvI ▸ Finset.subset_union_right))
        (fun z hz u _ c hc ↦ hirr_out z hz c (subtreeClauses_child_subset P hP.isTree u.2 hc)) hS
      rw [hvc_biUnion_Y] at hstep_stack
      dsimp only [gradedNodeStep]; split_ifs with hvX
      · rw [subtreeElimY_internal P hP.isTree IX hvI]; split_ifs
        rw [Finset.empty_union]; exact hstep_stack
      · have hvY := (Finset.mem_union.mp (hunion_I ▸ hvI)).resolve_left hvX
        let E_in0 : Finset V :=
          (nodeChildren P.T hP.isTree P.root v).biUnion (subtreeElimVars P hP.isTree)
        have hEin0_eq :
            (nodeChildren P.T hP.isTree P.root v).biUnion (subtreeElimY P hP.isTree IX) =
              E_in0 := by
          refine Finset.biUnion_congr rfl fun u hu ↦ ?_
          have hu' := (mem_nodeChildren_iff P.T hP.isTree P.root v u).mp hu
          rw [subtreeElimY_eq_inter hG hP.isTree u, Finset.inter_eq_left]
          intro x hx
          obtain ⟨w, hwI, hwS, hxpi⟩ := (mem_subtreeElimVars_iff P hP.isTree u x).mp hx
          exact hpiY w ((Finset.mem_union.mp (hunion_I ▸ hwI)).resolve_left
            (fun hwX ↦ hno_desc w hwX v hvY (hP.isTree.isAncestor_trans hu'.isAncestor hwS))) hxpi
        rw [hEin0_eq] at hstep_stack
        let G_in : PbFun V := fun b' ↦ ∑ c ∈ subtreeClauses P hP.isTree v, c.eval b'
        let G_out : PbFun V := fun b' ↦ ∑ c ∈ f.clauses \ subtreeClauses P hP.isTree v, c.eval b'
        have hF : ∀ b', objectiveFun f b' = G_in b' + G_out b' := by
          intro b'; rw [objectiveFun_apply, add_comm]
          exact (Finset.sum_sdiff (subtreeClauses_subset_clauses hP hP.isTree v)).symm
        have hdisj_pi : Disjoint (E_out ∪ E_in0) (elimList v).toFinset := by
          rw [hvalid.2.2.2 v, Finset.disjoint_union_left]
          exact ⟨hdisj.mono_right
            (subtreeElimVars_internal P hP.isTree hvI ▸ Finset.subset_union_left),
            disjoint_children_biUnion_pi P hP hP.isTree hvI⟩
        have hirr_in : ∀ z ∈ E_in0, IsIrrelevant z G_out := fun z hz ↦
          IsIrrelevant.sum _ (fun c : ConstraintOn f.vars ↦ c.eval) fun c hc ↦
            c.isIrrelevant_eval_of_notMem_vars
              (notMem_vars_of_notMem_subtreeClauses hP hP.isTree v
                (subtreeElimVars_internal P hP.isTree hvI ▸ Finset.mem_union_right _ hz)
                (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2)
        have hirr_out' : ∀ z ∈ E_out, IsIrrelevant z G_in :=
          fun z hz ↦ IsIrrelevant.sum _ (fun c : ConstraintOn f.vars ↦ c.eval) fun c hc ↦
            c.isIrrelevant_eval_of_notMem_vars (hirr_out z hz c hc)
        have hirr_xs : ∀ y ∈ (elimList v).toFinset, IsIrrelevant y G_out := by
          rw [hvalid.2.2.2 v]; intro y hy
          exact IsIrrelevant.sum _ (fun c : ConstraintOn f.vars ↦ c.eval) fun c hc ↦
            c.isIrrelevant_eval_of_notMem_vars
              (notMem_vars_of_notMem_subtreeClauses hP hP.isTree v
                (subtreeElimVars_internal P hP.isTree hvI ▸ Finset.mem_union_left _ hy)
                (Finset.mem_sdiff.mp hc).1 (Finset.mem_sdiff.mp hc).2)
        have hA_eval : ∀ b', (addADDList (runChildrenPlain
            (fun (u : {u : Node // hP.isTree.IsChild P.root v u}) s ↦
              computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList u.1 s)
            (validChildList P.T hP.isTree P.root childrenList v) S).1).eval b' =
            pbElimMaxSet E_in0 G_in b' := by
          intro b'
          have hch_ev := eval_addADDList_validChildren P.T hP.isTree P.root childrenList v
            (hvalid.1 v) (hvalid.2.1 v) _ (fun u s₁ s₂ ↦
              computeGradedValuationADDWithOrder_fst_indep P hP.isTree IX childrenList elimList
                u.1 s₁ s₂)
            (fun u b'' ↦ pbElimMaxSet (subtreeElimVars P hP.isTree u)
              (fun b''' ↦ ∑ c ∈ subtreeClauses P hP.isTree u, c.eval b''') b'')
            (fun u s b'' ↦ by
              rw [eval_computeGradedValuationADDWithOrder hG hP.isTree childrenList elimList
                hvalid u.1 s b'', gradedNodeValuation_eq_elimMinMaxSet hG hP.isTree u.1]
              have hx_sub_Y : subtreeElimVars P hP.isTree u.1 ⊆ Y := by
                intro z hz
                obtain ⟨w, hwI, hwS, hxpi⟩ := (mem_subtreeElimVars_iff P hP.isTree u.1 z).mp hz
                exact hpiY w ((Finset.mem_union.mp (hunion_I ▸ hwI)).resolve_left
                  (fun hwX ↦ hno_desc w hwX v hvY (hP.isTree.isAncestor_trans u.2.isAncestor hwS)))
                  hxpi
              rw [Finset.disjoint_iff_inter_eq_empty.mp
                  (Finset.disjoint_of_subset_left hx_sub_Y hG.1.symm),
                Finset.inter_eq_left.mpr hx_sub_Y, pbElimMinSet_empty]) S b'
          rw [hch_ev]
          have hirr_sum : ∀ u₁ ∈ nodeChildren P.T hP.isTree P.root v,
              ∀ u₂ ∈ nodeChildren P.T hP.isTree P.root v, u₁ ≠ u₂ →
              ∀ x ∈ subtreeElimVars P hP.isTree u₁,
              IsIrrelevant x (fun b'' ↦ ∑ c ∈ subtreeClauses P hP.isTree u₂, c.eval b'') :=
            fun u₁ hu₁ u₂ hu₂ hne x hx ↦
              IsIrrelevant.sum _ (fun c : ConstraintOn f.vars ↦ c.eval) fun c hc ↦
                c.isIrrelevant_eval_of_notMem_vars
                (notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne hP hP.isTree
                  ((mem_nodeChildren_iff P.T hP.isTree P.root v u₁).mp hu₁)
                  ((mem_nodeChildren_iff P.T hP.isTree P.root v u₂).mp hu₂) hne hc hx)
          rw [← Finset.sum_apply b' (nodeChildren P.T hP.isTree P.root v)
              (fun u ↦ pbElimMaxSet (subtreeElimVars P hP.isTree u)
                (fun b''' ↦ ∑ c ∈ subtreeClauses P hP.isTree u, c.eval b''')),
            pbElimMaxSet_sum _ _ _ hirr_sum]
          congr 1; ext b''; simp only [Finset.sum_apply]
          exact (sum_subtreeClauses_internal hP hP.isTree hvI (fun c ↦ c.eval b'')).symm
        have hres := graded_elimMaxList_stack_invariant (objectiveFun f) G_in G_out hF
          (elimList v) (hvalid.2.2.1 v) _ E_out E_in0 _ hdisj_pi hirr_in hirr_out' hirr_xs
          hA_eval hstep_stack
        have hsub_eq : E_in0 ∪ (elimList v).toFinset = subtreeElimY P hP.isTree IX v := by
          rw [subtreeElimY_eq_self_of_IY hG hP.isTree hvY, subtreeElimVars_internal P hP.isTree hvI,
            hvalid.2.2.2 v, Finset.union_comm]
        rwa [hsub_eq] at hres

/-- **Graded DPMS Min-MaxSAT Correctness (`DPMS.tex:567`, parameterized order)**: for any
`(X, Y)`-graded project-join tree `P` and valid traversal `(childrenList, elimList)`, the
synthesized Skolem function `synthesizeSkolem Y res.2` satisfies `IsMinMaxSATMaximizer f X Y`. -/
theorem graded_dpms_minMaxSAT_withOrder_correct {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList) :
    let res := computeGradedValuationADDWithOrder P hT IX childrenList elimList P.root []
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = minMaxSATVal f X Y ∧
      IsMinMaxSATMaximizer f X Y (synthesizeSkolem Y res.2) := by
  have hP : IsProjectJoinTree f P := hG.2.2.choose
  obtain rfl : hP.isTree = hT := Subsingleton.elim _ _
  have hstack := computeGradedValuationADDWithOrder_stack_invariant hG hP.isTree
    childrenList elimList hvalid P.root ∅ [] (Finset.disjoint_empty_left _)
    (fun _ h ↦ by cases h) .nil
  have hY_eq : ∅ ∪ subtreeElimY P hP.isTree IX P.root = Y := by
    rw [Finset.empty_union, subtreeElimY_eq_inter hG hP.isTree P.root,
      subtreeElimVars_root hP hP.isTree, ← hG.2.1, Finset.inter_eq_right]
    exact Finset.subset_union_right
  rw [hY_eq] at hstack
  refine ⟨isReduced_computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList
      P.root [], ?_, ?_⟩
  · rw [eval_computeGradedValuationADDWithOrder hG hP.isTree childrenList elimList hvalid
      P.root []]
    exact root_gradedNodeValuation_eq_minMaxSATVal hG hP.isTree
  · intro b₁
    obtain ⟨hmax, hout⟩ := constructMaximizer_correct hstack Y Finset.Subset.rfl b₁.1 b₁.1
      (by rw [Finset.sdiff_self, pbElimMaxSet_empty]) (fun _ _ ↦ rfl)
    have hov : overrideAssign Y b₁.1 (synthesizeSkolem Y
        (computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList P.root []).2
        b₁).1 =
        constructMaximizer
          (computeGradedValuationADDWithOrder P hP.isTree IX childrenList elimList P.root []).2
          b₁.1 := by
      ext z; by_cases hz : z ∈ Y <;> simp [synthesizeSkolem, hz, hout]
    exact (congrArg (objectiveFun f) hov).trans hmax

/-- **Canonical Graded DPMS Min-MaxSAT Correctness (`DPMS.tex:567`)**: using `Finset.toList`
for children and eliminated variables, `computeGradedValuationADD` and `synthesizeSkolem`
compute `minMaxSATVal f X Y` and a valid Skolem maximizer `IsMinMaxSATMaximizer f X Y`. -/
theorem graded_dpms_minMaxSAT_correct {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    {P : ProjectJoinTree V (ConstraintOn f.vars) Node} {X Y : Finset V} {IX IY : Finset Node}
    (hG : IsGradedProjectJoinTree f P X Y IX IY) (hT : P.T.IsTree) :
    let res := computeGradedValuationADD P hT IX P.root []
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = minMaxSATVal f X Y ∧
      IsMinMaxSATMaximizer f X Y (synthesizeSkolem Y res.2) :=
  graded_dpms_minMaxSAT_withOrder_correct hG hT _ _ (isValidTraversal_toList P hT)

/-- Formula-level Min-MaxSAT DPMS solver on a variable partition `(X, Y)`: constructs the
canonical two-level graded project-join tree and synthesizes the reduced value ADD together
with a Skolem response function `SubAssign X → SubAssign Y`. -/
noncomputable def gradedDpmsSolveFormula {V : Type*} [LinearOrder V]
    (f : ConjunctiveFormula V) (X Y : Finset V) :
    AlgebraicDecisionDiagram V ℝ × (SubAssign X → SubAssign Y) :=
  if hf : f.clauses.Nonempty then
    let P := twoLevelGradedTree f X Y hf
    let res := computeGradedValuationADD P (SimpleGraph.isTree_starGraph (some none))
      {none} P.root []
    (res.1, synthesizeSkolem Y res.2)
  else
    (AlgebraicDecisionDiagram.leaf 0, fun _ ↦ ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩)

/-- **Formula-Level Graded DPMS Correctness**: for any conjunctive formula `f` and partition
`X ∪ Y = f.vars` with `Disjoint X Y`, `gradedDpmsSolveFormula f X Y` returns a reduced ADD
evaluating to `minMaxSATVal f X Y` at `fun _ ↦ false` and a valid Skolem maximizer
`IsMinMaxSATMaximizer f X Y`. -/
theorem gradedDpmsSolveFormula_correct {V : Type*} [LinearOrder V]
    (f : ConjunctiveFormula V) (X Y : Finset V)
    (hdisj : Disjoint X Y) (hunion : X ∪ Y = f.vars) :
    let res := gradedDpmsSolveFormula f X Y
    res.1.IsReduced ∧
      res.1.eval (fun _ ↦ false) = minMaxSATVal f X Y ∧
      IsMinMaxSATMaximizer f X Y res.2 := by
  by_cases hf : f.clauses.Nonempty
  · simpa [gradedDpmsSolveFormula, hf] using
      graded_dpms_minMaxSAT_correct
        (isGradedProjectJoinTree_twoLevelGradedTree f X Y hf hdisj hunion)
        (SimpleGraph.isTree_starGraph (some none))
  · have hf_eq := Finset.not_nonempty_iff_eq_empty.mp hf
    have hobj : objectiveFun f = fun _ ↦ 0 := funext fun b ↦ by simp [objectiveFun_apply, hf_eq]
    have hminmax : minMaxSATVal f X Y = 0 := by
      rw [minMaxSATVal_eq_inf'_sup', hobj]; simp
    dsimp only [gradedDpmsSolveFormula]; split_ifs
    refine ⟨AlgebraicDecisionDiagram.isReduced_leaf 0, by simp [hminmax], fun b₁ ↦ ?_⟩
    rw [hobj, pbElimMaxSet_apply]; simp [Finset.sup'_const]

end GradedExecutionAndSkolem

end Papers.arxiv_2205_03747
