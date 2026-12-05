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

public import Papers.arxiv_2205_03747.ProjectJoinTree
public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Operations
public import PaperLib.Data.Bool.AlgebraicDecisionDiagram.Constraints
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin

/-!
# ADD Constraint Compilation and Symbolic Valuation Execution for DPMS

Formalization of Sections 4.2 and 4.4 (`prop:maximizer`, `prop:argmaxAndDerivative`,
`algo:computeValuationByADDMax`, `algo:maximizer`, and Algorithm 1 `DPMS(f)`) from Kyrillidis,
Vardi, and Zhang (`arXiv:2205.03747v1`):

1. **Constraint Compilation & Compact Size Bridges**: `compileConstraintADD`, reducedness,
   variable support, exact evaluation semantics, and Bryant–Bahar canonicity bridges to
   `clauseADD`, `xorADD`, `cardADD`, and `pbADD` with DAG size upper bounds (`O(l)`, `O(l^2)`, and
   `O(M * l^2)`).
2. **Maximizer Step & Derivative-Sign Characterization**: `pbMaximizer_step` (`prop:maximizer`) and
   `pbArgmax_iff_pbSgn_pbDeriv` (`prop:argmaxAndDerivative`).
3. **Symbolic ADD Execution**: `addADDList`, `elimMaxList`, `computeValuationADDWithOrder`,
   `computeValuationADD`, `constructMaximizer`, `dpmsSolveWithOrder`, `dpmsSolve`,
   `isReduced_computeValuationADD`, `vars_computeValuationADD_subset`, and
   `eval_computeValuationADD`.

## Source correspondence
- Section 4.2 & Table 1: ADD compilation of hybrid constraints (`ofClause`, `ofXor`, `ofCard`,
  `ofPB`) and compact DAG size upper bounds.
- Section 4.4 (`prop:maximizer`, `prop:argmaxAndDerivative`, `algo:computeValuationByADDMax`,
  `algo:maximizer`, `algorithm:algorithm:ADD-Based-MaxSAT-Solving`): symbolic ADD valuation
  computation and maximizer reconstruction.

## Formalization Notes
- Table 1 (`DPMS.tex:314`, ) states an `O(M * l)` ADD size bound
  for linear pseudo-Boolean constraints; the sharp bound proved here is `O(M * l^2)`
  (`dagSize_compileConstraintADD_ofPB_le`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

open PaperLib
open PaperLib.AlgebraicDecisionDiagram

/-! ### 1. Constraint Compilation to Reduced ADDs and Size Bridges -/

section ConstraintCompilation

/-- Compile a weighted Boolean constraint `c : ConstraintOn X` into its canonical reduced ordered
ADD over `V` with real terminals. -/
noncomputable def compileConstraintADD {V : Type*} [LinearOrder V] {X : Finset V}
    (c : ConstraintOn X) : AlgebraicDecisionDiagram V ℝ :=
  compileOnFinset c.vars c.eval

/-- Definitional characterization of `compileConstraintADD`. -/
theorem compileConstraintADD_def {V : Type*} [LinearOrder V] {X : Finset V}
    (c : ConstraintOn X) : compileConstraintADD c = compileOnFinset c.vars c.eval := rfl

/-- `compileConstraintADD c` is always reduced and ordered. -/
theorem isReduced_compileConstraintADD {V : Type*} [LinearOrder V] {X : Finset V}
    (c : ConstraintOn X) : (compileConstraintADD c).IsReduced :=
  isReduced_compileOnFinset c.vars c.eval

/-- Decision variables occurring in `compileConstraintADD c` are contained in `c.vars`. -/
lemma vars_compileConstraintADD_subset {V : Type*} [LinearOrder V] {X : Finset V}
    (c : ConstraintOn X) : (compileConstraintADD c).vars ⊆ c.vars :=
  vars_compileOnFinset_subset c.vars c.eval

/-- Evaluating `compileConstraintADD c` agrees everywhere with `c.eval`. -/
@[simp, grind =]
theorem eval_compileConstraintADD {V : Type*} [LinearOrder V] {X : Finset V}
    (c : ConstraintOn X) (b : Assign V) : (compileConstraintADD c).eval b = c.eval b := by
  refine eval_compileOnFinset c.vars c.eval (fun b₁ b₂ h ↦ ?_) b
  have hsub : (fun v : c.scope ↦ b₁ v.1.1) = (fun v : c.scope ↦ b₂ v.1.1) :=
    funext fun v ↦ h v.1.1 (Finset.mem_image_of_mem Subtype.val v.2)
  simp only [ConstraintOn.eval_apply, hsub]

lemma mem_finOrderEmb_range {V : Type*} [LinearOrder V] (S : Finset V) (i : Fin S.card) :
    finOrderEmb S i ∈ S :=
  Finset.mem_coe.mp (range_finOrderEmb S ▸ Set.mem_range_self i)

lemma exists_clause_lit {V : Type*} [LinearOrder V] {X : Finset V}
    (lits : Finset (X × Bool)) (i : Fin ((lits.image Prod.fst).image Subtype.val).card) :
    ∃ l ∈ lits, l.1.1 = finOrderEmb ((lits.image Prod.fst).image Subtype.val) i := by
  rcases Finset.mem_image.mp (mem_finOrderEmb_range _ i) with ⟨_, hx, hxv⟩
  rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
  exact ⟨l, hl, hxv⟩

/-- Canonical polarity map along sorted variables of a disjunctive clause `lits`. -/
noncomputable def clausePolOnFin {V : Type*} [LinearOrder V] {X : Finset V}
    (lits : Finset (X × Bool)) : Fin ((lits.image Prod.fst).image Subtype.val).card → Bool :=
  fun i ↦ (exists_clause_lit lits i).choose.2

/-- Structural canonicity bridge for disjunctive clauses: when `lits` assigns a consistent
polarity to each variable, `compileConstraintADD (ConstraintOn.ofClause lits w)` equals
`clauseADD`. -/
theorem compileConstraintADD_ofClause_eq {V : Type*} [LinearOrder V] {X : Finset V}
    (lits : Finset (X × Bool)) (w : ℝ)
    (hcons : ∀ l₁ ∈ lits, ∀ l₂ ∈ lits, l₁.1 = l₂.1 → l₁.2 = l₂.2) :
    compileConstraintADD (ConstraintOn.ofClause lits w) =
      clauseADD (finOrderEmb ((lits.image Prod.fst).image Subtype.val))
        (clausePolOnFin lits) w 0 := by
  let S := (lits.image Prod.fst).image Subtype.val
  refine eq_of_isReduced_of_eval_eq (isReduced_compileConstraintADD _)
    (isReduced_clauseADD (strictMono_finOrderEmb S) _ w 0) fun b ↦ ?_
  rw [eval_compileConstraintADD, ConstraintOn.eval_ofClause, eval_clauseADD]
  have hex_iff : (∃ l ∈ lits, b l.1.1 = l.2) ↔
      ∃ i : Fin S.card, b (finOrderEmb S i) = clausePolOnFin lits i := by
    constructor
    · rintro ⟨l, hl, hbl⟩
      have hvR : l.1.1 ∈ Set.range (finOrderEmb S) := by
        rw [range_finOrderEmb]; exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hl)
      obtain ⟨i, hi⟩ := hvR
      refine ⟨i, ?_⟩
      dsimp only [S] at hi
      have hpol : clausePolOnFin lits i = l.2 :=
        hcons _ (exists_clause_lit lits i).choose_spec.1 l hl
          (Subtype.ext ((exists_clause_lit lits i).choose_spec.2.trans hi))
      rw [hi, hpol, hbl]
    · rintro ⟨i, hbi⟩
      exact ⟨(exists_clause_lit lits i).choose, (exists_clause_lit lits i).choose_spec.1,
        by rw [(exists_clause_lit lits i).choose_spec.2]; exact hbi⟩
  dsimp only [S] at hex_iff; simp only [hex_iff]

/-- Linear DAG size upper bound for compiled disjunctive clauses: `dagSize ≤ lits.card + 2`. -/
theorem dagSize_compileConstraintADD_ofClause_le {V : Type*} [LinearOrder V] {X : Finset V}
    (lits : Finset (X × Bool)) (w : ℝ) :
    (compileConstraintADD (ConstraintOn.ofClause lits w)).dagSize ≤ lits.card + 2 := by
  by_cases hcons : ∀ l₁ ∈ lits, ∀ l₂ ∈ lits, l₁.1 = l₂.1 → l₁.2 = l₂.2
  · rw [compileConstraintADD_ofClause_eq lits w hcons]
    exact (dagSize_clauseADD_le _ _ w 0).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans Finset.card_image_le) 2)
  · push Not at hcons; obtain ⟨l₁, hl₁, l₂, hl₂, hvar, hpol⟩ := hcons
    have heq : compileConstraintADD (ConstraintOn.ofClause lits w) = leaf w := by
      refine eq_of_isReduced_of_eval_eq (isReduced_compileConstraintADD _) (isReduced_leaf w)
        fun b ↦ ?_
      rw [eval_compileConstraintADD, ConstraintOn.eval_ofClause, eval_leaf]
      have hex : ∃ l ∈ lits, b l.1.1 = l.2 := by
        by_cases h : b l₁.1.1 = l₁.2
        · exact ⟨l₁, hl₁, h⟩
        · refine ⟨l₂, hl₂, ?_⟩
          have h12 : l₁.1.1 = l₂.1.1 := congrArg Subtype.val hvar
          cases hb : b l₁.1.1 <;> cases h1 : l₁.2 <;> cases h2 : l₂.2 <;> simp_all
      simp [hex]
    rw [heq, dagSize_def, subdiagrams_leaf, Finset.card_singleton]; omega

private lemma fin_foldr_xor_eq_card_mod_two :
    ∀ (n : ℕ) (p : Fin n → Bool),
      Fin.foldr n (fun i acc ↦ xor (p i) acc) false =
        ((Finset.univ.filter (fun i : Fin n ↦ p i = true)).card % 2 == 1)
  | 0, _ => by simp
  | n + 1, p => by
    rw [Fin.foldr_succ, fin_foldr_xor_eq_card_mod_two n (fun i : Fin n ↦ p i.succ)]
    have hcard : (Finset.univ.filter (fun i : Fin (n + 1) ↦ p i = true)).card =
        (if p 0 = true then 1 else 0) +
          (Finset.univ.filter (fun i : Fin n ↦ p i.succ = true)).card := by
      rw [Finset.card_filter, Fin.sum_univ_succ]; simp only [Finset.card_filter]
    rw [hcard]
    rcases Nat.mod_two_eq_zero_or_one
        (Finset.univ.filter (fun i : Fin n ↦ p i.succ = true)).card with hm | hm <;>
      cases p 0 <;> simp [hm, Nat.add_mod]

/-- Order isomorphism between `Fin (vars.image Subtype.val).card` and `vars`. -/
noncomputable def scopeFinEquiv {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) : Fin (vars.image Subtype.val).card ≃ vars :=
  let S := vars.image Subtype.val
  have hmem : ∀ i : Fin S.card, ∃ x ∈ vars, x.1 = finOrderEmb S i :=
    fun i ↦ Finset.mem_image.mp (mem_finOrderEmb_range S i)
  have hinv : ∀ x : vars, x.1.1 ∈ Set.range (finOrderEmb S) :=
    fun x ↦ range_finOrderEmb S ▸ Finset.mem_image_of_mem _ x.2
  { toFun := fun i ↦ ⟨(hmem i).choose, (hmem i).choose_spec.1⟩
    invFun := fun x ↦ (hinv x).choose
    left_inv := fun i ↦ (strictMono_finOrderEmb S).injective
      ((hinv ⟨(hmem i).choose, (hmem i).choose_spec.1⟩).choose_spec.trans
        (hmem i).choose_spec.2)
    right_inv := fun x ↦ Subtype.ext (Subtype.ext
      ((hmem (hinv x).choose).choose_spec.2.trans (hinv x).choose_spec)) }

private lemma scopeFinEquiv_val {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (i : Fin (vars.image Subtype.val).card) :
    (scopeFinEquiv vars i).1.1 = finOrderEmb (vars.image Subtype.val) i := by
  dsimp [scopeFinEquiv]; generalize_proofs hmem; exact hmem.choose_spec.2

private lemma scopeFinEquiv_card_filter {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (b : Assign V) :
    (Finset.univ.filter (fun i : Fin (vars.image Subtype.val).card ↦
        b (finOrderEmb (vars.image Subtype.val) i) = true)).card =
      (vars.filter (fun v ↦ b v.1 = true)).card := by
  refine Finset.card_bij (fun i _ ↦ (scopeFinEquiv vars i).1)
    (fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨(scopeFinEquiv vars i).2, by rw [scopeFinEquiv_val]; exact hi.2⟩)
    (fun i₁ _ i₂ _ h ↦ (scopeFinEquiv vars).injective (Subtype.ext h))
    (fun x hx ↦ by
      rw [Finset.mem_filter] at hx
      refine ⟨(scopeFinEquiv vars).symm ⟨x, hx.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        congrArg Subtype.val ((scopeFinEquiv vars).apply_symm_apply ⟨x, hx.1⟩)⟩
      rw [← scopeFinEquiv_val, (scopeFinEquiv vars).apply_symm_apply]; exact hx.2)

/-- Structural canonicity bridge for XOR parity constraints. -/
theorem compileConstraintADD_ofXor_eq {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (rhs : Bool) (w : ℝ) :
    compileConstraintADD (ConstraintOn.ofXor vars rhs w) =
      xorADD (finOrderEmb (vars.image Subtype.val)) rhs w 0 := by
  refine eq_of_isReduced_of_eval_eq (isReduced_compileConstraintADD _)
    (isReduced_xorADD (strictMono_finOrderEmb _) rhs w 0) fun b ↦ ?_
  rw [eval_compileConstraintADD, ConstraintOn.eval_ofXor, eval_xorADD,
    fin_foldr_xor_eq_card_mod_two, scopeFinEquiv_card_filter]

/-- Linear DAG size upper bound for compiled XOR constraints: `dagSize ≤ 2 * vars.card + 2`. -/
theorem dagSize_compileConstraintADD_ofXor_le {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (rhs : Bool) (w : ℝ) :
    (compileConstraintADD (ConstraintOn.ofXor vars rhs w)).dagSize ≤ 2 * vars.card + 2 := by
  rw [compileConstraintADD_ofXor_eq]
  exact (dagSize_xorADD_le _ rhs w 0).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 2 Finset.card_image_le) 2)

/-- Structural canonicity bridge for cardinality constraints. -/
theorem compileConstraintADD_ofCard_eq {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (k : ℕ) (w : ℝ) :
    compileConstraintADD (ConstraintOn.ofCard vars k w) =
      cardADD (finOrderEmb (vars.image Subtype.val)) k w 0 := by
  refine eq_of_isReduced_of_eval_eq (isReduced_compileConstraintADD _)
    (isReduced_cardADD (strictMono_finOrderEmb _) k w 0) fun b ↦ ?_
  rw [eval_compileConstraintADD, ConstraintOn.eval_ofCard, eval_cardADD, scopeFinEquiv_card_filter]

/-- Quadratic DAG size upper bound for compiled cardinality constraints:
`dagSize ≤ vars.card * (vars.card + 1) / 2 + 2`. -/
theorem dagSize_compileConstraintADD_ofCard_le {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (k : ℕ) (w : ℝ) :
    (compileConstraintADD (ConstraintOn.ofCard vars k w)).dagSize ≤
      vars.card * (vars.card + 1) / 2 + 2 := by
  rw [compileConstraintADD_ofCard_eq]
  have hc : (vars.image Subtype.val).card ≤ vars.card := Finset.card_image_le
  exact (dagSize_cardADD_le _ k w 0).trans
    (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul hc (Nat.add_le_add_right hc 1))) 2)

/-- Linear pseudo-Boolean weight map indexed along `finOrderEmb (vars.image Subtype.val)`. -/
noncomputable def pbCoeffOnFin {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (coeff : X → ℤ) : Fin (vars.image Subtype.val).card → ℤ :=
  fun i ↦ coeff (scopeFinEquiv vars i).1

/-- Structural canonicity bridge for linear pseudo-Boolean inequality constraints. -/
theorem compileConstraintADD_ofPB_eq {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (coeff : X → ℤ) (rhs : ℤ) (w : ℝ) :
    compileConstraintADD (ConstraintOn.ofPB vars coeff rhs w) =
      pbADD (finOrderEmb (vars.image Subtype.val)) (pbCoeffOnFin vars coeff) rhs w 0 := by
  let S := vars.image Subtype.val
  refine eq_of_isReduced_of_eval_eq (isReduced_compileConstraintADD _)
    (isReduced_pbADD (strictMono_finOrderEmb S) _ rhs w 0) fun b ↦ ?_
  rw [eval_compileConstraintADD, ConstraintOn.eval_ofPB, eval_pbADD]
  have hsum : (∑ i : Fin S.card, if b (finOrderEmb S i) = true then
      pbCoeffOnFin vars coeff i else 0) =
      ∑ v ∈ vars, if b v.1 = true then coeff v else 0 :=
    Finset.sum_bij (fun i _ ↦ (scopeFinEquiv vars i).1)
      (fun i _ ↦ (scopeFinEquiv vars i).2)
      (fun i₁ _ i₂ _ h ↦ (scopeFinEquiv vars).injective (Subtype.ext h))
      (fun x hx ↦ ⟨(scopeFinEquiv vars).symm ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val ((scopeFinEquiv vars).apply_symm_apply ⟨x, hx⟩)⟩)
      (fun i _ ↦ by rw [← scopeFinEquiv_val]; rfl)
  rw [hsum]

/-- Pseudo-polynomial DAG size upper bound for compiled linear pseudo-Boolean constraints. -/
theorem dagSize_compileConstraintADD_ofPB_le {V : Type*} [LinearOrder V] {X : Finset V}
    (vars : Finset X) (coeff : X → ℤ) {M : ℕ} (hw : ∀ v ∈ vars, Int.natAbs (coeff v) ≤ M)
    (rhs : ℤ) (w : ℝ) :
    (compileConstraintADD (ConstraintOn.ofPB vars coeff rhs w)).dagSize ≤
      2 + vars.card + M * vars.card * (vars.card - 1) := by
  rw [compileConstraintADD_ofPB_eq]
  have hle := dagSize_pbADD_le (finOrderEmb (vars.image Subtype.val)) (pbCoeffOnFin vars coeff)
    (fun i ↦ hw _ (scopeFinEquiv vars i).2) rhs w 0
  have hc : (vars.image Subtype.val).card ≤ vars.card := Finset.card_image_le
  have hmul : M * (vars.image Subtype.val).card * ((vars.image Subtype.val).card - 1) ≤
      M * vars.card * (vars.card - 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left M hc) (Nat.sub_le_sub_right hc 1)
  omega

end ConstraintCompilation

/-! ### 2. Maximizer Step and Derivative-Sign Characterization (Propositions 2 & 3) -/

section MaximizerPropositions

variable {V : Type*} [DecidableEq V]

private lemma pbElimMaxSet_pbElimMax_comm (S : Finset V) (x : V) (F : PbFun V) :
    pbElimMaxSet S (pbElimMax x F) = pbElimMax x (pbElimMaxSet S F) :=
  Finset.induction_on S (by simp) fun y S _ ih ↦ by
    rw [pbElimMaxSet_insert, pbElimMaxSet_insert, ih, pbElimMax_comm]

/-- Proposition 3 (`DPMS.tex`): `x ∈ pbArgmaxSet x F b ↔ pbSgnNat (pbDeriv x F) b = 1`. -/
theorem pbArgmax_iff_pbSgn_pbDeriv (x : V) (F : PbFun V) (b : Assign V) :
    x ∈ pbArgmaxSet x F b ↔ pbSgnNat (pbDeriv x F) b = 1 := by
  simp only [pbArgmaxSet_apply, pbSgnNat_eq_one, pbDeriv_apply, sub_nonneg]
  by_cases h : F (Function.update b x false) ≤ F (Function.update b x true)
  · simp [(pbArgmax_eq_true x F b).mpr h, h]
  · simp [(pbArgmax_eq_false x F b).mpr (lt_of_not_ge h), h]

lemma decide_mem_pbArgmaxSet (x : V) (F : PbFun V) (b : Assign V) :
    decide (x ∈ pbArgmaxSet x F b) = pbArgmax x F b := by
  by_cases h : pbArgmax x F b = true <;> simp [pbArgmaxSet_apply, h]

/-- Proposition 2 (`DPMS.tex`): if `x ∈ S` and `b` maximizes `pbElimMax x F` on `S.erase x`
agreeing with `b₀` outside `S.erase x`, then `Function.update b x (decide (x ∈ pbArgmaxSet x F b))`
maximizes `F` on `S` and agrees with `b₀` outside `S`. -/
theorem pbMaximizer_step {x : V} {S : Finset V} (hx : x ∈ S) (F : PbFun V) (b b₀ : Assign V)
    (hmax : pbElimMax x F b = pbElimMaxSet (S.erase x) (pbElimMax x F) b₀)
    (hout : ∀ y ∉ S.erase x, b y = b₀ y) :
    let b' := Function.update b x (decide (x ∈ pbArgmaxSet x F b))
    F b' = pbElimMaxSet S F b₀ ∧ ∀ y ∉ S, b' y = b₀ y := by
  intro b'
  have hb' : b' = Function.update b x (pbArgmax x F b) := by
    simp only [b', decide_mem_pbArgmaxSet]
  refine ⟨?_, ?_⟩
  · rw [hb', apply_update_pbArgmax x F b, hmax, pbElimMaxSet_pbElimMax_comm, ← pbElimMaxSet_insert,
      Finset.insert_erase hx]
  · intro y hy
    rw [hb', Function.update_of_ne (by rintro rfl; exact hy hx),
      hout y (fun h ↦ hy (Finset.erase_subset x S h))]

end MaximizerPropositions

/-! ### 3. Symbolic ADD Algorithms 1–3 and Bottom-Up Valuation Correctness -/

section SymbolicADDExecution

/-- Sum a list of real-valued ADDs using `apply (· + ·)` starting from `leaf 0`. -/
noncomputable def addADDList {V : Type*} [LinearOrder V] :
    List (AlgebraicDecisionDiagram V ℝ) → AlgebraicDecisionDiagram V ℝ :=
  List.foldr (apply (· + ·)) (leaf 0)

@[simp, grind =]
lemma addADDList_nil {V : Type*} [LinearOrder V] :
    addADDList ([] : List (AlgebraicDecisionDiagram V ℝ)) = leaf 0 := rfl

@[simp, grind =]
lemma addADDList_cons {V : Type*} [LinearOrder V]
    (D : AlgebraicDecisionDiagram V ℝ) (Ds : List (AlgebraicDecisionDiagram V ℝ)) :
    addADDList (D :: Ds) = apply (· + ·) D (addADDList Ds) := rfl

/-- Evaluating `addADDList Ds` under `b` sums `D.eval b` across `Ds`. -/
@[simp, grind =]
theorem eval_addADDList {V : Type*} [LinearOrder V]
    (Ds : List (AlgebraicDecisionDiagram V ℝ)) (b : Assign V) :
    (addADDList Ds).eval b = (Ds.map (fun D ↦ D.eval b)).sum := by
  induction Ds with | nil => simp | cons _ _ ih => simp [ih]

/-- `addADDList Ds` is reduced whenever every ADD in `Ds` is ordered. -/
theorem isReduced_addADDList {V : Type*} [LinearOrder V] :
    ∀ Ds : List (AlgebraicDecisionDiagram V ℝ),
      (∀ D ∈ Ds, D.IsOrdered) → (addADDList Ds).IsReduced
  | [], _ => isReduced_leaf 0
  | D :: Ds, h => isReduced_apply (· + ·) (h D List.mem_cons_self)
      (isReduced_addADDList Ds (fun D' hD' ↦ h D' (List.mem_cons_of_mem D hD'))).isOrdered

/-- Variables in `addADDList Ds` appear in at least one ADD in `Ds`. -/
lemma vars_addADDList_subset {V : Type*} [LinearOrder V] :
    ∀ Ds : List (AlgebraicDecisionDiagram V ℝ),
      ∀ v ∈ (addADDList Ds).vars, ∃ D ∈ Ds, v ∈ D.vars
  | [], _, hv => by simp at hv
  | D :: Ds, v, hv => by
    rcases Finset.mem_union.mp (vars_apply_subset (· + ·) D (addADDList Ds) hv) with hvD | hvDs
    · exact ⟨D, List.mem_cons_self, hvD⟩
    · obtain ⟨D', hD', hvD'⟩ := vars_addADDList_subset Ds v hvDs
      exact ⟨D', List.mem_cons_of_mem D hD', hvD'⟩

lemma eval_addADDList_perm {V : Type*} [LinearOrder V]
    {L₁ L₂ : List (AlgebraicDecisionDiagram V ℝ)} (h : List.Perm L₁ L₂) (b : Assign V) :
    (addADDList L₁).eval b = (addADDList L₂).eval b := by
  rw [eval_addADDList, eval_addADDList]; exact (h.map (fun D ↦ D.eval b)).sum_eq

/-- Sequentially eliminate variables `xs` by `elimMax` while pushing `(x, (A.deriv x).sgnBool)`
onto the maximizer reconstruction stack `S`. -/
noncomputable def elimMaxList {V : Type*} [LinearOrder V] :
    List V → AlgebraicDecisionDiagram V ℝ → List (V × AlgebraicDecisionDiagram V Bool) →
      AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool)
  | [], A, S => (A, S)
  | x :: xs, A, S => elimMaxList xs (A.elimMax x) ((x, (A.deriv x).sgnBool) :: S)

/-- `elimMaxList` preserves reducedness of `A`. -/
theorem isReduced_elimMaxList {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ)
      (S : List (V × AlgebraicDecisionDiagram V Bool)),
      A.IsReduced → (elimMaxList xs A S).1.IsReduced
  | [], _, _, hA => hA
  | x :: xs, A, _, hA => isReduced_elimMaxList xs (A.elimMax x) _ (isReduced_elimMax x hA.isOrdered)

/-- `elimMaxList` removes `xs.toFinset` from `A.vars`. -/
lemma vars_elimMaxList_subset {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ)
      (S : List (V × AlgebraicDecisionDiagram V Bool)),
      (elimMaxList xs A S).1.vars ⊆ A.vars \ xs.toFinset
  | [], _, _ => by simp [elimMaxList]
  | x :: xs, A, _ => by
    refine (vars_elimMaxList_subset xs (A.elimMax x) _).trans fun y hy ↦ ?_
    rw [Finset.mem_sdiff] at hy
    rw [List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert, not_or]
    have hyA := Finset.mem_erase.mp (vars_elimMax_subset x A hy.1)
    exact ⟨hyA.2, ⟨hyA.1, hy.2⟩⟩

/-- Evaluating `(elimMaxList xs A S).1` equals `pbElimMaxSet xs.toFinset A.eval`. -/
@[simp, grind =]
theorem eval_elimMaxList {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ)
      (S : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V),
      (elimMaxList xs A S).1.eval b = pbElimMaxSet xs.toFinset A.eval b
  | [], A, _, b => by rw [elimMaxList, List.toFinset_nil, pbElimMaxSet_empty]
  | x :: xs, A, _, b => by
    rw [elimMaxList, eval_elimMaxList xs (A.elimMax x) _ b, List.toFinset_cons,
      pbElimMaxSet_insert]
    have heval : (A.elimMax x).eval = pbElimMax x A.eval := by
      ext b'; rw [eval_elimMax, pbElimMax_apply, max_comm]
    rw [heval, pbElimMaxSet_pbElimMax_comm]

/-- Helper threading a stack `List Stack` across a list of child subtrees. -/
def runChildrenPlain {α A Stack : Type*} (stepFn : α → List Stack → A × List Stack) :
    List α → List Stack → List A × List Stack
  | [], S => ([], S)
  | u :: us, S =>
    let res := stepFn u S
    let rest := runChildrenPlain stepFn us res.2
    (res.1 :: rest.1, rest.2)

/-- Filter `childrenList v` into certified child subtypes `{u : Node // hT.IsChild root v u}`. -/
noncomputable def validChildList {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node) : List {u : Node // hT.IsChild root v u} :=
  (childrenList v).attach.filterMap fun ⟨u, _⟩ ↦
    if hu : u ∈ nodeChildren T hT root v then
      some ⟨u, (mem_nodeChildren_iff T hT root v u).mp hu⟩
    else none

private lemma validChildList_aux {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root v : Node) :
    ∀ us : List Node, (∀ u ∈ us, u ∈ nodeChildren T hT root v) →
      ((us.attach.filterMap fun ⟨u, _⟩ ↦
        if hu : u ∈ nodeChildren T hT root v then
          some ⟨u, (mem_nodeChildren_iff T hT root v u).mp hu⟩
        else none).map Subtype.val) = us
  | [], _ => rfl
  | u :: us, hmem => by
    have hu : u ∈ nodeChildren T hT root v := hmem u List.mem_cons_self
    simp only [List.attach_cons, List.filterMap_cons, hu, ↓reduceDIte, List.map_cons,
      List.filterMap_map]
    exact congrArg (u :: ·) (validChildList_aux T hT root v us fun w hw ↦
      hmem w (List.mem_cons_of_mem u hw))

lemma validChildList_map_val {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node)
    (hsub : (childrenList v).toFinset = nodeChildren T hT root v) :
    (validChildList T hT root childrenList v).map Subtype.val = childrenList v :=
  validChildList_aux T hT root v (childrenList v) fun _ hu ↦ hsub ▸ List.mem_toFinset.mpr hu

lemma validChildList_nodup {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node)
    (hnodup : (childrenList v).Nodup)
    (hsub : (childrenList v).toFinset = nodeChildren T hT root v) :
    (validChildList T hT root childrenList v).Nodup :=
  List.Nodup.of_map Subtype.val
    (by rw [validChildList_map_val T hT root childrenList v hsub]; exact hnodup)

lemma validChildList_biUnion {α Node : Type*} [DecidableEq α] [Fintype Node]
    [DecidableEq Node] (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node)
    (hsub : (childrenList v).toFinset = nodeChildren T hT root v) (g : Node → Finset α) :
    ((validChildList T hT root childrenList v).toFinset.biUnion fun u ↦ g u.1) =
      (nodeChildren T hT root v).biUnion g := by
  ext x; simp only [Finset.mem_biUnion, List.mem_toFinset]
  constructor
  · rintro ⟨u, hu, hx⟩
    have hu_mem : u.1 ∈ childrenList v := by
      rw [← validChildList_map_val T hT root childrenList v hsub]; exact List.mem_map_of_mem hu
    exact ⟨u.1, hsub ▸ List.mem_toFinset.mpr hu_mem, hx⟩
  · rintro ⟨u, hu, hx⟩
    have hu_mem : u ∈ (validChildList T hT root childrenList v).map Subtype.val := by
      rw [validChildList_map_val T hT root childrenList v hsub]
      exact List.mem_toFinset.mp (hsub ▸ hu)
    rcases List.mem_map.mp hu_mem with ⟨⟨u', hu'⟩, hmem', rfl⟩
    exact ⟨⟨u', hu'⟩, hmem', hx⟩

lemma mem_internal_of_not_leaf {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node) {v : Node}
    (hv : v ∉ treeLeaves T hT root) : v ∈ treeInternalNodes T hT root :=
  (Finset.mem_union.mp
    (treeLeaves_union_treeInternalNodes T hT root ▸ Finset.mem_univ v)).resolve_left hv

lemma eq_of_mem_sector_of_leaf {Node : Type*} [Fintype Node] [DecidableEq Node]
    (T : SimpleGraph Node) (hT : T.IsTree) (root : Node) {v w : Node}
    (hv : v ∈ treeLeaves T hT root) (hwS : w ∈ hT.sector root v) : w = v := by
  by_contra hne
  obtain ⟨u, hu, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hwS, hne⟩
  exact (mem_treeLeaves_iff T hT root v).mp hv u hu.1

/-- Bottom-up ADD valuation on a project-join tree `P` using explicit child and elimination
lists `(childrenList, elimList)`, returning `(valADD, stack)`. -/
noncomputable def computeValuationADDWithOrder {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool) :=
  if _hv : v ∈ treeLeaves P.T hT P.root then
    (compileConstraintADD (P.gamma v), S)
  else
    let step := runChildrenPlain
      (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
        computeValuationADDWithOrder P hT childrenList elimList u.1 s)
      (validChildList P.T hT P.root childrenList v) S
    elimMaxList (elimList v) (addADDList step.1) step.2
termination_by maxRootDist P.T P.root - P.T.dist P.root v
decreasing_by
  exact maxRootDist_sub_lt_of_isChild u.2

/-- Canonical bottom-up ADD valuation using `Finset.toList` for children and eliminated
variables. -/
noncomputable def computeValuationADD {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool) :=
  computeValuationADDWithOrder P hT (fun u ↦ (nodeChildren P.T hT P.root u).toList)
    (fun u ↦ (P.pi u).toList) v S

/-- Algorithm 3 (`DPMS.tex`): reconstruct a maximizing Boolean assignment by popping `(x, Gx)`
pairs from `S` and updating `b x := Gx.eval b`. -/
def constructMaximizer {V : Type*} [DecidableEq V] :
    List (V × AlgebraicDecisionDiagram V Bool) → Assign V → Assign V
  | [], b => b
  | (x, Gx) :: S, b => constructMaximizer S (Function.update b x (Gx.eval b))

@[simp, grind =]
lemma constructMaximizer_nil {V : Type*} [DecidableEq V] (b : Assign V) :
    constructMaximizer [] b = b := rfl

@[simp, grind =]
lemma constructMaximizer_cons {V : Type*} [DecidableEq V] (x : V)
    (Gx : AlgebraicDecisionDiagram V Bool) (S : List (V × AlgebraicDecisionDiagram V Bool))
    (b : Assign V) :
    constructMaximizer ((x, Gx) :: S) b = constructMaximizer S (Function.update b x (Gx.eval b)) :=
  rfl

lemma constructMaximizer_append {V : Type*} [DecidableEq V]
    (S₁ S₂ : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V) :
    constructMaximizer (S₁ ++ S₂) b = constructMaximizer S₂ (constructMaximizer S₁ b) := by
  induction S₁ generalizing b with
  | nil => rfl
  | cons _ S₁ ih => rw [List.cons_append, constructMaximizer_cons, ih, constructMaximizer_cons]

/-- Algorithm 1 (`DPMS.tex`): symbolic ADD-based MaxSAT solver parameterized by traversal lists
`(childrenList, elimList)`, returning `(ansADD, bStar)`. -/
noncomputable def dpmsSolveWithOrder {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) :
    AlgebraicDecisionDiagram V ℝ × Assign V :=
  let res := computeValuationADDWithOrder P hT childrenList elimList P.root []
  (res.1, constructMaximizer res.2 (fun _ ↦ false))

/-- Canonical Algorithm 1 (`DPMS.tex`) solver using `Finset.toList`. -/
noncomputable def dpmsSolve {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree) :
    AlgebraicDecisionDiagram V ℝ × Assign V :=
  dpmsSolveWithOrder P hT (fun u ↦ (nodeChildren P.T hT P.root u).toList)
    (fun u ↦ (P.pi u).toList)

/-- Predicate stating that `(childrenList, elimList)` is a duplicate-free traversal listing
of `(P, hT)`. -/
def IsValidTraversal {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
    {f : ConjunctiveFormula V} (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) (childrenList : Node → List Node) (elimList : Node → List V) : Prop :=
  (∀ u, (childrenList u).Nodup) ∧
    (∀ u, (childrenList u).toFinset = nodeChildren P.T hT P.root u) ∧
    (∀ u, (elimList u).Nodup) ∧
    (∀ u, (elimList u).toFinset = P.pi u)

lemma isValidTraversal_toList {V Node : Type*} [DecidableEq V] [Fintype Node] [DecidableEq Node]
    {f : ConjunctiveFormula V} (P : ProjectJoinTree V (ConstraintOn f.vars) Node)
    (hT : P.T.IsTree) :
    IsValidTraversal P hT (fun u ↦ (nodeChildren P.T hT P.root u).toList)
      (fun u ↦ (P.pi u).toList) :=
  ⟨fun _ ↦ Finset.nodup_toList _, fun _ ↦ Finset.toList_toFinset _,
    fun _ ↦ Finset.nodup_toList _, fun _ ↦ Finset.toList_toFinset _⟩

lemma mem_runChildrenPlain_fst {α A Stack : Type*}
    (stepFn : α → List Stack → A × List Stack) :
    ∀ (us : List α) (s : List Stack) {D : A},
      D ∈ (runChildrenPlain stepFn us s).1 → ∃ u ∈ us, ∃ s', D = (stepFn u s').1
  | [], _, _, h => by cases h
  | u :: us, s, D, h => by
    rw [runChildrenPlain] at h
    rcases List.mem_cons.mp h with rfl | h'
    · exact ⟨u, List.mem_cons_self, s, rfl⟩
    · obtain ⟨w, hw, s', rfl⟩ := mem_runChildrenPlain_fst stepFn us _ h'
      exact ⟨w, List.mem_cons_of_mem u hw, s', rfl⟩

/-- Every intermediate and root ADD computed by `computeValuationADDWithOrder` is reduced. -/
theorem isReduced_computeValuationADDWithOrder {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeValuationADDWithOrder P hT childrenList elimList v S).1.IsReduced := by
  induction v using treeInduction P.T hT P.root generalizing S with
  | hstep v ih =>
    rw [computeValuationADDWithOrder]
    split_ifs
    · exact isReduced_compileConstraintADD (P.gamma v)
    · refine isReduced_elimMaxList _ _ _ (isReduced_addADDList _ fun D hD ↦ ?_)
      obtain ⟨u, _, s', rfl⟩ := mem_runChildrenPlain_fst _ _ S hD
      exact (ih u.1 u.2 s').isOrdered

/-- Canonical `computeValuationADD` always produces a reduced ADD. -/
theorem isReduced_computeValuationADD {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeValuationADD P hT v S).1.IsReduced :=
  isReduced_computeValuationADDWithOrder P hT _ _ v S

lemma runChildrenPlain_map_fst {α A Stack : Type*}
    (stepFn : α → List Stack → A × List Stack)
    (h_indep : ∀ u s₁ s₂, (stepFn u s₁).1 = (stepFn u s₂).1) :
    ∀ (us : List α) (s : List Stack),
      (runChildrenPlain stepFn us s).1 = us.map (fun u ↦ (stepFn u s).1)
  | [], _ => rfl
  | u :: us, s => by
    rw [runChildrenPlain, List.map_cons, runChildrenPlain_map_fst stepFn h_indep us _]
    exact congrArg ((stepFn u s).1 :: ·) (List.map_congr_left fun w _ ↦ h_indep w _ s)

lemma eval_addADDList_validChildren {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] (T : SimpleGraph Node) (hT : T.IsTree) (root : Node)
    (childrenList : Node → List Node) (v : Node)
    (hnodup : (childrenList v).Nodup)
    (hsub : (childrenList v).toFinset = nodeChildren T hT root v)
    (stepFn : {u : Node // hT.IsChild root v u} → List (V × AlgebraicDecisionDiagram V Bool) →
      AlgebraicDecisionDiagram V ℝ × List (V × AlgebraicDecisionDiagram V Bool))
    (h_indep : ∀ u s₁ s₂, (stepFn u s₁).1 = (stepFn u s₂).1)
    (valFn : Node → PbFun V)
    (h_eval : ∀ u : {u : Node // hT.IsChild root v u}, ∀ s b, (stepFn u s).1.eval b = valFn u.1 b)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V) :
    (addADDList (runChildrenPlain stepFn (validChildList T hT root childrenList v) S).1).eval b =
      ∑ u ∈ nodeChildren T hT root v, valFn u b := by
  rw [eval_addADDList, runChildrenPlain_map_fst stepFn h_indep, List.map_map]
  have h1 : ((fun D : AlgebraicDecisionDiagram V ℝ ↦ D.eval b) ∘ fun u ↦ (stepFn u S).1) =
      (fun u ↦ valFn u b) ∘ Subtype.val := by ext u; exact h_eval u S b
  rw [h1, ← List.map_map, validChildList_map_val T hT root childrenList v hsub,
    ← List.sum_toFinset (fun u ↦ valFn u b) hnodup, hsub]

lemma elimMaxList_fst_indep {V : Type*} [LinearOrder V] :
    ∀ (xs : List V) (A : AlgebraicDecisionDiagram V ℝ)
      (S₁ S₂ : List (V × AlgebraicDecisionDiagram V Bool)),
      (elimMaxList xs A S₁).1 = (elimMaxList xs A S₂).1
  | [], _, _, _ => rfl
  | x :: xs, A, _, _ => elimMaxList_fst_indep xs (A.elimMax x) _ _

private lemma computeValuationADDWithOrder_fst_indep {V Node : Type*} [LinearOrder V]
    [Fintype Node] [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node) :
    ∀ S₁ S₂ : List (V × AlgebraicDecisionDiagram V Bool),
      (computeValuationADDWithOrder P hT childrenList elimList v S₁).1 =
        (computeValuationADDWithOrder P hT childrenList elimList v S₂).1 := by
  induction v using treeInduction P.T hT P.root with
  | hstep v ih =>
    intro S₁ S₂; rw [computeValuationADDWithOrder, computeValuationADDWithOrder]
    split_ifs
    · rfl
    · have hmap := runChildrenPlain_map_fst
        (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
          computeValuationADDWithOrder P hT childrenList elimList u.1 s)
        (fun u s₁ s₂ ↦ ih u.1 u.2 s₁ s₂)
      dsimp only
      rw [hmap _ S₁, hmap _ S₂, List.map_congr_left fun u _ ↦ ih u.1 u.2 S₁ S₂]
      exact elimMaxList_fst_indep _ _ _ _

/-- Variables in `(computeValuationADDWithOrder ... v S).1` belong to subtree clauses minus
subtree eliminated variables. -/
theorem vars_computeValuationADDWithOrder_subset {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (childrenList : Node → List Node) (elimList : Node → List V)
    (hel : ∀ u, (elimList u).toFinset = P.pi u) (v : Node)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeValuationADDWithOrder P hT childrenList elimList v S).1.vars ⊆
      (subtreeClauses P hT v).biUnion ConstraintOn.vars \ subtreeElimVars P hT v := by
  classical
  induction v using treeInduction P.T hT P.root generalizing S with
  | hstep v ih =>
    rw [computeValuationADDWithOrder]
    split_ifs with hv
    · dsimp only
      rw [subtreeClauses_leaf P hT hv, subtreeElimVars_leaf P hT hv, Finset.singleton_biUnion,
        Finset.sdiff_empty]
      exact vars_compileConstraintADD_subset (P.gamma v)
    · have hvI := mem_internal_of_not_leaf P.T hT P.root hv
      refine (vars_elimMaxList_subset _ _ _).trans ?_
      rw [hel v, subtreeElimVars_internal P hT hvI]
      intro x hx; rw [Finset.mem_sdiff] at hx
      obtain ⟨D, hD, hxD⟩ := vars_addADDList_subset _ x hx.1
      obtain ⟨u, _, s', rfl⟩ := mem_runChildrenPlain_fst _ _ S hD
      have hsub_u := Finset.mem_sdiff.mp (ih u.1 u.2 s' hxD)
      rw [Finset.mem_sdiff, Finset.mem_union, not_or]
      refine ⟨?_, hx.2, ?_⟩
      · have hcl : subtreeClauses P hT u.1 ⊆ subtreeClauses P hT v := by
          rw [subtreeClauses_internal P hT hvI]
          exact Finset.subset_biUnion_of_mem (subtreeClauses P hT)
            ((mem_nodeChildren_iff P.T hT P.root v u.1).mpr u.2)
        exact Finset.biUnion_subset_biUnion_of_subset_left ConstraintOn.vars hcl hsub_u.1
      · rw [Finset.mem_biUnion]; push Not
        intro u₂ hu₂ hx_elim
        have hu₂' : hT.IsChild P.root v u₂ := (mem_nodeChildren_iff P.T hT P.root v u₂).mp hu₂
        by_cases heq : u.1 = u₂
        · exact hsub_u.2 (heq ▸ hx_elim)
        · obtain ⟨c, hc, hxc⟩ := Finset.mem_biUnion.mp hsub_u.1
          exact notMem_vars_of_mem_subtreeClauses_of_mem_subtreeElimVars_ne
            hP hT hu₂' u.2 (Ne.symm heq) hc hx_elim hxc

/-- Canonical variable-support bound for `computeValuationADD`. -/
theorem vars_computeValuationADD_subset {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hP : IsProjectJoinTree f P)
    (hT : P.T.IsTree) (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    (computeValuationADD P hT v S).1.vars ⊆
      (subtreeClauses P hT v).biUnion ConstraintOn.vars \ subtreeElimVars P hT v :=
  vars_computeValuationADDWithOrder_subset P hP hT _ _ (fun _ ↦ Finset.toList_toFinset _) v S

/-- Evaluating `(computeValuationADDWithOrder ... v S).1` agrees everywhere with
`nodeValuation P hT v`. -/
@[simp, grind =]
theorem eval_computeValuationADDWithOrder {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V)
    (hvalid : IsValidTraversal P hT childrenList elimList)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V) :
    (computeValuationADDWithOrder P hT childrenList elimList v S).1.eval b =
      nodeValuation P hT v b := by
  induction v using treeInduction P.T hT P.root generalizing S b with
  | hstep v ih =>
    rw [computeValuationADDWithOrder]
    split_ifs with hv
    · rw [nodeValuation_leaf P hT hv, eval_compileConstraintADD]
    · have hvI := mem_internal_of_not_leaf P.T hT P.root hv
      rw [nodeValuation_internal P hT hvI, eval_elimMaxList, hvalid.2.2.2 v]
      congr 1; ext b'; simp only [Finset.sum_apply]
      exact eval_addADDList_validChildren P.T hT P.root childrenList v (hvalid.1 v)
        (hvalid.2.1 v) _ (fun u s₁ s₂ ↦
          computeValuationADDWithOrder_fst_indep P hT childrenList elimList u.1 s₁ s₂)
        (nodeValuation P hT) (fun u s b'' ↦ ih u.1 u.2 s b'') S b'

/-- Canonical evaluation semantics for `computeValuationADD`. -/
@[simp, grind =]
theorem eval_computeValuationADD {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (v : Node) (S : List (V × AlgebraicDecisionDiagram V Bool)) (b : Assign V) :
    (computeValuationADD P hT v S).1.eval b = nodeValuation P hT v b :=
  eval_computeValuationADDWithOrder P hT _ _ (isValidTraversal_toList P hT) v S b

@[simp, grind =]
lemma elimMaxList_nil {V : Type*} [LinearOrder V]
    (A : AlgebraicDecisionDiagram V ℝ) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    elimMaxList [] A S = (A, S) := rfl

@[simp, grind =]
lemma elimMaxList_cons {V : Type*} [LinearOrder V] (x : V) (xs : List V)
    (A : AlgebraicDecisionDiagram V ℝ) (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    elimMaxList (x :: xs) A S =
      elimMaxList xs (A.elimMax x) ((x, (A.deriv x).sgnBool) :: S) := rfl

@[simp, grind =]
lemma runChildrenPlain_nil {α A Stack : Type*}
    (stepFn : α → List Stack → A × List Stack) (S : List Stack) :
    runChildrenPlain stepFn [] S = ([], S) := rfl

@[simp, grind =]
lemma runChildrenPlain_cons {α A Stack : Type*}
    (stepFn : α → List Stack → A × List Stack) (u : α) (us : List α) (S : List Stack) :
    runChildrenPlain stepFn (u :: us) S =
      let res := stepFn u S
      let rest := runChildrenPlain stepFn us res.2
      (res.1 :: rest.1, rest.2) := rfl

lemma computeValuationADDWithOrder_eq {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) (v : Node)
    (S : List (V × AlgebraicDecisionDiagram V Bool)) :
    computeValuationADDWithOrder P hT childrenList elimList v S =
      if v ∈ treeLeaves P.T hT P.root then
        (compileConstraintADD (P.gamma v), S)
      else
        let step := runChildrenPlain
          (fun (u : {u : Node // hT.IsChild P.root v u}) s ↦
            computeValuationADDWithOrder P hT childrenList elimList u.1 s)
          (validChildList P.T hT P.root childrenList v) S
        elimMaxList (elimList v) (addADDList step.1) step.2 := by
  rw [computeValuationADDWithOrder.eq_def]; split_ifs <;> rfl

lemma dpmsSolveWithOrder_def {V Node : Type*} [LinearOrder V] [Fintype Node]
    [DecidableEq Node] {f : ConjunctiveFormula V}
    (P : ProjectJoinTree V (ConstraintOn f.vars) Node) (hT : P.T.IsTree)
    (childrenList : Node → List Node) (elimList : Node → List V) :
    dpmsSolveWithOrder P hT childrenList elimList =
      let res := computeValuationADDWithOrder P hT childrenList elimList P.root []
      (res.1, constructMaximizer res.2 (fun _ ↦ false)) := rfl

end SymbolicADDExecution

end Papers.arxiv_2205_03747
