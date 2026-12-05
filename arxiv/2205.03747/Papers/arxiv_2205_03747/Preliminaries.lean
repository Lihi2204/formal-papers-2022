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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

/-!
# Preliminaries for DPMS

Formalization of pseudo-Boolean functions, variable elimination, discrete derivatives,
irrelevance, sign indicators, weighted hybrid Boolean constraints, conjunctive formulas, and
MaxSAT, Min-MaxSAT, and MinSAT formulations from Kyrillidis, Vardi, and Zhang
(`arXiv:2205.03747v1`).

## Main declarations
- `Papers.arxiv_2205_03747.Assign`, `Papers.arxiv_2205_03747.SubAssign`
- `Papers.arxiv_2205_03747.PbFun`, `Papers.arxiv_2205_03747.pbAdd`
- `Papers.arxiv_2205_03747.pbElimMax`, `Papers.arxiv_2205_03747.pbElimMin`
- `Papers.arxiv_2205_03747.pbElimMaxSet`, `Papers.arxiv_2205_03747.pbElimMinSet`
- `Papers.arxiv_2205_03747.pbArgmax`, `Papers.arxiv_2205_03747.pbArgmaxSet`
- `Papers.arxiv_2205_03747.pbArgmin`, `Papers.arxiv_2205_03747.pbArgminSet`
- `Papers.arxiv_2205_03747.pbDeriv`, `Papers.arxiv_2205_03747.IsIrrelevant`,
  `Papers.arxiv_2205_03747.DependsOnlyOn`
- `Papers.arxiv_2205_03747.pbSgn`, `Papers.arxiv_2205_03747.pbSgnNat`
- `Papers.arxiv_2205_03747.ConstraintOn`, `Papers.arxiv_2205_03747.ConjunctiveFormula`,
  `Papers.arxiv_2205_03747.objectiveFun`
- `Papers.arxiv_2205_03747.maxSATVal`, `Papers.arxiv_2205_03747.minMaxSATVal`,
  `Papers.arxiv_2205_03747.minSATVal`

## Source correspondence
- Section 3.1 (`defn:optimization`, `defn:derivative`, `defn:sign`): pseudo-Boolean functions,
  variable elimination by maximization/minimization, `argmax`/`argmin`, discrete derivative,
  irrelevance, and sign functions.
- Section 3.2 (`defn:objectiveFunction`, Table 1, `defn:maxsat`, `defn:minmax`): weighted hybrid
  Boolean constraints (CNF clauses, XOR, cardinality, pseudo-Boolean), conjunctive formulas,
  and MaxSAT, Min-MaxSAT, and MinSAT optimization problems.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2205_03747

/-! ### Boolean Assignments and Sub-Assignments -/

/-- A total Boolean assignment on variable type `V`. -/
abbrev Assign (V : Type*) : Type _ := V → Bool

/-- Pointwise Boolean OR (`union`) of two assignments, matching union of variable subsets. -/
def unionAssign {V : Type*} (b₁ b₂ : Assign V) : Assign V := fun v ↦ b₁ v || b₂ v

@[simp, grind =]
theorem unionAssign_apply {V : Type*} (b₁ b₂ : Assign V) (v : V) :
    unionAssign b₁ b₂ v = (b₁ v || b₂ v) := rfl

/-- A Boolean assignment supported on a finite variable set `S : Finset V`, defaulting to
`false` outside `S`. -/
def SubAssign {V : Type*} (S : Finset V) : Type _ := {b : Assign V // ∀ v ∉ S, b v = false}

namespace SubAssign

/-- Underlying total Boolean assignment of a sub-assignment on `S`. -/
def toAssign {V : Type*} {S : Finset V} (b : SubAssign S) : Assign V := b.1

@[simp, grind =]
theorem coe_toAssign {V : Type*} {S : Finset V} (b : SubAssign S) : b.toAssign = b.1 := rfl

/-- Variables outside `S` are assigned `false` by any `b : SubAssign S`. -/
theorem eq_false_of_notMem {V : Type*} {S : Finset V} (b : SubAssign S) {v : V} (hv : v ∉ S) :
    b.1 v = false := b.2 v hv

@[ext]
theorem ext {V : Type*} {S : Finset V} {b₁ b₂ : SubAssign S} (h : ∀ v, b₁.1 v = b₂.1 v) :
    b₁ = b₂ := Subtype.ext (funext h)

end SubAssign

/-- Every `SubAssign S` is inhabited by the all-`false` assignment. -/
instance instNonemptySubAssign {V : Type*} (S : Finset V) : Nonempty (SubAssign S) :=
  ⟨⟨fun _ ↦ false, fun _ _ ↦ rfl⟩⟩

section SubAssignSection

variable {V : Type*} [DecidableEq V]

/-- Equivalence between `SubAssign S` and total Boolean functions on the subtype `S`. -/
def subAssignEquivFun (S : Finset V) : SubAssign S ≃ (S → Bool) where
  toFun b v := b.1 v.1
  invFun f := ⟨fun v ↦ if hv : v ∈ S then f ⟨v, hv⟩ else false, fun _ hv ↦ dite_eq_right hv⟩
  left_inv b := by ext v; by_cases hv : v ∈ S <;> simp [hv, b.2]
  right_inv f := by ext ⟨v, hv⟩; simp [hv]

@[simp, grind =]
theorem subAssignEquivFun_apply (S : Finset V) (b : SubAssign S) (v : S) :
    subAssignEquivFun S b v = b.1 v.1 := rfl

@[simp, grind =]
theorem subAssignEquivFun_symm_apply (S : Finset V) (f : S → Bool) (v : V) :
    ((subAssignEquivFun S).symm f).1 v = if hv : v ∈ S then f ⟨v, hv⟩ else false := rfl

/-- Equivalence between `SubAssign S` and subsets of `S`. -/
def subAssignEquivFinset (S : Finset V) : SubAssign S ≃ {A : Finset V // A ⊆ S} where
  toFun b := ⟨S.filter (fun v ↦ b.1 v = true), Finset.filter_subset _ _⟩
  invFun A := ⟨fun v ↦ decide (v ∈ A.1), fun _ hv ↦ decide_eq_false (fun h ↦ hv (A.2 h))⟩
  left_inv b := by
    ext v; by_cases hv : v ∈ S
    · cases hb : b.1 v <;> simp [hv, hb]
    · simp [hv, b.2 v hv]
  right_inv A := by
    ext v; simp only [Finset.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hv ↦ A.2 hv

@[simp, grind =]
theorem subAssignEquivFinset_apply (S : Finset V) (b : SubAssign S) :
    (subAssignEquivFinset S b).1 = S.filter (fun v ↦ b.1 v = true) := rfl

@[simp, grind =]
theorem subAssignEquivFinset_symm_apply (S : Finset V) (A : {A : Finset V // A ⊆ S}) (v : V) :
    ((subAssignEquivFinset S).symm A).1 v = decide (v ∈ A.1) := rfl

/-- Fintype instance on `SubAssign S` via `subAssignEquivFun S`. -/
instance instFintypeSubAssign (S : Finset V) : Fintype (SubAssign S) :=
  Fintype.ofEquiv (S → Bool) (subAssignEquivFun S).symm

/-- Decidable equality on `SubAssign S` via `subAssignEquivFun S`. -/
instance instDecidableEqSubAssign (S : Finset V) : DecidableEq (SubAssign S) :=
  Equiv.decidableEq (subAssignEquivFun S)

/-- Restrict a total Boolean assignment `b` to `S`, setting variables outside `S` to `false`. -/
def restrictAssign (S : Finset V) (b : Assign V) : SubAssign S :=
  ⟨fun v ↦ if v ∈ S then b v else false, fun _ hv ↦ ite_eq_right hv⟩

@[simp, grind =]
theorem restrictAssign_apply (S : Finset V) (b : Assign V) (v : V) :
    (restrictAssign S b).1 v = if v ∈ S then b v else false := rfl

theorem restrictAssign_def (S : Finset V) (b : Assign V) :
    restrictAssign S b = ⟨fun v ↦ if v ∈ S then b v else false, fun _ hv ↦ ite_eq_right hv⟩ :=
  rfl

@[simp, grind =]
theorem restrictAssign_subAssign (S : Finset V) (b : SubAssign S) :
    restrictAssign S b.1 = b := by ext v; by_cases hv : v ∈ S <;> simp [hv, b.2]

/-- Override `b₁` on `S` with the values of `b₂`, keeping `b₁` outside `S`. -/
def overrideAssign (S : Finset V) (b₁ b₂ : Assign V) : Assign V :=
  fun v ↦ if v ∈ S then b₂ v else b₁ v

@[simp, grind =]
theorem overrideAssign_apply (S : Finset V) (b₁ b₂ : Assign V) (v : V) :
    overrideAssign S b₁ b₂ v = if v ∈ S then b₂ v else b₁ v := rfl

/-- On disjointly supported assignments, `overrideAssign` agrees with `unionAssign`. -/
theorem overrideAssign_eq_unionAssign (S : Finset V) {b₁ b₂ : Assign V}
    (hb₁ : ∀ v ∈ S, b₁ v = false) (hb₂ : ∀ v ∉ S, b₂ v = false) :
    overrideAssign S b₁ b₂ = unionAssign b₁ b₂ := by
  ext v; by_cases hv : v ∈ S <;> simp [hv, hb₁, hb₂]

end SubAssignSection

/-! ### Pseudo-Boolean Functions and Optimization Operators -/

/-- A pseudo-Boolean function mapping Boolean assignments over `V` to `ℝ`. -/
abbrev PbFun (V : Type*) : Type _ := Assign V → ℝ

/-- Pointwise sum of two pseudo-Boolean functions. -/
def pbAdd {V : Type*} (F G : PbFun V) : PbFun V := F + G

theorem pbAdd_def {V : Type*} (F G : PbFun V) : pbAdd F G = F + G := rfl

@[simp, grind =]
theorem pbAdd_apply {V : Type*} (F G : PbFun V) (b : Assign V) : pbAdd F G b = F b + G b := rfl

section DecidableVar

variable {V : Type*} [DecidableEq V]

/-- Eliminate variable `x` by maximization:
`(max_x F)(b) = max (F (b[x ↦ true])) (F (b[x ↦ false]))`. -/
def pbElimMax (x : V) (F : PbFun V) : PbFun V :=
  fun b ↦ max (F (Function.update b x true)) (F (Function.update b x false))

theorem pbElimMax_def (x : V) (F : PbFun V) : pbElimMax x F =
    fun b ↦ max (F (Function.update b x true)) (F (Function.update b x false)) := rfl

@[simp, grind =]
theorem pbElimMax_apply (x : V) (F : PbFun V) (b : Assign V) : pbElimMax x F b =
    max (F (Function.update b x true)) (F (Function.update b x false)) := rfl

/-- Eliminate variable `x` by minimization:
`(min_x F)(b) = min (F (b[x ↦ true])) (F (b[x ↦ false]))`. -/
def pbElimMin (x : V) (F : PbFun V) : PbFun V :=
  fun b ↦ min (F (Function.update b x true)) (F (Function.update b x false))

theorem pbElimMin_def (x : V) (F : PbFun V) : pbElimMin x F =
    fun b ↦ min (F (Function.update b x true)) (F (Function.update b x false)) := rfl

@[simp, grind =]
theorem pbElimMin_apply (x : V) (F : PbFun V) (b : Assign V) : pbElimMin x F b =
    min (F (Function.update b x true)) (F (Function.update b x false)) := rfl

/-- Eliminate a finite set `S` of variables by maximization. -/
def pbElimMaxSet (S : Finset V) (F : PbFun V) : PbFun V :=
  fun b ↦ Finset.univ.sup' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1))

theorem pbElimMaxSet_def (S : Finset V) (F : PbFun V) : pbElimMaxSet S F = fun b ↦
    Finset.univ.sup' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1)) :=
  rfl

@[simp, grind =]
theorem pbElimMaxSet_apply (S : Finset V) (F : PbFun V) (b : Assign V) : pbElimMaxSet S F b =
    Finset.univ.sup' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1)) :=
  rfl

/-- Eliminate a finite set `S` of variables by minimization. -/
def pbElimMinSet (S : Finset V) (F : PbFun V) : PbFun V :=
  fun b ↦ Finset.univ.inf' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1))

theorem pbElimMinSet_def (S : Finset V) (F : PbFun V) : pbElimMinSet S F = fun b ↦
    Finset.univ.inf' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1)) :=
  rfl

@[simp, grind =]
theorem pbElimMinSet_apply (S : Finset V) (F : PbFun V) (b : Assign V) : pbElimMinSet S F b =
    Finset.univ.inf' Finset.univ_nonempty (fun b₂ : SubAssign S ↦ F (overrideAssign S b b₂.1)) :=
  rfl

/-- Boolean `argmax` of `F` with respect to `x`:
`true` iff `F (b[x ↦ true]) ≥ F (b[x ↦ false])`. -/
noncomputable def pbArgmax (x : V) (F : PbFun V) : Assign V → Bool :=
  fun b ↦ decide (F (Function.update b x false) ≤ F (Function.update b x true))

theorem pbArgmax_def (x : V) (F : PbFun V) : pbArgmax x F =
    fun b ↦ decide (F (Function.update b x false) ≤ F (Function.update b x true)) := rfl

@[simp, grind =]
theorem pbArgmax_eq_true (x : V) (F : PbFun V) (b : Assign V) :
    pbArgmax x F b = true ↔ F (Function.update b x false) ≤ F (Function.update b x true) :=
  decide_eq_true_iff

@[simp, grind =]
theorem pbArgmax_eq_false (x : V) (F : PbFun V) (b : Assign V) :
    pbArgmax x F b = false ↔ F (Function.update b x true) < F (Function.update b x false) := by
  simp [pbArgmax]

/-- Set-valued `argmax` of `F` with respect to `x`: `{x}` if `F (b[x ↦ true]) ≥ F (b[x ↦ false])`
and `∅` otherwise. -/
noncomputable def pbArgmaxSet (x : V) (F : PbFun V) : Assign V → Finset V :=
  fun b ↦ if pbArgmax x F b then {x} else ∅

theorem pbArgmaxSet_def (x : V) (F : PbFun V) :
    pbArgmaxSet x F = fun b ↦ if pbArgmax x F b then {x} else ∅ := rfl

@[simp, grind =]
theorem pbArgmaxSet_apply (x : V) (F : PbFun V) (b : Assign V) :
    pbArgmaxSet x F b = if pbArgmax x F b then {x} else ∅ := rfl

/-- Boolean `argmin` of `F` with respect to `x`:
`true` iff `F (b[x ↦ true]) ≤ F (b[x ↦ false])`. -/
noncomputable def pbArgmin (x : V) (F : PbFun V) : Assign V → Bool :=
  fun b ↦ decide (F (Function.update b x true) ≤ F (Function.update b x false))

theorem pbArgmin_def (x : V) (F : PbFun V) : pbArgmin x F =
    fun b ↦ decide (F (Function.update b x true) ≤ F (Function.update b x false)) := rfl

@[simp, grind =]
theorem pbArgmin_eq_true (x : V) (F : PbFun V) (b : Assign V) :
    pbArgmin x F b = true ↔ F (Function.update b x true) ≤ F (Function.update b x false) :=
  decide_eq_true_iff

@[simp, grind =]
theorem pbArgmin_eq_false (x : V) (F : PbFun V) (b : Assign V) :
    pbArgmin x F b = false ↔ F (Function.update b x false) < F (Function.update b x true) := by
  simp [pbArgmin]

/-- Set-valued `argmin` of `F` with respect to `x`: `{x}` if `F (b[x ↦ true]) ≤ F (b[x ↦ false])`
and `∅` otherwise. -/
noncomputable def pbArgminSet (x : V) (F : PbFun V) : Assign V → Finset V :=
  fun b ↦ if pbArgmin x F b then {x} else ∅

theorem pbArgminSet_def (x : V) (F : PbFun V) :
    pbArgminSet x F = fun b ↦ if pbArgmin x F b then {x} else ∅ := rfl

@[simp, grind =]
theorem pbArgminSet_apply (x : V) (F : PbFun V) (b : Assign V) :
    pbArgminSet x F b = if pbArgmin x F b then {x} else ∅ := rfl

/-- Evaluating `F` after updating `x` to `pbArgmax x F b` yields `pbElimMax x F b`. -/
theorem apply_update_pbArgmax (x : V) (F : PbFun V) (b : Assign V) :
    F (Function.update b x (pbArgmax x F b)) = pbElimMax x F b := by
  by_cases h : F (Function.update b x false) ≤ F (Function.update b x true)
  · simp [pbArgmax, h]
  · simp [pbArgmax, h, (lt_of_not_ge h).le]

/-- Evaluating `F` after updating `x` to `pbArgmin x F b` yields `pbElimMin x F b`. -/
theorem apply_update_pbArgmin (x : V) (F : PbFun V) (b : Assign V) :
    F (Function.update b x (pbArgmin x F b)) = pbElimMin x F b := by
  by_cases h : F (Function.update b x true) ≤ F (Function.update b x false)
  · simp [pbArgmin, h]
  · simp [pbArgmin, h, (lt_of_not_ge h).le]

private lemma update_comm_bool {x y : V} (hxy : x ≠ y) (b : Assign V) (u v : Bool) :
    Function.update (Function.update b x u) y v =
      Function.update (Function.update b y v) x u := by
  ext z; by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all

/-- Single-variable maximization commutes across variables. -/
theorem pbElimMax_comm (x y : V) (F : PbFun V) :
    pbElimMax x (pbElimMax y F) = pbElimMax y (pbElimMax x F) := by
  ext b; by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [pbElimMax_apply, update_comm_bool hxy, max_assoc, max_left_comm]

/-- Single-variable minimization commutes across variables. -/
theorem pbElimMin_comm (x y : V) (F : PbFun V) :
    pbElimMin x (pbElimMin y F) = pbElimMin y (pbElimMin x F) := by
  ext b; by_cases hxy : x = y
  · subst hxy; rfl
  · simp only [pbElimMin_apply, update_comm_bool hxy, min_assoc, min_left_comm]

private lemma overrideAssign_empty (b : Assign V) (b₂ : SubAssign (∅ : Finset V)) :
    overrideAssign ∅ b b₂.1 = b := by ext v; simp

private def extendSubAssign (x : V) (S : Finset V) (val : Bool) (b₂ : SubAssign S) :
    SubAssign (insert x S) :=
  ⟨fun v ↦ if v ∈ S then b₂.1 v else if v = x then val else false, fun v hv ↦ by
    simp only [Finset.mem_insert, not_or] at hv; simp [hv.1, hv.2]⟩

private lemma overrideAssign_insert_restrict (x : V) (S : Finset V) (b : Assign V)
    (b₂ : SubAssign (insert x S)) :
    overrideAssign (insert x S) b b₂.1 =
      overrideAssign S (Function.update b x (b₂.1 x)) (restrictAssign S b₂.1).1 := by
  ext v; by_cases hvx : v = x
  · rw [hvx]; by_cases hxS : x ∈ S <;> simp [hxS]
  · by_cases hvS : v ∈ S <;> simp [hvx, hvS]

private lemma overrideAssign_insert_extend (x : V) (S : Finset V) (b : Assign V) (val : Bool)
    (b₂ : SubAssign S) :
    overrideAssign S (Function.update b x val) b₂.1 =
      overrideAssign (insert x S) b (extendSubAssign x S val b₂).1 := by
  ext v; by_cases hvx : v = x
  · rw [hvx]; by_cases hxS : x ∈ S <;> simp [extendSubAssign, hxS]
  · by_cases hvS : v ∈ S <;> simp [extendSubAssign, hvx, hvS]

@[simp, grind =]
theorem pbElimMaxSet_empty (F : PbFun V) : pbElimMaxSet ∅ F = F := by
  ext b; rw [pbElimMaxSet_apply]
  refine le_antisymm (Finset.sup'_le _ _ fun b₂ _ ↦ by rw [overrideAssign_empty]) ?_
  let b₀ : SubAssign (∅ : Finset V) := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
  exact le_trans (le_of_eq (congrArg F (overrideAssign_empty b b₀).symm))
    (Finset.le_sup' (fun b₂ : SubAssign (∅ : Finset V) ↦ F (overrideAssign ∅ b b₂.1))
      (Finset.mem_univ b₀))

@[simp, grind =]
theorem pbElimMinSet_empty (F : PbFun V) : pbElimMinSet ∅ F = F := by
  ext b; rw [pbElimMinSet_apply]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun b₂ _ ↦ by rw [overrideAssign_empty])
  let b₀ : SubAssign (∅ : Finset V) := ⟨fun _ ↦ false, fun _ _ ↦ rfl⟩
  exact le_trans (Finset.inf'_le (fun b₂ : SubAssign (∅ : Finset V) ↦ F (overrideAssign ∅ b b₂.1))
    (Finset.mem_univ b₀)) (le_of_eq (congrArg F (overrideAssign_empty b b₀)))

@[simp, grind =]
theorem pbElimMaxSet_insert (x : V) (S : Finset V) (F : PbFun V) :
    pbElimMaxSet (insert x S) F = pbElimMax x (pbElimMaxSet S F) := by
  ext b
  have hval (val : Bool) : pbElimMaxSet S F (Function.update b x val) ≤
      pbElimMaxSet (insert x S) F b := Finset.sup'_le _ _ fun b₂ _ ↦ by
    rw [overrideAssign_insert_extend]
    exact Finset.le_sup' (s := (Finset.univ : Finset (SubAssign (insert x S))))
      (fun c ↦ F (overrideAssign (insert x S) b c.1)) (Finset.mem_univ _)
  refine le_antisymm (Finset.sup'_le _ _ fun b₂ _ ↦ ?_) (max_le (hval true) (hval false))
  rw [overrideAssign_insert_restrict]
  exact le_trans (Finset.le_sup' (s := (Finset.univ : Finset (SubAssign S)))
    (fun c ↦ F (overrideAssign S (Function.update b x (b₂.1 x)) c.1)) (Finset.mem_univ _))
    (by cases b₂.1 x <;> simp)

@[simp, grind =]
theorem pbElimMinSet_insert (x : V) (S : Finset V) (F : PbFun V) :
    pbElimMinSet (insert x S) F = pbElimMin x (pbElimMinSet S F) := by
  ext b
  have hval (val : Bool) : pbElimMinSet (insert x S) F b ≤
      pbElimMinSet S F (Function.update b x val) := Finset.le_inf' _ _ fun b₂ _ ↦ by
    rw [overrideAssign_insert_extend]
    exact Finset.inf'_le (s := (Finset.univ : Finset (SubAssign (insert x S))))
      (fun c ↦ F (overrideAssign (insert x S) b c.1)) (Finset.mem_univ _)
  refine le_antisymm (le_min (hval true) (hval false)) (Finset.le_inf' _ _ fun b₂ _ ↦ ?_)
  rw [overrideAssign_insert_restrict]
  exact le_trans (by cases b₂.1 x <;> simp)
    (Finset.inf'_le (s := (Finset.univ : Finset (SubAssign S)))
      (fun c ↦ F (overrideAssign S (Function.update b x (b₂.1 x)) c.1)) (Finset.mem_univ _))

@[simp, grind =]
theorem pbElimMaxSet_singleton (x : V) (F : PbFun V) : pbElimMaxSet {x} F = pbElimMax x F :=
  (pbElimMaxSet_insert x ∅ F).trans (by rw [pbElimMaxSet_empty])

@[simp, grind =]
theorem pbElimMinSet_singleton (x : V) (F : PbFun V) : pbElimMinSet {x} F = pbElimMin x F :=
  (pbElimMinSet_insert x ∅ F).trans (by rw [pbElimMinSet_empty])

/-- Eliminating a union of variable sets by maximization decomposes sequentially. -/
theorem pbElimMaxSet_union (S₁ S₂ : Finset V) (F : PbFun V) :
    pbElimMaxSet (S₁ ∪ S₂) F = pbElimMaxSet S₁ (pbElimMaxSet S₂ F) :=
  Finset.induction_on S₁ (by simp) fun x S₁ _ ih ↦ by
    rw [Finset.insert_union, pbElimMaxSet_insert, pbElimMaxSet_insert, ih]

/-- Eliminating a union of variable sets by minimization decomposes sequentially. -/
theorem pbElimMinSet_union (S₁ S₂ : Finset V) (F : PbFun V) :
    pbElimMinSet (S₁ ∪ S₂) F = pbElimMinSet S₁ (pbElimMinSet S₂ F) :=
  Finset.induction_on S₁ (by simp) fun x S₁ _ ih ↦ by
    rw [Finset.insert_union, pbElimMinSet_insert, pbElimMinSet_insert, ih]

/-- Eliminate a list of variables sequentially by maximization. -/
def pbElimMaxList (xs : List V) (F : PbFun V) : PbFun V := xs.foldr pbElimMax F

@[simp, grind =] theorem pbElimMaxList_nil (F : PbFun V) : pbElimMaxList [] F = F := rfl

@[simp, grind =]
theorem pbElimMaxList_cons (x : V) (xs : List V) (F : PbFun V) :
    pbElimMaxList (x :: xs) F = pbElimMax x (pbElimMaxList xs F) := rfl

/-- Eliminating a list of variables by maximization agrees with set-based maximization on
`xs.toFinset`. -/
theorem pbElimMaxList_eq_pbElimMaxSet (xs : List V) (F : PbFun V) :
    pbElimMaxList xs F = pbElimMaxSet xs.toFinset F :=
  xs.rec (by simp) fun _ _ ih ↦ by simp [ih]

/-- Eliminate a list of variables sequentially by minimization. -/
def pbElimMinList (xs : List V) (F : PbFun V) : PbFun V := xs.foldr pbElimMin F

@[simp, grind =] theorem pbElimMinList_nil (F : PbFun V) : pbElimMinList [] F = F := rfl

@[simp, grind =]
theorem pbElimMinList_cons (x : V) (xs : List V) (F : PbFun V) :
    pbElimMinList (x :: xs) F = pbElimMin x (pbElimMinList xs F) := rfl

/-- Eliminating a list of variables by minimization agrees with set-based minimization on
`xs.toFinset`. -/
theorem pbElimMinList_eq_pbElimMinSet (xs : List V) (F : PbFun V) :
    pbElimMinList xs F = pbElimMinSet xs.toFinset F :=
  xs.rec (by simp) fun _ _ ih ↦ by simp [ih]

/-! ### Discrete Derivative and Variable Irrelevance -/

/-- Discrete derivative of `F` with respect to `x`:
`(∇_x F)(b) = F(b[x ↦ true]) - F(b[x ↦ false])`. -/
def pbDeriv (x : V) (F : PbFun V) : PbFun V :=
  fun b ↦ F (Function.update b x true) - F (Function.update b x false)

theorem pbDeriv_def (x : V) (F : PbFun V) : pbDeriv x F =
    fun b ↦ F (Function.update b x true) - F (Function.update b x false) := rfl

@[simp, grind =]
theorem pbDeriv_apply (x : V) (F : PbFun V) (b : Assign V) : pbDeriv x F b =
    F (Function.update b x true) - F (Function.update b x false) := rfl

/-- Variable `x` is irrelevant with respect to `F` if `∇_x F ≡ 0`. -/
def IsIrrelevant (x : V) (F : PbFun V) : Prop := ∀ b, pbDeriv x F b = 0

/-- Pseudo-Boolean function `F` depends only on variables in `S` if every `x ∉ S` is
irrelevant with respect to `F`. -/
def DependsOnlyOn (F : PbFun V) (S : Finset V) : Prop := ∀ x ∉ S, IsIrrelevant x F

/-- Irrelevance of `x` in `F` is equivalent to invariance under flipping `x`. -/
theorem isIrrelevant_iff (x : V) (F : PbFun V) :
    IsIrrelevant x F ↔ ∀ b, F (Function.update b x true) = F (Function.update b x false) := by
  simp [IsIrrelevant, sub_eq_zero]

/-- An irrelevant variable can be updated to any Boolean value without changing `F b`. -/
theorem IsIrrelevant.update_eq {x : V} {F : PbFun V} (h : IsIrrelevant x F)
    (b : Assign V) (v : Bool) : F (Function.update b x v) = F b := by
  have htf := (isIrrelevant_iff x F).mp h b
  have hself : Function.update b x (b x) = b := Function.update_eq_self x b
  cases hb : b x <;> cases v <;> rw [hb] at hself
  · rw [hself]
  · rw [htf, hself]
  · rw [← htf, hself]
  · rw [hself]

/-- Pointwise sum preserves irrelevance of `x`. -/
theorem IsIrrelevant.add {x : V} {F G : PbFun V}
    (hF : IsIrrelevant x F) (hG : IsIrrelevant x G) : IsIrrelevant x (F + G) := by
  intro b; simp [(isIrrelevant_iff x F).mp hF b, (isIrrelevant_iff x G).mp hG b]

/-- `pbAdd` preserves irrelevance of `x`. -/
theorem IsIrrelevant.pbAdd {x : V} {F G : PbFun V}
    (hF : IsIrrelevant x F) (hG : IsIrrelevant x G) : IsIrrelevant x (pbAdd F G) := hF.add hG

/-- Pointwise difference preserves irrelevance of `x`. -/
theorem IsIrrelevant.sub {x : V} {F G : PbFun V}
    (hF : IsIrrelevant x F) (hG : IsIrrelevant x G) : IsIrrelevant x (F - G) := by
  intro b; simp [(isIrrelevant_iff x F).mp hF b, (isIrrelevant_iff x G).mp hG b]

end DecidableVar

/-- Finite sums preserve irrelevance of `x`. -/
theorem IsIrrelevant.sum {ι V : Type*} [DecidableEq V] (s : Finset ι) (f : ι → PbFun V)
    {x : V} (h : ∀ i ∈ s, IsIrrelevant x (f i)) :
    IsIrrelevant x (fun b ↦ ∑ i ∈ s, f i b) := by
  intro b; simp only [pbDeriv_apply]
  rw [Finset.sum_congr rfl (fun i hi ↦ (isIrrelevant_iff x (f i)).mp (h i hi) b), sub_self]

section DecidableVar2

variable {V : Type*} [DecidableEq V]

/-- Eliminating `y ≠ x` by maximization preserves irrelevance of `x`. -/
theorem IsIrrelevant.elimMax_of_ne (y x : V) (hyx : y ≠ x) {F : PbFun V} (h : IsIrrelevant x F) :
    IsIrrelevant x (pbElimMax y F) := by
  rw [isIrrelevant_iff] at h ⊢; intro b; simp only [pbElimMax_apply, update_comm_bool hyx.symm, h]

/-- Eliminating `y ≠ x` by minimization preserves irrelevance of `x`. -/
theorem IsIrrelevant.elimMin_of_ne (y x : V) (hyx : y ≠ x) {F : PbFun V} (h : IsIrrelevant x F) :
    IsIrrelevant x (pbElimMin y F) := by
  rw [isIrrelevant_iff] at h ⊢; intro b; simp only [pbElimMin_apply, update_comm_bool hyx.symm, h]

/-- Eliminating `x` by maximization makes `x` irrelevant. -/
theorem isIrrelevant_elimMax_self (x : V) (F : PbFun V) : IsIrrelevant x (pbElimMax x F) := by
  rw [isIrrelevant_iff]; intro b; simp

/-- Eliminating `x` by minimization makes `x` irrelevant. -/
theorem isIrrelevant_elimMin_self (x : V) (F : PbFun V) : IsIrrelevant x (pbElimMin x F) := by
  rw [isIrrelevant_iff]; intro b; simp

/-- Every variable in `S` becomes irrelevant after `pbElimMaxSet S`. -/
theorem isIrrelevant_elimMaxSet_of_mem {x : V} {S : Finset V} (hx : x ∈ S) (F : PbFun V) :
    IsIrrelevant x (pbElimMaxSet S F) := by
  rw [← Finset.insert_eq_of_mem hx, pbElimMaxSet_insert]; exact isIrrelevant_elimMax_self x _

/-- Every variable in `S` becomes irrelevant after `pbElimMinSet S`. -/
theorem isIrrelevant_elimMinSet_of_mem {x : V} {S : Finset V} (hx : x ∈ S) (F : PbFun V) :
    IsIrrelevant x (pbElimMinSet S F) := by
  rw [← Finset.insert_eq_of_mem hx, pbElimMinSet_insert]; exact isIrrelevant_elimMin_self x _

/-- Set maximization preserves irrelevance of `x`. -/
theorem IsIrrelevant.elimMaxSet (S : Finset V) {x : V} {F : PbFun V} (h : IsIrrelevant x F) :
    IsIrrelevant x (pbElimMaxSet S F) :=
  Finset.induction_on S (by simpa using h) fun y S _ ih ↦ by
    rw [pbElimMaxSet_insert]
    exact if hyx : y = x then hyx ▸ isIrrelevant_elimMax_self y _ else ih.elimMax_of_ne y x hyx

/-- Set minimization preserves irrelevance of `x`. -/
theorem IsIrrelevant.elimMinSet (S : Finset V) {x : V} {F : PbFun V} (h : IsIrrelevant x F) :
    IsIrrelevant x (pbElimMinSet S F) :=
  Finset.induction_on S (by simpa using h) fun y S _ ih ↦ by
    rw [pbElimMinSet_insert]
    exact if hyx : y = x then hyx ▸ isIrrelevant_elimMin_self y _ else ih.elimMin_of_ne y x hyx

private lemma eq_zero_outside_finset (F : PbFun V) (T : Finset V)
    (hT : ∀ x ∈ T, IsIrrelevant x F) (b : Assign V) :
    F b = F (fun v ↦ if v ∈ T then false else b v) := by
  revert hT
  induction T using Finset.induction_on with
  | empty => intro _; simp
  | @insert x T _ ih =>
    intro hT
    rw [ih (fun y hy ↦ hT y (Finset.mem_insert_of_mem hy)),
      ← (hT x (Finset.mem_insert_self x T)).update_eq _ false]
    congr 1; ext v; by_cases hvx : v = x <;> simp [hvx]

/-- A pseudo-Boolean function over finite variable universe `V` depends only on `S` iff
evaluating on any assignment equals evaluating on its restriction to `S`. -/
theorem dependsOnlyOn_iff_eq_restrict [Finite V] (F : PbFun V) (S : Finset V) :
    DependsOnlyOn F S ↔ ∀ b, F b = F (restrictAssign S b).1 := by
  constructor
  · intro hDep b
    let _ := Fintype.ofFinite V
    let T : Finset V := Finset.univ.filter (fun v ↦ v ∉ S)
    rw [eq_zero_outside_finset F T (fun x hx ↦ hDep x (Finset.mem_filter.mp hx).2) b]
    congr 1; ext v; by_cases hv : v ∈ S <;> simp [T, hv]
  · intro hEq x hx
    rw [isIrrelevant_iff]; intro b
    rw [hEq (Function.update b x true), hEq (Function.update b x false)]
    congr 1; ext v; by_cases hv : v = x <;> simp [hv, hx]

/-- Eliminating `S` by maximization removes `S` from the support of `F`. -/
theorem DependsOnlyOn.elimMaxSet {F : PbFun V} {X : Finset V} (h : DependsOnlyOn F X)
    (S : Finset V) : DependsOnlyOn (pbElimMaxSet S F) (X \ S) := fun x hx ↦
  if hxS : x ∈ S then isIrrelevant_elimMaxSet_of_mem hxS F
  else (h x (fun hmem ↦ hx (Finset.mem_sdiff.mpr ⟨hmem, hxS⟩))).elimMaxSet S

/-- Eliminating `S` by minimization removes `S` from the support of `F`. -/
theorem DependsOnlyOn.elimMinSet {F : PbFun V} {X : Finset V} (h : DependsOnlyOn F X)
    (S : Finset V) : DependsOnlyOn (pbElimMinSet S F) (X \ S) := fun x hx ↦
  if hxS : x ∈ S then isIrrelevant_elimMinSet_of_mem hxS F
  else (h x (fun hmem ↦ hx (Finset.mem_sdiff.mpr ⟨hmem, hxS⟩))).elimMinSet S

end DecidableVar2

/-! ### Sign Function -/

/-- Boolean sign indicator of `F`: `true` iff `0 ≤ F b`. -/
noncomputable def pbSgn {V : Type*} (F : PbFun V) : Assign V → Bool := fun b ↦ decide (0 ≤ F b)

theorem pbSgn_def {V : Type*} (F : PbFun V) : pbSgn F = fun b ↦ decide (0 ≤ F b) := rfl

@[simp, grind =]
theorem pbSgn_eq_true {V : Type*} (F : PbFun V) (b : Assign V) :
    pbSgn F b = true ↔ 0 ≤ F b := decide_eq_true_iff

@[simp, grind =]
theorem pbSgn_eq_false {V : Type*} (F : PbFun V) (b : Assign V) :
    pbSgn F b = false ↔ F b < 0 := by simp [pbSgn]

/-- Natural-number (`0`/`1`) sign indicator of `F`: `1` if `0 ≤ F b` and `0` otherwise. -/
noncomputable def pbSgnNat {V : Type*} (F : PbFun V) : Assign V → ℕ :=
  fun b ↦ if 0 ≤ F b then 1 else 0

theorem pbSgnNat_def {V : Type*} (F : PbFun V) :
    pbSgnNat F = fun b ↦ if 0 ≤ F b then 1 else 0 := rfl

@[simp, grind =]
theorem pbSgnNat_eq_one {V : Type*} (F : PbFun V) (b : Assign V) :
    pbSgnNat F b = 1 ↔ 0 ≤ F b := by by_cases h : 0 ≤ F b <;> simp [pbSgnNat, h]

@[simp, grind =]
theorem pbSgnNat_eq_zero {V : Type*} (F : PbFun V) (b : Assign V) :
    pbSgnNat F b = 0 ↔ F b < 0 := by
  by_cases h : 0 ≤ F b
  · simp [pbSgnNat, h]
  · simp [pbSgnNat, h, lt_of_not_ge h]

/-- Relationship between `pbSgnNat` and `pbSgn`. -/
theorem pbSgnNat_eq_ite_pbSgn {V : Type*} (F : PbFun V) (b : Assign V) :
    pbSgnNat F b = if pbSgn F b then 1 else 0 := by
  by_cases h : 0 ≤ F b <;> simp [pbSgnNat, pbSgn, h]

/-- `argmax` of `F` with respect to `x` equals the sign of the derivative `∇_x F`. -/
theorem pbArgmax_eq_pbSgn_pbDeriv {V : Type*} [DecidableEq V] (x : V) (F : PbFun V) :
    pbArgmax x F = pbSgn (pbDeriv x F) := by ext b; simp [pbArgmax, pbSgn, sub_nonneg]

/-! ### Weighted Boolean Constraints and Conjunctive Formulas -/

/-- A weighted Boolean constraint over ambient variable set `X`, with explicit scope
`scope ⊆ X`, Boolean satisfaction predicate `sat`, and real weight `weight`. -/
@[ext]
structure ConstraintOn {V : Type*} (X : Finset V) where
  /-- Variables appearing in the constraint. -/
  scope : Finset X
  /-- Satisfaction predicate on assignments to `scope`. -/
  sat : (scope → Bool) → Bool
  /-- Real weight awarded when the constraint is satisfied. -/
  weight : ℝ

namespace ConstraintOn

/-- Pseudo-Boolean indicator function of `c`: `c.weight` if `b` satisfies `c`, else `0`. -/
def eval {V : Type*} {X : Finset V} (c : ConstraintOn X) : PbFun V :=
  fun b ↦ if c.sat (fun v ↦ b v.1.1) then c.weight else 0

theorem eval_def {V : Type*} {X : Finset V} (c : ConstraintOn X) :
    c.eval = fun b ↦ if c.sat (fun v ↦ b v.1.1) then c.weight else 0 := rfl

@[grind =]
theorem eval_apply {V : Type*} {X : Finset V} (c : ConstraintOn X) (b : Assign V) :
    c.eval b = if c.sat (fun v ↦ b v.1.1) then c.weight else 0 := rfl

private lemma card_attach_filter {α : Type*} (s : Finset α) (p : α → Bool) :
    (s.attach.filter (fun x ↦ p x.1 = true)).card = (s.filter (fun x ↦ p x = true)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_attach s (fun x ↦ if p x = true then 1 else 0)

/-- Construct a weighted XOR constraint over `vars` with parity `rhs`. -/
def ofXor {V : Type*} {X : Finset V} (vars : Finset X) (rhs : Bool) (w : ℝ) : ConstraintOn X :=
  ⟨vars, fun a ↦ decide (((vars.attach.filter (fun v ↦ a v = true)).card % 2 == 1) = rhs), w⟩

@[simp, grind =]
theorem eval_ofXor {V : Type*} {X : Finset V} (vars : Finset X) (rhs : Bool) (w : ℝ)
    (b : Assign V) : (ofXor vars rhs w).eval b =
      if ((vars.filter (fun v ↦ b v.1 = true)).card % 2 == 1) = rhs then w else 0 := by
  classical
  simp only [eval_apply, ofXor, decide_eq_true_eq, card_attach_filter vars (fun v ↦ b v.1)]

/-- Construct a weighted cardinality constraint `∑_{v ∈ vars} v ≥ k`. -/
def ofCard {V : Type*} {X : Finset V} (vars : Finset X) (k : ℕ) (w : ℝ) : ConstraintOn X :=
  ⟨vars, fun a ↦ decide (k ≤ (vars.attach.filter (fun v ↦ a v = true)).card), w⟩

@[simp, grind =]
theorem eval_ofCard {V : Type*} {X : Finset V} (vars : Finset X) (k : ℕ) (w : ℝ) (b : Assign V) :
    (ofCard vars k w).eval b =
      if k ≤ (vars.filter (fun v ↦ b v.1 = true)).card then w else 0 := by
  classical
  simp only [eval_apply, ofCard, decide_eq_true_eq, card_attach_filter vars (fun v ↦ b v.1)]

/-- Construct a weighted pseudo-Boolean linear inequality constraint
`∑_{v ∈ vars} coeff v * v ≥ rhs`. -/
def ofPB {V : Type*} {X : Finset V} (vars : Finset X) (coeff : X → ℤ) (rhs : ℤ) (w : ℝ) :
    ConstraintOn X :=
  ⟨vars, fun a ↦ decide (rhs ≤ ∑ v ∈ vars.attach, if a v = true then coeff v.1 else 0), w⟩

@[simp, grind =]
theorem eval_ofPB {V : Type*} {X : Finset V} (vars : Finset X) (coeff : X → ℤ) (rhs : ℤ) (w : ℝ)
    (b : Assign V) : (ofPB vars coeff rhs w).eval b =
      if rhs ≤ ∑ v ∈ vars, (if b v.1 = true then coeff v else 0) then w else 0 := by
  classical
  simp only [eval_apply, ofPB, decide_eq_true_eq]
  rw [Finset.sum_attach vars (fun v ↦ if b v.1 = true then coeff v else 0)]

section DecidableScope

variable {V : Type*} [DecidableEq V] {X : Finset V}

/-- Ambient variables occurring in the constraint scope. -/
def vars (c : ConstraintOn X) : Finset V := c.scope.image Subtype.val

theorem vars_def (c : ConstraintOn X) : c.vars = c.scope.image Subtype.val := rfl

@[simp, grind =]
theorem vars_ofXor (vars : Finset X) (rhs : Bool) (w : ℝ) :
    (ofXor vars rhs w).vars = vars.image Subtype.val := rfl

@[simp, grind =]
theorem vars_ofCard (vars : Finset X) (k : ℕ) (w : ℝ) :
    (ofCard vars k w).vars = vars.image Subtype.val := rfl

@[simp, grind =]
theorem vars_ofPB (vars : Finset X) (coeff : X → ℤ) (rhs : ℤ) (w : ℝ) :
    (ofPB vars coeff rhs w).vars = vars.image Subtype.val := rfl

/-- All variables occurring in `c` belong to the ambient variable set `X`. -/
theorem vars_subset (c : ConstraintOn X) : c.vars ⊆ X := by
  intro v hv; rcases Finset.mem_image.mp hv with ⟨⟨x, hx⟩, _, rfl⟩; exact hx

/-- Variables outside `c.vars` are irrelevant to `c.eval`. -/
theorem isIrrelevant_eval_of_notMem_vars (c : ConstraintOn X) {x : V} (hx : x ∉ c.vars) :
    IsIrrelevant x c.eval := by
  rw [isIrrelevant_iff]; intro b
  have hfun : (fun v : c.scope ↦ Function.update b x true v.1.1) =
      (fun v : c.scope ↦ Function.update b x false v.1.1) := by
    ext v; simp [show v.1.1 ≠ x from fun h ↦ hx (Finset.mem_image.mpr ⟨v.1, v.2, h⟩)]
  simp only [eval_apply, hfun]

/-- The indicator function `c.eval` depends only on `c.vars`. -/
theorem dependsOnlyOn_eval (c : ConstraintOn X) : DependsOnlyOn c.eval c.vars :=
  fun _ hx ↦ c.isIrrelevant_eval_of_notMem_vars hx

/-- Construct a weighted disjunctive CNF clause from literals `(v, polarity)`. -/
def ofClause (lits : Finset (X × Bool)) (w : ℝ) : ConstraintOn X :=
  ⟨lits.image Prod.fst,
    fun a ↦ decide (∃ l ∈ lits.attach, ∃ h : l.1.1 ∈ lits.image Prod.fst, a ⟨l.1.1, h⟩ = l.1.2), w⟩

@[simp, grind =]
theorem vars_ofClause (lits : Finset (X × Bool)) (w : ℝ) :
    (ofClause lits w).vars = (lits.image Prod.fst).image Subtype.val := rfl

@[simp, grind =]
theorem eval_ofClause (lits : Finset (X × Bool)) (w : ℝ) (b : Assign V) :
    (ofClause lits w).eval b = if ∃ l ∈ lits, b l.1.1 = l.2 then w else 0 := by
  classical
  simp only [eval_apply, ofClause, decide_eq_true_eq]
  exact if_congr ⟨fun ⟨⟨l, hl⟩, _, _, hlb⟩ ↦ ⟨l, hl, hlb⟩,
    fun ⟨l, hl, hlb⟩ ↦ ⟨⟨l, hl⟩, Finset.mem_attach _ _, Finset.mem_image_of_mem _ hl, hlb⟩⟩ rfl rfl

end DecidableScope

end ConstraintOn

/-- A conjunctive Boolean formula over variable set `vars` with weighted constraints `clauses`. -/
@[ext]
structure ConjunctiveFormula (V : Type*) where
  /-- Finite set of Boolean variables appearing in the formula. -/
  vars : Finset V
  /-- Finite set of weighted constraints over `vars`. -/
  clauses : Finset (ConstraintOn vars)

/-- Objective pseudo-Boolean function `F_f(b) = ∑_{c ∈ C_f} c(b)` of a conjunctive formula `f`. -/
def objectiveFun {V : Type*} (f : ConjunctiveFormula V) : PbFun V :=
  fun b ↦ ∑ c ∈ f.clauses, c.eval b

theorem objectiveFun_def {V : Type*} (f : ConjunctiveFormula V) :
    objectiveFun f = fun b ↦ ∑ c ∈ f.clauses, c.eval b := rfl

@[simp, grind =]
theorem objectiveFun_apply {V : Type*} (f : ConjunctiveFormula V) (b : Assign V) :
    objectiveFun f b = ∑ c ∈ f.clauses, c.eval b := rfl

/-- The objective function `objectiveFun f` depends only on `f.vars`. -/
theorem dependsOnlyOn_objectiveFun {V : Type*} [DecidableEq V] (f : ConjunctiveFormula V) :
    DependsOnlyOn (objectiveFun f) f.vars :=
  fun _ hx ↦ IsIrrelevant.sum f.clauses (fun c ↦ c.eval) fun c _ ↦
    c.isIrrelevant_eval_of_notMem_vars (fun hmem ↦ hx (c.vars_subset hmem))

/-! ### MaxSAT, Min-MaxSAT, and MinSAT Formulations -/

section OptProblems

variable {V : Type*} [DecidableEq V]

/-- Optimal MaxSAT objective value `max_X F_f` of a conjunctive formula `f`. -/
def maxSATVal (f : ConjunctiveFormula V) : ℝ :=
  pbElimMaxSet f.vars (objectiveFun f) (fun _ ↦ false)

private lemma overrideAssign_false_subAssign (S : Finset V) (b : SubAssign S) :
    overrideAssign S (fun _ ↦ false) b.1 = b.1 := by ext v; by_cases hv : v ∈ S <;> simp [hv, b.2]

/-- `maxSATVal f` equals the supremum of `objectiveFun f` over `SubAssign f.vars`. -/
theorem maxSATVal_eq_sup' (f : ConjunctiveFormula V) : maxSATVal f =
    Finset.univ.sup' Finset.univ_nonempty (fun b : SubAssign f.vars ↦ objectiveFun f b.1) := by
  simp only [maxSATVal, pbElimMaxSet_apply, overrideAssign_false_subAssign]

/-- Every sub-assignment on `f.vars` achieves objective value at most `maxSATVal f`. -/
theorem le_maxSATVal (f : ConjunctiveFormula V) (b : SubAssign f.vars) :
    objectiveFun f b.1 ≤ maxSATVal f := by
  rw [maxSATVal_eq_sup']
  exact Finset.le_sup' (fun c : SubAssign f.vars ↦ objectiveFun f c.1) (Finset.mem_univ b)

/-- A sub-assignment `b` on `f.vars` is a MaxSAT maximizer if `F_f(b) = max_X F_f`. -/
def IsMaxSATMaximizer (f : ConjunctiveFormula V) (b : SubAssign f.vars) : Prop :=
  objectiveFun f b.1 = maxSATVal f

theorem isMaxSATMaximizer_def (f : ConjunctiveFormula V) (b : SubAssign f.vars) :
    IsMaxSATMaximizer f b ↔ objectiveFun f b.1 = maxSATVal f := Iff.rfl

@[simp, grind =]
theorem isMaxSATMaximizer_iff (f : ConjunctiveFormula V) (b : SubAssign f.vars) :
    IsMaxSATMaximizer f b ↔ objectiveFun f b.1 = maxSATVal f := Iff.rfl

/-- Every conjunctive formula admits a MaxSAT maximizer on `f.vars`. -/
theorem exists_isMaxSATMaximizer (f : ConjunctiveFormula V) :
    ∃ b : SubAssign f.vars, IsMaxSATMaximizer f b :=
  let ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun c : SubAssign f.vars ↦ objectiveFun f c.1)
  ⟨b, hb.symm.trans (maxSATVal_eq_sup' f).symm⟩

/-- Optimal Min-MaxSAT value `min_X max_Y F_f` for variable sets `X` and `Y`. -/
def minMaxSATVal (f : ConjunctiveFormula V) (X Y : Finset V) : ℝ :=
  pbElimMinSet X (pbElimMaxSet Y (objectiveFun f)) (fun _ ↦ false)

/-- `minMaxSATVal f X Y` equals `inf'_{b₁ ∈ SubAssign X} sup'_{b₂ ∈ SubAssign Y}`. -/
theorem minMaxSATVal_eq_inf'_sup' (f : ConjunctiveFormula V) (X Y : Finset V) :
    minMaxSATVal f X Y = Finset.univ.inf' Finset.univ_nonempty (fun b₁ : SubAssign X ↦
      Finset.univ.sup' Finset.univ_nonempty (fun b₂ : SubAssign Y ↦
        objectiveFun f (overrideAssign Y b₁.1 b₂.1))) := by
  simp only [minMaxSATVal, pbElimMinSet_apply, pbElimMaxSet_apply, overrideAssign_false_subAssign]

/-- A Skolem-style response function `M : SubAssign X → SubAssign Y` is a Min-MaxSAT maximizer
if `M b₁` maximizes `F_f` over `Y` given `b₁` on `X`. -/
def IsMinMaxSATMaximizer (f : ConjunctiveFormula V) (X Y : Finset V)
    (M : SubAssign X → SubAssign Y) : Prop := ∀ b₁ : SubAssign X,
  objectiveFun f (overrideAssign Y b₁.1 (M b₁).1) = pbElimMaxSet Y (objectiveFun f) b₁.1

theorem isMinMaxSATMaximizer_def (f : ConjunctiveFormula V) (X Y : Finset V)
    (M : SubAssign X → SubAssign Y) :
    IsMinMaxSATMaximizer f X Y M ↔ ∀ b₁ : SubAssign X,
      objectiveFun f (overrideAssign Y b₁.1 (M b₁).1) = pbElimMaxSet Y (objectiveFun f) b₁.1 :=
  Iff.rfl

/-- Every Min-MaxSAT instance admits a Skolem-style maximizer `M : SubAssign X → SubAssign Y`. -/
theorem exists_isMinMaxSATMaximizer (f : ConjunctiveFormula V) (X Y : Finset V) :
    ∃ M : SubAssign X → SubAssign Y, IsMinMaxSATMaximizer f X Y M := by
  classical
  have hex (b₁ : SubAssign X) : ∃ b₂ : SubAssign Y,
      objectiveFun f (overrideAssign Y b₁.1 b₂.1) = pbElimMaxSet Y (objectiveFun f) b₁.1 :=
    let ⟨b₂, _, hb₂⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun c : SubAssign Y ↦ objectiveFun f (overrideAssign Y b₁.1 c.1))
    ⟨b₂, hb₂.symm⟩
  exact ⟨fun b₁ ↦ Classical.choose (hex b₁), fun b₁ ↦ Classical.choose_spec (hex b₁)⟩

/-- Optimal MinSAT objective value `min_X F_f` of a conjunctive formula `f`. -/
def minSATVal (f : ConjunctiveFormula V) : ℝ :=
  pbElimMinSet f.vars (objectiveFun f) (fun _ ↦ false)

/-- MinSAT is the special case of Min-MaxSAT where the existential variable set `Y` is empty. -/
theorem minMaxSATVal_empty_right (f : ConjunctiveFormula V) :
    minMaxSATVal f f.vars ∅ = minSATVal f := by simp [minMaxSATVal, minSATVal]

end OptProblems

end Papers.arxiv_2205_03747
