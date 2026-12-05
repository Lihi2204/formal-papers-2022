module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Tyrrell, "New Lower Bounds for Cap
   Sets", arXiv:2209.10045, https://arxiv.org/abs/2209.10045, DOI:
   https://doi.org/10.19086/da.91076. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ExtendedCapProduct
public import PaperLib.Combinatorics.BooleanFunction.CNFFormula
public import PaperLib.Combinatorics.BooleanFunction.Literal
public import Mathlib.Data.Finset.Sort

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# SAT/CNF Encoding of Constant-Weight Admissible Sets for `arXiv:2209.10045`

Section 5 of Fred Tyrrell, *New Lower Bounds for Cap Sets* (`arXiv:2209.10045`): CNF
definitions (`CnfFormula`, `evalCnf`, `IsSatisfiable`), Section 5.1 encoding of `I(m, w)`
(`SuppIdx`, `CnfVar`, `admissibleCnf`, `decodeAssignment`, `admissibleCnf_equisatisfiable`), and
Section 5.2 heuristic constraints (`heuristicClauses11_7`, `heuristicClauses11_6`,
`heuristicClauses10_6`, `soundness_cnf_extension`).

## Source correspondence
Corresponds to `main.tex` Section 5 (Sections 5.1 and 5.2).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2209_10045

section CnfDefinitions

/-- A Boolean formula in conjunctive normal form (CNF) on `n` variables. -/
abbrev CnfFormula (n : ℕ) : Type := Finset (Finset (BooleanFunction.Literal n))

/-- Evaluates a CNF formula `F` at a Boolean assignment `x : Fin n → Bool`. -/
def evalCnf {n : ℕ} (F : CnfFormula n) (x : Fin n → Bool) : Bool :=
  decide (∀ C ∈ F, BooleanFunction.evalClause C x = true)

theorem evalCnf_def {n : ℕ} (F : CnfFormula n) :
    evalCnf F = fun x ↦ decide (∀ C ∈ F, BooleanFunction.evalClause C x = true) := by
  unfold evalCnf; rfl

theorem evalCnf_apply {n : ℕ} (F : CnfFormula n) (x : Fin n → Bool) :
    evalCnf F x = decide (∀ C ∈ F, BooleanFunction.evalClause C x = true) := by
  unfold evalCnf; rfl

/-- Bridge identifying `evalCnf` with `BooleanFunction.boolConj` applied to clause evaluations. -/
@[simp] theorem evalCnf_eq_boolConj {n : ℕ} (F : CnfFormula n) (x : Fin n → Bool) :
    evalCnf F x = BooleanFunction.boolConj (F.image BooleanFunction.evalClause) x := by
  apply Bool.eq_iff_iff.mpr; simp [evalCnf_apply]

@[grind =] theorem evalCnf_eq_true_iff {n : ℕ} {F : CnfFormula n} {x : Fin n → Bool} :
    evalCnf F x = true ↔ ∀ C ∈ F, BooleanFunction.evalClause C x = true := by simp

@[grind =] theorem evalCnf_eq_false_iff {n : ℕ} {F : CnfFormula n} {x : Fin n → Bool} :
    evalCnf F x = false ↔ ∃ C ∈ F, BooleanFunction.evalClause C x = false := by simp

theorem evalCnf_empty {n : ℕ} (x : Fin n → Bool) : evalCnf (∅ : CnfFormula n) x = true := by simp

theorem evalCnf_singleton {n : ℕ} (C : Finset (BooleanFunction.Literal n)) (x : Fin n → Bool) :
    evalCnf ({C} : CnfFormula n) x = BooleanFunction.evalClause C x := by simp

theorem evalCnf_union {n : ℕ} (F₁ F₂ : CnfFormula n) (x : Fin n → Bool) :
    evalCnf (F₁ ∪ F₂) x = (evalCnf F₁ x && evalCnf F₂ x) := by
  apply Bool.eq_iff_iff.mpr; simp [or_imp, forall_and]

/-- A CNF formula `F` is satisfiable iff some assignment `x` satisfies `evalCnf F x = true`. -/
def IsSatisfiable {n : ℕ} (F : CnfFormula n) : Prop := ∃ x : Fin n → Bool, evalCnf F x = true

theorem isSatisfiable_def {n : ℕ} (F : CnfFormula n) :
    IsSatisfiable F = ∃ x : Fin n → Bool, evalCnf F x = true := by unfold IsSatisfiable; rfl

@[simp, grind =] theorem isSatisfiable_iff {n : ℕ} {F : CnfFormula n} :
    IsSatisfiable F ↔ ∃ x : Fin n → Bool, evalCnf F x = true := Iff.rfl

end CnfDefinitions

section VariablesAndSupports

/-- Support indexing for `I(m, w)`: subsets `s ⊆ Fin m` of cardinality `w`. -/
abbrev SuppIdx (m w : ℕ) : Type := {s : Finset (Fin m) // s.card = w}

private def suppIdxPowersetEquiv (m w : ℕ) :
    SuppIdx m w ≃ ((Finset.univ : Finset (Fin m)).powersetCard w) :=
  ⟨fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩,
   fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- There are `m.choose w` distinct weight-`w` supports in `Fin m`. -/
theorem card_suppIdx (m w : ℕ) : Fintype.card (SuppIdx m w) = m.choose w := by
  rw [Fintype.card_congr (suppIdxPowersetEquiv m w), Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]

/-- Boolean variables for the Section 5.1 CNF encoding of `I(m, w)`:
- `single i k hk` represents `S_i^k` (`true` iff entry `k` is `1`, `false` iff `2`),
- `pairEq i j hne k hki hkj` represents `S_{i,j}^k` (`false` witnesses `x_k ≠ y_k`). -/
inductive CnfVar (m w : ℕ) : Type
  | single (i : SuppIdx m w) (k : Fin m) (hk : k ∈ i.1)
  | pairEq (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m) (hki : k ∈ i.1) (hkj : k ∈ j.1)

/-- Equivalence decomposing `CnfVar m w` into single-coordinate and pair-overlap subtypes. -/
def CnfVar.equivSum (m w : ℕ) :
    CnfVar m w ≃
      {p : SuppIdx m w × Fin m // p.2 ∈ p.1.1} ⊕
      {q : (SuppIdx m w × SuppIdx m w) × Fin m //
        q.1.1 ≠ q.1.2 ∧ q.2 ∈ q.1.1.1 ∧ q.2 ∈ q.1.2.1} where
  toFun | .single i k hk => Sum.inl ⟨(i, k), hk⟩
        | .pairEq i j hne k hki hkj => Sum.inr ⟨((i, j), k), hne, hki, hkj⟩
  invFun | Sum.inl ⟨(i, k), hk⟩ => .single i k hk
         | Sum.inr ⟨((i, j), k), hne, hki, hkj⟩ => .pairEq i j hne k hki hkj
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with ⟨⟨_, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _, _, _⟩ <;> rfl

instance instDecidableEqCnfVar (m w : ℕ) : DecidableEq (CnfVar m w) := fun a b ↦
  decidable_of_iff (CnfVar.equivSum m w a = CnfVar.equivSum m w b)
    (CnfVar.equivSum m w).injective.eq_iff

instance instFintypeCnfVar (m w : ℕ) : Fintype (CnfVar m w) :=
  Fintype.ofEquiv _ (CnfVar.equivSum m w).symm

/-- Predicate identifying single-coordinate variables `S_i^k` inside `CnfVar m w`. -/
def CnfVar.isSingle {m w : ℕ} : CnfVar m w → Bool | .single .. => true | .pairEq .. => false

@[simp] theorem CnfVar.isSingle_single {m w : ℕ} (i : SuppIdx m w) (k : Fin m) (hk : k ∈ i.1) :
    (CnfVar.single i k hk).isSingle = true := by unfold CnfVar.isSingle; rfl

@[simp] theorem CnfVar.isSingle_pairEq {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) :
    (CnfVar.pairEq i j hne k hki hkj).isSingle = false := by unfold CnfVar.isSingle; rfl

/-- There are `w * m.choose w` single-coordinate variables `S_i^k` in `CnfVar m w`. -/
theorem card_single_cnfVar (m w : ℕ) :
    ((Finset.univ : Finset (CnfVar m w)).filter fun v ↦ v.isSingle = true).card =
      w * m.choose w := by
  rw [← Fintype.card_subtype]
  let e : {v : CnfVar m w // v.isSingle = true} ≃
      (Σ i : SuppIdx m w, {k : Fin m // k ∈ i.1}) :=
    { toFun := fun | ⟨.single i k hk, _⟩ => ⟨i, ⟨k, hk⟩⟩ | ⟨.pairEq .., hv⟩ => by simp at hv
      invFun := fun ⟨i, ⟨k, hk⟩⟩ ↦ ⟨.single i k hk, CnfVar.isSingle_single i k hk⟩
      left_inv := by rintro ⟨⟨i, k, hk⟩ | ⟨_, _, _, _, _, _⟩, hv⟩ <;> [rfl; simp at hv]
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_coe, fun i : SuppIdx m w ↦ i.2]
  rw [Finset.sum_const, Finset.card_univ, card_suppIdx, smul_eq_mul, mul_comm]

/-- Canonical bijection `CnfVar m w ≃ Fin (Fintype.card (CnfVar m w))` via `Fintype.equivFin`. -/
noncomputable def cnfVarEquiv (m w : ℕ) : CnfVar m w ≃ Fin (Fintype.card (CnfVar m w)) :=
  Fintype.equivFin (CnfVar m w)

theorem cnfVarEquiv_def (m w : ℕ) : cnfVarEquiv m w = Fintype.equivFin (CnfVar m w) := by
  unfold cnfVarEquiv; rfl

/-- Boolean literal on `CnfVar m w` with polarity `pol`. -/
noncomputable def cnfLit {m w : ℕ} (v : CnfVar m w) (pol : Bool) :
    BooleanFunction.Literal (Fintype.card (CnfVar m w)) := ⟨cnfVarEquiv m w v, pol⟩

theorem cnfLit_def {m w : ℕ} (v : CnfVar m w) (pol : Bool) :
    cnfLit v pol = ⟨cnfVarEquiv m w v, pol⟩ := by unfold cnfLit; rfl

@[simp, grind =] theorem eval_cnfLit {m w : ℕ} (v : CnfVar m w) (pol : Bool)
    (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    (cnfLit v pol).eval a = (a (cnfVarEquiv m w v) == pol) := by
  simp [cnfLit_def, BooleanFunction.Literal.eval_def]

/-- Positive or negative literal on `S_i^k`. -/
noncomputable def singleLit {m w : ℕ} (i : SuppIdx m w) (k : Fin m) (hk : k ∈ i.1) (pol : Bool) :
    BooleanFunction.Literal (Fintype.card (CnfVar m w)) := cnfLit (.single i k hk) pol

theorem singleLit_def {m w : ℕ} (i : SuppIdx m w) (k : Fin m) (hk : k ∈ i.1) (pol : Bool) :
    singleLit i k hk pol = cnfLit (.single i k hk) pol := by unfold singleLit; rfl

@[simp, grind =] theorem eval_singleLit {m w : ℕ} (i : SuppIdx m w) (k : Fin m) (hk : k ∈ i.1)
    (pol : Bool) (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    (singleLit i k hk pol).eval a = (a (cnfVarEquiv m w (.single i k hk)) == pol) := by
  rw [singleLit_def, eval_cnfLit]

/-- Positive or negative literal on `S_{i,j}^k`. -/
noncomputable def pairEqLit {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) :
    BooleanFunction.Literal (Fintype.card (CnfVar m w)) := cnfLit (.pairEq i j hne k hki hkj) pol

theorem pairEqLit_def {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) :
    pairEqLit i j hne k hki hkj pol = cnfLit (.pairEq i j hne k hki hkj) pol := by
  unfold pairEqLit; rfl

@[simp, grind =] theorem eval_pairEqLit {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    (pairEqLit i j hne k hki hkj pol).eval a =
      (a (cnfVarEquiv m w (.pairEq i j hne k hki hkj)) == pol) := by
  rw [pairEqLit_def, eval_cnfLit]

end VariablesAndSupports

section AdmissibleCnfClauses

/-- Pair-reconciliation 3-clause `(S_{i,j}^k ∨ S_i^k ∨ S_j^k)` (`pol = true`) or
`(S_{i,j}^k ∨ ¬S_i^k ∨ ¬S_j^k)` (`pol = false`). -/
noncomputable def pairClause {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) :
    Finset (BooleanFunction.Literal (Fintype.card (CnfVar m w))) :=
  {pairEqLit i j hne k hki hkj true, singleLit i k hki pol, singleLit j k hkj pol}

theorem pairClause_def {m w : ℕ} (i j : SuppIdx m w) (hne : i ≠ j) (k : Fin m)
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) : pairClause i j hne k hki hkj pol =
      {pairEqLit i j hne k hki hkj true, singleLit i k hki pol, singleLit j k hkj pol} := by
  unfold pairClause; rfl

/-- Pair-reconciliation clauses for every `i ≠ j` and `k ∈ i.1 ∩ j.1`. -/
noncomputable def pairClauses (m w : ℕ) : CnfFormula (Fintype.card (CnfVar m w)) :=
  (Finset.univ : Finset (SuppIdx m w)).biUnion fun i ↦
    (Finset.univ : Finset (SuppIdx m w)).biUnion fun j ↦
      if hne : i ≠ j then (i.1 ∩ j.1).attach.biUnion fun k ↦
        let hk := Finset.mem_inter.mp k.2
        {pairClause i j hne k.1 hk.1 hk.2 true, pairClause i j hne k.1 hk.1 hk.2 false}
      else ∅

theorem pairClauses_def (m w : ℕ) :
    pairClauses m w = (Finset.univ : Finset (SuppIdx m w)).biUnion fun i ↦
      (Finset.univ : Finset (SuppIdx m w)).biUnion fun j ↦
        if hne : i ≠ j then (i.1 ∩ j.1).attach.biUnion fun k ↦
          let hk := Finset.mem_inter.mp k.2
          {pairClause i j hne k.1 hk.1 hk.2 true, pairClause i j hne k.1 hk.1 hk.2 false}
        else ∅ := by unfold pairClauses; rfl

private lemma mem_pairClauses {m w : ℕ} {i j : SuppIdx m w} (hne : i ≠ j) {k : Fin m}
    (hki : k ∈ i.1) (hkj : k ∈ j.1) (pol : Bool) :
    pairClause i j hne k hki hkj pol ∈ pairClauses m w := by
  rw [pairClauses_def]
  refine Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩⟩
  split_ifs
  refine Finset.mem_biUnion.mpr
    ⟨⟨k, Finset.mem_inter.mpr ⟨hki, hkj⟩⟩, Finset.mem_attach _ _, ?_⟩
  cases pol <;> simp

/-- Predicate stating that no coordinate `k : Fin m` belongs to exactly one of `s₁, s₂, s₃`. -/
def NoUniqueCoord {m : ℕ} (s₁ s₂ s₃ : Finset (Fin m)) : Prop :=
  ∀ k : Fin m, ¬ ((k ∈ s₁ ∧ k ∉ s₂ ∧ k ∉ s₃) ∨
    (k ∉ s₁ ∧ k ∈ s₂ ∧ k ∉ s₃) ∨ (k ∉ s₁ ∧ k ∉ s₂ ∧ k ∈ s₃))

theorem noUniqueCoord_def {m : ℕ} (s₁ s₂ s₃ : Finset (Fin m)) :
    NoUniqueCoord s₁ s₂ s₃ = (∀ k : Fin m, ¬ ((k ∈ s₁ ∧ k ∉ s₂ ∧ k ∉ s₃) ∨
      (k ∉ s₁ ∧ k ∈ s₂ ∧ k ∉ s₃) ∨ (k ∉ s₁ ∧ k ∉ s₂ ∧ k ∈ s₃))) := by
  unfold NoUniqueCoord; rfl

@[simp, grind =] theorem noUniqueCoord_iff {m : ℕ} {s₁ s₂ s₃ : Finset (Fin m)} :
    NoUniqueCoord s₁ s₂ s₃ ↔ ∀ k : Fin m, ¬ ((k ∈ s₁ ∧ k ∉ s₂ ∧ k ∉ s₃) ∨
      (k ∉ s₁ ∧ k ∈ s₂ ∧ k ∉ s₃) ∨ (k ∉ s₁ ∧ k ∉ s₂ ∧ k ∈ s₃)) := Iff.rfl

instance instDecidableNoUniqueCoord {m : ℕ} (s₁ s₂ s₃ : Finset (Fin m)) :
    Decidable (NoUniqueCoord s₁ s₂ s₃) := decidable_of_iff' _ noUniqueCoord_iff

/-- Negated pair-equality literals `¬ S_{i,j}^k` over coordinates `k ∈ (i ∩ j) \ l`. -/
noncomputable def tripleDiffLits {m w : ℕ} (i j l : SuppIdx m w) (hij : i ≠ j) :
    Finset (BooleanFunction.Literal (Fintype.card (CnfVar m w))) :=
  ((i.1 ∩ j.1) \ l.1).attach.image fun k ↦
    let hk := Finset.mem_inter.mp (Finset.mem_sdiff.mp k.2).1
    pairEqLit i j hij k.1 hk.1 hk.2 false

theorem tripleDiffLits_def {m w : ℕ} (i j l : SuppIdx m w) (hij : i ≠ j) :
    tripleDiffLits i j l hij = ((i.1 ∩ j.1) \ l.1).attach.image fun k ↦
      let hk := Finset.mem_inter.mp (Finset.mem_sdiff.mp k.2).1
      pairEqLit i j hij k.1 hk.1 hk.2 false := by unfold tripleDiffLits; rfl

private lemma mem_tripleDiffLits_iff {m w : ℕ} {i j l : SuppIdx m w} {hij : i ≠ j}
    {lit : BooleanFunction.Literal (Fintype.card (CnfVar m w))} :
    lit ∈ tripleDiffLits i j l hij ↔
      ∃ k hki hkj, k ∉ l.1 ∧ lit = pairEqLit i j hij k hki hkj false := by
  rw [tripleDiffLits_def]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_sdiff,
    Finset.mem_inter]
  exact ⟨fun ⟨k, ⟨⟨hki, hkj⟩, hkl⟩, h⟩ ↦ ⟨k, hki, hkj, hkl, h.symm⟩,
    fun ⟨k, hki, hkj, hkl, h⟩ ↦ ⟨k, ⟨⟨hki, hkj⟩, hkl⟩, h.symm⟩⟩

/-- Single triple-condition clause on pairwise distinct supports `(i, j, l)`. -/
noncomputable def tripleClause {m w : ℕ} (i j l : SuppIdx m w)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    Finset (BooleanFunction.Literal (Fintype.card (CnfVar m w))) :=
  tripleDiffLits i j l hij ∪ (tripleDiffLits i l j hil ∪ tripleDiffLits j l i hjl)

theorem tripleClause_def {m w : ℕ} (i j l : SuppIdx m w)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    tripleClause i j l hij hjl hil =
      tripleDiffLits i j l hij ∪ (tripleDiffLits i l j hil ∪ tripleDiffLits j l i hjl) := by
  unfold tripleClause; rfl

/-- Triple-condition clauses for pairwise distinct triples `(i, j, l)` with
`NoUniqueCoord i.1 j.1 l.1`. -/
noncomputable def tripleClauses (m w : ℕ) : CnfFormula (Fintype.card (CnfVar m w)) :=
  (Finset.univ : Finset {t : SuppIdx m w × SuppIdx m w × SuppIdx m w //
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      NoUniqueCoord t.1.1 t.2.1.1 t.2.2.1}).image fun t ↦
    tripleClause t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1

theorem tripleClauses_def (m w : ℕ) :
    tripleClauses m w = (Finset.univ : Finset {t : SuppIdx m w × SuppIdx m w × SuppIdx m w //
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
        NoUniqueCoord t.1.1 t.2.1.1 t.2.2.1}).image fun t ↦
      tripleClause t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2.1 t.2.2.2.1 := by unfold tripleClauses; rfl

private lemma mem_tripleClauses {m w : ℕ} {i j l : SuppIdx m w}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hnu : NoUniqueCoord i.1 j.1 l.1) :
    tripleClause i j l hij hjl hil ∈ tripleClauses m w := by
  rw [tripleClauses_def]
  exact Finset.mem_image.mpr ⟨⟨(i, j, l), hij, hjl, hil, hnu⟩, Finset.mem_univ _, rfl⟩

/-- Complete Section 5.1 CNF formula encoding existence of a constant-weight admissible set
`I(m, w)`. -/
noncomputable def admissibleCnf (m w : ℕ) : CnfFormula (Fintype.card (CnfVar m w)) :=
  pairClauses m w ∪ tripleClauses m w

theorem admissibleCnf_def (m w : ℕ) :
    admissibleCnf m w = pairClauses m w ∪ tripleClauses m w := by unfold admissibleCnf; rfl

end AdmissibleCnfClauses

section DecodingAndEquisatisfiability

/-- Decodes a ternary vector `Fin m → Fin 3` for support `i` from a Boolean assignment `a`. -/
noncomputable def decodeVec {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) (k : Fin m) : Fin 3 :=
  if hk : k ∈ i.1 then if a (cnfVarEquiv m w (.single i k hk)) then 1 else 2 else 0

theorem decodeVec_def {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool) (i : SuppIdx m w) :
    decodeVec a i = fun k ↦
      if hk : k ∈ i.1 then if a (cnfVarEquiv m w (.single i k hk)) then 1 else 2 else 0 := by
  unfold decodeVec; rfl

@[simp, grind =] theorem decodeVec_apply_of_mem {m w : ℕ}
    (a : Fin (Fintype.card (CnfVar m w)) → Bool) (i : SuppIdx m w) {k : Fin m} (hk : k ∈ i.1) :
    decodeVec a i k = if a (cnfVarEquiv m w (.single i k hk)) then 1 else 2 := by
  rw [decodeVec_def]; simp [hk]

@[simp, grind =] theorem decodeVec_apply_of_notMem {m w : ℕ}
    (a : Fin (Fintype.card (CnfVar m w)) → Bool) (i : SuppIdx m w) {k : Fin m} (hk : k ∉ i.1) :
    decodeVec a i k = 0 := by rw [decodeVec_def]; simp [hk]

@[simp] theorem decodeVec_eq_zero_iff {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) (k : Fin m) : decodeVec a i k = 0 ↔ k ∉ i.1 := by
  by_cases hk : k ∈ i.1
  · rw [decodeVec_apply_of_mem a i hk]; cases a (cnfVarEquiv m w (.single i k hk)) <;> simp [hk]
  · simp [hk]

theorem decodeVec_ne_zero_iff {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) (k : Fin m) : decodeVec a i k ≠ 0 ↔ k ∈ i.1 := by simp

theorem decodeVec_eq_one_iff {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) {k : Fin m} (hk : k ∈ i.1) :
    decodeVec a i k = 1 ↔ a (cnfVarEquiv m w (.single i k hk)) = true := by
  rw [decodeVec_apply_of_mem a i hk]; cases a (cnfVarEquiv m w (.single i k hk)) <;> decide

theorem decodeVec_eq_two_iff {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) {k : Fin m} (hk : k ∈ i.1) :
    decodeVec a i k = 2 ↔ a (cnfVarEquiv m w (.single i k hk)) = false := by
  rw [decodeVec_apply_of_mem a i hk]; cases a (cnfVarEquiv m w (.single i k hk)) <;> decide

theorem decodeVec_injective {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    Function.Injective (decodeVec a) := by
  intro i j hij; apply Subtype.ext; ext k
  rw [← decodeVec_ne_zero_iff a i k, ← decodeVec_ne_zero_iff a j k, hij]

/-- Explicit decoding of `a` into a `Finset (Fin m → Fin 3)` of size `m.choose w`, weight `w`. -/
noncomputable def decodeAssignment {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    Finset (Fin m → Fin 3) := (Finset.univ : Finset (SuppIdx m w)).image (decodeVec a)

theorem decodeAssignment_def {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    decodeAssignment a = (Finset.univ : Finset (SuppIdx m w)).image (decodeVec a) := by
  unfold decodeAssignment; rfl

@[simp, grind =] theorem mem_decodeAssignment_iff {m w : ℕ}
    {a : Fin (Fintype.card (CnfVar m w)) → Bool} {s : Fin m → Fin 3} :
    s ∈ decodeAssignment a ↔ ∃ i : SuppIdx m w, decodeVec a i = s := by
  rw [decodeAssignment_def]; simp

theorem card_decodeAssignment {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    (decodeAssignment a).card = m.choose w := by
  rw [decodeAssignment_def, Finset.card_image_of_injective _ (decodeVec_injective a),
    Finset.card_univ, card_suppIdx]

theorem ternaryWeight_decodeVec {m w : ℕ} (a : Fin (Fintype.card (CnfVar m w)) → Bool)
    (i : SuppIdx m w) : Finset.ternaryWeight (decodeVec a i) = w := by
  rw [Finset.ternaryWeight_def]
  have hfilt : (Finset.univ.filter fun k : Fin m ↦ decodeVec a i k ≠ 0) = i.1 := by ext k; simp
  rw [hfilt, i.2]

private lemma exists_mem_sdiff_of_ne_card {m w : ℕ} {i j : SuppIdx m w} (hne : i ≠ j) :
    ∃ k : Fin m, k ∈ i.1 ∧ k ∉ j.1 := by
  by_contra h; push Not at h
  exact hne (Subtype.ext
    (Finset.eq_of_subset_of_card_le (fun k hk ↦ h k hk) (by rw [i.2, j.2])))

private lemma decodeVec_ne_of_pairEq_false {m w : ℕ}
    {a : Fin (Fintype.card (CnfVar m w)) → Bool}
    (hp : ∀ C ∈ pairClauses m w, BooleanFunction.evalClause C a = true)
    {i j : SuppIdx m w} (hne : i ≠ j) {k : Fin m} (hki : k ∈ i.1) (hkj : k ∈ j.1)
    (hpair : a (cnfVarEquiv m w (.pairEq i j hne k hki hkj)) = false) :
    decodeVec a i k ≠ decodeVec a j k := by
  have hpos := hp _ (mem_pairClauses hne hki hkj true)
  have hneg := hp _ (mem_pairClauses hne hki hkj false)
  simp only [pairClause_def, BooleanFunction.evalClause_eq_true_iff, Finset.mem_insert,
    Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, eval_pairEqLit, eval_singleLit,
    beq_iff_eq, hpair, Bool.false_eq_true, false_or] at hpos hneg
  rw [decodeVec_apply_of_mem a i hki, decodeVec_apply_of_mem a j hkj]
  cases hi : a (cnfVarEquiv m w (.single i k hki)) <;>
    cases hj : a (cnfVarEquiv m w (.single j k hkj)) <;> simp_all

/-- Soundness: any satisfying assignment of `admissibleCnf m w` decodes to an `I(m, w)` set. -/
theorem isConstWeightAdmissible_decodeAssignment {m w : ℕ}
    {a : Fin (Fintype.card (CnfVar m w)) → Bool}
    (ha : evalCnf (admissibleCnf m w) a = true) :
    Finset.IsConstWeightAdmissible m w (decodeAssignment a) := by
  rw [admissibleCnf_def, evalCnf_union, Bool.and_eq_true, evalCnf_eq_true_iff,
    evalCnf_eq_true_iff] at ha
  rcases ha with ⟨hp, ht⟩
  refine ⟨⟨?_, ?_⟩, card_decodeAssignment a, ?_⟩
  · intro s hs s' hs' hne
    rw [mem_decodeAssignment_iff] at hs hs'; rcases hs with ⟨i, rfl⟩; rcases hs' with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hne (congrArg (decodeVec a) h)
    obtain ⟨k₁, hk1i, hk1j⟩ := exists_mem_sdiff_of_ne_card hij.symm
    obtain ⟨k₂, hk2i, hk2j⟩ := exists_mem_sdiff_of_ne_card hij
    exact ⟨⟨k₁, (decodeVec_eq_zero_iff a i k₁).mpr hk1j, (decodeVec_ne_zero_iff a j k₁).mpr hk1i⟩,
      ⟨k₂, (decodeVec_ne_zero_iff a i k₂).mpr hk2i, (decodeVec_eq_zero_iff a j k₂).mpr hk2j⟩⟩
  · intro s₁ hs₁ s₂ hs₂ s₃ hs₃ h12 h23 h13
    rw [mem_decodeAssignment_iff] at hs₁ hs₂ hs₃
    rcases hs₁ with ⟨i, rfl⟩; rcases hs₂ with ⟨j, rfl⟩; rcases hs₃ with ⟨l, rfl⟩
    have hij : i ≠ j := fun h ↦ h12 (congrArg (decodeVec a) h)
    have hjl : j ≠ l := fun h ↦ h23 (congrArg (decodeVec a) h)
    have hil : i ≠ l := fun h ↦ h13 (congrArg (decodeVec a) h)
    by_cases hnu : NoUniqueCoord i.1 j.1 l.1
    · obtain ⟨lit, hlit, heval⟩ :=
        BooleanFunction.evalClause_eq_true_iff.mp (ht _ (mem_tripleClauses hij hjl hil hnu))
      rw [tripleClause_def, Finset.mem_union, Finset.mem_union, mem_tripleDiffLits_iff,
        mem_tripleDiffLits_iff, mem_tripleDiffLits_iff] at hlit
      rcases hlit with ⟨k, hki, hkj, hkl, rfl⟩ | ⟨k, hki, hkl, hkj, rfl⟩ |
          ⟨k, hkj, hkl, hki, rfl⟩ <;> rw [eval_pairEqLit, beq_iff_eq] at heval
      · exact ⟨k, Or.inr (Or.inr (Or.inr ⟨decodeVec_ne_of_pairEq_false hp hij hki hkj heval,
          by rw [decodeVec_apply_of_notMem a l hkl]; exact (decodeVec_ne_zero_iff a j k).mpr hkj,
          by rw [decodeVec_apply_of_notMem a l hkl]
             exact (decodeVec_ne_zero_iff a i k).mpr hki⟩))⟩
      · exact ⟨k, Or.inr (Or.inr (Or.inr
          ⟨by rw [decodeVec_apply_of_notMem a j hkj]; exact (decodeVec_ne_zero_iff a i k).mpr hki,
           by rw [decodeVec_apply_of_notMem a j hkj]
              exact ((decodeVec_ne_zero_iff a l k).mpr hkl).symm,
           decodeVec_ne_of_pairEq_false hp hil hki hkl heval⟩))⟩
      · exact ⟨k, Or.inr (Or.inr (Or.inr
          ⟨by rw [decodeVec_apply_of_notMem a i hki]
              exact ((decodeVec_ne_zero_iff a j k).mpr hkj).symm,
           decodeVec_ne_of_pairEq_false hp hjl hkj hkl heval,
           by rw [decodeVec_apply_of_notMem a i hki]
              exact ((decodeVec_ne_zero_iff a l k).mpr hkl).symm⟩))⟩
    · rw [noUniqueCoord_iff] at hnu; push Not at hnu
      rcases hnu with ⟨k, ⟨hki, hkj, hkl⟩ | ⟨hki, hkj, hkl⟩ | ⟨hki, hkj, hkl⟩⟩
      · exact ⟨k, Or.inr (Or.inr (Or.inl ⟨(decodeVec_ne_zero_iff a i k).mpr hki,
          (decodeVec_eq_zero_iff a j k).mpr hkj, (decodeVec_eq_zero_iff a l k).mpr hkl⟩))⟩
      · exact ⟨k, Or.inr (Or.inl ⟨(decodeVec_eq_zero_iff a i k).mpr hki,
          (decodeVec_ne_zero_iff a j k).mpr hkj, (decodeVec_eq_zero_iff a l k).mpr hkl⟩)⟩
      · exact ⟨k, Or.inl ⟨(decodeVec_eq_zero_iff a i k).mpr hki,
          (decodeVec_eq_zero_iff a j k).mpr hkj, (decodeVec_ne_zero_iff a l k).mpr hkl⟩⟩
  · intro s hs; rw [mem_decodeAssignment_iff] at hs; rcases hs with ⟨i, rfl⟩
    exact ternaryWeight_decodeVec a i

private lemma supp_eq_of_isConstWeightAdmissible {m w : ℕ} {S : Finset (Fin m → Fin 3)}
    (hS : Finset.IsConstWeightAdmissible m w S) (i : SuppIdx m w) :
    ∃ s ∈ S, (Finset.univ.filter fun k : Fin m ↦ s k ≠ 0) = i.1 := by
  let f : {s : Fin m → Fin 3 // s ∈ S} → SuppIdx m w := fun ⟨s, hs⟩ ↦
    ⟨Finset.univ.filter fun k : Fin m ↦ s k ≠ 0,
      by have hw := hS.2.2 s hs; rwa [Finset.ternaryWeight_def] at hw⟩
  have hf_inj : Function.Injective f := by
    intro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq; by_contra hne
    obtain ⟨⟨k, hk1, hk2⟩, _⟩ := hS.1.1 s₁ hs₁ s₂ hs₂ (fun h ↦ hne (Subtype.ext h))
    have hmem : k ∈ (f ⟨s₂, hs₂⟩).1 := by simp [f, hk2]
    rw [← congrArg Subtype.val heq] at hmem; simp [f, hk1] at hmem
  have hcard : Fintype.card {s : Fin m → Fin 3 // s ∈ S} = Fintype.card (SuppIdx m w) := by
    rw [Fintype.card_coe, hS.2.1, card_suppIdx]
  obtain ⟨⟨s, hs⟩, hfs⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩).2 i
  exact ⟨s, hs, congrArg Subtype.val hfs⟩

private lemma fin3_eq_one_or_two {x : Fin 3} (hx : x ≠ 0) : x = 1 ∨ x = 2 := by
  match x with | 0 => exact absurd rfl hx | 1 => exact Or.inl rfl | 2 => exact Or.inr rfl

private lemma not_isGoodTriple_of_all_ne_zero {a b c : Fin 3}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : ¬ Ternary.IsGoodTriple a b c := by
  rcases fin3_eq_one_or_two ha with rfl | rfl <;>
    rcases fin3_eq_one_or_two hb with rfl | rfl <;>
    rcases fin3_eq_one_or_two hc with rfl | rfl <;> decide

private lemma isGoodTriple_ne {a b c : Fin 3} (hg : Ternary.IsGoodTriple a b c) :
    (a ≠ 0 → b ≠ 0 → a ≠ b) ∧ (a ≠ 0 → c ≠ 0 → a ≠ c) ∧ (b ≠ 0 → c ≠ 0 → b ≠ c) := by
  rcases hg with ⟨h1, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨_, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    refine ⟨?_, ?_, ?_⟩ <;> simp_all

/-- Completeness: every `I(m, w)` set induces a satisfying assignment of `admissibleCnf m w`. -/
theorem isSatisfiable_admissibleCnf_of_isConstWeightAdmissible {m w : ℕ}
    {S : Finset (Fin m → Fin 3)} (hS : Finset.IsConstWeightAdmissible m w S) :
    IsSatisfiable (admissibleCnf m w) := by
  classical
  choose vec hvec_mem hvec_supp using supp_eq_of_isConstWeightAdmissible hS
  have hvec_nz : ∀ i k, vec i k ≠ 0 ↔ k ∈ i.1 := fun i k ↦ by rw [← hvec_supp i]; simp
  have hvec_inj : Function.Injective vec := fun i j hij ↦
    Subtype.ext (by rw [← hvec_supp i, ← hvec_supp j, hij])
  let assignVar : CnfVar m w → Bool
    | .single i k _ => decide (vec i k = 1)
    | .pairEq i j _ k _ _ => decide (vec i k = vec j k)
  let a : Fin (Fintype.card (CnfVar m w)) → Bool := fun idx ↦
    assignVar ((cnfVarEquiv m w).symm idx)
  have ha_eval : ∀ v, a (cnfVarEquiv m w v) = assignVar v := fun v ↦ by simp [a]
  refine ⟨a, ?_⟩
  rw [admissibleCnf_def, evalCnf_union, Bool.and_eq_true, evalCnf_eq_true_iff,
    evalCnf_eq_true_iff]
  constructor
  · intro C hC; rw [pairClauses_def] at hC
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hC
    rcases hC with ⟨i, j, hC⟩; split_ifs at hC with hne
    · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with ⟨k, ⟨hki, hkj⟩, rfl | rfl⟩ <;>
      · simp only [pairClause_def, BooleanFunction.evalClause_eq_true_iff, Finset.mem_insert,
          Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, eval_pairEqLit, eval_singleLit,
          ha_eval, beq_iff_eq]
        rcases fin3_eq_one_or_two ((hvec_nz i k).mpr hki) with hi | hi <;>
          rcases fin3_eq_one_or_two ((hvec_nz j k).mpr hkj) with hj | hj <;>
          simp [assignVar, hi, hj]
    · simp at hC
  · intro C hC; rw [tripleClauses_def, Finset.mem_image] at hC
    rcases hC with ⟨⟨⟨i, j, l⟩, hij, hjl, hil, hnu⟩, _, rfl⟩
    obtain ⟨k, hgood⟩ := hS.1.2 _ (hvec_mem i) _ (hvec_mem j) _ (hvec_mem l)
      (fun h ↦ hij (hvec_inj h)) (fun h ↦ hjl (hvec_inj h)) (fun h ↦ hil (hvec_inj h))
    have hk_not := (noUniqueCoord_iff.mp hnu) k
    rw [BooleanFunction.evalClause_eq_true_iff]
    by_cases hki : k ∈ i.1 <;> by_cases hkj : k ∈ j.1 <;> by_cases hkl : k ∈ l.1
    · exact absurd hgood (not_isGoodTriple_of_all_ne_zero
        ((hvec_nz i k).mpr hki) ((hvec_nz j k).mpr hkj) ((hvec_nz l k).mpr hkl))
    · have hne := (isGoodTriple_ne hgood).1 ((hvec_nz i k).mpr hki) ((hvec_nz j k).mpr hkj)
      exact ⟨pairEqLit i j hij k hki hkj false,
        (by rw [tripleClause_def, Finset.mem_union]
            exact Or.inl (mem_tripleDiffLits_iff.mpr ⟨k, hki, hkj, hkl, rfl⟩)),
        by simp [ha_eval, assignVar, hne]⟩
    · have hne := (isGoodTriple_ne hgood).2.1 ((hvec_nz i k).mpr hki) ((hvec_nz l k).mpr hkl)
      exact ⟨pairEqLit i l hil k hki hkl false,
        (by rw [tripleClause_def, Finset.mem_union, Finset.mem_union]
            exact Or.inr (Or.inl (mem_tripleDiffLits_iff.mpr ⟨k, hki, hkl, hkj, rfl⟩))),
        by simp [ha_eval, assignVar, hne]⟩
    · exact absurd (Or.inl ⟨hki, hkj, hkl⟩) hk_not
    · have hne := (isGoodTriple_ne hgood).2.2 ((hvec_nz j k).mpr hkj) ((hvec_nz l k).mpr hkl)
      exact ⟨pairEqLit j l hjl k hkj hkl false,
        (by rw [tripleClause_def, Finset.mem_union, Finset.mem_union]
            exact Or.inr (Or.inr (mem_tripleDiffLits_iff.mpr ⟨k, hkj, hkl, hki, rfl⟩))),
        by simp [ha_eval, assignVar, hne]⟩
    · exact absurd (Or.inr (Or.inl ⟨hki, hkj, hkl⟩)) hk_not
    · exact absurd (Or.inr (Or.inr ⟨hki, hkj, hkl⟩)) hk_not
    · exact absurd hgood (by
        rw [not_not.mp ((hvec_nz i k).not.mpr hki), not_not.mp ((hvec_nz j k).not.mpr hkj),
          not_not.mp ((hvec_nz l k).not.mpr hkl)]; decide)

/-- Equisatisfiability: `admissibleCnf m w` is satisfiable iff `I(m, w)` exists. -/
theorem admissibleCnf_equisatisfiable (m w : ℕ) :
    IsSatisfiable (admissibleCnf m w) ↔
      ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨decodeAssignment a, isConstWeightAdmissible_decodeAssignment ha⟩,
   fun ⟨_, hS⟩ ↦ isSatisfiable_admissibleCnf_of_isConstWeightAdmissible hS⟩

end DecodingAndEquisatisfiability

section HeuristicConstraints

/-- The `r`-th nonzero coordinate (in increasing order) of a support `i : SuppIdx m w`. -/
def nthNonzeroCoord {m w : ℕ} (i : SuppIdx m w) (r : Fin w) : Fin m := i.1.orderEmbOfFin i.2 r

theorem nthNonzeroCoord_def {m w : ℕ} (i : SuppIdx m w) :
    nthNonzeroCoord i = i.1.orderEmbOfFin i.2 := by unfold nthNonzeroCoord; rfl

theorem nthNonzeroCoord_mem {m w : ℕ} (i : SuppIdx m w) (r : Fin w) :
    nthNonzeroCoord i r ∈ i.1 := by
  rw [nthNonzeroCoord_def]; exact Finset.orderEmbOfFin_mem i.1 i.2 r

theorem strictMono_nthNonzeroCoord {m w : ℕ} (i : SuppIdx m w) :
    StrictMono (nthNonzeroCoord i) := by
  rw [nthNonzeroCoord_def]; exact (i.1.orderEmbOfFin i.2).strictMono

/-- Literal on `S_i^k` at the `r`-th nonzero coordinate of `i`. -/
noncomputable def nthNonzeroLit {m w : ℕ} (i : SuppIdx m w) (r : Fin w) (pol : Bool) :
    BooleanFunction.Literal (Fintype.card (CnfVar m w)) :=
  singleLit i (nthNonzeroCoord i r) (nthNonzeroCoord_mem i r) pol

theorem nthNonzeroLit_def {m w : ℕ} (i : SuppIdx m w) (r : Fin w) (pol : Bool) :
    nthNonzeroLit i r pol = singleLit i (nthNonzeroCoord i r) (nthNonzeroCoord_mem i r) pol := by
  unfold nthNonzeroLit; rfl

@[simp, grind =] theorem eval_nthNonzeroLit {m w : ℕ} (i : SuppIdx m w) (r : Fin w) (pol : Bool)
    (a : Fin (Fintype.card (CnfVar m w)) → Bool) :
    (nthNonzeroLit i r pol).eval a =
      (a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r) (nthNonzeroCoord_mem i r))) == pol) :=
  by rw [nthNonzeroLit_def, eval_singleLit]

/-- Clause pair forcing nonzero positions `r₁` and `r₂` of support `i` to differ. -/
noncomputable def twoDiffPairClauses {m w : ℕ} (i : SuppIdx m w) (r₁ r₂ : Fin w) :
    CnfFormula (Fintype.card (CnfVar m w)) :=
  {{nthNonzeroLit i r₁ true, nthNonzeroLit i r₂ true},
   {nthNonzeroLit i r₁ false, nthNonzeroLit i r₂ false}}

theorem twoDiffPairClauses_def {m w : ℕ} (i : SuppIdx m w) (r₁ r₂ : Fin w) :
    twoDiffPairClauses i r₁ r₂ = {{nthNonzeroLit i r₁ true, nthNonzeroLit i r₂ true},
      {nthNonzeroLit i r₁ false, nthNonzeroLit i r₂ false}} := by unfold twoDiffPairClauses; rfl

/-- Clause pair forcing nonzero positions `r₁, r₂, r₃` to contain both `1` and `2`. -/
noncomputable def threeMixedClauses {m w : ℕ} (i : SuppIdx m w) (r₁ r₂ r₃ : Fin w) :
    CnfFormula (Fintype.card (CnfVar m w)) :=
  {{nthNonzeroLit i r₁ true, nthNonzeroLit i r₂ true, nthNonzeroLit i r₃ true},
   {nthNonzeroLit i r₁ false, nthNonzeroLit i r₂ false, nthNonzeroLit i r₃ false}}

theorem threeMixedClauses_def {m w : ℕ} (i : SuppIdx m w) (r₁ r₂ r₃ : Fin w) :
    threeMixedClauses i r₁ r₂ r₃ =
      {{nthNonzeroLit i r₁ true, nthNonzeroLit i r₂ true, nthNonzeroLit i r₃ true},
       {nthNonzeroLit i r₁ false, nthNonzeroLit i r₂ false, nthNonzeroLit i r₃ false}} := by
  unfold threeMixedClauses; rfl

/-- Section 5.2.1 heuristic clauses for `I(11, 7)`: first 2 nonzeros differ; positions `3..5`
have both `1` and `2`; position `2` in `0..6` is `1`; position `3` in `0..6` is `2`. -/
noncomputable def heuristicClauses11_7 : CnfFormula (Fintype.card (CnfVar 11 7)) :=
  (Finset.univ : Finset (SuppIdx 11 7)).biUnion fun i ↦
    twoDiffPairClauses i 0 1 ∪ threeMixedClauses i 3 4 5 ∪
    (if (nthNonzeroCoord i 2).1 < 7 then {{nthNonzeroLit i 2 true}} else ∅) ∪
    (if (nthNonzeroCoord i 3).1 < 7 then {{nthNonzeroLit i 3 false}} else ∅)

theorem heuristicClauses11_7_def :
    heuristicClauses11_7 = (Finset.univ : Finset (SuppIdx 11 7)).biUnion fun i ↦
      twoDiffPairClauses i 0 1 ∪ threeMixedClauses i 3 4 5 ∪
      (if (nthNonzeroCoord i 2).1 < 7 then {{nthNonzeroLit i 2 true}} else ∅) ∪
      (if (nthNonzeroCoord i 3).1 < 7 then {{nthNonzeroLit i 3 false}} else ∅) := by
  unfold heuristicClauses11_7; rfl

/-- Section 5.2.2 heuristic clauses for `I(11, 6)`: first 2 nonzeros differ, final 3 nonzeros
contain both `1` and `2`, and position `2` in coordinates `0..6` is `1`. -/
noncomputable def heuristicClauses11_6 : CnfFormula (Fintype.card (CnfVar 11 6)) :=
  (Finset.univ : Finset (SuppIdx 11 6)).biUnion fun i ↦
    twoDiffPairClauses i 0 1 ∪ threeMixedClauses i 3 4 5 ∪
    (if (nthNonzeroCoord i 2).1 < 7 then {{nthNonzeroLit i 2 true}} else ∅)

theorem heuristicClauses11_6_def :
    heuristicClauses11_6 = (Finset.univ : Finset (SuppIdx 11 6)).biUnion fun i ↦
      twoDiffPairClauses i 0 1 ∪ threeMixedClauses i 3 4 5 ∪
      (if (nthNonzeroCoord i 2).1 < 7 then {{nthNonzeroLit i 2 true}} else ∅) := by
  unfold heuristicClauses11_6; rfl

/-- Section 5.2.3 heuristic clauses for `I(10, 6)`: positions `1`/`2` in `0..5` are `1`/`2`,
and no vector ends in `(2, 2)` at coordinates `(8, 9)`. -/
noncomputable def heuristicClauses10_6 : CnfFormula (Fintype.card (CnfVar 10 6)) :=
  (Finset.univ : Finset (SuppIdx 10 6)).biUnion fun i ↦
    (if (nthNonzeroCoord i 1).1 < 6 then {{nthNonzeroLit i 1 true}} else ∅) ∪
    (if (nthNonzeroCoord i 2).1 < 6 then {{nthNonzeroLit i 2 false}} else ∅) ∪
    (if h : (8 : Fin 10) ∈ i.1 ∧ (9 : Fin 10) ∈ i.1 then
      {{singleLit i 8 h.1 true, singleLit i 9 h.2 true}} else ∅)

theorem heuristicClauses10_6_def :
    heuristicClauses10_6 = (Finset.univ : Finset (SuppIdx 10 6)).biUnion fun i ↦
      (if (nthNonzeroCoord i 1).1 < 6 then {{nthNonzeroLit i 1 true}} else ∅) ∪
      (if (nthNonzeroCoord i 2).1 < 6 then {{nthNonzeroLit i 2 false}} else ∅) ∪
      (if h : (8 : Fin 10) ∈ i.1 ∧ (9 : Fin 10) ∈ i.1 then
        {{singleLit i 8 h.1 true, singleLit i 9 h.2 true}} else ∅) := by
  unfold heuristicClauses10_6; rfl

private lemma evalCnf_biUnion_eq_true {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → CnfFormula n) (a : Fin n → Bool) :
    evalCnf (s.biUnion f) a = true ↔ ∀ x ∈ s, evalCnf (f x) a = true := by
  rw [evalCnf_eq_true_iff]
  simp only [Finset.mem_biUnion, forall_exists_index, and_imp, evalCnf_eq_true_iff]
  exact ⟨fun h x hx C hC ↦ h C x hx hC, fun h C x hx hC ↦ h x hx C hC⟩

private lemma evalCnf_twoDiffPairClauses_iff {m w : ℕ}
    {a : Fin (Fintype.card (CnfVar m w)) → Bool} {i : SuppIdx m w} {r₁ r₂ : Fin w} :
    evalCnf (twoDiffPairClauses i r₁ r₂) a = true ↔
      decodeVec a i (nthNonzeroCoord i r₁) ≠ decodeVec a i (nthNonzeroCoord i r₂) := by
  rw [twoDiffPairClauses_def, evalCnf_eq_true_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    BooleanFunction.evalClause_eq_true_iff, exists_eq_or_imp, exists_eq_left, eval_nthNonzeroLit,
    beq_iff_eq, decodeVec_apply_of_mem a i (nthNonzeroCoord_mem i r₁),
    decodeVec_apply_of_mem a i (nthNonzeroCoord_mem i r₂)]
  cases a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r₁) (nthNonzeroCoord_mem i r₁))) <;>
    cases a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r₂) (nthNonzeroCoord_mem i r₂))) <;>
    decide

private lemma evalCnf_threeMixedClauses_iff {m w : ℕ}
    {a : Fin (Fintype.card (CnfVar m w)) → Bool} {i : SuppIdx m w} {r₁ r₂ r₃ : Fin w} :
    evalCnf (threeMixedClauses i r₁ r₂ r₃) a = true ↔
      (decodeVec a i (nthNonzeroCoord i r₁) = 1 ∨ decodeVec a i (nthNonzeroCoord i r₂) = 1 ∨
       decodeVec a i (nthNonzeroCoord i r₃) = 1) ∧
      (decodeVec a i (nthNonzeroCoord i r₁) = 2 ∨ decodeVec a i (nthNonzeroCoord i r₂) = 2 ∨
       decodeVec a i (nthNonzeroCoord i r₃) = 2) := by
  rw [threeMixedClauses_def, evalCnf_eq_true_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    BooleanFunction.evalClause_eq_true_iff, exists_eq_or_imp, exists_eq_left, eval_nthNonzeroLit,
    beq_iff_eq, decodeVec_apply_of_mem a i (nthNonzeroCoord_mem i r₁),
    decodeVec_apply_of_mem a i (nthNonzeroCoord_mem i r₂),
    decodeVec_apply_of_mem a i (nthNonzeroCoord_mem i r₃)]
  cases a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r₁) (nthNonzeroCoord_mem i r₁))) <;>
    cases a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r₂) (nthNonzeroCoord_mem i r₂))) <;>
    cases a (cnfVarEquiv m w (.single i (nthNonzeroCoord i r₃) (nthNonzeroCoord_mem i r₃))) <;>
    decide

private lemma evalCnf_ite_nthNonzero_iff {m w : ℕ} (p : Prop) [Decidable p] (pol : Bool)
    {a : Fin (Fintype.card (CnfVar m w)) → Bool} {i : SuppIdx m w} {r : Fin w} :
    evalCnf (if p then {{nthNonzeroLit i r pol}} else ∅) a = true ↔
      (p → decodeVec a i (nthNonzeroCoord i r) = if pol = true then 1 else 2) := by
  by_cases hp : p
  · simp only [hp, ite_true, evalCnf_singleton, BooleanFunction.evalClause_eq_true_iff,
      Finset.mem_singleton, exists_eq_left, eval_nthNonzeroLit, beq_iff_eq, true_implies]
    cases pol <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (decodeVec_eq_two_iff a i (nthNonzeroCoord_mem i r)).symm
    · exact (decodeVec_eq_one_iff a i (nthNonzeroCoord_mem i r)).symm
  · simp [hp]

/-- Characterization of `heuristicClauses11_7` on decoded vectors. -/
theorem evalCnf_heuristicClauses11_7_iff {a : Fin (Fintype.card (CnfVar 11 7)) → Bool} :
    evalCnf heuristicClauses11_7 a = true ↔
      ∀ i : SuppIdx 11 7,
        decodeVec a i (nthNonzeroCoord i 0) ≠ decodeVec a i (nthNonzeroCoord i 1) ∧
        ((decodeVec a i (nthNonzeroCoord i 3) = 1 ∨ decodeVec a i (nthNonzeroCoord i 4) = 1 ∨
          decodeVec a i (nthNonzeroCoord i 5) = 1) ∧
         (decodeVec a i (nthNonzeroCoord i 3) = 2 ∨ decodeVec a i (nthNonzeroCoord i 4) = 2 ∨
          decodeVec a i (nthNonzeroCoord i 5) = 2)) ∧
        ((nthNonzeroCoord i 2).1 < 7 → decodeVec a i (nthNonzeroCoord i 2) = 1) ∧
        ((nthNonzeroCoord i 3).1 < 7 → decodeVec a i (nthNonzeroCoord i 3) = 2) := by
  simp only [heuristicClauses11_7_def, evalCnf_biUnion_eq_true, Finset.mem_univ, true_imp_iff,
    evalCnf_union, Bool.and_eq_true, evalCnf_twoDiffPairClauses_iff,
    evalCnf_threeMixedClauses_iff, evalCnf_ite_nthNonzero_iff, ite_true, Bool.false_eq_true,
    ite_false, and_assoc]

/-- Characterization of `heuristicClauses11_6` on decoded vectors. -/
theorem evalCnf_heuristicClauses11_6_iff {a : Fin (Fintype.card (CnfVar 11 6)) → Bool} :
    evalCnf heuristicClauses11_6 a = true ↔
      ∀ i : SuppIdx 11 6,
        decodeVec a i (nthNonzeroCoord i 0) ≠ decodeVec a i (nthNonzeroCoord i 1) ∧
        ((decodeVec a i (nthNonzeroCoord i 3) = 1 ∨ decodeVec a i (nthNonzeroCoord i 4) = 1 ∨
          decodeVec a i (nthNonzeroCoord i 5) = 1) ∧
         (decodeVec a i (nthNonzeroCoord i 3) = 2 ∨ decodeVec a i (nthNonzeroCoord i 4) = 2 ∨
          decodeVec a i (nthNonzeroCoord i 5) = 2)) ∧
        ((nthNonzeroCoord i 2).1 < 7 → decodeVec a i (nthNonzeroCoord i 2) = 1) := by
  simp only [heuristicClauses11_6_def, evalCnf_biUnion_eq_true, Finset.mem_univ, true_imp_iff,
    evalCnf_union, Bool.and_eq_true, evalCnf_twoDiffPairClauses_iff,
    evalCnf_threeMixedClauses_iff, evalCnf_ite_nthNonzero_iff, ite_true, and_assoc]

private lemma evalCnf_endNot22_iff {a : Fin (Fintype.card (CnfVar 10 6)) → Bool}
    {i : SuppIdx 10 6} :
    evalCnf (if h : (8 : Fin 10) ∈ i.1 ∧ (9 : Fin 10) ∈ i.1 then
      {{singleLit i 8 h.1 true, singleLit i 9 h.2 true}} else ∅) a = true ↔
      ¬ (decodeVec a i 8 = 2 ∧ decodeVec a i 9 = 2) := by
  split_ifs with hm
  · rw [evalCnf_singleton, BooleanFunction.evalClause_eq_true_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      eval_singleLit, beq_iff_eq, decodeVec_eq_two_iff a i hm.1, decodeVec_eq_two_iff a i hm.2]
    cases a (cnfVarEquiv 10 6 (.single i 8 hm.1)) <;>
      cases a (cnfVarEquiv 10 6 (.single i 9 hm.2)) <;> decide
  · rw [evalCnf_empty]; simp only [true_iff]; rintro ⟨h8, h9⟩
    exact hm ⟨(decodeVec_ne_zero_iff a i 8).mp (by rw [h8]; decide),
      (decodeVec_ne_zero_iff a i 9).mp (by rw [h9]; decide)⟩

/-- Characterization of `heuristicClauses10_6` on decoded vectors. -/
theorem evalCnf_heuristicClauses10_6_iff {a : Fin (Fintype.card (CnfVar 10 6)) → Bool} :
    evalCnf heuristicClauses10_6 a = true ↔
      ∀ i : SuppIdx 10 6,
        ((nthNonzeroCoord i 1).1 < 6 → decodeVec a i (nthNonzeroCoord i 1) = 1) ∧
        ((nthNonzeroCoord i 2).1 < 6 → decodeVec a i (nthNonzeroCoord i 2) = 2) ∧
        ¬ (decodeVec a i 8 = 2 ∧ decodeVec a i 9 = 2) := by
  simp only [heuristicClauses10_6_def, evalCnf_biUnion_eq_true, Finset.mem_univ, true_imp_iff,
    evalCnf_union, Bool.and_eq_true, evalCnf_ite_nthNonzero_iff, ite_true, Bool.false_eq_true,
    ite_false, evalCnf_endNot22_iff, and_assoc]

/-- Soundness of CNF extensions: any assignment satisfying `admissibleCnf m w ∪ E` decodes to an
`I(m, w)` constant-weight admissible set. -/
theorem soundness_cnf_extension {m w : ℕ} (E : CnfFormula (Fintype.card (CnfVar m w)))
    {a : Fin (Fintype.card (CnfVar m w)) → Bool}
    (ha : evalCnf (admissibleCnf m w ∪ E) a = true) :
    Finset.IsConstWeightAdmissible m w (decodeAssignment a) := by
  rw [evalCnf_union, Bool.and_eq_true] at ha; exact isConstWeightAdmissible_decodeAssignment ha.1

/-- Satisfiability of `admissibleCnf m w ∪ E` implies existence of an `I(m, w)` set. -/
theorem exists_constWeightAdmissible_of_isSatisfiable_extension {m w : ℕ}
    (E : CnfFormula (Fintype.card (CnfVar m w))) (hsat : IsSatisfiable (admissibleCnf m w ∪ E)) :
    ∃ S : Finset (Fin m → Fin 3), Finset.IsConstWeightAdmissible m w S :=
  let ⟨a, ha⟩ := hsat; ⟨decodeAssignment a, soundness_cnf_extension E ha⟩

end HeuristicConstraints

end Papers.arxiv_2209_10045
