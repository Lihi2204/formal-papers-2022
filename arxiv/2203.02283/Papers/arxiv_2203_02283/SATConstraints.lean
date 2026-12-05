module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Tan, "An attack on Zarankiewicz's
   problem through SAT solving", arXiv:2203.02283, https://arxiv.org/abs/2203.02283. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BooleanFunction.SequentialCounter
public import Mathlib.Logic.Relation
public import Papers.arxiv_2203_02283.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# SAT Encodings for Zarankiewicz's Problem (`arXiv:2203.02283`)

Formalizes the CNF encodings and unit-propagation properties from Section 3 of Jeremy Tan,
*An attack on Zarankiewicz's problem through SAT solving* (`arXiv:2203.02283`) under standard
Lean axioms: (1) minor-avoidance CNF, (2) unit propagation calculus, (3) Sinz's equality
sequential counter with soundness, parsimonious completeness, and both unit-propagation
properties, and (4) lexicographic comparison CNF with erratum counterexamples for the literal
formula and soundness/completeness/uniqueness of the sharp repair.
-/

public section

open BooleanFunction Finset Matrix

namespace Papers.arxiv_2203_02283

/-! ### 1. Basic Minor-Avoidance CNF Encoding -/

/-- Negative clause forbidding an all-one minor on row subset `R` and column subset `C`. -/
def minorClause {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d)
    (R : Finset (Fin m)) (C : Finset (Fin n)) : Finset (Literal d) :=
  (R ×ˢ C).image fun p ↦ Literal.mk (entryVar p.1 p.2) false

lemma minorClause_def {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d)
    (R : Finset (Fin m)) (C : Finset (Fin n)) :
    minorClause entryVar R C = (R ×ˢ C).image fun p ↦ Literal.mk (entryVar p.1 p.2) false := by
  unfold minorClause; rfl

lemma evalClause_minorClause_eq_true_iff {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d)
    (R : Finset (Fin m)) (C : Finset (Fin n)) (x : Fin d → Bool) :
    evalClause (minorClause entryVar R C) x = true ↔
      ∃ i ∈ R, ∃ j ∈ C, x (entryVar i j) = false := by
  rw [minorClause_def, evalClause_eq_true_iff]
  refine ⟨fun ⟨l, hl, he⟩ ↦ ?_, fun ⟨i, hi, j, hj, hfl⟩ ↦
    ⟨Literal.mk (entryVar i j) false,
      Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, rfl⟩, by simp [hfl]⟩⟩
  rcases Finset.mem_image.mp hl with ⟨⟨i, j⟩, hij, rfl⟩
  rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
  exact ⟨i, hi, j, hj, by simpa using he⟩

/-- Minor-avoidance CNF containing one negative clause for every `a × b` minor. -/
noncomputable def minorAvoidanceCNF {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d)
    (a b : ℕ) : CNF d :=
  ((Finset.univ : Finset (Fin m)).powersetCard a).toList.flatMap fun R ↦
    ((Finset.univ : Finset (Fin n)).powersetCard b).toList.map fun C ↦ minorClause entryVar R C

lemma minorAvoidanceCNF_def {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d) (a b : ℕ) :
    minorAvoidanceCNF entryVar a b =
      ((Finset.univ : Finset (Fin m)).powersetCard a).toList.flatMap fun R ↦
        ((Finset.univ : Finset (Fin n)).powersetCard b).toList.map fun C ↦
          minorClause entryVar R C := by unfold minorAvoidanceCNF; rfl

/-- An assignment satisfies `minorAvoidanceCNF` iff the induced matrix is `(a, b)`-admissible. -/
theorem evalCNF_minorAvoidanceCNF_iff {m n d : ℕ} (entryVar : Fin m → Fin n → Fin d)
    (a b : ℕ) (x : Fin d → Bool) :
    evalCNF (minorAvoidanceCNF entryVar a b) x = true ↔
      IsAdmissible a b (Matrix.of fun i j ↦ x (entryVar i j)) := by
  rw [minorAvoidanceCNF_def, evalCNF_flatMap, List.all_eq_true]
  simp only [evalCNF_map, List.all_eq_true, Finset.mem_toList, Finset.mem_powersetCard,
    Finset.subset_univ, true_and, evalClause_minorClause_eq_true_iff, isAdmissible_iff,
    Matrix.of_apply]
  exact ⟨fun h R C hR hC ↦ h R hR C hC, fun h R hR C hC ↦ h R C hR hC⟩

/-! ### 2. Unit Propagation Calculus on `BooleanFunction.CNF` -/

/-- A partial Boolean assignment on `d` variables. -/
abbrev PartialAssign (d : ℕ) : Type := Fin d → Option Bool

/-- A total assignment `x` extends `ρ` if it agrees with `ρ` on every assigned variable. -/
def Extends {d : ℕ} (ρ : PartialAssign d) (x : Fin d → Bool) : Prop :=
  ∀ (v : Fin d) (b : Bool), ρ v = some b → x v = b
lemma extends_def {d : ℕ} (ρ : PartialAssign d) (x : Fin d → Bool) :
    Extends ρ x = (∀ (v : Fin d) (b : Bool), ρ v = some b → x v = b) := by unfold Extends; rfl
@[simp] lemma extends_iff {d : ℕ} (ρ : PartialAssign d) (x : Fin d → Bool) :
    Extends ρ x ↔ ∀ (v : Fin d) (b : Bool), ρ v = some b → x v = b := by rw [extends_def]

/-- A clause `C` is falsified by `ρ` if every literal in `C` is assigned opposite polarity. -/
def ClauseFalsified {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d)) : Prop :=
  ∀ l ∈ C, ρ l.var = some (!l.polarity)
lemma clauseFalsified_def {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d)) :
    ClauseFalsified ρ C = (∀ l ∈ C, ρ l.var = some (!l.polarity)) := by unfold ClauseFalsified; rfl
@[simp] lemma clauseFalsified_iff {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d)) :
    ClauseFalsified ρ C ↔ ∀ l ∈ C, ρ l.var = some (!l.polarity) := by rw [clauseFalsified_def]

/-- A clause `C` is unit for `l` under `ρ` if `l ∈ C`, `l.var` is unassigned, and every other
literal in `C` is falsified by `ρ`. -/
def IsUnitClause {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d)) (l : Literal d) : Prop :=
  l ∈ C ∧ ρ l.var = none ∧ ∀ l' ∈ C, l' ≠ l → ρ l'.var = some (!l'.polarity)
lemma isUnitClause_def {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d)) (l : Literal d) :
    IsUnitClause ρ C l =
      (l ∈ C ∧ ρ l.var = none ∧ ∀ l' ∈ C, l' ≠ l → ρ l'.var = some (!l'.polarity)) := by
  unfold IsUnitClause; rfl
@[simp] lemma isUnitClause_iff {d : ℕ} (ρ : PartialAssign d) (C : Finset (Literal d))
    (l : Literal d) :
    IsUnitClause ρ C l ↔
      l ∈ C ∧ ρ l.var = none ∧ ∀ l' ∈ C, l' ≠ l → ρ l'.var = some (!l'.polarity) := by
  rw [isUnitClause_def]

/-- One step of unit propagation on `F`. -/
def UnitPropStep {d : ℕ} (F : CNF d) (ρ₁ ρ₂ : PartialAssign d) : Prop :=
  ∃ C ∈ F, ∃ l : Literal d,
    IsUnitClause ρ₁ C l ∧ ρ₂ = Function.update ρ₁ l.var (some l.polarity)
lemma unitPropStep_def {d : ℕ} (F : CNF d) (ρ₁ ρ₂ : PartialAssign d) :
    UnitPropStep F ρ₁ ρ₂ = (∃ C ∈ F, ∃ l : Literal d,
      IsUnitClause ρ₁ C l ∧ ρ₂ = Function.update ρ₁ l.var (some l.polarity)) := by
  unfold UnitPropStep; rfl
@[simp] lemma unitPropStep_iff {d : ℕ} (F : CNF d) (ρ₁ ρ₂ : PartialAssign d) :
    UnitPropStep F ρ₁ ρ₂ ↔ ∃ C ∈ F, ∃ l : Literal d,
      IsUnitClause ρ₁ C l ∧ ρ₂ = Function.update ρ₁ l.var (some l.polarity) := by
  rw [unitPropStep_def]

/-- Reflexive-transitive closure of single-step unit propagation on `F`. -/
def UnitPropReachable {d : ℕ} (F : CNF d) : PartialAssign d → PartialAssign d → Prop :=
  Relation.ReflTransGen (UnitPropStep F)
lemma unitPropReachable_def {d : ℕ} (F : CNF d) :
    UnitPropReachable F = Relation.ReflTransGen (UnitPropStep F) := by unfold UnitPropReachable; rfl
lemma UnitPropReachable.refl {d : ℕ} {F : CNF d} (ρ : PartialAssign d) :
    UnitPropReachable F ρ ρ := by rw [unitPropReachable_def]
lemma UnitPropReachable.single {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    (h : UnitPropStep F ρ₁ ρ₂) : UnitPropReachable F ρ₁ ρ₂ := by
  rw [unitPropReachable_def]; exact Relation.ReflTransGen.single h
lemma UnitPropReachable.trans {d : ℕ} {F : CNF d} {ρ₁ ρ₂ ρ₃ : PartialAssign d}
    (h₁ : UnitPropReachable F ρ₁ ρ₂) (h₂ : UnitPropReachable F ρ₂ ρ₃) :
    UnitPropReachable F ρ₁ ρ₃ := by rw [unitPropReachable_def] at h₁ h₂ ⊢; exact h₁.trans h₂

/-- A partial assignment `ρ` reaches a unit-propagation conflict on `F` if some reachable
assignment falsifies a clause of `F`. -/
def UnitPropConflict {d : ℕ} (F : CNF d) (ρ : PartialAssign d) : Prop :=
  ∃ ρ' : PartialAssign d, UnitPropReachable F ρ ρ' ∧ ∃ C ∈ F, ClauseFalsified ρ' C
lemma unitPropConflict_def {d : ℕ} (F : CNF d) (ρ : PartialAssign d) :
    UnitPropConflict F ρ =
      (∃ ρ' : PartialAssign d, UnitPropReachable F ρ ρ' ∧ ∃ C ∈ F, ClauseFalsified ρ' C) := by
  unfold UnitPropConflict; rfl
@[simp] lemma unitPropConflict_iff {d : ℕ} (F : CNF d) (ρ : PartialAssign d) :
    UnitPropConflict F ρ ↔
      ∃ ρ' : PartialAssign d, UnitPropReachable F ρ ρ' ∧ ∃ C ∈ F, ClauseFalsified ρ' C := by
  rw [unitPropConflict_def]

lemma UnitPropStep.mono_some {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    (hstep : UnitPropStep F ρ₁ ρ₂) {v : Fin d} {b : Bool} (hv : ρ₁ v = some b) :
    ρ₂ v = some b := by
  rcases (unitPropStep_iff _ _ _).mp hstep with ⟨_, _, l, ⟨_, hnone, _⟩, rfl⟩
  have hne : v ≠ l.var := fun h ↦ by rw [h, hnone] at hv; simp at hv
  rw [Function.update_of_ne hne, hv]

lemma UnitPropReachable.mono_some {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    (hreach : UnitPropReachable F ρ₁ ρ₂) {v : Fin d} {b : Bool} (hv : ρ₁ v = some b) :
    ρ₂ v = some b := by
  rw [unitPropReachable_def] at hreach
  induction hreach with
  | refl => exact hv
  | tail _ hstep ih => exact hstep.mono_some ih

/-- Soundness of a single unit propagation step. -/
theorem extends_of_unitPropStep {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    {x : Fin d → Bool} (hstep : UnitPropStep F ρ₁ ρ₂) (hext : Extends ρ₁ x)
    (hsat : evalCNF F x = true) : Extends ρ₂ x := by
  rcases (unitPropStep_iff _ _ _).mp hstep with ⟨C, hCF, l, ⟨_, _, hother⟩, rfl⟩
  rw [extends_iff] at hext ⊢; intro v b hv
  by_cases hvl : v = l.var
  · subst hvl; rw [Function.update_self] at hv
    have hb : b = l.polarity := (Option.some.inj hv).symm; subst hb
    rcases evalClause_eq_true_iff.mp ((evalCNF_eq_true_iff.mp hsat) C hCF) with ⟨l', hl'C, hl'e⟩
    by_cases heq : l' = l
    · subst heq; exact (Literal.eval_eq_true_iff l' x).mp hl'e
    · have hfls := hext l'.var (!l'.polarity) (hother l' hl'C heq)
      have htr := (Literal.eval_eq_true_iff l' x).mp hl'e
      rw [hfls] at htr; cases hpol : l'.polarity <;> simp [hpol] at htr
  · rw [Function.update_of_ne hvl] at hv; exact hext v b hv

/-- Soundness of multi-step unit propagation. -/
theorem extends_of_unitPropReachable {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    {x : Fin d → Bool} (hreach : UnitPropReachable F ρ₁ ρ₂) (hext : Extends ρ₁ x)
    (hsat : evalCNF F x = true) : Extends ρ₂ x := by
  rw [unitPropReachable_def] at hreach
  induction hreach with
  | refl => exact hext
  | tail _ hstep ih => exact extends_of_unitPropStep hstep ih hsat

/-- A falsified clause prevents any extension of `ρ` from satisfying `F`. -/
theorem not_evalCNF_of_clauseFalsified {d : ℕ} {F : CNF d} {ρ : PartialAssign d}
    {C : Finset (Literal d)} {x : Fin d → Bool} (hCF : C ∈ F) (hfals : ClauseFalsified ρ C)
    (hext : Extends ρ x) : evalCNF F x ≠ true := by
  intro hsat
  rcases evalClause_eq_true_iff.mp ((evalCNF_eq_true_iff.mp hsat) C hCF) with ⟨l, hlC, hle⟩
  have htr := (Literal.eval_eq_true_iff l x).mp hle
  have hf := (extends_iff _ _).mp hext l.var (!l.polarity)
    ((clauseFalsified_iff _ _).mp hfals l hlC)
  rw [hf] at htr; cases hpol : l.polarity <;> simp [hpol] at htr

/-- Soundness of unit-propagation conflict detection: no extension of `ρ` satisfies `F`. -/
theorem not_exists_extends_evalCNF_of_unitPropConflict {d : ℕ} {F : CNF d} {ρ : PartialAssign d}
    (hconf : UnitPropConflict F ρ) :
    ¬ ∃ x : Fin d → Bool, Extends ρ x ∧ evalCNF F x = true := by
  rintro ⟨x, hext, hsat⟩
  rcases (unitPropConflict_iff _ _).mp hconf with ⟨ρ', hreach, C, hCF, hfals⟩
  exact not_evalCNF_of_clauseFalsified hCF hfals
    (extends_of_unitPropReachable hreach hext hsat) hsat

private lemma card_none_lt_of_unitPropStep {d : ℕ} {F : CNF d} {ρ₁ ρ₂ : PartialAssign d}
    (hstep : UnitPropStep F ρ₁ ρ₂) :
    (Finset.univ.filter fun v : Fin d ↦ ρ₂ v = none).card <
      (Finset.univ.filter fun v : Fin d ↦ ρ₁ v = none).card := by
  rcases (unitPropStep_iff _ _ _).mp hstep with ⟨_, _, l, ⟨_, hnone, _⟩, rfl⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    by_cases hvl : v = l.var
    · subst hvl; simp [Function.update_self] at hv
    · rwa [Function.update_of_ne hvl] at hv
  · have hmem : l.var ∈ Finset.univ.filter fun v : Fin d ↦ ρ₁ v = none := by simp [hnone]
    rw [← heq] at hmem; simp [Function.update_self] at hmem

/-- Every partial assignment reaches a unit-propagation fixed point. -/
theorem exists_unitPropReachable_no_step {d : ℕ} (F : CNF d) (ρ : PartialAssign d) :
    ∃ ρ' : PartialAssign d, UnitPropReachable F ρ ρ' ∧ ∀ ρ'', ¬ UnitPropStep F ρ' ρ'' := by
  suffices ∀ n : ℕ, ∀ ρ₀ : PartialAssign d,
      (Finset.univ.filter fun v : Fin d ↦ ρ₀ v = none).card ≤ n →
      ∃ ρ' : PartialAssign d, UnitPropReachable F ρ₀ ρ' ∧ ∀ ρ'', ¬ UnitPropStep F ρ' ρ'' from
    this d ρ ((Finset.card_filter_le _ _).trans (by simp))
  intro n; induction n with
  | zero =>
    exact fun ρ₀ hle ↦ ⟨ρ₀, UnitPropReachable.refl ρ₀, fun _ hs ↦
      absurd (card_none_lt_of_unitPropStep hs) (by omega)⟩
  | succ n ih =>
    intro ρ₀ hle
    by_cases hex : ∃ ρ₁, UnitPropStep F ρ₀ ρ₁
    · rcases hex with ⟨ρ₁, hstep⟩
      have hlt := card_none_lt_of_unitPropStep hstep
      rcases ih ρ₁ (by omega) with ⟨ρ', hreach, hclosed⟩
      exact ⟨ρ', (UnitPropReachable.single hstep).trans hreach, hclosed⟩
    · push Not at hex; exact ⟨ρ₀, UnitPropReachable.refl ρ₀, hex⟩

private lemma unitPropClosed_force_lit {d : ℕ} {F : CNF d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep F ρ' ρ'') (hnoconf : ∀ C ∈ F, ¬ ClauseFalsified ρ' C)
    {C : Finset (Literal d)} (hCF : C ∈ F) {l : Literal d} (hlC : l ∈ C)
    (hother : ∀ l' ∈ C, l' ≠ l → ρ' l'.var = some (!l'.polarity)) :
    ρ' l.var = some l.polarity := by
  cases hval : ρ' l.var with
  | none =>
    exact False.elim (hclosed (Function.update ρ' l.var (some l.polarity))
      ((unitPropStep_iff _ _ _).mpr ⟨C, hCF, l, ⟨hlC, hval, hother⟩, rfl⟩))
  | some b =>
    by_cases hb : b = l.polarity
    · subst hb; rfl
    · exfalso; apply hnoconf C hCF; rw [clauseFalsified_iff]; intro l' hl'C
      by_cases heq : l' = l
      · subst heq; rw [hval]; congr 1; cases b <;> cases hpol : l'.polarity <;> simp_all
      · exact hother l' hl'C heq

private def negPartial {d : ℕ} (ρ : PartialAssign d) : PartialAssign d := fun v ↦ (ρ v).map (!·)

private lemma negPartial_invol {d : ℕ} (ρ : PartialAssign d) : negPartial (negPartial ρ) = ρ := by
  funext v; unfold negPartial; cases ρ v <;> simp

private lemma negPartial_eq_some {d : ℕ} (ρ : PartialAssign d) (v : Fin d) (b : Bool) :
    negPartial ρ v = some b ↔ ρ v = some (!b) := by
  unfold negPartial; cases ρ v with | none => simp | some c => cases b <;> cases c <;> simp

private lemma negPartial_eq_none {d : ℕ} (ρ : PartialAssign d) (v : Fin d) :
    negPartial ρ v = none ↔ ρ v = none := by unfold negPartial; cases ρ v <;> simp

private lemma image_negate_invol {d : ℕ} (C : Finset (Literal d)) :
    (C.image Literal.negate).image Literal.negate = C := by
  ext l; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨l', hl', rfl⟩, h⟩ ↦ by rw [← h, Literal.negate_negate]; exact hl',
    fun hl ↦ ⟨l.negate, ⟨l, hl, rfl⟩, Literal.negate_negate l⟩⟩

private lemma evalClause_image_negate' {d : ℕ} (C : Finset (Literal d)) (x : Fin d → Bool) :
    evalClause (C.image Literal.negate) (fun v ↦ !x v) = evalClause C x := by
  apply Bool.eq_iff_iff.mpr; simp only [evalClause_eq_true_iff, Finset.mem_image]
  refine ⟨fun ⟨_, ⟨l, hl, rfl⟩, he⟩ ↦ ⟨l, hl, (Literal.eval_eq_true_iff l x).mpr ?_⟩,
    fun ⟨l, hl, he⟩ ↦ ⟨l.negate, ⟨l, hl, rfl⟩, (Literal.eval_eq_true_iff _ _).mpr ?_⟩⟩
  · have h := (Literal.eval_eq_true_iff l.negate (fun v ↦ !x v)).mp he
    simp only [Literal.var_negate, Literal.polarity_negate] at h; exact Bool.not_inj h
  · simp [(Literal.eval_eq_true_iff l x).mp he]

private lemma evalCNF_of_dual {d : ℕ} {F₁ F₂ : CNF d}
    (hdual : ∀ C, C ∈ F₂ ↔ C.image Literal.negate ∈ F₁) (x : Fin d → Bool) :
    evalCNF F₂ (fun v ↦ !x v) = evalCNF F₁ x := by
  apply Bool.eq_iff_iff.mpr; simp only [evalCNF_eq_true_iff]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · have hC' := (hdual _).mpr (by rwa [image_negate_invol])
    have := h _ hC'; rwa [evalClause_image_negate'] at this
  · have := h _ ((hdual C).mp hC)
    rwa [← evalClause_image_negate' (C.image Literal.negate) x, image_negate_invol] at this

private lemma unitPropStep_of_dual {d : ℕ} {F₁ F₂ : CNF d}
    (hdual : ∀ C, C ∈ F₂ ↔ C.image Literal.negate ∈ F₁) {ρ₁ ρ₂ : PartialAssign d}
    (hstep : UnitPropStep F₁ ρ₁ ρ₂) : UnitPropStep F₂ (negPartial ρ₁) (negPartial ρ₂) := by
  rcases (unitPropStep_iff _ _ _).mp hstep with ⟨C, hCF, l, ⟨hlC, hnone, hother⟩, rfl⟩
  refine (unitPropStep_iff _ _ _).mpr ⟨C.image Literal.negate,
    (hdual _).mpr (by rwa [image_negate_invol]), l.negate, ?_, ?_⟩
  · refine ⟨Finset.mem_image_of_mem _ hlC, (negPartial_eq_none _ _).mpr hnone, fun l' hl' hne ↦ ?_⟩
    rcases Finset.mem_image.mp hl' with ⟨m, hmC, rfl⟩
    simp [negPartial_eq_some, hother m hmC fun h ↦ hne (h ▸ rfl)]
  · funext v; unfold negPartial
    by_cases hv : v = l.var
    · subst hv; simp [Function.update_self]
    · simp [Function.update_of_ne hv]

private lemma unitPropReachable_of_dual {d : ℕ} {F₁ F₂ : CNF d}
    (hdual : ∀ C, C ∈ F₂ ↔ C.image Literal.negate ∈ F₁) {ρ₁ ρ₂ : PartialAssign d}
    (hreach : UnitPropReachable F₁ ρ₁ ρ₂) :
    UnitPropReachable F₂ (negPartial ρ₁) (negPartial ρ₂) := by
  rw [unitPropReachable_def] at hreach ⊢
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact ih.tail (unitPropStep_of_dual hdual hstep)

private lemma unitPropConflict_of_dual {d : ℕ} {F₁ F₂ : CNF d}
    (hdual : ∀ C, C ∈ F₂ ↔ C.image Literal.negate ∈ F₁) {ρ : PartialAssign d}
    (hconf : UnitPropConflict F₁ ρ) : UnitPropConflict F₂ (negPartial ρ) := by
  rcases (unitPropConflict_iff _ _).mp hconf with ⟨ρ', hreach, C, hCF, hfals⟩
  refine (unitPropConflict_iff _ _).mpr ⟨negPartial ρ', unitPropReachable_of_dual hdual hreach,
    C.image Literal.negate, (hdual _).mpr (by rwa [image_negate_invol]), ?_⟩
  simp only [clauseFalsified_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Literal.var_negate, Literal.polarity_negate, negPartial_eq_some,
    Bool.not_not]
  exact (clauseFalsified_iff _ _).mp hfals

/-! ### 3. Sinz Equality Sequential Counter Encoding -/

/-- Cardinality predicate asserting that exactly `k` coordinates of `x` are `true`. -/
def exactKCard {n : ℕ} (x : Fin n → Bool) (k : ℕ) : Prop :=
  (Finset.univ.filter fun r : Fin n ↦ x r = true).card = k
lemma exactKCard_def {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    exactKCard x k = ((Finset.univ.filter fun r : Fin n ↦ x r = true).card = k) := by
  unfold exactKCard; rfl
@[simp] lemma exactKCard_iff {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    exactKCard x k ↔ (Finset.univ.filter fun r : Fin n ↦ x r = true).card = k := by
  rw [exactKCard_def]

private def optAuxLit {k m d : ℕ} (aux : Fin k → Fin m → Fin d) (i j : ℕ) (pol : Bool) :
    Finset (Literal d) :=
  if hi : 1 ≤ i ∧ i ≤ k then
    if hj : 1 ≤ j ∧ j ≤ m then {Literal.mk (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) pol} else ∅
  else ∅

/-- First clause family (`¬a_{i,j} ∨ a_{i,j+1}`). -/
def sinzEqFamily1 {n k d : ℕ} (aux : Fin k → Fin (n - k) → Fin d) : CNF d :=
  (List.finRange k).flatMap fun i ↦ (List.finRange (n - k - 1)).map fun j ↦
    {Literal.mk (aux i ⟨j.1, by omega⟩) false, Literal.mk (aux i ⟨j.1 + 1, by omega⟩) true}

/-- Second clause family (`¬a_{i,j} ∨ a_{i+1,j} ∨ ¬b_{i+j}`, out-of-range `a` dropped). -/
def sinzEqFamily2 {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) : CNF d :=
  (List.finRange (k + 1)).flatMap fun i ↦ (List.finRange (n - k)).map fun j ↦
    optAuxLit aux i.1 (j.1 + 1) false ∪ optAuxLit aux (i.1 + 1) (j.1 + 1) true ∪
      {Literal.mk (vars ⟨i.1 + j.1, by omega⟩) false}

/-- Third clause family (`a_{i,j} ∨ ¬a_{i+1,j}`). -/
def sinzEqFamily3 {n k d : ℕ} (aux : Fin k → Fin (n - k) → Fin d) : CNF d :=
  (List.finRange (k - 1)).flatMap fun i ↦ (List.finRange (n - k)).map fun j ↦
    {Literal.mk (aux ⟨i.1, by omega⟩ j) true, Literal.mk (aux ⟨i.1 + 1, by omega⟩ j) false}

/-- Fourth clause family (`a_{i,j} ∨ ¬a_{i,j+1} ∨ b_{i+j}`, out-of-range `a` dropped). -/
def sinzEqFamily4 {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) : CNF d :=
  (List.finRange k).flatMap fun i ↦ (List.finRange (n - k + 1)).map fun j ↦
    optAuxLit aux (i.1 + 1) j.1 true ∪ optAuxLit aux (i.1 + 1) (j.1 + 1) false ∪
      {Literal.mk (vars ⟨i.1 + j.1, by omega⟩) true}

/-- Equality variant of Sinz's sequential counter CNF encoding requiring exactly `k` of `n`
primary variables `vars` to be `true`, using `k * (n - k)` auxiliary variables `aux`. -/
def sinzEqCNF {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) : CNF d :=
  sinzEqFamily1 aux ++ sinzEqFamily2 hk vars aux ++ sinzEqFamily3 aux ++ sinzEqFamily4 hk vars aux
lemma sinzEqCNF_def {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) :
    sinzEqCNF hk vars aux = sinzEqFamily1 aux ++ sinzEqFamily2 hk vars aux ++
      sinzEqFamily3 aux ++ sinzEqFamily4 hk vars aux := by unfold sinzEqCNF; rfl

/-- Canonical value of `a_{i,j}`: `true` iff at least `i + 1` of the first `i + j + 1` bits are
`true`. -/
def sinzEqCounterBit {n k : ℕ} (x : Fin n → Bool) (i : Fin k) (j : Fin (n - k)) : Bool :=
  decide (i.1 + 1 ≤ (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 ∧ x r = true).card)
lemma sinzEqCounterBit_def {n k : ℕ} (x : Fin n → Bool) (i : Fin k) (j : Fin (n - k)) :
    sinzEqCounterBit x i j =
      decide (i.1 + 1 ≤
        (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 ∧ x r = true).card) := by
  unfold sinzEqCounterBit; rfl
@[simp] lemma sinzEqCounterBit_eq_true_iff {n k : ℕ} (x : Fin n → Bool) (i : Fin k)
    (j : Fin (n - k)) :
    sinzEqCounterBit x i j = true ↔
      i.1 + 1 ≤ (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 ∧ x r = true).card := by
  rw [sinzEqCounterBit_def, decide_eq_true_iff]

private def auxT {n k d : ℕ} (hk : k ≤ n) (aux : Fin k → Fin (n - k) → Fin d) :
    Fin (n - k) → Fin (n - (n - k)) → Fin d := fun j i ↦ aux ⟨i.1, by omega⟩ j

private lemma optAuxLit_auxT {n k d : ℕ} (hk : k ≤ n) (aux : Fin k → Fin (n - k) → Fin d)
    (i j : ℕ) (pol : Bool) :
    (optAuxLit (auxT hk aux) j i pol).image Literal.negate = optAuxLit aux i j (!pol) := by
  unfold optAuxLit auxT; split_ifs <;> first | omega | simp [Literal.negate_def]

private lemma optAuxLit_auxT_inv {n k d : ℕ} (hk : k ≤ n) (aux : Fin k → Fin (n - k) → Fin d)
    (i j : ℕ) (pol : Bool) :
    (optAuxLit aux i j pol).image Literal.negate = optAuxLit (auxT hk aux) j i (!pol) := by
  have h := optAuxLit_auxT hk aux i j (!pol); rw [Bool.not_not] at h; rw [← h, image_negate_invol]

private lemma sinzEqFamily13_dual {n k d : ℕ} (hk : k ≤ n)
    (aux : Fin k → Fin (n - k) → Fin d) (C : Finset (Literal d)) :
    C ∈ sinzEqFamily1 (auxT hk aux) ↔ C.image Literal.negate ∈ sinzEqFamily3 aux := by
  unfold sinzEqFamily1 sinzEqFamily3
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨j, i, h⟩ ↦ ⟨⟨i.1, by omega⟩, j, ?_⟩, fun ⟨i, j, h⟩ ↦ ⟨j, ⟨i.1, by omega⟩, ?_⟩⟩
  · subst h; ext l; simp [auxT, Literal.negate_def]
  · rw [← image_negate_invol C, ← h]; ext l; simp [auxT, Literal.negate_def]

private lemma sinzEqFamily24_dual {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) (C : Finset (Literal d)) :
    C ∈ sinzEqFamily2 (Nat.sub_le n k) vars (auxT hk aux) ↔
      C.image Literal.negate ∈ sinzEqFamily4 hk vars aux := by
  unfold sinzEqFamily2 sinzEqFamily4
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  refine ⟨fun ⟨j, i, h⟩ ↦ ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ?_⟩,
    fun ⟨i, j, h⟩ ↦ ⟨⟨j.1, by omega⟩, ⟨i.1, by omega⟩, ?_⟩⟩
  · subst h; simp [Finset.image_union, optAuxLit_auxT, Literal.negate_def,
      show (⟨i.1 + j.1, by omega⟩ : Fin n) = ⟨j.1 + i.1, by omega⟩ from Fin.ext (by dsimp; omega)]
  · rw [← image_negate_invol C, ← h]; simp [Finset.image_union, optAuxLit_auxT_inv hk,
      Literal.negate_def,
      show (⟨j.1 + i.1, by omega⟩ : Fin n) = ⟨i.1 + j.1, by omega⟩ from Fin.ext (by dsimp; omega)]

private lemma sinzEqCNF_dual_mem {n k d : ℕ} (hk : k ≤ n) (vars : Fin n → Fin d)
    (aux : Fin k → Fin (n - k) → Fin d) (C : Finset (Literal d)) :
    C ∈ sinzEqCNF (Nat.sub_le n k) vars (auxT hk aux) ↔
      C.image Literal.negate ∈ sinzEqCNF hk vars aux := by
  have h31 : C ∈ sinzEqFamily3 (auxT hk aux) ↔ C.image Literal.negate ∈ sinzEqFamily1 aux := by
    unfold sinzEqFamily1 sinzEqFamily3
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨fun ⟨j, i, h⟩ ↦ ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ?_⟩,
      fun ⟨i, j, h⟩ ↦ ⟨⟨j.1, by omega⟩, ⟨i.1, by omega⟩, ?_⟩⟩
    · subst h; ext l; simp [auxT, Literal.negate_def]
    · rw [← image_negate_invol C, ← h]; ext l; simp [auxT, Literal.negate_def]
  have h42 : C ∈ sinzEqFamily4 (Nat.sub_le n k) vars (auxT hk aux) ↔
      C.image Literal.negate ∈ sinzEqFamily2 hk vars aux := by
    unfold sinzEqFamily2 sinzEqFamily4
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨fun ⟨j, i, h⟩ ↦ ⟨⟨i.1, by omega⟩, ⟨j.1, by omega⟩, ?_⟩,
      fun ⟨i, j, h⟩ ↦ ⟨⟨j.1, by omega⟩, ⟨i.1, by omega⟩, ?_⟩⟩
    · subst h; simp [Finset.image_union, optAuxLit_auxT, Literal.negate_def,
        show (⟨i.1 + j.1, by omega⟩ : Fin n) = ⟨j.1 + i.1, by omega⟩ from Fin.ext (by dsimp; omega)]
    · rw [← image_negate_invol C, ← h]; simp [Finset.image_union, optAuxLit_auxT_inv hk,
        Literal.negate_def,
        show (⟨j.1 + i.1, by omega⟩ : Fin n) = ⟨i.1 + j.1, by omega⟩ from Fin.ext (by dsimp; omega)]
  simp only [sinzEqCNF_def, List.mem_append, sinzEqFamily13_dual hk, sinzEqFamily24_dual hk,
    h31, h42]; tauto

private def gridPartial {n k d : ℕ} (aux : Fin k → Fin (n - k) → Fin d)
    (ρ : PartialAssign d) (i j : ℕ) : Option Bool :=
  if hi0 : i = 0 then some true else if hj0 : j = 0 then some false
  else if hi : i ≤ k then
    if hj : j ≤ n - k then ρ (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) else some true
  else some false

private lemma gridPartial_interior {n k d : ℕ} (aux : Fin k → Fin (n - k) → Fin d)
    (ρ : PartialAssign d) {i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j) (hjn : j ≤ n - k) :
    gridPartial aux ρ i j = ρ (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) := by
  unfold gridPartial; split_ifs <;> first | rfl | omega

private lemma falsified_optAuxLit_of_grid {n k d : ℕ} {aux : Fin k → Fin (n - k) → Fin d}
    {ρ' : PartialAssign d} {i j : ℕ} {pol : Bool} (hgrid : gridPartial aux ρ' i j = some (!pol)) :
    ∀ l ∈ optAuxLit aux i j pol, ρ' l.var = some (!l.polarity) := by
  intro l hl; unfold optAuxLit at hl; split_ifs at hl with hi hj
  · rw [Finset.mem_singleton.mp hl]; rwa [gridPartial_interior aux ρ' hi.1 hi.2 hj.1 hj.2] at hgrid
  · exact False.elim (Finset.notMem_empty l hl)
  · exact False.elim (Finset.notMem_empty l hl)

private lemma closed_optAux_force_aux {n k d : ℕ} {F : CNF d}
    {aux : Fin k → Fin (n - k) → Fin d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep F ρ' ρ'') (hnoconf : ∀ C ∈ F, ¬ ClauseFalsified ρ' C)
    {i₁ j₁ i₂ j₂ : ℕ} {p₁ p₂ : Bool} {l : Literal d}
    (hmem : (optAuxLit aux i₁ j₁ p₁ ∪ optAuxLit aux i₂ j₂ p₂ ∪ {l}) ∈ F)
    (h1 : gridPartial aux ρ' i₁ j₁ = some (!p₁)) (hl : ρ' l.var = some (!l.polarity)) :
    gridPartial aux ρ' i₂ j₂ = some p₂ := by
  by_cases h2 : (1 ≤ i₂ ∧ i₂ ≤ k) ∧ (1 ≤ j₂ ∧ j₂ ≤ n - k)
  · rcases h2 with ⟨hi, hj⟩; rw [gridPartial_interior aux ρ' hi.1 hi.2 hj.1 hj.2]
    let l₀ : Literal d := Literal.mk (aux ⟨i₂ - 1, by omega⟩ ⟨j₂ - 1, by omega⟩) p₂
    have hl₀ : l₀ ∈ optAuxLit aux i₁ j₁ p₁ ∪ optAuxLit aux i₂ j₂ p₂ ∪ {l} := by
      simp only [Finset.mem_union]; left; right; unfold optAuxLit; split_ifs; simp [l₀]
    exact unitPropClosed_force_lit hclosed hnoconf hmem hl₀ fun l' hl' hne ↦ by
      simp only [Finset.mem_union, Finset.mem_singleton] at hl'
      rcases hl' with (hl' | hl') | rfl
      · exact falsified_optAuxLit_of_grid h1 l' hl'
      · unfold optAuxLit at hl'; split_ifs at hl'
        exact False.elim (hne (Finset.mem_singleton.mp hl'))
      · exact hl
  · exfalso; apply hnoconf _ hmem; rw [clauseFalsified_iff]; intro l' hl'
    simp only [Finset.mem_union, Finset.mem_singleton] at hl'
    rcases hl' with (hl' | hl') | rfl
    · exact falsified_optAuxLit_of_grid h1 l' hl'
    · unfold optAuxLit at hl'; split_ifs at hl'
      · omega
      · exact False.elim (Finset.notMem_empty l' hl')
      · exact False.elim (Finset.notMem_empty l' hl')
    · exact hl

private lemma closed_optAux_force_lit {n k d : ℕ} {F : CNF d}
    {aux : Fin k → Fin (n - k) → Fin d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep F ρ' ρ'') (hnoconf : ∀ C ∈ F, ¬ ClauseFalsified ρ' C)
    {i₁ j₁ i₂ j₂ : ℕ} {p₁ p₂ : Bool} {l : Literal d}
    (hmem : (optAuxLit aux i₁ j₁ p₁ ∪ optAuxLit aux i₂ j₂ p₂ ∪ {l}) ∈ F)
    (h1 : gridPartial aux ρ' i₁ j₁ = some (!p₁))
    (h2 : gridPartial aux ρ' i₂ j₂ = some (!p₂)) : ρ' l.var = some l.polarity :=
  unitPropClosed_force_lit hclosed hnoconf hmem (by simp) fun l' hl' hne ↦ by
    simp only [Finset.mem_union, Finset.mem_singleton] at hl'
    rcases hl' with (hl' | hl') | rfl
    · exact falsified_optAuxLit_of_grid h1 l' hl'
    · exact falsified_optAuxLit_of_grid h2 l' hl'
    · exact False.elim (hne rfl)

private lemma mem_sinz1 {n k d : ℕ} {hk : k ≤ n} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {i j : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) (hj1 : 1 ≤ j)
    (hjn : j + 1 ≤ n - k) :
    ({Literal.mk (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) false,
      Literal.mk (aux ⟨i - 1, by omega⟩ ⟨j, by omega⟩) true} : Finset (Literal d)) ∈
      sinzEqCNF hk vars aux := by
  rw [sinzEqCNF_def, List.mem_append, List.mem_append, List.mem_append]; left; left; left
  unfold sinzEqFamily1; rw [List.mem_flatMap]
  refine ⟨⟨i - 1, by omega⟩, List.mem_finRange _, List.mem_map.mpr ⟨⟨j - 1, by omega⟩,
    List.mem_finRange _, ?_⟩⟩
  simp [show (⟨j - 1 + 1, by omega⟩ : Fin (n - k)) = ⟨j, by omega⟩ from Fin.ext (by dsimp; omega)]

private lemma mem_sinz2 {n k d : ℕ} {hk : k ≤ n} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {i j : ℕ} (hik : i ≤ k) (hj1 : 1 ≤ j) (hjn : j ≤ n - k) :
    (optAuxLit aux i j false ∪ optAuxLit aux (i + 1) j true ∪
      {Literal.mk (vars ⟨i + j - 1, by omega⟩) false}) ∈ sinzEqCNF hk vars aux := by
  rw [sinzEqCNF_def, List.mem_append, List.mem_append, List.mem_append]; left; left; right
  unfold sinzEqFamily2; rw [List.mem_flatMap]
  refine ⟨⟨i, by omega⟩, List.mem_finRange _, List.mem_map.mpr ⟨⟨j - 1, by omega⟩,
    List.mem_finRange _, ?_⟩⟩
  simp [show j - 1 + 1 = j by omega, show i + (j - 1) = i + j - 1 by omega]

private def prefTrue {n d : ℕ} (vars : Fin n → Fin d) (ρ : PartialAssign d) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ ρ (vars r) = some true).card

private lemma prefTrue_le {n d : ℕ} (vars : Fin n → Fin d) (ρ : PartialAssign d) (m : ℕ) :
    prefTrue vars ρ m ≤ m := by
  unfold prefTrue
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (by rw [Finset.card_range])
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2.1

private lemma prefTrue_succ {n d : ℕ} (vars : Fin n → Fin d) (ρ : PartialAssign d)
    {m : ℕ} (hm : m < n) :
    prefTrue vars ρ (m + 1) =
      prefTrue vars ρ m + if ρ (vars ⟨m, hm⟩) = some true then 1 else 0 := by
  unfold prefTrue
  rw [Finset.card_filter, Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨m, hm⟩),
    ← Finset.add_sum_erase Finset.univ (fun r : Fin n ↦
      if r.1 < m ∧ ρ (vars r) = some true then 1 else 0) (Finset.mem_univ ⟨m, hm⟩)]
  simp only [Nat.lt_succ_self, true_and, lt_self_iff_false, false_and, ↓reduceIte, zero_add]
  rw [Nat.add_comm]; congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hne : r.1 ≠ m := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
  simp [show r.1 < m + 1 ↔ r.1 < m by omega]

private lemma prefTrue_sub_le {n d : ℕ} (vars : Fin n → Fin d) (ρ : PartialAssign d) (m : ℕ) :
    prefTrue vars ρ n - prefTrue vars ρ m ≤ n - m := by
  let A := Finset.univ.filter fun r : Fin n ↦ r.1 < n ∧ ρ (vars r) = some true
  let B := Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ ρ (vars r) = some true
  have hsub : B ⊆ A := fun r hr ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨r.isLt, hr.2⟩
  rw [show prefTrue vars ρ n - prefTrue vars ρ m = (A \ B).card by
    unfold prefTrue; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]]
  have hge : ∀ r ∈ A \ B, m ≤ r.1 := fun r hr ↦ by
    simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    by_contra hlt; exact hr.2 ⟨by omega, hr.1.2⟩
  have hinj : Set.InjOn (fun r : Fin n ↦ r.1 - m) ↑(A \ B) := fun r₁ h1 r₂ h2 heq ↦ by
    dsimp at heq; have := hge r₁ h1; have := hge r₂ h2; exact Fin.ext (by omega)
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card fun x hx ↦ ?_).trans (by rw [Finset.card_range])
  rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
  have := hge r hr; exact Finset.mem_range.mpr (by omega)

private lemma card_prefix_bool_sum {n : ℕ} (f : Fin n → Bool) {m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ f r = true).card +
      (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ (!f r) = true).card = m := by
  rw [← Finset.card_union_of_disjoint]
  · have heq : (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ f r = true) ∪
        (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ (!f r) = true) =
        Finset.univ.filter fun r : Fin n ↦ r.1 < m := by
      ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases f r <;> simp
    rw [heq, ← Finset.card_image_of_injective _ Fin.val_injective]
    have hbij : (Finset.univ.filter fun r : Fin n ↦ r.1 < m).image Fin.val = Finset.range m := by
      ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨fun ⟨r, hr, heq⟩ ↦ heq ▸ hr, fun hy ↦ ⟨⟨y, by omega⟩, hy, rfl⟩⟩
    rw [hbij, Finset.card_range]
  · exact Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; simp [h1.2] at h2

private lemma sinz_closed_fwd_true {n k d : ℕ} {hk : k ≤ n} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep (sinzEqCNF hk vars aux) ρ' ρ'')
    (hnoconf : ∀ C ∈ sinzEqCNF hk vars aux, ¬ ClauseFalsified ρ' C) :
    ∀ m ≤ n, ∀ i j : ℕ, i ≤ k + 1 → 1 ≤ j → j ≤ n - k → i + j - 1 = m →
      i ≤ prefTrue vars ρ' m → gridPartial aux ρ' i j = some true := by
  intro m; induction m with
  | zero =>
    intro _ i j _ _ _ _ hi; have : prefTrue vars ρ' 0 = 0 := by simp [prefTrue]
    have hi0 : i = 0 := by omega
    subst hi0; simp [gridPartial]
  | succ m ih =>
    intro hm i j hik hj1 hjn hij hi
    by_cases hi0 : i = 0
    · subst hi0; simp [gridPartial]
    · rw [prefTrue_succ vars ρ' (by omega)] at hi
      by_cases hle : i ≤ prefTrue vars ρ' m
      · have hpm := prefTrue_le vars ρ' m
        have hprev := ih (by omega) i (j - 1) hik (by omega) (by omega) (by omega) hle
        by_cases hik' : i ≤ k
        · rw [gridPartial_interior aux ρ' (by omega) hik' (by omega) (by omega)] at hprev
          rw [gridPartial_interior aux ρ' (by omega) hik' hj1 hjn]
          have hmem := mem_sinz1 (hk := hk) (vars := vars) (aux := aux)
            (i := i) (j := j - 1) (by omega) hik' (by omega) (by omega)
          simpa using unitPropClosed_force_lit hclosed hnoconf hmem
            (l := Literal.mk (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) true) (by simp)
            fun l' hl' hne ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
              rcases hl' with rfl | rfl
              · simpa using hprev
              · exact False.elim (hne rfl)
        · unfold gridPartial at hprev; split_ifs at hprev <;> simp at hprev
      · have hbt : ρ' (vars ⟨m, by omega⟩) = some true := by
          split_ifs at hi with h; · exact h
          · omega
        simp only [hbt, ↓reduceIte] at hi
        have hprev := ih (by omega) (i - 1) j (by omega) hj1 hjn (by omega) (by omega)
        have hbt' : ρ' (vars ⟨i - 1 + j - 1, by omega⟩) = some true := by
          rwa [show (⟨i - 1 + j - 1, by omega⟩ : Fin n) = ⟨m, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        simpa [show i - 1 + 1 = i by omega] using closed_optAux_force_aux hclosed hnoconf
          (mem_sinz2 (hk := hk) (vars := vars) (aux := aux) (by omega) hj1 hjn) hprev
          (by simpa using hbt')

private lemma sinz_closed_bwd_false {n k d : ℕ} {hk : k ≤ n} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep (sinzEqCNF hk vars aux) ρ' ρ'')
    (hnoconf : ∀ C ∈ sinzEqCNF hk vars aux, ¬ ClauseFalsified ρ' C) :
    ∀ t ≤ n, ∀ i j : ℕ, i ≤ k + 1 → 1 ≤ j → j ≤ n - k → i + j - 1 = n - t →
      k + 1 ≤ i + (prefTrue vars ρ' n - prefTrue vars ρ' (n - t)) →
      gridPartial aux ρ' i j = some false := by
  intro t; induction t with
  | zero =>
    intro _ i j hik hj1 _ _ hsuf; rw [Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hsuf
    unfold gridPartial; split_ifs <;> first | rfl | omega
  | succ t ih =>
    intro ht i j hik hj1 hjn hij hsuf
    by_cases hik' : k < i
    · unfold gridPartial; split_ifs <;> first | rfl | omega
    · have hm_lt : n - (t + 1) < n := by omega
      have hstep_p := prefTrue_succ vars ρ' hm_lt
      rw [show n - (t + 1) + 1 = n - t by omega] at hstep_p
      have hle_n : prefTrue vars ρ' (n - t) ≤ prefTrue vars ρ' n :=
        Finset.card_le_card fun r hr ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨r.isLt, hr.2⟩
      by_cases hbt : ρ' (vars ⟨n - (t + 1), hm_lt⟩) = some true
      · simp only [hbt, ↓reduceIte] at hstep_p
        have hnext := ih (by omega) (i + 1) j (by omega) hj1 hjn (by omega) (by omega)
        have hbt' : ρ' (vars ⟨i + j - 1, by omega⟩) = some true := by
          rwa [show (⟨i + j - 1, by omega⟩ : Fin n) = ⟨n - (t + 1), hm_lt⟩ from
            Fin.ext (by dsimp; omega)]
        have hmem := mem_sinz2 (hk := hk) (vars := vars) (aux := aux) (i := i) (j := j)
          (by omega) hj1 hjn
        rw [Finset.union_comm (optAuxLit aux i j false)] at hmem
        exact closed_optAux_force_aux hclosed hnoconf hmem hnext (by simpa using hbt')
      · simp only [hbt, ↓reduceIte, Nat.add_zero] at hstep_p
        have hbound := prefTrue_sub_le vars ρ' (n - t)
        have hjn1 : j + 1 ≤ n - k := by omega
        have hnext := ih (by omega) i (j + 1) hik (by omega) hjn1 (by omega) (by omega)
        by_cases hi1 : 1 ≤ i
        · rw [gridPartial_interior aux ρ' hi1 (by omega) (by omega) hjn1] at hnext
          rw [gridPartial_interior aux ρ' hi1 (by omega) hj1 hjn]
          have hmem := mem_sinz1 (hk := hk) (vars := vars) (aux := aux) hi1 (by omega) hj1 hjn1
          simpa using unitPropClosed_force_lit hclosed hnoconf hmem
            (l := Literal.mk (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) false) (by simp)
            fun l' hl' hne ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
              rcases hl' with rfl | rfl
              · exact False.elim (hne rfl)
              · simpa using hnext
        · have hi0 : i = 0 := by omega
          subst hi0; simp [gridPartial] at hnext

private lemma sinz_closed_card_true_le {n k d : ℕ} {hk : k ≤ n} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {ρ' : PartialAssign d}
    (hclosed : ∀ ρ'', ¬ UnitPropStep (sinzEqCNF hk vars aux) ρ' ρ'')
    (hnoconf : ∀ C ∈ sinzEqCNF hk vars aux, ¬ ClauseFalsified ρ' C) :
    (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true).card ≤ k := by
  by_contra hgt; push Not at hgt
  have hle_n : (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true).card ≤ n :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hall : prefTrue vars ρ' n =
      (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true).card := by
    unfold prefTrue; congr 1; ext r; simp
  have hgrid := sinz_closed_fwd_true hclosed hnoconf n le_rfl (k + 1) (n - k) le_rfl
    (by omega) le_rfl (by omega) (by omega)
  unfold gridPartial at hgrid; split_ifs at hgrid <;> simp at hgrid <;> omega

private lemma totalAssign_closed_noconf {d : ℕ} {F : CNF d} {x : Fin d → Bool}
    (hsat : evalCNF F x = true) :
    (∀ ρ'', ¬ UnitPropStep F (fun v ↦ some (x v)) ρ'') ∧
    (∀ C ∈ F, ¬ ClauseFalsified (fun v ↦ some (x v)) C) :=
  ⟨fun _ hstep ↦ by
      rcases (unitPropStep_iff _ _ _).mp hstep with ⟨_, _, _, ⟨_, hnone, _⟩, _⟩; simp at hnone,
    fun C hCF hfals ↦ not_evalCNF_of_clauseFalsified hCF hfals
      ((extends_iff _ _).mpr fun _ _ hb ↦ Option.some.inj hb) hsat⟩

/-- **Unconditional soundness of `sinzEqCNF`**: every satisfying assignment has exactly `k` true
primary variables (no injectivity or disjointness required). -/
theorem exactKCard_of_evalCNF_sinzEqCNF {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d} {x : Fin d → Bool}
    (hsat : evalCNF (sinzEqCNF hk vars aux) x = true) : exactKCard (fun r ↦ x (vars r)) k := by
  rcases totalAssign_closed_noconf hsat with ⟨hc1, hn1⟩
  have ht := sinz_closed_card_true_le hc1 hn1
  have hsat_dual : evalCNF (sinzEqCNF (Nat.sub_le n k) vars (auxT hk aux)) (fun v ↦ !x v) = true :=
    (evalCNF_of_dual (sinzEqCNF_dual_mem hk vars aux) x).trans hsat
  rcases totalAssign_closed_noconf hsat_dual with ⟨hc2, hn2⟩
  have hf := sinz_closed_card_true_le hc2 hn2
  simp only [Option.some.injEq] at ht hf
  have hsum := card_prefix_bool_sum (fun r ↦ x (vars r)) (m := n) le_rfl
  simp only [Fin.is_lt, true_and] at hsum; rw [exactKCard_iff]; omega

/-- Deterministic characterization of auxiliary variables on any satisfying assignment. -/
theorem evalCNF_sinzEqCNF_aux_eq {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d} {x : Fin d → Bool}
    (hsat : evalCNF (sinzEqCNF hk vars aux) x = true) (i : Fin k) (j : Fin (n - k)) :
    x (aux i j) = sinzEqCounterBit (fun r ↦ x (vars r)) i j := by
  rcases totalAssign_closed_noconf hsat with ⟨hc1, hn1⟩
  apply Bool.eq_iff_iff.mpr; rw [sinzEqCounterBit_eq_true_iff]
  have hpt : prefTrue vars (fun v ↦ some (x v)) (i.1 + j.1 + 1) =
      (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 ∧ x (vars r) = true).card := by
    simp [prefTrue]
  constructor
  · intro hax; by_contra hlt; push Not at hlt
    have hsat_dual :
        evalCNF (sinzEqCNF (Nat.sub_le n k) vars (auxT hk aux)) (fun v ↦ !x v) = true :=
      (evalCNF_of_dual (sinzEqCNF_dual_mem hk vars aux) x).trans hsat
    rcases totalAssign_closed_noconf hsat_dual with ⟨hc2, hn2⟩
    have hsum := card_prefix_bool_sum (fun r ↦ x (vars r)) (m := i.1 + j.1 + 1) (by omega)
    have hpf : prefTrue vars (fun v ↦ some (!x v)) (i.1 + j.1 + 1) =
        (Finset.univ.filter fun r : Fin n ↦ r.1 < i.1 + j.1 + 1 ∧ (!x (vars r)) = true).card := by
      simp [prefTrue]
    have hgrid := sinz_closed_fwd_true hc2 hn2 (i.1 + j.1 + 1) (by omega) (j.1 + 1) (i.1 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [gridPartial_interior (auxT hk aux) _ (by omega) (by omega) (by omega) (by omega)] at hgrid
    simp only [auxT, Nat.add_sub_cancel, Fin.eta, Option.some.injEq, hax, Bool.not_true] at hgrid
    exact Bool.noConfusion hgrid
  · intro hge
    have hgrid := sinz_closed_fwd_true hc1 hn1 (i.1 + j.1 + 1) (by omega) (i.1 + 1) (j.1 + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [gridPartial_interior aux _ (by omega) (by omega) (by omega) (by omega)] at hgrid
    simpa only [Nat.add_sub_cancel, Fin.eta, Option.some.injEq] using hgrid

private def sinzEqExtend {n k d : ℕ} (vars : Fin n → Fin d) (aux : Fin k → Fin (n - k) → Fin d)
    (x : Fin d → Bool) (v : Fin d) : Bool :=
  if ∃ p : Fin k × Fin (n - k), aux p.1 p.2 = v then
    decide (∃ p : Fin k × Fin (n - k),
      aux p.1 p.2 = v ∧ sinzEqCounterBit (fun r ↦ x (vars r)) p.1 p.2 = true)
  else x v

private lemma sinzEqExtend_of_notMem {n k d : ℕ} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} {x : Fin d → Bool} {v : Fin d}
    (hv : v ∉ Set.range (Function.uncurry aux)) : sinzEqExtend vars aux x v = x v := by
  unfold sinzEqExtend; split_ifs with h; · exact False.elim (hv h)
  · rfl

private lemma sinzEqExtend_aux {n k d : ℕ} {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} (haux : Function.Injective (Function.uncurry aux))
    (x : Fin d → Bool) (i : Fin k) (j : Fin (n - k)) :
    sinzEqExtend vars aux x (aux i j) = sinzEqCounterBit (fun r ↦ x (vars r)) i j := by
  unfold sinzEqExtend; split_ifs with h
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
    exact ⟨fun ⟨p, hp, hbit⟩ ↦ by have : p = (i, j) := haux hp; subst this; exact hbit,
      fun hbit ↦ ⟨(i, j), rfl, hbit⟩⟩
  · exact False.elim (h ⟨(i, j), rfl⟩)

private lemma evalClause_optAuxLit_iff {k m d : ℕ} {aux : Fin k → Fin m → Fin d}
    {y : Fin d → Bool} {i j : ℕ} {pol : Bool} :
    evalClause (optAuxLit aux i j pol) y = true ↔
      ∃ hi : 1 ≤ i ∧ i ≤ k, ∃ hj : 1 ≤ j ∧ j ≤ m,
        y (aux ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩) = pol := by
  unfold optAuxLit; split_ifs with hi hj
  · rw [evalClause_singleton, Literal.eval_eq_true_iff]
    exact ⟨fun h ↦ ⟨hi, hj, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  · simp [hj]
  · simp [hi]

private lemma auxT_injective {n k d : ℕ} (hk : k ≤ n) {aux : Fin k → Fin (n - k) → Fin d}
    (haux : Function.Injective (Function.uncurry aux)) :
    Function.Injective (Function.uncurry (auxT hk aux)) := by
  rintro ⟨j₁, i₁⟩ ⟨j₂, i₂⟩ h
  have heq := @haux (⟨i₁.1, by omega⟩, j₁) (⟨i₂.1, by omega⟩, j₂) h
  simp only [Prod.mk.injEq, Fin.ext_iff] at heq ⊢; omega

private lemma evalCNF_sinz12_extend {n k d : ℕ} (hk : k ≤ n) {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r)
    {x : Fin d → Bool} (hcard : exactKCard (fun r ↦ x (vars r)) k) :
    evalCNF (sinzEqFamily1 aux ++ sinzEqFamily2 hk vars aux) (sinzEqExtend vars aux x) = true := by
  let S : ℕ → ℕ := fun m ↦ (Finset.univ.filter fun r : Fin n ↦ r.1 < m ∧ x (vars r) = true).card
  have hS_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → S m₁ ≤ S m₂ := fun hle ↦
    Finset.card_le_card fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨lt_of_lt_of_le hr.1 hle, hr.2⟩
  have hS_step : ∀ {m : ℕ} (hm : m < n),
      S (m + 1) = S m + if x (vars ⟨m, hm⟩) = true then 1 else 0 := fun hm ↦ by
    simpa [S, prefTrue] using prefTrue_succ vars (fun v ↦ some (x v)) hm
  have hS_n : S n = k := by rw [exactKCard_iff] at hcard; convert hcard using 2; ext r; simp
  have hy_aux : ∀ (i : Fin k) (j : Fin (n - k)),
      sinzEqExtend vars aux x (aux i j) = true ↔ i.1 + 1 ≤ S (i.1 + j.1 + 1) := fun i j ↦ by
    rw [sinzEqExtend_aux haux, sinzEqCounterBit_eq_true_iff]
  have hy_vars : ∀ r : Fin n, sinzEqExtend vars aux x (vars r) = x (vars r) := fun r ↦
    sinzEqExtend_of_notMem fun ⟨⟨i, j⟩, hij⟩ ↦ hdisj i j r hij
  rw [evalCNF_append, Bool.and_eq_true]; refine ⟨?_, ?_⟩
  · rw [sinzEqFamily1, evalCNF_flatMap, List.all_eq_true]; intro i _
    rw [evalCNF_map, List.all_eq_true]; intro j _
    rw [evalClause_imp, hy_aux, hy_aux]; exact fun h ↦ h.trans (hS_mono (by dsimp; omega))
  · rw [sinzEqFamily2, evalCNF_flatMap, List.all_eq_true]; intro i _
    rw [evalCNF_map, List.all_eq_true]; intro j _
    rw [evalClause_union, evalClause_union, Bool.or_eq_true, Bool.or_eq_true,
      evalClause_optAuxLit_iff, evalClause_optAuxLit_iff, evalClause_singleton,
      Literal.eval_mk_false, hy_vars]
    by_cases hbx : x (vars ⟨i.1 + j.1, by omega⟩) = true
    · left; by_cases hi0 : i.1 = 0
      · right
        have hkpos : 1 ≤ k := by
          have : 1 ≤ S n := Finset.card_pos.mpr ⟨⟨i.1 + j.1, by omega⟩, by simp [hbx]⟩; omega
        refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, (hy_aux _ _).mpr ?_⟩
        have hstep := hS_step (m := i.1 + j.1) (by omega); simp only [hbx, ↓reduceIte] at hstep
        dsimp; omega
      · by_cases hS : i.1 ≤ S (i.1 + j.1)
        · right
          have hstep := hS_step (m := i.1 + j.1) (by omega); simp only [hbx, ↓reduceIte] at hstep
          have hle_n := hS_mono (m₁ := i.1 + j.1 + 1) (m₂ := n) (by omega)
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, (hy_aux _ _).mpr ?_⟩; dsimp; omega
        · left
          refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, Bool.eq_false_iff.mpr fun ht ↦ ?_⟩
          have := (hy_aux ⟨i.1 - 1, by omega⟩ j).mp ht
          dsimp at this; rw [show i.1 - 1 + j.1 + 1 = i.1 + j.1 by omega] at this; omega
    · right; cases h : x (vars ⟨i.1 + j.1, by omega⟩) <;> simp_all

private lemma evalCNF_sinzEqCNF_extend {n k d : ℕ} (hk : k ≤ n) {vars : Fin n → Fin d}
    {aux : Fin k → Fin (n - k) → Fin d} (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r)
    {x : Fin d → Bool} (hcard : exactKCard (fun r ↦ x (vars r)) k) :
    evalCNF (sinzEqCNF hk vars aux) (sinzEqExtend vars aux x) = true := by
  have h12 := evalCNF_sinz12_extend hk haux hdisj hcard
  have hauxT := auxT_injective hk haux
  have hdisjT : ∀ (j : Fin (n - k)) (i : Fin (n - (n - k))) (r : Fin n),
      auxT hk aux j i ≠ vars r := fun j i r ↦ hdisj ⟨i.1, by omega⟩ j r
  have hcardT : exactKCard (fun r ↦ (fun v ↦ !x v) (vars r)) (n - k) := by
    rw [exactKCard_iff] at hcard ⊢; dsimp only
    have hsum := card_prefix_bool_sum (fun r ↦ x (vars r)) (m := n) le_rfl
    simp only [Fin.is_lt, true_and] at hsum; omega
  have h12T := evalCNF_sinz12_extend (Nat.sub_le n k) hauxT hdisjT (x := fun v ↦ !x v) hcardT
  have hext_dual : sinzEqExtend vars (auxT hk aux) (fun v ↦ !x v) =
      fun v ↦ !sinzEqExtend vars aux x v := by
    funext v; by_cases hv : v ∈ Set.range (Function.uncurry aux)
    · rcases hv with ⟨⟨i, j⟩, rfl⟩
      change sinzEqExtend vars (auxT hk aux) (fun v ↦ !x v) (aux i j) =
        !sinzEqExtend vars aux x (aux i j)
      have hv' : aux i j = auxT hk aux j ⟨i.1, by omega⟩ := rfl
      rw [hv', sinzEqExtend_aux hauxT, ← hv', sinzEqExtend_aux haux]
      apply Bool.eq_iff_iff.mpr
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sinzEqCounterBit_eq_true_iff,
        sinzEqCounterBit_eq_true_iff]
      have hsum := card_prefix_bool_sum (fun r ↦ x (vars r)) (m := i.1 + j.1 + 1) (by omega)
      rw [show j.1 + (⟨i.1, by omega⟩ : Fin (n - (n - k))).1 + 1 = i.1 + j.1 + 1 by dsimp; omega]
      omega
    · have hvT : v ∉ Set.range (Function.uncurry (auxT hk aux)) := fun ⟨⟨j, i⟩, hij⟩ ↦
        hv ⟨(⟨i.1, by omega⟩, j), hij⟩
      rw [sinzEqExtend_of_notMem hvT, sinzEqExtend_of_notMem hv]
  rw [hext_dual] at h12T
  rw [sinzEqCNF_def, evalCNF_append, evalCNF_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨h12, ?_⟩, ?_⟩
  · rw [evalCNF_eq_true_iff] at h12T ⊢; intro C hC
    have hmem := (sinzEqFamily13_dual hk aux _).mpr (by rwa [image_negate_invol])
    have := h12T _ (List.mem_append_left _ hmem); rwa [evalClause_image_negate'] at this
  · rw [evalCNF_eq_true_iff] at h12T ⊢; intro C hC
    have hmem := (sinzEqFamily24_dual hk vars aux _).mpr (by rwa [image_negate_invol])
    have := h12T _ (List.mem_append_right _ hmem); rwa [evalClause_image_negate'] at this

/-- **Completeness and unique auxiliary extension of `sinzEqCNF`**. -/
theorem existsUnique_evalCNF_sinzEqCNF_of_exactKCard {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d}
    (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r)
    {x : Fin d → Bool} (hcard : exactKCard (fun r ↦ x (vars r)) k) :
    ∃! x' : Fin d → Bool,
      (∀ v ∉ Set.range (Function.uncurry aux), x' v = x v) ∧
      evalCNF (sinzEqCNF hk vars aux) x' = true := by
  refine ⟨sinzEqExtend vars aux x,
    ⟨fun _ hv ↦ sinzEqExtend_of_notMem hv, evalCNF_sinzEqCNF_extend hk haux hdisj hcard⟩, ?_⟩
  rintro x' ⟨hagree, hsat⟩
  have hvars_eq : (fun r ↦ x' (vars r)) = (fun r ↦ x (vars r)) :=
    funext fun r ↦ hagree (vars r) fun ⟨⟨i, j⟩, hij⟩ ↦ hdisj i j r hij
  ext v; by_cases hv : v ∈ Set.range (Function.uncurry aux)
  · rcases hv with ⟨⟨i, j⟩, rfl⟩; change x' (aux i j) = sinzEqExtend vars aux x (aux i j)
    rw [evalCNF_sinzEqCNF_aux_eq hk hsat i j, sinzEqExtend_aux haux, hvars_eq]
  · rw [hagree v hv, sinzEqExtend_of_notMem hv]

/-- **Equisatisfiability of `sinzEqCNF`**. -/
theorem exists_evalCNF_sinzEqCNF_iff_exactKCard {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d}
    (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r) (x : Fin d → Bool) :
    (∃ x' : Fin d → Bool, (∀ v ∉ Set.range (Function.uncurry aux), x' v = x v) ∧
      evalCNF (sinzEqCNF hk vars aux) x' = true) ↔ exactKCard (fun r ↦ x (vars r)) k := by
  refine ⟨fun ⟨x', hagree, hsat⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · have hvars_eq : (fun r ↦ x' (vars r)) = (fun r ↦ x (vars r)) :=
      funext fun r ↦ hagree (vars r) fun ⟨⟨i, j⟩, hij⟩ ↦ hdisj i j r hij
    rw [← hvars_eq]; exact exactKCard_of_evalCNF_sinzEqCNF hk hsat
  · rcases existsUnique_evalCNF_sinzEqCNF_of_exactKCard hk haux hdisj hcard with ⟨x', hx', _⟩
    exact ⟨x', hx'⟩

/-- **Unit Propagation Property 1 (excess `true`)**. -/
theorem sinzEqCNF_unitProp_conflict_of_gt_k_true {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d} {ρ : PartialAssign d}
    (hgt : k < (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some true).card) :
    UnitPropConflict (sinzEqCNF hk vars aux) ρ := by
  rcases exists_unitPropReachable_no_step (sinzEqCNF hk vars aux) ρ with ⟨ρ', hreach, hclosed⟩
  by_contra hnoconf
  have hnf : ∀ C ∈ sinzEqCNF hk vars aux, ¬ ClauseFalsified ρ' C := fun C hCF hfals ↦
    hnoconf ((unitPropConflict_iff _ _).mpr ⟨ρ', hreach, C, hCF, hfals⟩)
  have hle := sinz_closed_card_true_le hclosed hnf
  have hsub : (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some true) ⊆
      (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true) := fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hreach.mono_some hr
  have := Finset.card_le_card hsub; omega

/-- **Unit Propagation Property 1 (excess `false`)**. -/
theorem sinzEqCNF_unitProp_conflict_of_gt_nk_false {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d} {ρ : PartialAssign d}
    (hgt : n - k < (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some false).card) :
    UnitPropConflict (sinzEqCNF hk vars aux) ρ := by
  have hgt' : n - k <
      (Finset.univ.filter fun r : Fin n ↦ negPartial ρ (vars r) = some true).card := by
    convert hgt using 2; ext r; simp [negPartial_eq_some]
  have hconf := sinzEqCNF_unitProp_conflict_of_gt_k_true (Nat.sub_le n k)
    (aux := auxT hk aux) hgt'
  have hdual : ∀ C, C ∈ sinzEqCNF hk vars aux ↔
      C.image Literal.negate ∈ sinzEqCNF (Nat.sub_le n k) vars (auxT hk aux) := fun C ↦ by
    rw [sinzEqCNF_dual_mem, image_negate_invol]
  simpa [negPartial_invol] using unitPropConflict_of_dual hdual hconf

private lemma exists_extends_of_vars_pred {n d : ℕ} {vars : Fin n → Fin d}
    (hvars : Function.Injective vars) (ρ : PartialAssign d) (P : Fin n → Prop)
    (hT : ∀ r, ρ (vars r) = some true → P r) (hF : ∀ r, ρ (vars r) = some false → ¬ P r) :
    ∃ x : Fin d → Bool, Extends ρ x ∧ ∀ r : Fin n, x (vars r) = true ↔ P r := by
  classical
  let x : Fin d → Bool := fun v ↦
    if ∃ r : Fin n, vars r = v then decide (∃ r : Fin n, vars r = v ∧ P r) else (ρ v).getD false
  have hxv : ∀ r : Fin n, x (vars r) = true ↔ P r := fun r ↦ by
    simp only [x, show ∃ r' : Fin n, vars r' = vars r from ⟨r, rfl⟩, ↓reduceIte, decide_eq_true_iff]
    exact ⟨fun ⟨r', hr', h⟩ ↦ hvars hr' ▸ h, fun h ↦ ⟨r, rfl, h⟩⟩
  refine ⟨x, (extends_iff _ _).mpr fun v b hvb ↦ ?_, hxv⟩
  by_cases hv : ∃ r : Fin n, vars r = v
  · rcases hv with ⟨r, rfl⟩
    cases b with
    | true => exact (hxv r).mpr (hT r hvb)
    | false =>
      by_contra hne
      have htr : x (vars r) = true := by cases h : x (vars r) <;> simp_all
      exact hF r hvb ((hxv r).mp htr)
  · simp only [x, hv, ↓reduceIte, hvb, Option.getD_some]

/-- **Unit Propagation Property 1 (combined)**: any incompletable partial assignment yields a
unit-propagation conflict on `sinzEqCNF`. -/
theorem sinzEqCNF_unitProp_conflict_of_incompletable {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d}
    (hvars : Function.Injective vars) {ρ : PartialAssign d}
    (hincomp : ¬ ∃ x : Fin d → Bool, Extends ρ x ∧ exactKCard (fun r ↦ x (vars r)) k) :
    UnitPropConflict (sinzEqCNF hk vars aux) ρ := by
  let T := Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some true
  let F := Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some false
  let U := Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = none
  by_cases hT : k < T.card
  · exact sinzEqCNF_unitProp_conflict_of_gt_k_true hk hT
  · by_cases hF : n - k < F.card
    · exact sinzEqCNF_unitProp_conflict_of_gt_nk_false hk hF
    · exfalso
      have hdisjTF : Disjoint T F := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [T, F, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; simp [h1] at h2
      have hdisjTFU : Disjoint (T ∪ F) U := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [T, F, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h | h <;> simp [h] at h2
      have hsum : T.card + F.card + U.card = n := by
        rw [← Finset.card_union_of_disjoint hdisjTF, ← Finset.card_union_of_disjoint hdisjTFU]
        have huniv : T ∪ F ∪ U = Finset.univ := by
          ext r; simp only [T, F, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          cases ρ (vars r) with | none => exact Or.inr rfl | some b => cases b <;> simp
        rw [huniv, Finset.card_fin]
      rcases Finset.exists_subset_card_eq (s := U) (n := k - T.card) (by omega) with ⟨S, hSU, hSc⟩
      rcases exists_extends_of_vars_pred hvars ρ (fun r ↦ r ∈ T ∨ r ∈ S)
        (fun r h ↦ Or.inl (by simp [T, h]))
        (fun r h hTS ↦ by
          rcases hTS with hrT | hrS
          · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hrT; simp [h] at hrT
          · have hrU := hSU hrS
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hrU; simp [h] at hrU)
        with ⟨x, hext, hx_vars⟩
      apply hincomp; refine ⟨x, hext, ?_⟩; rw [exactKCard_iff]
      have hfilt : (Finset.univ.filter fun r : Fin n ↦ x (vars r) = true) = T ∪ S := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hx_vars]
      have hdisjTS : Disjoint T S := Finset.disjoint_left.mpr fun r hrT hrS ↦ by
        have hrU := hSU hrS
        simp only [T, U, Finset.mem_filter, Finset.mem_univ, true_and] at hrT hrU; simp [hrT] at hrU
      rw [hfilt, Finset.card_union_of_disjoint hdisjTS, hSc]; omega

/-- **Unit Propagation Property 2 (exact `k` true)**: assigning no auxiliary variables and
exactly `k` primary variables `true` forces every remaining primary variable to `false`. -/
theorem sinzEqCNF_unitProp_forces_false_of_k_true {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d}
    (hvars : Function.Injective vars) (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r)
    {ρ : PartialAssign d} (haux_none : ∀ (i : Fin k) (j : Fin (n - k)), ρ (aux i j) = none)
    (hk_true : (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some true).card = k) :
    ∃ ρ' : PartialAssign d, UnitPropReachable (sinzEqCNF hk vars aux) ρ ρ' ∧
      ∀ r : Fin n, ρ (vars r) ≠ some true → ρ' (vars r) = some false := by
  rcases exists_extends_of_vars_pred hvars ρ (fun r ↦ ρ (vars r) = some true)
    (fun _ h ↦ h) (fun _ h ht ↦ by simp [h] at ht) with ⟨x₀, hext₀, hx₀_vars⟩
  have hcard₀ : exactKCard (fun r ↦ x₀ (vars r)) k := by
    rw [exactKCard_iff]; convert hk_true using 2; ext r; simp [hx₀_vars]
  let x := sinzEqExtend vars aux x₀
  have hsat := evalCNF_sinzEqCNF_extend hk haux hdisj hcard₀
  have hext : Extends ρ x := (extends_iff _ _).mpr fun v b hvb ↦ by
    by_cases hv_aux : v ∈ Set.range (Function.uncurry aux)
    · rcases hv_aux with ⟨⟨i, j⟩, rfl⟩; simp [haux_none i j] at hvb
    · dsimp [x]; rw [sinzEqExtend_of_notMem hv_aux]; exact (extends_iff _ _).mp hext₀ v b hvb
  rcases exists_unitPropReachable_no_step (sinzEqCNF hk vars aux) ρ with ⟨ρ', hreach, hclosed⟩
  have hnf : ∀ C ∈ sinzEqCNF hk vars aux, ¬ ClauseFalsified ρ' C := fun C hCF hfals ↦
    not_exists_extends_evalCNF_of_unitPropConflict
      ((unitPropConflict_iff _ _).mpr ⟨ρ', hreach, C, hCF, hfals⟩) ⟨x, hext, hsat⟩
  have hsub : (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some true) ⊆
      (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true) := fun r hr ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hreach.mono_some hr
  have hcard_le := sinz_closed_card_true_le hclosed hnf
  have hcard_eq : (Finset.univ.filter fun r : Fin n ↦ ρ' (vars r) = some true).card = k := by
    have := Finset.card_le_card hsub; omega
  have hset_eq := Finset.eq_of_subset_of_card_le hsub (by omega)
  refine ⟨ρ', hreach, fun r hr_ne ↦ ?_⟩
  have hr'_ne : ρ' (vars r) ≠ some true := fun htr ↦ by
    have hmem : r ∈ Finset.univ.filter fun s : Fin n ↦ ρ' (vars s) = some true := by simp [htr]
    rw [← hset_eq] at hmem; exact hr_ne (Finset.mem_filter.mp hmem).2
  let i := prefTrue vars ρ' r.1; let j := r.1 + 1 - i
  have hi_le_r := prefTrue_le vars ρ' r.1
  have hpn : prefTrue vars ρ' n = k := by unfold prefTrue; convert hcard_eq using 2; ext s; simp
  have hstep_r := prefTrue_succ vars ρ' r.isLt
  simp only [hr'_ne, ↓reduceIte, Nat.add_zero] at hstep_r
  have hrem := prefTrue_sub_le vars ρ' (r.1 + 1)
  have hle_n : prefTrue vars ρ' (r.1 + 1) ≤ prefTrue vars ρ' n :=
    Finset.card_le_card fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨s.isLt, hs.2⟩
  have h1 := sinz_closed_fwd_true hclosed hnf r.1 (by omega) i j (by omega) (by omega) (by omega)
    (by omega) le_rfl
  have ht_eq : n - (n - (r.1 + 1)) = r.1 + 1 := by omega
  have h2 := sinz_closed_bwd_false hclosed hnf (n - (r.1 + 1)) (by omega) (i + 1) j
    (by omega) (by omega) (by omega) (by omega) (by rw [ht_eq]; omega)
  have hbit := closed_optAux_force_lit hclosed hnf
    (mem_sinz2 (hk := hk) (vars := vars) (aux := aux) (by omega) (by omega) (by omega)) h1 h2
  have hr_eq : (⟨i + j - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp; omega)
  simpa [hr_eq] using hbit

/-- **Unit Propagation Property 2 (exact `n - k` false, dual)**: assigning no auxiliary variables
and exactly `n - k` primary variables `false` forces every remaining primary variable to `true`. -/
theorem sinzEqCNF_unitProp_forces_true_of_nk_false {n k d : ℕ} (hk : k ≤ n)
    {vars : Fin n → Fin d} {aux : Fin k → Fin (n - k) → Fin d}
    (hvars : Function.Injective vars) (haux : Function.Injective (Function.uncurry aux))
    (hdisj : ∀ (i : Fin k) (j : Fin (n - k)) (r : Fin n), aux i j ≠ vars r)
    {ρ : PartialAssign d} (haux_none : ∀ (i : Fin k) (j : Fin (n - k)), ρ (aux i j) = none)
    (hnk_false : (Finset.univ.filter fun r : Fin n ↦ ρ (vars r) = some false).card = n - k) :
    ∃ ρ' : PartialAssign d, UnitPropReachable (sinzEqCNF hk vars aux) ρ ρ' ∧
      ∀ r : Fin n, ρ (vars r) ≠ some false → ρ' (vars r) = some true := by
  have hdisjT : ∀ (j : Fin (n - k)) (i : Fin (n - (n - k))) (r : Fin n),
      auxT hk aux j i ≠ vars r := fun j i r ↦ hdisj ⟨i.1, by omega⟩ j r
  have hnoneT : ∀ j i, negPartial ρ (auxT hk aux j i) = none := fun j i ↦
    (negPartial_eq_none _ _).mpr (haux_none ⟨i.1, by omega⟩ j)
  have hcardT : (Finset.univ.filter fun r : Fin n ↦ negPartial ρ (vars r) = some true).card =
      n - k := by convert hnk_false using 2; ext r; simp [negPartial_eq_some]
  rcases sinzEqCNF_unitProp_forces_false_of_k_true (Nat.sub_le n k) hvars (auxT_injective hk haux)
    hdisjT hnoneT hcardT with ⟨ρ', hreach, hforce⟩
  have hdual : ∀ C, C ∈ sinzEqCNF hk vars aux ↔
      C.image Literal.negate ∈ sinzEqCNF (Nat.sub_le n k) vars (auxT hk aux) := fun C ↦ by
    rw [sinzEqCNF_dual_mem, image_negate_invol]
  refine ⟨negPartial ρ', by simpa [negPartial_invol] using unitPropReachable_of_dual hdual hreach,
    fun r hr ↦ (negPartial_eq_some _ _ _).mpr
      (hforce r fun h ↦ hr ((negPartial_eq_some _ _ _).mp h))⟩

/-! ### 4. Lexicographic Comparison CNF Encoding -/

/-- Big-endian unsigned binary value of a Boolean vector `a : Fin n → Bool` (`a 0` is MSB). -/
def bitsVal {n : ℕ} (a : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if a i then 2 ^ (n - 1 - i.1) else 0

lemma bitsVal_def {n : ℕ} (a : Fin n → Bool) :
    bitsVal a = ∑ i : Fin n, if a i then 2 ^ (n - 1 - i.1) else 0 := by unfold bitsVal; rfl

/-- Optional auxiliary literal `c_{idx}` (1-based `1 ≤ idx ≤ n - 1`), dropped for `0` and `n`. -/
def optLexLit {n d : ℕ} (c : Fin (n - 1) → Fin d) (idx : ℕ) (pol : Bool) : Finset (Literal d) :=
  if h : 1 ≤ idx ∧ idx ≤ n - 1 then {Literal.mk (c ⟨idx - 1, by omega⟩) pol} else ∅

lemma optLexLit_def {n d : ℕ} (c : Fin (n - 1) → Fin d) (idx : ℕ) (pol : Bool) :
    optLexLit c idx pol =
      if h : 1 ≤ idx ∧ idx ≤ n - 1 then {Literal.mk (c ⟨idx - 1, by omega⟩) pol} else ∅ := by
  unfold optLexLit; rfl

/-- Literal lexicographic comparison CNF formula with Clauses 3–5 indexed `1..n` and `c_0, c_n`
dropped. -/
def lexLeCNF_literal {n d : ℕ} (a b : Fin n → Fin d) (c : Fin (n - 1) → Fin d) : CNF d :=
  (List.finRange (n - 2)).map (fun i ↦
    {Literal.mk (c ⟨i.1, by omega⟩) false, Literal.mk (c ⟨i.1 + 1, by omega⟩) true}) ++
  (List.finRange n).map (fun i ↦
    optLexLit c i.1 true ∪ {Literal.mk (a i) false, Literal.mk (b i) true}) ++
  (List.finRange n).map (fun i ↦
    optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) false ∪
      {Literal.mk (a i) true, Literal.mk (b i) true}) ++
  (List.finRange n).map (fun i ↦
    optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) false ∪
      {Literal.mk (a i) false, Literal.mk (b i) false}) ++
  (List.finRange n).map (fun i ↦
    optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) true ∪
      {Literal.mk (a i) true, Literal.mk (b i) false})

lemma lexLeCNF_literal_def {n d : ℕ} (a b : Fin n → Fin d) (c : Fin (n - 1) → Fin d) :
    lexLeCNF_literal a b c =
      (List.finRange (n - 2)).map (fun i ↦
        {Literal.mk (c ⟨i.1, by omega⟩) false, Literal.mk (c ⟨i.1 + 1, by omega⟩) true}) ++
      (List.finRange n).map (fun i ↦
        optLexLit c i.1 true ∪ {Literal.mk (a i) false, Literal.mk (b i) true}) ++
      (List.finRange n).map (fun i ↦
        optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) false ∪
          {Literal.mk (a i) true, Literal.mk (b i) true}) ++
      (List.finRange n).map (fun i ↦
        optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) false ∪
          {Literal.mk (a i) false, Literal.mk (b i) false}) ++
      (List.finRange n).map (fun i ↦
        optLexLit c i.1 true ∪ optLexLit c (i.1 + 1) true ∪
          {Literal.mk (a i) true, Literal.mk (b i) false}) := by unfold lexLeCNF_literal; rfl

private lemma lexLeCNF_literal_cl35 {d : ℕ} {a b : Fin 2 → Fin d} {c : Fin 1 → Fin d}
    {x : Fin d → Bool} (ha0 : x (a 0) = false) (hb0 : x (b 0) = false)
    (hsat : evalCNF (lexLeCNF_literal a b c) x = true) :
    x (c 0) = false ∧
      (x (c 0) = true ∨ x (a 1) = true ∨ x (b 1) = true) ∧
      (x (c 0) = true ∨ x (a 1) = true ∨ x (b 1) = false) := by
  rw [lexLeCNF_literal_def, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsat
  have hcl3 := hsat.1.1.2; have hcl5 := hsat.2
  rw [evalCNF_map, List.all_eq_true] at hcl3 hcl5
  have hcl : ∀ (p q : Bool),
      evalClause (optLexLit (n := 2) c 1 true ∪ optLexLit (n := 2) c 2 p ∪
        {Literal.mk (a 1) true, Literal.mk (b 1) q}) x = true →
      x (c 0) = true ∨ x (a 1) = true ∨ x (b 1) = q := fun p q h ↦ by
    rcases evalClause_eq_true_iff.mp h with ⟨l, hl, he⟩
    simp only [optLexLit_def, Nat.reduceSub, show ¬ (1 ≤ 2 ∧ 2 ≤ 1) by omega, ↓reduceDIte,
      le_refl, and_self, Finset.union_empty, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp_all
  refine ⟨?_, hcl false true (hcl3 1 (List.mem_finRange 1)),
    hcl true false (hcl5 1 (List.mem_finRange 1))⟩
  rcases evalClause_eq_true_iff.mp (hcl3 0 (List.mem_finRange 0)) with ⟨l, hl, he⟩
  simp only [optLexLit_def, Fin.val_zero, Nat.reduceSub, Nat.reduceAdd,
    show ¬ (1 ≤ 0 ∧ 0 ≤ 1) by omega, ↓reduceDIte, le_refl, and_self, Finset.empty_union,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | rfl <;> simp_all

/-- Erratum counterexample (equal inputs): for `n = 2`, `a = (false, false)` and
`b = (false, false)` satisfy `bitsVal a ≤ bitsVal b` yet `lexLeCNF_literal` is unsatisfiable. -/
theorem lexLeCNF_literal_unsat_equal {d : ℕ} (a b : Fin 2 → Fin d) (c : Fin 1 → Fin d) :
    bitsVal ![false, false] ≤ bitsVal ![false, false] ∧
      ¬ ∃ x : Fin d → Bool, (∀ i : Fin 2, x (a i) = ![false, false] i) ∧
        (∀ i : Fin 2, x (b i) = ![false, false] i) ∧ evalCNF (lexLeCNF_literal a b c) x = true := by
  refine ⟨le_rfl, fun ⟨x, ha, hb, hsat⟩ ↦ ?_⟩
  rcases lexLeCNF_literal_cl35 (ha 0) (hb 0) hsat with ⟨hc0, h3, _⟩
  have ha1 : x (a 1) = false := ha 1; have hb1 : x (b 1) = false := hb 1; simp_all

/-- Erratum counterexample (strict inequality): for `n = 2`, `a = (false, false)` and
`b = (false, true)` satisfy `bitsVal a < bitsVal b` yet `lexLeCNF_literal` is unsatisfiable. -/
theorem lexLeCNF_literal_unsat_strict_lt {d : ℕ} (a b : Fin 2 → Fin d) (c : Fin 1 → Fin d) :
    bitsVal ![false, false] < bitsVal ![false, true] ∧
      ¬ ∃ x : Fin d → Bool, (∀ i : Fin 2, x (a i) = ![false, false] i) ∧
        (∀ i : Fin 2, x (b i) = ![false, true] i) ∧ evalCNF (lexLeCNF_literal a b c) x = true := by
  refine ⟨by rw [bitsVal_def, bitsVal_def]; decide, fun ⟨x, ha, hb, hsat⟩ ↦ ?_⟩
  rcases lexLeCNF_literal_cl35 (ha 0) (hb 0) hsat with ⟨hc0, _, h5⟩
  have ha1 : x (a 1) = false := ha 1; have hb1 : x (b 1) = true := hb 1; simp_all

/-- Sharp repaired lexicographic comparison CNF encoding (`bitsVal a ≤ bitsVal b`):
Clause 1 over `1..n-2`, Clause 2 over `1..n`, and Clauses 3–5 over `1..n-1`. -/
def lexLeCNF {n d : ℕ} (a b : Fin n → Fin d) (c : Fin (n - 1) → Fin d) : CNF d :=
  (List.finRange (n - 2)).map (fun i ↦
    {Literal.mk (c ⟨i.1, by omega⟩) false, Literal.mk (c ⟨i.1 + 1, by omega⟩) true}) ++
  (List.finRange n).map (fun i ↦
    optLexLit c i.1 true ∪ {Literal.mk (a i) false, Literal.mk (b i) true}) ++
  (List.finRange (n - 1)).map (fun i ↦
    optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) true,
      Literal.mk (b ⟨i.1, by omega⟩) true, Literal.mk (c i) false}) ++
  (List.finRange (n - 1)).map (fun i ↦
    optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) false,
      Literal.mk (b ⟨i.1, by omega⟩) false, Literal.mk (c i) false}) ++
  (List.finRange (n - 1)).map (fun i ↦
    optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) true,
      Literal.mk (b ⟨i.1, by omega⟩) false, Literal.mk (c i) true})

lemma lexLeCNF_def {n d : ℕ} (a b : Fin n → Fin d) (c : Fin (n - 1) → Fin d) :
    lexLeCNF a b c =
      (List.finRange (n - 2)).map (fun i ↦
        {Literal.mk (c ⟨i.1, by omega⟩) false, Literal.mk (c ⟨i.1 + 1, by omega⟩) true}) ++
      (List.finRange n).map (fun i ↦
        optLexLit c i.1 true ∪ {Literal.mk (a i) false, Literal.mk (b i) true}) ++
      (List.finRange (n - 1)).map (fun i ↦
        optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) true,
          Literal.mk (b ⟨i.1, by omega⟩) true, Literal.mk (c i) false}) ++
      (List.finRange (n - 1)).map (fun i ↦
        optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) false,
          Literal.mk (b ⟨i.1, by omega⟩) false, Literal.mk (c i) false}) ++
      (List.finRange (n - 1)).map (fun i ↦
        optLexLit c i.1 true ∪ {Literal.mk (a ⟨i.1, by omega⟩) true,
          Literal.mk (b ⟨i.1, by omega⟩) false, Literal.mk (c i) true}) := by unfold lexLeCNF; rfl

private def prefixVal {n : ℕ} (a : Fin n → Bool) (m : ℕ) : ℕ :=
  ∑ i : Fin n, if i.1 < m then (if a i then 2 ^ (m - 1 - i.1) else 0) else 0

private lemma prefixVal_self {n : ℕ} (a : Fin n → Bool) : prefixVal a n = bitsVal a := by
  rw [prefixVal, bitsVal_def]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private lemma prefixVal_succ {n : ℕ} (a : Fin n → Bool) {m : ℕ} (hm : m < n) :
    prefixVal a (m + 1) = 2 * prefixVal a m + if a ⟨m, hm⟩ then 1 else 0 := by
  unfold prefixVal; rw [Finset.mul_sum]
  let idx : Fin n := ⟨m, hm⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
    ← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ 2 * if i.1 < m then (if a i then 2 ^ (m - 1 - i.1) else 0) else 0)
      (Finset.mem_univ idx)]
  simp only [idx, Nat.lt_succ_self, ↓reduceIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    lt_self_iff_false, mul_zero, zero_add]
  rw [Nat.add_comm]; congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ m := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
  by_cases hlt : i.1 < m
  · simp only [show i.1 < m + 1 by omega, hlt, ↓reduceIte]
    cases a i with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [show m - i.1 = (m - 1 - i.1) + 1 by omega, pow_succ, Nat.mul_comm]
  · simp [show ¬ i.1 < m + 1 by omega, hlt]

private def lexAuxVal {n d : ℕ} (c : Fin (n - 1) → Fin d) (x : Fin d → Bool) (m : ℕ) : Bool :=
  if h : 1 ≤ m ∧ m ≤ n - 1 then x (c ⟨m - 1, by omega⟩) else false

private lemma evalClause_optLexLit_union {n d : ℕ} {c : Fin (n - 1) → Fin d} {x : Fin d → Bool}
    (m : ℕ) (C : Finset (Literal d)) :
    evalClause (optLexLit c m true ∪ C) x = true ↔
      lexAuxVal c x m = true ∨ evalClause C x = true := by
  rw [evalClause_union, Bool.or_eq_true]; unfold optLexLit lexAuxVal
  split_ifs with h
  · rw [evalClause_singleton, Literal.eval_mk_true]
  · simp

private lemma lexLeCNF_invariant {n d : ℕ} {a b : Fin n → Fin d} {c : Fin (n - 1) → Fin d}
    {x : Fin d → Bool} (hsat : evalCNF (lexLeCNF a b c) x = true) :
    ∀ m < n, prefixVal (fun i ↦ x (a i)) m ≤ prefixVal (fun i ↦ x (b i)) m ∧
      (lexAuxVal c x m = true ↔
        prefixVal (fun i ↦ x (a i)) m < prefixVal (fun i ↦ x (b i)) m) := by
  rw [lexLeCNF_def, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsat
  rcases hsat with ⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩
  rw [evalCNF_map, List.all_eq_true] at hc1 hc2 hc3 hc4 hc5
  have h1 : ∀ i : Fin (n - 2), x (c ⟨i.1, by omega⟩) = true → x (c ⟨i.1 + 1, by omega⟩) = true :=
    fun i ↦ (evalClause_imp _ _ x).mp (hc1 i (List.mem_finRange i))
  have h2 : ∀ i : Fin n, lexAuxVal c x i.1 = true ∨ (x (a i) = true → x (b i) = true) := fun i ↦ by
    have hi := hc2 i (List.mem_finRange i); rwa [evalClause_optLexLit_union, evalClause_imp] at hi
  have h3 : ∀ i : Fin (n - 1), lexAuxVal c x i.1 = true ∨ x (a ⟨i.1, by omega⟩) = true ∨
      x (b ⟨i.1, by omega⟩) = true ∨ x (c i) = false := fun i ↦ by
    have hi := hc3 i (List.mem_finRange i); rw [evalClause_optLexLit_union, evalClause_triple] at hi
    simpa [Bool.or_eq_true, Literal.eval_mk_true, Literal.eval_mk_false, or_assoc] using hi
  have h4 : ∀ i : Fin (n - 1), lexAuxVal c x i.1 = true ∨ x (a ⟨i.1, by omega⟩) = false ∨
      x (b ⟨i.1, by omega⟩) = false ∨ x (c i) = false := fun i ↦ by
    have hi := hc4 i (List.mem_finRange i); rw [evalClause_optLexLit_union, evalClause_triple] at hi
    simpa [Bool.or_eq_true, Literal.eval_mk_true, Literal.eval_mk_false, or_assoc] using hi
  have h5 : ∀ i : Fin (n - 1), lexAuxVal c x i.1 = true ∨ x (a ⟨i.1, by omega⟩) = true ∨
      x (b ⟨i.1, by omega⟩) = false ∨ x (c i) = true := fun i ↦ by
    have hi := hc5 i (List.mem_finRange i); rw [evalClause_optLexLit_union, evalClause_triple] at hi
    simpa [Bool.or_eq_true, Literal.eval_mk_true, Literal.eval_mk_false, or_assoc] using hi
  intro m; induction m with
  | zero => intro _; simp [prefixVal, lexAuxVal]
  | succ m ih =>
    intro hm; rcases ih (by omega) with ⟨hle, hlt_iff⟩
    rw [prefixVal_succ _ (by omega), prefixVal_succ _ (by omega)]
    have hcm1 : lexAuxVal c x (m + 1) = x (c ⟨m, by omega⟩) := by
      unfold lexAuxVal; split_ifs; · rfl
      · omega
    have h2m := h2 ⟨m, by omega⟩; have h3m := h3 ⟨m, by omega⟩
    have h4m := h4 ⟨m, by omega⟩; have h5m := h5 ⟨m, by omega⟩; dsimp at h2m h3m h4m h5m
    by_cases hcm : lexAuxVal c x m = true
    · have hlt := hlt_iff.mp hcm
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        subst hm0; simp [lexAuxVal] at hcm
      have hcm_eq : x (c ⟨m - 1, by omega⟩) = true := by
        unfold lexAuxVal at hcm; split_ifs at hcm; exact hcm
      have hcnext : x (c ⟨m, by omega⟩) = true := by
        have := h1 ⟨m - 1, by omega⟩ hcm_eq
        rwa [show (⟨m - 1 + 1, by omega⟩ : Fin (n - 1)) = ⟨m, by omega⟩ from
          Fin.ext (by dsimp; omega)] at this
      rw [hcm1, hcnext]
      exact ⟨by cases x (a ⟨m, by omega⟩) <;> cases x (b ⟨m, by omega⟩) <;> simp <;> omega,
        by simp only [true_iff]
           cases x (a ⟨m, by omega⟩) <;> cases x (b ⟨m, by omega⟩) <;> simp <;> omega⟩
    · have hcmf : lexAuxVal c x m = false := by cases h : lexAuxVal c x m <;> simp_all
      have heq_ab : prefixVal (fun i ↦ x (a i)) m = prefixVal (fun i ↦ x (b i)) m := by
        have : ¬ prefixVal (fun i ↦ x (a i)) m < prefixVal (fun i ↦ x (b i)) m :=
          fun hlt ↦ hcm (hlt_iff.mpr hlt)
        omega
      rw [heq_ab, hcm1]
      cases ha : x (a ⟨m, by omega⟩) <;> cases hb : x (b ⟨m, by omega⟩) <;> simp_all

/-- **Unconditional soundness of `lexLeCNF`**: any satisfying assignment obeys
`bitsVal (x ∘ a) ≤ bitsVal (x ∘ b)`. -/
theorem bitsVal_le_of_evalCNF_lexLeCNF {n d : ℕ} {a b : Fin n → Fin d}
    {c : Fin (n - 1) → Fin d} {x : Fin d → Bool} (hsat : evalCNF (lexLeCNF a b c) x = true) :
    bitsVal (fun i ↦ x (a i)) ≤ bitsVal (fun i ↦ x (b i)) := by
  cases n with
  | zero => simp [bitsVal_def]
  | succ m =>
    rcases lexLeCNF_invariant hsat m (by omega) with ⟨hle, hlt_iff⟩
    rw [← prefixVal_self, ← prefixVal_self,
      prefixVal_succ _ (by omega), prefixVal_succ _ (by omega)]
    rw [lexLeCNF_def, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append,
      Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hsat
    have hc2 := hsat.1.1.1.2; rw [evalCNF_map, List.all_eq_true] at hc2
    have hm := hc2 ⟨m, by omega⟩ (List.mem_finRange _)
    rw [evalClause_optLexLit_union, evalClause_imp] at hm
    rcases hm with hlt | himp
    · have := hlt_iff.mp hlt
      cases x (a ⟨m, by omega⟩) <;> cases x (b ⟨m, by omega⟩) <;> simp <;> omega
    · cases ha : x (a ⟨m, by omega⟩) <;> cases hb : x (b ⟨m, by omega⟩) <;>
        simp [ha, hb] at himp ⊢ <;> omega

private def lexLeExtend {n d : ℕ} (a b : Fin n → Fin d) (c : Fin (n - 1) → Fin d)
    (x : Fin d → Bool) (v : Fin d) : Bool :=
  if ∃ i : Fin (n - 1), c i = v then
    decide (∃ i : Fin (n - 1), c i = v ∧
      prefixVal (fun r ↦ x (a r)) (i.1 + 1) < prefixVal (fun r ↦ x (b r)) (i.1 + 1))
  else x v

private lemma lexLeExtend_of_notMem {n d : ℕ} {a b : Fin n → Fin d} {c : Fin (n - 1) → Fin d}
    {x : Fin d → Bool} {v : Fin d} (hv : v ∉ Set.range c) : lexLeExtend a b c x v = x v := by
  unfold lexLeExtend; split_ifs with h; · exact False.elim (hv h)
  · rfl

private lemma lexLeExtend_c {n d : ℕ} {a b : Fin n → Fin d} {c : Fin (n - 1) → Fin d}
    (hc : Function.Injective c) (x : Fin d → Bool) (i : Fin (n - 1)) :
    lexLeExtend a b c x (c i) =
      decide (prefixVal (fun r ↦ x (a r)) (i.1 + 1) < prefixVal (fun r ↦ x (b r)) (i.1 + 1)) := by
  unfold lexLeExtend; split_ifs with h
  · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
    exact ⟨fun ⟨j, hj, hlt⟩ ↦ hc hj ▸ hlt, fun hlt ↦ ⟨i, rfl, hlt⟩⟩
  · exact False.elim (h ⟨i, rfl⟩)

private lemma prefixVal_le_of_bitsVal_le {n : ℕ} {u v : Fin n → Bool}
    (hle : bitsVal u ≤ bitsVal v) : ∀ m ≤ n, prefixVal u m ≤ prefixVal v m := by
  have hstep : ∀ k < n, prefixVal u (k + 1) ≤ prefixVal v (k + 1) →
      prefixVal u k ≤ prefixVal v k := fun k hk h ↦ by
    rw [prefixVal_succ _ hk, prefixVal_succ _ hk] at h
    cases hu : u ⟨k, hk⟩ <;> cases hv : v ⟨k, hk⟩ <;> simp [hu, hv] at h <;> omega
  suffices ∀ t ≤ n, prefixVal u (n - t) ≤ prefixVal v (n - t) by
    intro m hm; simpa [show n - (n - m) = m by omega] using this (n - m) (by omega)
  intro t; induction t with
  | zero => intro _; simpa [prefixVal_self] using hle
  | succ t ih =>
    intro ht; have hprev := ih (by omega)
    exact hstep (n - (t + 1)) (by omega) (by rwa [show n - (t + 1) + 1 = n - t by omega])

private lemma evalCNF_lexLeCNF_extend {n d : ℕ} {a b : Fin n → Fin d} {c : Fin (n - 1) → Fin d}
    (hc : Function.Injective c) (hdisj_a : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ a j)
    (hdisj_b : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ b j)
    {x : Fin d → Bool} (hle : bitsVal (fun i ↦ x (a i)) ≤ bitsVal (fun i ↦ x (b i))) :
    evalCNF (lexLeCNF a b c) (lexLeExtend a b c x) = true := by
  have hya : ∀ i : Fin n, lexLeExtend a b c x (a i) = x (a i) := fun i ↦
    lexLeExtend_of_notMem fun ⟨j, hj⟩ ↦ hdisj_a j i hj
  have hyb : ∀ i : Fin n, lexLeExtend a b c x (b i) = x (b i) := fun i ↦
    lexLeExtend_of_notMem fun ⟨j, hj⟩ ↦ hdisj_b j i hj
  have hyc : ∀ i : Fin (n - 1), lexLeExtend a b c x (c i) = true ↔
      prefixVal (fun r ↦ x (a r)) (i.1 + 1) < prefixVal (fun r ↦ x (b r)) (i.1 + 1) := fun i ↦ by
    rw [lexLeExtend_c hc, decide_eq_true_iff]
  have haux : ∀ m < n, lexAuxVal c (lexLeExtend a b c x) m = true ↔
      prefixVal (fun r ↦ x (a r)) m < prefixVal (fun r ↦ x (b r)) m := fun m hm ↦ by
    unfold lexAuxVal; split_ifs with h
    · rw [hyc]; dsimp only; rw [show m - 1 + 1 = m by omega]
    · have hm0 : m = 0 := by omega
      subst hm0; simp [prefixVal]
  have hpref_le := prefixVal_le_of_bitsVal_le hle
  rw [lexLeCNF_def, evalCNF_append, evalCNF_append, evalCNF_append, evalCNF_append,
    Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [evalCNF_map, List.all_eq_true]; intro i _
    rw [evalClause_imp, hyc, hyc]; intro hlt; have hi1 : i.1 + 1 < n := by omega
    change prefixVal (fun r ↦ x (a r)) (i.1 + 1 + 1) < prefixVal (fun r ↦ x (b r)) (i.1 + 1 + 1)
    rw [prefixVal_succ _ hi1, prefixVal_succ _ hi1]; dsimp at hlt
    cases x (a ⟨i.1 + 1, hi1⟩) <;> cases x (b ⟨i.1 + 1, hi1⟩) <;> simp <;> omega
  · rw [evalCNF_map, List.all_eq_true]; intro i _
    rw [evalClause_optLexLit_union, evalClause_imp, haux i.1 i.isLt, hya, hyb]
    have h1 := hpref_le (i.1 + 1) (by omega)
    rw [prefixVal_succ _ i.isLt, prefixVal_succ _ i.isLt] at h1
    by_cases hlt : prefixVal (fun r ↦ x (a r)) i.1 < prefixVal (fun r ↦ x (b r)) i.1
    · exact Or.inl hlt
    · right; have h0 := hpref_le i.1 (by omega)
      cases ha : x (a i) <;> cases hb : x (b i) <;> simp [ha, hb] at h1 ⊢; omega
  all_goals
    rw [evalCNF_map, List.all_eq_true]; intro i _
    rw [evalClause_optLexLit_union, evalClause_triple, haux i.1 (by omega)]
    simp only [Bool.or_eq_true, Literal.eval_mk_true, Literal.eval_mk_false,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hya, hyb, hyc]
    by_cases hlt : prefixVal (fun r ↦ x (a r)) i.1 < prefixVal (fun r ↦ x (b r)) i.1
    · exact Or.inl hlt
    · right; have h0 := hpref_le i.1 (by omega)
      have heq : prefixVal (fun r ↦ x (a r)) i.1 = prefixVal (fun r ↦ x (b r)) i.1 := by omega
      rw [prefixVal_succ _ (by omega), prefixVal_succ _ (by omega), heq]
      cases x (a ⟨i.1, by omega⟩) <;> cases x (b ⟨i.1, by omega⟩) <;> simp

/-- **Completeness and unique auxiliary extension of `lexLeCNF`**. -/
theorem existsUnique_evalCNF_lexLeCNF_of_bitsVal_le {n d : ℕ} {a b : Fin n → Fin d}
    {c : Fin (n - 1) → Fin d} (hc : Function.Injective c)
    (hdisj_a : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ a j)
    (hdisj_b : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ b j)
    {x : Fin d → Bool} (hle : bitsVal (fun i ↦ x (a i)) ≤ bitsVal (fun i ↦ x (b i))) :
    ∃! x' : Fin d → Bool,
      (∀ v ∉ Set.range c, x' v = x v) ∧ evalCNF (lexLeCNF a b c) x' = true := by
  refine ⟨lexLeExtend a b c x,
    ⟨fun _ hv ↦ lexLeExtend_of_notMem hv, evalCNF_lexLeCNF_extend hc hdisj_a hdisj_b hle⟩, ?_⟩
  rintro x' ⟨hagree, hsat⟩
  have ha_eq : (fun i ↦ x' (a i)) = (fun i ↦ x (a i)) :=
    funext fun i ↦ hagree (a i) fun ⟨j, hj⟩ ↦ hdisj_a j i hj
  have hb_eq : (fun i ↦ x' (b i)) = (fun i ↦ x (b i)) :=
    funext fun i ↦ hagree (b i) fun ⟨j, hj⟩ ↦ hdisj_b j i hj
  ext v; by_cases hv : v ∈ Set.range c
  · rcases hv with ⟨i, rfl⟩
    have hinv := (lexLeCNF_invariant hsat (i.1 + 1) (by omega)).2
    have haux_eq : lexAuxVal c x' (i.1 + 1) = x' (c i) := by
      unfold lexAuxVal; split_ifs; · rfl
      · omega
    rw [haux_eq] at hinv
    rw [lexLeExtend_c hc, Bool.eq_iff_iff, decide_eq_true_iff, hinv, ha_eq, hb_eq]
  · rw [hagree v hv, lexLeExtend_of_notMem hv]

/-- **Equisatisfiability of `lexLeCNF`**. -/
theorem exists_evalCNF_lexLeCNF_iff_bitsVal_le {n d : ℕ} {a b : Fin n → Fin d}
    {c : Fin (n - 1) → Fin d} (hc : Function.Injective c)
    (hdisj_a : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ a j)
    (hdisj_b : ∀ (i : Fin (n - 1)) (j : Fin n), c i ≠ b j) (x : Fin d → Bool) :
    (∃ x' : Fin d → Bool, (∀ v ∉ Set.range c, x' v = x v) ∧ evalCNF (lexLeCNF a b c) x' = true) ↔
      bitsVal (fun i ↦ x (a i)) ≤ bitsVal (fun i ↦ x (b i)) := by
  refine ⟨fun ⟨x', hagree, hsat⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have ha_eq : (fun i ↦ x' (a i)) = (fun i ↦ x (a i)) :=
      funext fun i ↦ hagree (a i) fun ⟨j, hj⟩ ↦ hdisj_a j i hj
    have hb_eq : (fun i ↦ x' (b i)) = (fun i ↦ x (b i)) :=
      funext fun i ↦ hagree (b i) fun ⟨j, hj⟩ ↦ hdisj_b j i hj
    rw [← ha_eq, ← hb_eq]; exact bitsVal_le_of_evalCNF_lexLeCNF hsat
  · rcases existsUnique_evalCNF_lexLeCNF_of_bitsVal_le hc hdisj_a hdisj_b hle with ⟨x', hx', _⟩
    exact ⟨x', hx'⟩

end Papers.arxiv_2203_02283
