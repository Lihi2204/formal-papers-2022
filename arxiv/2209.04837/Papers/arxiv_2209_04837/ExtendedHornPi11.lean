module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.ExtendedHorn
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic.FinCases

/-!
# Embedding `Π¹₁` into `Π²₁-EHORN^r` and Infinite-Structure Separation

This module establishes the all-structure inclusion and infinite-structure separation for
`SO-EHORN^r` in Section 5 of Feng and Zhao (`arXiv:2209.04837`, `revisedhorn.tex:1265-1323`):

* **`pi11_to_pi21EhornR`**: On ALL structures (empty, finite, and infinite), every `Π¹₁` formula
  is equivalent to a `Π²₁-EHORN^r` formula (hence to an `SO-EHORN^r` formula,
  `pi11_to_soEhornR`), proved by a uniform Tseitin compilation using universal subformula
  predicates `T_θ` and one existential failure witness `R_i` per Tseitin requirement.
* **`soEhornR_not_subset_pi11_all`**: On arbitrary (possibly infinite) structures, the converse
  fails: the existential `SO-EHORN^r` sentence encoding `¬ dagFormula` (`not acyclic`) is not
  equivalent to any `Π¹₁` sentence across all `digraphLang`-structures `M : Type`, proved via
  the first-order compactness theorem (`Theory.isSatisfiable_iff_isFinitelySatisfiable`).

For **Theorem 4** (`SO-EHORN^r ≡ Π¹₁` on all finite structures), **Corollary 7**, and
**Corollary 8**, see `ExtendedHornFinite.lean`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure

universe u v w

/-! ### `Π¹₁ ⊆ Π²₁-EHORN^r ⊆ SO-EHORN^r` on All Structures (Tseitin Compilation) -/

section Pi11ToEHORN

private def castPred {M : Type w} {a b : ℕ} (h : a = b) (S : Set (Fin a → M)) :
    Set (Fin b → M) :=
  {x | x ∘ Fin.cast h ∈ S}

private lemma castPred_castPred {M : Type w} {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (S : Set (Fin a → M)) :
    castPred h₂ (castPred h₁ S) = castPred (h₁.trans h₂) S := by
  subst h₁; subst h₂; rfl

private lemma castPred_relInterp {V : Type} {ar : V → ℕ} {M : Type w}
    (R : RelInterp ar M) {a b : V} (h : a = b) {c : ℕ} (hb : ar b = c) :
    castPred hb (R b) = castPred ((congrArg ar h).trans hb) (R a) := by
  subst h; rfl

private lemma addCases_of_castAdd {m n : ℕ} {ar : Fin (m + n) → ℕ} {M : Type w}
    (L : RelInterp (fun i => ar (Fin.castAdd n i)) M)
    (R : RelInterp (fun j => ar (Fin.natAdd m j)) M)
    {k : Fin (m + n)} {i : Fin m} (h : k = Fin.castAdd n i) :
    Fin.addCases (motive := fun x => Set (Fin (ar x) → M)) L R k =
      castPred (congrArg ar h.symm) (L i) := by
  subst h; rw [Fin.addCases_left]; ext x; simp [castPred, Function.comp_def]

private lemma addCases_of_natAdd {m n : ℕ} {ar : Fin (m + n) → ℕ} {M : Type w}
    (L : RelInterp (fun i => ar (Fin.castAdd n i)) M)
    (R : RelInterp (fun j => ar (Fin.natAdd m j)) M)
    {k : Fin (m + n)} {j : Fin n} (h : k = Fin.natAdd m j) :
    Fin.addCases (motive := fun x => Set (Fin (ar x) → M)) L R k =
      castPred (congrArg ar h.symm) (R j) := by
  subst h; rw [Fin.addCases_right]; ext x; simp [castPred, Function.comp_def]

private lemma evalPrefix_eq_castAdd {M : Type w} :
    ∀ {m n : ℕ} (h : m = n + 1) (q : Fin m → SOQuantifier) (ar : Fin m → ℕ)
      (_ : q ⟨0, by omega⟩ = .all) (P : RelInterp ar M → Prop),
      evalPrefix q ar P ↔
        ∀ A : Set (Fin (ar ⟨0, by omega⟩) → M),
          evalPrefix (fun i : Fin n => q ⟨i.val + 1, by omega⟩)
            (fun i : Fin n => ar ⟨i.val + 1, by omega⟩)
            (fun Rs => P fun k : Fin m =>
              if hk : k.val = 0 then
                castPred (congrArg ar (Fin.ext hk.symm)) A
              else
                castPred (congrArg ar (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))))
                  (Rs ⟨k.val - 1, by omega⟩))
  | _, _, rfl, q, ar, hq0, P => by
    have hq0' : q 0 = .all := hq0
    rw [evalPrefix_succ, hq0']
    refine forall_congr' fun A => evalPrefix_congr fun Rs => ?_
    refine iff_of_eq (congrArg P (funext fun k => ?_))
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [Fin.cons_zero, Fin.val_zero, ↓reduceDIte]
      rfl
    · simp only [Fin.cons_succ, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceDIte]
      have hIdx : (⟨(j.val + 1) - 1, by omega⟩ : Fin _) = j := by
        ext; exact Nat.add_sub_cancel j.val 1
      cases hIdx
      rfl

/-- Evaluate a `Π²₁` quantifier prefix splitting at `n₁` universal followed by `n₂` existential
second-order quantifiers. -/
theorem evalPrefix_all_append_ex {M : Type w} {n₁ n₂ : ℕ}
    (q : Fin (n₁ + n₂) → SOQuantifier) (ar : Fin (n₁ + n₂) → ℕ)
    (hq₁ : ∀ i : Fin n₁, q (Fin.castAdd n₂ i) = .all)
    (hq₂ : ∀ j : Fin n₂, q (Fin.natAdd n₁ j) = .ex)
    (P : RelInterp ar M → Prop) :
    evalPrefix q ar P ↔
      ∀ (P_all : RelInterp (fun i : Fin n₁ => ar (Fin.castAdd n₂ i)) M),
      ∃ (R_ex : RelInterp (fun j : Fin n₂ => ar (Fin.natAdd n₁ j)) M),
        P (Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all R_ex) := by
  induction n₁ with
  | zero =>
    have hq₂' : ∀ i : Fin (0 + n₂), q i = .ex := fun i => by
      have h := hq₂ ⟨i.val, lt_of_lt_of_eq i.isLt (Nat.zero_add n₂)⟩
      rwa [show Fin.natAdd 0 ⟨i.val, lt_of_lt_of_eq i.isLt (Nat.zero_add n₂)⟩ = i from
        Fin.ext (Nat.zero_add _)] at h
    rw [evalPrefix_ex_iff hq₂']
    constructor
    · intro ⟨R, hR⟩ _
      refine ⟨fun j => R (Fin.natAdd 0 j), ?_⟩
      convert hR using 1
      funext i
      have hi : i = Fin.natAdd 0 ⟨i.val, lt_of_lt_of_eq i.isLt (Nat.zero_add n₂)⟩ :=
        Fin.ext (Nat.zero_add _).symm
      rw [hi, Fin.addCases_right]
    · intro h
      obtain ⟨R, hR⟩ := h (fun i => i.elim0)
      exact ⟨Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) (fun i => i.elim0) R, hR⟩
  | succ n₁ ih =>
    have hq0 : q ⟨0, by omega⟩ = .all := by
      have h := hq₁ 0
      rwa [show Fin.castAdd n₂ (0 : Fin (n₁ + 1)) = ⟨0, by omega⟩ from Fin.ext rfl] at h
    rw [evalPrefix_eq_castAdd (Nat.succ_add n₁ n₂) q ar hq0 P]
    let q' : Fin (n₁ + n₂) → SOQuantifier := fun i => q ⟨i.val + 1, by omega⟩
    let ar' : Fin (n₁ + n₂) → ℕ := fun i => ar ⟨i.val + 1, by omega⟩
    have hq₁' : ∀ i : Fin n₁, q' (Fin.castAdd n₂ i) = .all := fun i => by
      have h := hq₁ i.succ
      rwa [show Fin.castAdd n₂ i.succ = ⟨(Fin.castAdd n₂ i).val + 1, by omega⟩ from
        Fin.ext rfl] at h
    have hq₂' : ∀ j : Fin n₂, q' (Fin.natAdd n₁ j) = .ex := fun j => by
      have h := hq₂ j
      dsimp only [q']
      rwa [show (⟨(Fin.natAdd n₁ j).val + 1, by omega⟩ : Fin ((n₁ + 1) + n₂)) =
        Fin.natAdd (n₁ + 1) j from by ext; simp [Fin.val_natAdd]; omega]
    have hArEq : ∀ j : Fin n₂, ar' (Fin.natAdd n₁ j) = ar (Fin.natAdd (n₁ + 1) j) := fun j =>
      congrArg ar (by ext; simp [Fin.val_natAdd]; omega)
    have hCastEq : ∀ (P_all : RelInterp (fun i : Fin (n₁ + 1) => ar (Fin.castAdd n₂ i)) M)
        (R_ex : RelInterp (fun j : Fin n₂ => ar' (Fin.natAdd n₁ j)) M),
        (fun k : Fin ((n₁ + 1) + n₂) =>
          if hk : k.val = 0 then
            castPred (congrArg ar (Fin.ext hk.symm)) (P_all 0)
          else
            castPred (congrArg ar (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk))))
              ((Fin.addCases (motive := fun i => Set (Fin (ar' i) → M))
                (fun i : Fin n₁ => P_all i.succ) R_ex) ⟨k.val - 1, by omega⟩)) =
        Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all
          (fun j => castPred (hArEq j) (R_ex j)) := by
      intro P_all R_ex
      funext k
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceDIte]
        have hk' : k = Fin.castAdd n₂ 0 := Fin.ext hk0
        rw [addCases_of_castAdd P_all _ hk']
      · simp only [hk0, ↓reduceDIte]
        have hkPred : (k.val - 1) + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        by_cases hk1 : k.val < n₁ + 1
        · have hl₁ : k = Fin.castAdd n₂ ⟨k.val, hk1⟩ := Fin.ext rfl
          have hl₂ : (⟨k.val - 1, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.castAdd n₂ ⟨k.val - 1, by omega⟩ := Fin.ext rfl
          rw [addCases_of_castAdd P_all _ hl₁,
            addCases_of_castAdd (fun i : Fin n₁ => P_all i.succ) R_ex hl₂, castPred_castPred]
          have hIdx : (⟨k.val - 1, by omega⟩ : Fin n₁).succ = ⟨k.val, hk1⟩ := by
            ext; simp [hkPred]
          exact castPred_relInterp P_all hIdx.symm _
        · have hr₁ : k = Fin.natAdd (n₁ + 1) ⟨k.val - (n₁ + 1), by omega⟩ := by
            ext; simp; omega
          have hr₂ : (⟨k.val - 1, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.natAdd n₁ ⟨k.val - (n₁ + 1), by omega⟩ := by
            ext; simp; omega
          rw [addCases_of_natAdd P_all _ hr₁, addCases_of_natAdd _ R_ex hr₂, castPred_castPred,
            castPred_castPred]
    constructor
    · intro h P_all
      have ihA := (ih q' ar' hq₁' hq₂' _).1 (h (castPred (congrArg ar (Fin.ext rfl)) (P_all 0)))
        (fun i : Fin n₁ => P_all i.succ)
      obtain ⟨R_ex, hR⟩ := ihA
      refine ⟨fun j => castPred (hArEq j) (R_ex j), ?_⟩
      convert hR using 1
      rw [← hCastEq P_all R_ex]
      funext k
      split_ifs with hk
      · ext x; simp only [castPred, Set.mem_ofPred_eq, Function.comp_def, Fin.cast_cast]; rfl
      · rfl
    · intro h A
      refine (ih q' ar' hq₁' hq₂' _).2 fun P' => ?_
      let P_all : RelInterp (fun i : Fin (n₁ + 1) => ar (Fin.castAdd n₂ i)) M := fun i =>
        match i with
        | ⟨0, _⟩ => castPred (congrArg ar (Fin.ext rfl)) A
        | ⟨j + 1, hj⟩ => P' ⟨j, by omega⟩
      obtain ⟨R_ex, hR⟩ := h P_all
      refine ⟨fun j => castPred (hArEq j).symm (R_ex j), ?_⟩
      convert hR using 1
      funext k
      by_cases hk0 : k.val = 0
      · simp only [hk0, ↓reduceDIte]
        have hk' : k = Fin.castAdd n₂ 0 := Fin.ext hk0
        rw [addCases_of_castAdd P_all R_ex hk']
        ext x; simp only [P_all, castPred, Set.mem_ofPred_eq, Function.comp_def]; rfl
      · simp only [hk0, ↓reduceDIte]
        have hkPred : (k.val - 1) + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        by_cases hk1 : k.val < n₁ + 1
        · have hl₁ : k = Fin.castAdd n₂ ⟨k.val, hk1⟩ := Fin.ext rfl
          have hl₂ : (⟨k.val - 1, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.castAdd n₂ ⟨k.val - 1, by omega⟩ := Fin.ext rfl
          rw [addCases_of_castAdd P_all R_ex hl₁, addCases_of_castAdd P' _ hl₂, castPred_castPred]
          have hIdx : (⟨(k.val - 1) + 1, by omega⟩ : Fin (n₁ + 1)) = ⟨k.val, hk1⟩ := by
            ext; simp [hkPred]
          exact castPred_relInterp P_all hIdx.symm _
        · have hr₁ : k = Fin.natAdd (n₁ + 1) ⟨k.val - (n₁ + 1), by omega⟩ := by
            ext; simp; omega
          have hr₂ : (⟨k.val - 1, by omega⟩ : Fin (n₁ + n₂)) =
              Fin.natAdd n₁ ⟨k.val - (n₁ + 1), by omega⟩ := by
            ext; simp; omega
          rw [addCases_of_natAdd P_all R_ex hr₁, addCases_of_natAdd P' _ hr₂, castPred_castPred,
            castPred_castPred]

/-- Reindex a `RelationLit` along a variable-index map `f` preserving arities via `hf`. -/
private def mapRelationLit {L : Language.{u, v}} {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    {α : Type} (f : V₁ → V₂) (hf : ∀ v, ar₁ v = ar₂ (f v)) (u : RelationLit L ar₁ α) :
    RelationLit L ar₂ α where
  pos := u.pos
  rel := f u.rel
  args := fun j => u.args (Fin.cast (hf u.rel).symm j)

private def comapRelInterp {M : Type w} {V₁ V₂ : Type} {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ}
    (f : V₁ → V₂) (hf : ∀ v, ar₁ v = ar₂ (f v)) (R₂ : RelInterp ar₂ M) : RelInterp ar₁ M :=
  fun v => {t | t ∘ Fin.cast (hf v).symm ∈ R₂ (f v)}

private theorem mapRelationLit_holds {L : Language.{u, v}} {V₁ V₂ : Type}
    {ar₁ : V₁ → ℕ} {ar₂ : V₂ → ℕ} {α : Type} {M : Type w} [L.Structure M]
    (f : V₁ → V₂) (hf : ∀ v, ar₁ v = ar₂ (f v)) (u : RelationLit L ar₁ α)
    (R₂ : RelInterp ar₂ M) (v : α → M) :
    (mapRelationLit f hf u).Holds R₂ v ↔ u.Holds (comapRelInterp f hf R₂) v := by
  cases h : u.pos <;> simp [mapRelationLit, RelationLit.holds_def, comapRelInterp, h] <;> rfl

/-- A single branch `∀ x̄, (⋀ lits) ∧ (⋀ pLits) ∧ (⋀ tLits) → R(headArgs)` of a Tseitin axiom. -/
private structure TseitinBranch (L : Language.{u, v}) (free : ℕ)
    {numP : ℕ} (arP : Fin numP → ℕ) {numT : ℕ} (arT : Fin numT → ℕ) (rAr : ℕ) :
    Type (max u v) where
  width : ℕ
  lits : List (Literal L (Fin free ⊕ Fin width))
  pLits : List (RelationLit L arP (Fin free ⊕ Fin width))
  tLits : List (RelationLit L arT (Fin free ⊕ Fin width))
  headArgs : Fin rAr → L.Term (Fin free ⊕ Fin width)

private def TseitinBranch.mapT {L : Language.{u, v}} {free numP numT₁ numT₂ rAr : ℕ}
    {arP : Fin numP → ℕ} {arT₁ : Fin numT₁ → ℕ} {arT₂ : Fin numT₂ → ℕ}
    (f : Fin numT₁ → Fin numT₂) (hf : ∀ i, arT₁ i = arT₂ (f i))
    (b : TseitinBranch L free arP arT₁ rAr) :
    TseitinBranch L free arP arT₂ rAr where
  width := b.width
  lits := b.lits
  pLits := b.pLits
  tLits := b.tLits.map (mapRelationLit f hf)
  headArgs := b.headArgs

/-- A Tseitin requirement `∀ y : Fin rAr → M, ∃ branch` firing onto `y`. -/
private structure TseitinAxiom (L : Language.{u, v}) (free : ℕ)
    {numP : ℕ} (arP : Fin numP → ℕ) {numT : ℕ} (arT : Fin numT → ℕ) :
    Type (max u v) where
  rAr : ℕ
  branches : List (TseitinBranch L free arP arT rAr)

private def TseitinAxiom.mapT {L : Language.{u, v}} {free numP numT₁ numT₂ : ℕ}
    {arP : Fin numP → ℕ} {arT₁ : Fin numT₁ → ℕ} {arT₂ : Fin numT₂ → ℕ}
    (f : Fin numT₁ → Fin numT₂) (hf : ∀ i, arT₁ i = arT₂ (f i))
    (ax : TseitinAxiom L free arP arT₁) :
    TseitinAxiom L free arP arT₂ where
  rAr := ax.rAr
  branches := ax.branches.map (TseitinBranch.mapT f hf)

private def TseitinAxiom.Satisfied {L : Language.{u, v}} {free numP numT : ℕ}
    {arP : Fin numP → ℕ} {arT : Fin numT → ℕ} {M : Type w} [L.Structure M]
    (ax : TseitinAxiom L free arP arT) (P : RelInterp arP M) (T : RelInterp arT M)
    (a : Fin free → M) : Prop :=
  ∀ y : Fin ax.rAr → M, ∃ b ∈ ax.branches, ∃ x : Fin b.width → M,
    (∀ l ∈ b.lits, l.Realize (Sum.elim a x)) ∧
    (∀ p ∈ b.pLits, p.Holds P (Sum.elim a x)) ∧
    (∀ t ∈ b.tLits, t.Holds T (Sum.elim a x)) ∧
    (fun j => (b.headArgs j).realize (Sum.elim a x)) = y

private theorem tseitinAxiom_satisfied_mapT {L : Language.{u, v}} {free numP numT₁ numT₂ : ℕ}
    {arP : Fin numP → ℕ} {arT₁ : Fin numT₁ → ℕ} {arT₂ : Fin numT₂ → ℕ}
    {M : Type w} [L.Structure M]
    (f : Fin numT₁ → Fin numT₂) (hf : ∀ i, arT₁ i = arT₂ (f i))
    (ax : TseitinAxiom L free arP arT₁)
    (P : RelInterp arP M) (T₂ : RelInterp arT₂ M) (a : Fin free → M) :
    (ax.mapT f hf).Satisfied P T₂ a ↔
      ax.Satisfied P (comapRelInterp f hf T₂) a := by
  refine forall_congr' fun y => ?_
  simp only [TseitinAxiom.mapT]
  constructor
  · rintro ⟨b', hb', x, hl, hp, ht, heq⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    refine ⟨b, hb, x, hl, hp, fun t htm => ?_, heq⟩
    exact (mapRelationLit_holds f hf t T₂ (Sum.elim a x)).1
      (ht _ (List.mem_map.mpr ⟨t, htm, rfl⟩))
  · rintro ⟨b, hb, x, hl, hp, ht, heq⟩
    refine ⟨b.mapT f hf, List.mem_map.mpr ⟨b, hb, rfl⟩, x, hl, hp, fun t' ht' => ?_, heq⟩
    obtain ⟨t, htm, rfl⟩ := List.mem_map.mp ht'
    exact (mapRelationLit_holds f hf t T₂ (Sum.elim a x)).2 (ht t htm)

/-- Compiled Tseitin normal form of a bounded formula at quantifier depth `k`. -/
private structure CompiledBF (L : Language.{u, v}) (free : ℕ)
    {numP : ℕ} (arP : Fin numP → ℕ) (k : ℕ) : Type (max u v) where
  numT : ℕ
  arT : Fin numT → ℕ
  root : Fin numT
  rootAr : arT root = k
  axioms : List (TseitinAxiom L free arP arT)

private def toBaseTerm {L : Language.{u, v}} {n : ℕ} {ar : Fin n → ℕ} {α : Type*} :
    (addRels L ar).Term α → L.Term α
  | .var a => .var a
  | .func f ts => .func f (fun i => toBaseTerm (ts i))

private lemma toBaseTerm_realize {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {ar : Fin n → ℕ} (R : RelInterp ar M) {α : Type*} (v : α → M)
    (t : (addRels L ar).Term α) :
    (toBaseTerm t).realize v =
      @Term.realize (addRels L ar) M (addRelsStruct M R) α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [toBaseTerm, Term.realize]
    congr 1; funext i; exact ih i

private def consAppendAr {n₁ n₂ : ℕ} (k : ℕ) (ar₁ : Fin n₁ → ℕ) (ar₂ : Fin n₂ → ℕ) :
    Fin (1 + (n₁ + n₂)) → ℕ
  | ⟨0, _⟩ => k
  | ⟨i + 1, _⟩ =>
    if h : i < n₁ then ar₁ ⟨i, h⟩
    else ar₂ ⟨i - n₁, by omega⟩

private def consAppendInterp {n₁ n₂ : ℕ} {ar₁ : Fin n₁ → ℕ} {ar₂ : Fin n₂ → ℕ} {M : Type w}
    (k : ℕ) (S : Set (Fin k → M)) (T₁ : RelInterp ar₁ M) (T₂ : RelInterp ar₂ M) :
    RelInterp (consAppendAr k ar₁ ar₂) M
  | ⟨0, _⟩ => S
  | ⟨i + 1, _⟩ =>
    if h : i < n₁ then castPred (by simp [consAppendAr, h]) (T₁ ⟨i, h⟩)
    else castPred (by simp [consAppendAr, h]) (T₂ ⟨i - n₁, by omega⟩)

private def mkEquivAxioms {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ} (k : ℕ)
    (bPos bNeg : TseitinBranch L free arP (fun _ : Fin 1 => k) k) :
    List (TseitinAxiom L free arP (fun _ : Fin 1 => k)) :=
  [ { rAr := k
      branches :=
        [ { width := k, lits := [], pLits := []
            tLits := [⟨false, 0, fun j => .var (.inr j)⟩]
            headArgs := fun j => .var (.inr j) },
          bPos ] },
    { rAr := k
      branches :=
        [ { width := k, lits := [], pLits := []
            tLits := [⟨true, 0, fun j => .var (.inr j)⟩]
            headArgs := fun j => .var (.inr j) },
          bNeg ] } ]

private lemma mkEquivAxioms_sound {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ}
    {M : Type w} [L.Structure M] (P : RelInterp arP M) (a : Fin free → M) (k : ℕ)
    (bPos bNeg : TseitinBranch L free arP (fun _ : Fin 1 => k) k)
    (Q : (Fin k → M) → Prop)
    (hwP : bPos.width = k) (hwN : bNeg.width = k)
    (hArgsP : bPos.headArgs = fun j => .var (.inr (Fin.cast hwP.symm j)))
    (hArgsN : bNeg.headArgs = fun j => .var (.inr (Fin.cast hwN.symm j)))
    (hbP : ∀ xs : Fin k → M,
      (∀ l ∈ bPos.lits, l.Realize (Sum.elim a (xs ∘ Fin.cast hwP))) →
      (∀ p ∈ bPos.pLits, p.Holds P (Sum.elim a (xs ∘ Fin.cast hwP))) → Q xs)
    (hbN : ∀ xs : Fin k → M,
      (∀ l ∈ bNeg.lits, l.Realize (Sum.elim a (xs ∘ Fin.cast hwN))) →
      (∀ p ∈ bNeg.pLits, p.Holds P (Sum.elim a (xs ∘ Fin.cast hwN))) → ¬ Q xs)
    (T : RelInterp (fun _ : Fin 1 => k) M)
    (hAx : ∀ ax ∈ mkEquivAxioms k bPos bNeg, ax.Satisfied P T a)
    (xs : Fin k → M) :
    xs ∈ T 0 ↔ Q xs := by
  have h1 := hAx _ (List.mem_cons_self ..) xs
  have h2 := hAx _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)) xs
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at h1 h2
  constructor
  · intro hMem
    rcases h1 with ⟨x, _, _, htx, heq⟩ | ⟨x, hl, hp, _, heq⟩
    · have hEqx : x = xs := funext fun j => congrFun heq j
      have htx' := htx _ rfl
      simp only [RelationLit.holds_def] at htx'
      rw [hEqx] at htx'
      exact absurd hMem htx'
    · have hEqx : x = xs ∘ Fin.cast hwP := by
        funext j
        have hcon := congrFun heq (Fin.cast hwP j)
        simp only [hArgsP, Term.realize_var, Sum.elim_inr, Fin.cast_cast, Fin.cast_eq_self] at hcon
        exact hcon
      rw [hEqx] at hl hp
      exact hbP xs hl hp
  · intro hQ
    rcases h2 with ⟨x, _, _, htx, heq⟩ | ⟨x, hl, hp, _, heq⟩
    · have hEqx : x = xs := funext fun j => congrFun heq j
      have htx' := htx _ rfl
      simp only [RelationLit.holds_def] at htx'
      rwa [hEqx] at htx'
    · have hEqx : x = xs ∘ Fin.cast hwN := by
        funext j
        have hcon := congrFun heq (Fin.cast hwN j)
        simp only [hArgsN, Term.realize_var, Sum.elim_inr, Fin.cast_cast, Fin.cast_eq_self] at hcon
        exact hcon
      rw [hEqx] at hl hp
      exact absurd hQ (hbN xs hl hp)

private lemma mkEquivAxioms_complete {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ}
    {M : Type w} [L.Structure M] (P : RelInterp arP M) (a : Fin free → M) (k : ℕ)
    (bPos bNeg : TseitinBranch L free arP (fun _ : Fin 1 => k) k)
    (Q : (Fin k → M) → Prop)
    (hbP : ∀ y : Fin k → M, Q y →
      ∃ x : Fin bPos.width → M,
        (∀ l ∈ bPos.lits, l.Realize (Sum.elim a x)) ∧
        (∀ p ∈ bPos.pLits, p.Holds P (Sum.elim a x)) ∧
        (∀ t ∈ bPos.tLits, t.Holds (fun _ => {xs | Q xs}) (Sum.elim a x)) ∧
        (fun j => (bPos.headArgs j).realize (Sum.elim a x)) = y)
    (hbN : ∀ y : Fin k → M, ¬ Q y →
      ∃ x : Fin bNeg.width → M,
        (∀ l ∈ bNeg.lits, l.Realize (Sum.elim a x)) ∧
        (∀ p ∈ bNeg.pLits, p.Holds P (Sum.elim a x)) ∧
        (∀ t ∈ bNeg.tLits, t.Holds (fun _ => {xs | Q xs}) (Sum.elim a x)) ∧
        (fun j => (bNeg.headArgs j).realize (Sum.elim a x)) = y) :
    ∀ ax ∈ mkEquivAxioms k bPos bNeg, ax.Satisfied P (fun _ => {xs | Q xs}) a := by
  intro ax hax y
  simp only [mkEquivAxioms, List.mem_cons, List.not_mem_nil, or_false] at hax
  rcases hax with rfl | rfl
  · by_cases hQ : Q y
    · obtain ⟨x, hl, hp, ht, heq⟩ := hbP y hQ
      exact ⟨bPos, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), x, hl, hp, ht, heq⟩
    · refine ⟨_, List.mem_cons_self .., y,
        fun _ hl => (List.not_mem_nil hl).elim,
        fun _ hp => (List.not_mem_nil hp).elim,
        fun t ht => ?_, rfl⟩
      rw [List.mem_singleton] at ht; subst ht
      simpa [RelationLit.holds_def] using hQ
  · by_cases hQ : Q y
    · refine ⟨_, List.mem_cons_self .., y,
        fun _ hl => (List.not_mem_nil hl).elim,
        fun _ hp => (List.not_mem_nil hp).elim,
        fun t ht => ?_, rfl⟩
      rw [List.mem_singleton] at ht; subst ht
      simpa [RelationLit.holds_def] using hQ
    · obtain ⟨x, hl, hp, ht, heq⟩ := hbN y hQ
      exact ⟨bNeg, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), x, hl, hp, ht, heq⟩

private def compileBF {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ} :
    {k : ℕ} → (addRels L arP).BoundedFormula (Fin free) k → CompiledBF L free arP k
  | k, .falsum =>
    { numT := 1
      arT := fun _ => k
      root := 0
      rootAr := rfl
      axioms :=
        [ { rAr := k
            branches :=
              [ { width := k, lits := [], pLits := []
                  tLits := [⟨false, 0, fun j => .var (.inr j)⟩]
                  headArgs := fun j => .var (.inr j) } ] } ] }
  | k, .equal t₁ t₂ =>
    { numT := 1
      arT := fun _ => k
      root := 0
      rootAr := rfl
      axioms := mkEquivAxioms k
        { width := k, lits := [Literal.eq (toBaseTerm t₁) (toBaseTerm t₂)], pLits := [],
          tLits := [], headArgs := fun j => .var (.inr j) }
        { width := k, lits := [Literal.ne (toBaseTerm t₁) (toBaseTerm t₂)], pLits := [],
          tLits := [], headArgs := fun j => .var (.inr j) } }
  | k, .rel r args =>
    match r with
    | .inl r₀ =>
      { numT := 1
        arT := fun _ => k
        root := 0
        rootAr := rfl
        axioms := mkEquivAxioms k
          { width := k, lits := [⟨true, .rel r₀ (fun i => toBaseTerm (args i))⟩],
            pLits := [], tLits := [], headArgs := fun j => .var (.inr j) }
          { width := k, lits := [⟨false, .rel r₀ (fun i => toBaseTerm (args i))⟩],
            pLits := [], tLits := [], headArgs := fun j => .var (.inr j) } }
    | .inr ⟨⟨j, hj⟩⟩ =>
      { numT := 1
        arT := fun _ => k
        root := 0
        rootAr := rfl
        axioms := mkEquivAxioms k
          { width := k, lits := []
            pLits := [⟨true, j, fun i => toBaseTerm (args (Fin.cast hj i))⟩], tLits := []
            headArgs := fun i => .var (.inr i) }
          { width := k, lits := []
            pLits := [⟨false, j, fun i => toBaseTerm (args (Fin.cast hj i))⟩], tLits := []
            headArgs := fun i => .var (.inr i) } }
  | k, .imp φ₁ φ₂ =>
    let u₁ := compileBF φ₁
    let u₂ := compileBF φ₂
    let arT' := consAppendAr k u₁.arT u₂.arT
    let f₁ : Fin u₁.numT → Fin (1 + (u₁.numT + u₂.numT)) := fun i => ⟨i.val + 1, by omega⟩
    let f₂ : Fin u₂.numT → Fin (1 + (u₁.numT + u₂.numT)) :=
      fun j => ⟨u₁.numT + j.val + 1, by omega⟩
    have hf₁ : ∀ i, u₁.arT i = arT' (f₁ i) := fun i => by
      simp [arT', consAppendAr, f₁, i.isLt]
    have hf₂ : ∀ j, u₂.arT j = arT' (f₂ j) := fun j => by
      simp [arT', consAppendAr, f₂]
    let r₁ := f₁ u₁.root
    let r₂ := f₂ u₂.root
    have hr₁ : arT' r₁ = k := (hf₁ u₁.root).symm.trans u₁.rootAr
    have hr₂ : arT' r₂ = k := (hf₂ u₂.root).symm.trans u₂.rootAr
    let ax1 : TseitinAxiom L free arP arT' :=
      { rAr := k
        branches :=
          [ { width := k, lits := [], pLits := []
              tLits := [⟨false, 0, fun j => .var (.inr j)⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k, lits := [], pLits := []
              tLits := [⟨false, r₁, fun j => .var (.inr (Fin.cast hr₁ j))⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k, lits := [], pLits := []
              tLits := [⟨true, r₂, fun j => .var (.inr (Fin.cast hr₂ j))⟩]
              headArgs := fun j => .var (.inr j) } ] }
    let ax2 : TseitinAxiom L free arP arT' :=
      { rAr := k
        branches :=
          [ { width := k, lits := [], pLits := []
              tLits := [⟨true, r₁, fun j => .var (.inr (Fin.cast hr₁ j))⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k, lits := [], pLits := []
              tLits := [⟨true, 0, fun j => .var (.inr j)⟩]
              headArgs := fun j => .var (.inr j) } ] }
    let ax3 : TseitinAxiom L free arP arT' :=
      { rAr := k
        branches :=
          [ { width := k, lits := [], pLits := []
              tLits := [⟨false, r₂, fun j => .var (.inr (Fin.cast hr₂ j))⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k, lits := [], pLits := []
              tLits := [⟨true, 0, fun j => .var (.inr j)⟩]
              headArgs := fun j => .var (.inr j) } ] }
    { numT := 1 + (u₁.numT + u₂.numT)
      arT := arT'
      root := 0
      rootAr := rfl
      axioms :=
        [ax1, ax2, ax3] ++ u₁.axioms.map (TseitinAxiom.mapT f₁ hf₁) ++
          u₂.axioms.map (TseitinAxiom.mapT f₂ hf₂) }
  | k, .all φ =>
    let u := compileBF φ
    let arT' : Fin (u.numT + 1) → ℕ := Fin.cons k u.arT
    let f : Fin u.numT → Fin (u.numT + 1) := Fin.succ
    have hf : ∀ i, u.arT i = arT' (f i) := fun _ => rfl
    let r' := f u.root
    have hr' : arT' r' = k + 1 := u.rootAr
    let axAll1 : TseitinAxiom L free arP arT' :=
      { rAr := k
        branches :=
          [ { width := k, lits := [], pLits := []
              tLits := [⟨true, 0, fun j => .var (.inr j)⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k + 1, lits := [], pLits := []
              tLits := [⟨false, r', fun j => .var (.inr (Fin.cast hr' j))⟩]
              headArgs := fun j => .var (.inr j.castSucc) } ] }
    let axAll2 : TseitinAxiom L free arP arT' :=
      { rAr := k + 1
        branches :=
          [ { width := k + 1, lits := [], pLits := []
              tLits := [⟨false, 0, fun j => .var (.inr j.castSucc)⟩]
              headArgs := fun j => .var (.inr j) },
            { width := k + 1, lits := [], pLits := []
              tLits := [⟨true, r', fun j => .var (.inr (Fin.cast hr' j))⟩]
              headArgs := fun j => .var (.inr j) } ] }
    { numT := u.numT + 1
      arT := arT'
      root := 0
      rootAr := rfl
      axioms := [axAll1, axAll2] ++ u.axioms.map (TseitinAxiom.mapT f hf) }

private theorem compileBF_sound {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ}
    {M : Type w} [L.Structure M] (P : RelInterp arP M) (a : Fin free → M) :
    {k : ℕ} → (φ : (addRels L arP).BoundedFormula (Fin free) k) →
    ∀ T : RelInterp (compileBF φ).arT M,
      (∀ ax ∈ (compileBF φ).axioms, ax.Satisfied P T a) →
      ∀ xs : Fin k → M,
        (xs ∘ Fin.cast (compileBF φ).rootAr ∈ T (compileBF φ).root) ↔
          @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k φ a xs
  | k, .falsum, T, hAx, xs => by
    have h0 := hAx _ (List.mem_singleton.mpr rfl) xs
    obtain ⟨b, hb, x, _, _, ht, heq⟩ := h0
    dsimp only [compileBF] at hb
    cases hb with
    | head =>
      have htx := ht _ (List.mem_singleton.mpr rfl)
      have hEqx : x = xs := funext fun j => congrFun heq j
      erw [RelationLit.holds_def] at htx
      simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var] at htx
      rw [hEqx] at htx
      dsimp only [compileBF, BoundedFormula.Realize]
      exact ⟨fun h => absurd h htx, False.elim⟩
    | tail _ h => cases h
  | k, .equal t₁ t₂, T, hAx, xs => by
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    dsimp only [compileBF] at hAx ⊢
    exact mkEquivAxioms_sound P a k _ _
      (fun y => BoundedFormula.Realize (.equal t₁ t₂) a y)
      rfl rfl rfl rfl
      (fun y hl _ => by
        have h := hl _ (List.mem_singleton.mpr rfl)
        simp only [Literal.realize_eq] at h
        rw [toBaseTerm_realize P, toBaseTerm_realize P] at h
        simpa [BoundedFormula.Realize] using h)
      (fun y hl _ => by
        have h := hl _ (List.mem_singleton.mpr rfl)
        simp only [Literal.realize_ne] at h
        rw [toBaseTerm_realize P, toBaseTerm_realize P] at h
        simpa [BoundedFormula.Realize] using h)
      T hAx xs
  | k, .rel r args, T, hAx, xs => by
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    cases r with
    | inl r₀ =>
      dsimp only [compileBF] at hAx ⊢
      exact mkEquivAxioms_sound P a k _ _
        (fun y => BoundedFormula.Realize (.rel (Sum.inl r₀) args) a y)
        rfl rfl rfl rfl
        (fun y hl _ => by
          have h := hl _ (List.mem_singleton.mpr rfl)
          simp only [Literal.realize_def, AtomFormula.realize_rel, ↓reduceIte,
            toBaseTerm_realize P] at h
          dsimp only [BoundedFormula.Realize]; exact h)
        (fun y hl _ => by
          have h := hl _ (List.mem_singleton.mpr rfl)
          simp only [Literal.realize_def, AtomFormula.realize_rel, Bool.false_eq_true, ↓reduceIte,
            toBaseTerm_realize P] at h
          dsimp only [BoundedFormula.Realize]; exact h)
        T hAx xs
    | inr r₁ =>
      obtain ⟨⟨j, hj⟩⟩ := r₁
      dsimp only [compileBF] at hAx ⊢
      exact mkEquivAxioms_sound P a k _ _
        (fun y => BoundedFormula.Realize (.rel (Sum.inr ⟨⟨j, hj⟩⟩) args) a y)
        rfl rfl rfl rfl
        (fun y _ hp => by
          have h := hp _ (List.mem_singleton.mpr rfl)
          simp only [RelationLit.holds_def, ↓reduceIte, toBaseTerm_realize P] at h
          dsimp only [BoundedFormula.Realize]; exact h)
        (fun y _ hp => by
          have h := hp _ (List.mem_singleton.mpr rfl)
          simp only [RelationLit.holds_def, Bool.false_eq_true, ↓reduceIte,
            toBaseTerm_realize P] at h
          dsimp only [BoundedFormula.Realize]; exact h)
        T hAx xs
  | k, .imp φ₁ φ₂, T, hAx, xs => by
    let u₁ := compileBF φ₁
    let u₂ := compileBF φ₂
    let arT' := consAppendAr k u₁.arT u₂.arT
    let f₁ : Fin u₁.numT → Fin (1 + (u₁.numT + u₂.numT)) := fun i => ⟨i.val + 1, by omega⟩
    let f₂ : Fin u₂.numT → Fin (1 + (u₁.numT + u₂.numT)) :=
      fun j => ⟨u₁.numT + j.val + 1, by omega⟩
    have hf₁ : ∀ i, u₁.arT i = arT' (f₁ i) := fun i => by
      simp [arT', consAppendAr, f₁, i.isLt]
    have hf₂ : ∀ j, u₂.arT j = arT' (f₂ j) := fun j => by
      simp [arT', consAppendAr, f₂]
    dsimp only [compileBF] at hAx ⊢
    have hAx1 : ∀ ax ∈ u₁.axioms, ax.Satisfied P (comapRelInterp f₁ hf₁ T) a := by
      intro ax hmem
      exact (tseitinAxiom_satisfied_mapT f₁ hf₁ ax P T a).1
        (hAx _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map.mpr ⟨ax, hmem, rfl⟩))))
    have hAx2 : ∀ ax ∈ u₂.axioms, ax.Satisfied P (comapRelInterp f₂ hf₂ T) a := by
      intro ax hmem
      exact (tseitinAxiom_satisfied_mapT f₂ hf₂ ax P T a).1
        (hAx _ (List.mem_append_right _ (List.mem_map.mpr ⟨ax, hmem, rfl⟩)))
    have ih₁ := compileBF_sound P a φ₁ (comapRelInterp f₁ hf₁ T) hAx1 xs
    have ih₂ := compileBF_sound P a φ₂ (comapRelInterp f₂ hf₂ T) hAx2 xs
    have ha1 := hAx _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..))) xs
    have ha2 := hAx _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) xs
    have ha3 := hAx _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))))) xs
    have hm1 : (xs ∘ Fin.cast u₁.rootAr ∈ comapRelInterp f₁ hf₁ T u₁.root) ↔
        (xs ∘ Fin.cast ((hf₁ u₁.root).symm.trans u₁.rootAr) ∈ T (f₁ u₁.root)) := by
      simp only [comapRelInterp, Set.mem_ofPred_eq]; rfl
    have hm2 : (xs ∘ Fin.cast u₂.rootAr ∈ comapRelInterp f₂ hf₂ T u₂.root) ↔
        (xs ∘ Fin.cast ((hf₂ u₂.root).symm.trans u₂.rootAr) ∈ T (f₂ u₂.root)) := by
      simp only [comapRelInterp, Set.mem_ofPred_eq]; rfl
    rw [hm1] at ih₁
    rw [hm2] at ih₂
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    rw [BoundedFormula.realize_imp, ← ih₁, ← ih₂]
    constructor
    · intro h0 h1
      obtain ⟨b, hb, x, _, _, ht, heq⟩ := ha1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · have hEqx : x = xs := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var] at htx
        rw [hEqx] at htx; exact absurd h0 htx
      · have hEqx : x = xs := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
        rw [hEqx] at htx; exact absurd h1 htx
      · have hEqx : x = xs := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
        rwa [hEqx] at htx
    · intro hImp
      by_cases h1 : xs ∘ Fin.cast ((hf₁ u₁.root).symm.trans u₁.rootAr) ∈ T (f₁ u₁.root)
      · have h2 := hImp h1
        obtain ⟨b, hb, x, _, _, ht, heq⟩ := ha3
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have hEqx : x = xs := funext fun j => congrFun heq j
          have htx := ht _ (List.mem_singleton.mpr rfl)
          erw [RelationLit.holds_def] at htx
          simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
          rw [hEqx] at htx; exact absurd h2 htx
        · have hEqx : x = xs := funext fun j => congrFun heq j
          have htx := ht _ (List.mem_singleton.mpr rfl)
          erw [RelationLit.holds_def] at htx
          simp only [↓reduceIte, Term.realize_var] at htx
          rwa [hEqx] at htx
      · obtain ⟨b, hb, x, _, _, ht, heq⟩ := ha2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · have hEqx : x = xs := funext fun j => congrFun heq j
          have htx := ht _ (List.mem_singleton.mpr rfl)
          erw [RelationLit.holds_def] at htx
          simp only [↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
          rw [hEqx] at htx; exact absurd htx h1
        · have hEqx : x = xs := funext fun j => congrFun heq j
          have htx := ht _ (List.mem_singleton.mpr rfl)
          erw [RelationLit.holds_def] at htx
          simp only [↓reduceIte, Term.realize_var] at htx
          rwa [hEqx] at htx
  | k, .all φ, T, hAx, xs => by
    let u := compileBF φ
    let arT' : Fin (u.numT + 1) → ℕ := Fin.cons k u.arT
    let f : Fin u.numT → Fin (u.numT + 1) := Fin.succ
    have hf : ∀ i, u.arT i = arT' (f i) := fun _ => rfl
    dsimp only [compileBF] at hAx ⊢
    have hAxU : ∀ ax ∈ u.axioms, ax.Satisfied P (comapRelInterp f hf T) a := by
      intro ax hmem
      exact (tseitinAxiom_satisfied_mapT f hf ax P T a).1
        (hAx _ (List.mem_append_right _ (List.mem_map.mpr ⟨ax, hmem, rfl⟩)))
    have ih := compileBF_sound P a φ (comapRelInterp f hf T) hAxU
    have hm : ∀ ys : Fin (k + 1) → M,
        (ys ∘ Fin.cast u.rootAr ∈ comapRelInterp f hf T u.root) ↔
          (ys ∘ Fin.cast u.rootAr ∈ T (f u.root)) := fun ys => Iff.rfl
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    rw [BoundedFormula.realize_all]
    constructor
    · intro h0 y
      rw [← ih (Fin.snoc xs y), hm]
      have ha2 := hAx _ (List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))) (Fin.snoc xs y)
      obtain ⟨b, hb, x, _, _, ht, heq⟩ := ha2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have hEqx : x = Fin.snoc xs y := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var] at htx
        rw [hEqx] at htx
        exact absurd (by
          refine (iff_of_eq (congrArg (· ∈ T (0 : Fin (u.numT + 1))) ?_)).mpr h0
          funext j; exact Fin.snoc_castSucc (α := fun _ => M) y xs ⟨j.val, by simpa using j.isLt⟩)
          htx
      · have hEqx : x = Fin.snoc xs y := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
        rwa [hEqx] at htx
    · intro hAll
      have ha1 := hAx _ (List.mem_append_left _ (List.mem_cons_self ..)) xs
      obtain ⟨b, hb, x, _, _, ht, heq⟩ := ha1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · have hEqx : x = xs := funext fun j => congrFun heq j
        have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [↓reduceIte, Term.realize_var] at htx
        rwa [hEqx] at htx
      · have htx := ht _ (List.mem_singleton.mpr rfl)
        erw [RelationLit.holds_def] at htx
        simp only [Bool.false_eq_true, ↓reduceIte, Term.realize_var, Sum.elim_inr] at htx
        have hEqSnoc : x = Fin.snoc xs (x (Fin.last k)) := by
          funext j
          refine Fin.lastCases ?_ (fun l => ?_) j
          · rw [Fin.snoc_last]
          · rw [Fin.snoc_castSucc]; exact congrFun heq l
        have hmem := (ih x).2 (by rw [hEqSnoc]; exact hAll (x (Fin.last k)))
        rw [hm] at hmem
        exact absurd hmem htx

private def evalCompileBF {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ}
    {M : Type w} [L.Structure M] (P : RelInterp arP M) (a : Fin free → M) :
    {k : ℕ} → (φ : (addRels L arP).BoundedFormula (Fin free) k) →
    RelInterp (compileBF φ).arT M
  | _, .falsum => fun _ => ∅
  | k, .equal t₁ t₂ => fun _ =>
    {xs | @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k
      (.equal t₁ t₂) a xs}
  | k, .rel r args =>
    match r with
    | .inl _ => fun _ =>
      {xs | @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k
        (.rel r args) a xs}
    | .inr _ => fun _ =>
      {xs | @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k
        (.rel r args) a xs}
  | k, .imp φ₁ φ₂ =>
    consAppendInterp k {xs | @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P)
      (Fin free) k (φ₁.imp φ₂) a xs}
      (evalCompileBF P a φ₁) (evalCompileBF P a φ₂)
  | k, .all φ =>
    Fin.cons {xs | @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k
      φ.all a xs} (evalCompileBF P a φ)

private theorem evalCompileBF_complete {L : Language.{u, v}} {free numP : ℕ} {arP : Fin numP → ℕ}
    {M : Type w} [L.Structure M] (P : RelInterp arP M) (a : Fin free → M) :
    {k : ℕ} → (φ : (addRels L arP).BoundedFormula (Fin free) k) →
    (∀ ax ∈ (compileBF φ).axioms, ax.Satisfied P (evalCompileBF P a φ) a) ∧
      ∀ xs : Fin k → M,
        (xs ∘ Fin.cast (compileBF φ).rootAr ∈ evalCompileBF P a φ (compileBF φ).root) ↔
          @BoundedFormula.Realize (addRels L arP) M (addRelsStruct M P) (Fin free) k φ a xs
  | k, .falsum => by
    refine ⟨fun ax hax => ?_, fun xs => by
      dsimp only [compileBF, evalCompileBF, BoundedFormula.Realize]
      exact ⟨fun h => (Set.notMem_empty _ h).elim, False.elim⟩⟩
    dsimp only [compileBF] at hax
    cases hax with
    | head =>
      intro y
      refine ⟨_, List.mem_singleton.mpr rfl, y, fun _ hl => (List.not_mem_nil hl).elim,
        fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
      cases ht with
      | head =>
        erw [RelationLit.holds_def]
        simp only [Bool.false_eq_true, ↓reduceIte, evalCompileBF, Set.mem_empty_iff_false,
          not_false_eq_true]
      | tail _ h => cases h
    | tail _ h => cases h
  | k, .equal t₁ t₂ => by
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    dsimp only [compileBF, evalCompileBF]
    refine ⟨mkEquivAxioms_complete P a k _ _ (fun y => BoundedFormula.Realize (.equal t₁ t₂) a y)
      (fun y h => ⟨y, fun l hl => ?_, fun _ hp => (List.not_mem_nil hp).elim,
        fun _ ht => (List.not_mem_nil ht).elim, rfl⟩)
      (fun y h => ⟨y, fun l hl => ?_, fun _ hp => (List.not_mem_nil hp).elim,
        fun _ ht => (List.not_mem_nil ht).elim, rfl⟩),
      fun xs => Iff.rfl⟩
    · rw [List.mem_singleton] at hl; subst hl
      simp only [Literal.realize_eq]
      rw [toBaseTerm_realize P, toBaseTerm_realize P]
      simpa [BoundedFormula.Realize] using h
    · rw [List.mem_singleton] at hl; subst hl
      simp only [Literal.realize_ne]
      rw [toBaseTerm_realize P, toBaseTerm_realize P]
      simpa [BoundedFormula.Realize] using h
  | k, .rel r args => by
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    cases r with
    | inl r₀ =>
      dsimp only [compileBF, evalCompileBF]
      refine ⟨mkEquivAxioms_complete P a k _ _
        (fun y => BoundedFormula.Realize (.rel (Sum.inl r₀) args) a y)
        (fun y h => ⟨y, fun l hl => ?_, fun _ hp => (List.not_mem_nil hp).elim,
          fun _ ht => (List.not_mem_nil ht).elim, rfl⟩)
        (fun y h => ⟨y, fun l hl => ?_, fun _ hp => (List.not_mem_nil hp).elim,
          fun _ ht => (List.not_mem_nil ht).elim, rfl⟩),
        fun xs => Iff.rfl⟩
      · rw [List.mem_singleton] at hl; subst hl
        simp only [BoundedFormula.Realize] at h
        simp only [Literal.realize_def, AtomFormula.realize_rel, ↓reduceIte, toBaseTerm_realize P]
        exact h
      · rw [List.mem_singleton] at hl; subst hl
        simp only [BoundedFormula.Realize] at h
        simp only [Literal.realize_def, AtomFormula.realize_rel, Bool.false_eq_true, ↓reduceIte,
          toBaseTerm_realize P]
        exact h
    | inr r₁ =>
      obtain ⟨⟨j, hj⟩⟩ := r₁
      dsimp only [compileBF, evalCompileBF]
      refine ⟨mkEquivAxioms_complete P a k _ _
        (fun y => BoundedFormula.Realize (.rel (Sum.inr ⟨⟨j, hj⟩⟩) args) a y)
        (fun y h => ⟨y, fun _ hl => (List.not_mem_nil hl).elim, fun p hp => ?_,
          fun _ ht => (List.not_mem_nil ht).elim, rfl⟩)
        (fun y h => ⟨y, fun _ hl => (List.not_mem_nil hl).elim, fun p hp => ?_,
          fun _ ht => (List.not_mem_nil ht).elim, rfl⟩),
        fun xs => Iff.rfl⟩
      · rw [List.mem_singleton] at hp; subst hp
        simp only [BoundedFormula.Realize] at h
        simp only [RelationLit.holds_def, ↓reduceIte, toBaseTerm_realize P]
        exact h
      · rw [List.mem_singleton] at hp; subst hp
        simp only [BoundedFormula.Realize] at h
        simp only [RelationLit.holds_def, Bool.false_eq_true, ↓reduceIte, toBaseTerm_realize P]
        exact h
  | k, .imp φ₁ φ₂ => by
    let u₁ := compileBF φ₁
    let u₂ := compileBF φ₂
    let arT' := consAppendAr k u₁.arT u₂.arT
    let f₁ : Fin u₁.numT → Fin (1 + (u₁.numT + u₂.numT)) := fun i => ⟨i.val + 1, by omega⟩
    let f₂ : Fin u₂.numT → Fin (1 + (u₁.numT + u₂.numT)) :=
      fun j => ⟨u₁.numT + j.val + 1, by omega⟩
    have hf₁ : ∀ i, u₁.arT i = arT' (f₁ i) := fun i => by
      simp [arT', consAppendAr, f₁, i.isLt]
    have hf₂ : ∀ j, u₂.arT j = arT' (f₂ j) := fun j => by
      simp [arT', consAppendAr, f₂]
    have ih₁ := evalCompileBF_complete P a φ₁
    have ih₂ := evalCompileBF_complete P a φ₂
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    let T : RelInterp arT' M := evalCompileBF P a (.imp φ₁ φ₂)
    have hComap₁ : comapRelInterp f₁ hf₁ T = evalCompileBF P a φ₁ := by
      funext i
      dsimp only [comapRelInterp, T, evalCompileBF, f₁, consAppendInterp]
      split_ifs with h
      · ext xs; simp only [Set.mem_ofPred_eq, castPred, Function.comp_def]; rfl
      · exfalso; exact h i.isLt
    have hComap₂ : comapRelInterp f₂ hf₂ T = evalCompileBF P a φ₂ := by
      funext j
      dsimp only [comapRelInterp, T, evalCompileBF, f₂, consAppendInterp]
      split_ifs with h
      · exfalso; change u₁.numT + j.val < u₁.numT at h; omega
      · have hEqJ : (⟨u₁.numT + j.val - u₁.numT,
            Nat.sub_lt_left_of_lt_add (Nat.le_add_right _ _)
              (by simpa [Nat.add_comm] using Nat.add_lt_add_left j.isLt u₁.numT)⟩ :
              Fin u₂.numT) = j :=
          Fin.ext (Nat.add_sub_cancel_left u₁.numT j.val)
        have hCastSet : ∀ {a b : ℕ} (hc : a = b) (S : Set (Fin a → M)),
            {t | t ∘ Fin.cast hc ∈ S} = castPred hc S := fun _ _ => rfl
        rw [hCastSet, castPred_castPred]
        exact (castPred_relInterp (evalCompileBF P a φ₂) hEqJ
            (by rfl : u₂.arT j = u₂.arT j)).symm.trans
          (by ext xs; simp [castPred, Function.comp_def])
    have hAx₁ : ∀ ax ∈ u₁.axioms.map (TseitinAxiom.mapT f₁ hf₁), ax.Satisfied P T a := by
      intro ax' hax'
      obtain ⟨ax, hax, rfl⟩ := List.mem_map.mp hax'
      rw [tseitinAxiom_satisfied_mapT, hComap₁]; exact ih₁.1 ax hax
    have hAx₂ : ∀ ax ∈ u₂.axioms.map (TseitinAxiom.mapT f₂ hf₂), ax.Satisfied P T a := by
      intro ax' hax'
      obtain ⟨ax, hax, rfl⟩ := List.mem_map.mp hax'
      rw [tseitinAxiom_satisfied_mapT, hComap₂]; exact ih₂.1 ax hax
    have hR₁ : ∀ y : Fin k → M,
        (y ∘ Fin.cast ((hf₁ u₁.root).symm.trans u₁.rootAr) ∈ T (f₁ u₁.root)) ↔
          φ₁.Realize a y := fun y => by
      have h := ih₁.2 y; rwa [← hComap₁] at h
    have hR₂ : ∀ y : Fin k → M,
        (y ∘ Fin.cast ((hf₂ u₂.root).symm.trans u₂.rootAr) ∈ T (f₂ u₂.root)) ↔
          φ₂.Realize a y := fun y => by
      have h := ih₂.2 y; rwa [← hComap₂] at h
    refine ⟨fun ax hax => ?_, fun xs => Iff.rfl⟩
    change ax ∈ ([_, _, _] ++ u₁.axioms.map (TseitinAxiom.mapT f₁ hf₁)) ++
      u₂.axioms.map (TseitinAxiom.mapT f₂ hf₂) at hax
    rcases List.mem_append.mp hax with hL | h2
    · rcases List.mem_append.mp hL with hHeads | h1
      · cases hHeads with
        | head =>
          intro y
          by_cases h0 : φ₁.Realize a y → φ₂.Realize a y
          · by_cases h1 : φ₁.Realize a y
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_singleton.mpr rfl)),
                y, fun _ hl => (List.not_mem_nil hl).elim,
                fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
              cases ht with
              | head =>
                erw [RelationLit.holds_def]
                simp only [Term.realize_var, Sum.elim_inr, ↓reduceIte]
                exact (hR₂ y).2 (h0 h1)
              | tail _ hNil => cases hNil
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), y,
                fun _ hl => (List.not_mem_nil hl).elim,
                fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
              cases ht with
              | head =>
                erw [RelationLit.holds_def]
                simp only [Term.realize_var, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
                exact (hR₁ y).not.mpr h1
              | tail _ hNil => cases hNil
          · refine ⟨_, List.mem_cons_self .., y,
              fun _ hl => (List.not_mem_nil hl).elim,
              fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
            cases ht with
            | head =>
              erw [RelationLit.holds_def]
              simp only [Term.realize_var, Bool.false_eq_true, ↓reduceIte]
              change ¬ ((φ₁ ⟹ φ₂).Realize a y)
              rw [BoundedFormula.realize_imp]
              exact h0
            | tail _ hNil => cases hNil
        | tail _ hHeads2 =>
          cases hHeads2 with
          | head =>
            intro y
            by_cases h1 : φ₁.Realize a y
            · refine ⟨_, List.mem_cons_self .., y,
                fun _ hl => (List.not_mem_nil hl).elim,
                fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
              cases ht with
              | head =>
                erw [RelationLit.holds_def]
                simp only [Term.realize_var, Sum.elim_inr, ↓reduceIte]
                exact (hR₁ y).2 h1
              | tail _ hNil => cases hNil
            · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), y,
                fun _ hl => (List.not_mem_nil hl).elim,
                fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
              cases ht with
              | head =>
                erw [RelationLit.holds_def]
                simp only [Term.realize_var, ↓reduceIte]
                change (φ₁ ⟹ φ₂).Realize a y
                rw [BoundedFormula.realize_imp]
                exact fun h => absurd h h1
              | tail _ hNil => cases hNil
          | tail _ hHeads3 =>
            cases hHeads3 with
            | head =>
              intro y
              by_cases h2 : φ₂.Realize a y
              · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), y,
                  fun _ hl => (List.not_mem_nil hl).elim,
                  fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
                cases ht with
                | head =>
                  erw [RelationLit.holds_def]
                  simp only [Term.realize_var, ↓reduceIte]
                  change (φ₁ ⟹ φ₂).Realize a y
                  rw [BoundedFormula.realize_imp]
                  exact fun _ => h2
                | tail _ hNil => cases hNil
              · refine ⟨_, List.mem_cons_self .., y,
                  fun _ hl => (List.not_mem_nil hl).elim,
                  fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
                cases ht with
                | head =>
                  erw [RelationLit.holds_def]
                  simp only [Term.realize_var, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
                  exact (hR₂ y).not.mpr h2
                | tail _ hNil => cases hNil
            | tail _ hNil => cases hNil
      · exact hAx₁ ax h1
    · exact hAx₂ ax h2
  | k, .all φ => by
    let u := compileBF φ
    let arT' : Fin (u.numT + 1) → ℕ := Fin.cons k u.arT
    let f : Fin u.numT → Fin (u.numT + 1) := Fin.succ
    have hf : ∀ i, u.arT i = arT' (f i) := fun _ => rfl
    have ih := evalCompileBF_complete P a φ
    let _ : (addRels L arP).Structure M := @addRelsStruct L numP arP M _ P
    let T : RelInterp arT' M := evalCompileBF P a φ.all
    have hComap : comapRelInterp f hf T = evalCompileBF P a φ := by
      funext i; ext xs; rfl
    have hAxU : ∀ ax ∈ u.axioms.map (TseitinAxiom.mapT f hf), ax.Satisfied P T a := by
      intro ax' hax'
      obtain ⟨ax, hax, rfl⟩ := List.mem_map.mp hax'
      rw [tseitinAxiom_satisfied_mapT, hComap]; exact ih.1 ax hax
    have hR' : ∀ y : Fin (k + 1) → M,
        (y ∘ Fin.cast u.rootAr ∈ T (f u.root)) ↔ φ.Realize a y := fun y => by
      have h := ih.2 y; rwa [← hComap] at h
    refine ⟨fun ax hax => ?_, fun xs => Iff.rfl⟩
    change ax ∈ [_, _] ++ u.axioms.map (TseitinAxiom.mapT f hf) at hax
    rcases List.mem_append.mp hax with hHeads | hU
    · cases hHeads with
      | head =>
        intro y
        by_cases hAll : ∀ z : M, φ.Realize a (Fin.snoc y z)
        · refine ⟨_, List.mem_cons_self .., y,
            fun _ hl => (List.not_mem_nil hl).elim,
            fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
          cases ht with
          | head =>
            erw [RelationLit.holds_def]
            simp only [Term.realize_var, ↓reduceIte]
            change (∀' φ).Realize a y
            rw [BoundedFormula.realize_all]
            exact hAll
          | tail _ hNil => cases hNil
        · push Not at hAll
          obtain ⟨z, hz⟩ := hAll
          refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), Fin.snoc y z,
            fun _ hl => (List.not_mem_nil hl).elim,
            fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, ?_⟩
          · cases ht with
            | head =>
              erw [RelationLit.holds_def]
              simp only [Term.realize_var, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
              exact (hR' (Fin.snoc y z)).not.mpr hz
            | tail _ hNil => cases hNil
          · funext j; simp [Fin.snoc_castSucc]
      | tail _ hHeads2 =>
        cases hHeads2 with
        | head =>
          intro y
          by_cases h0 : φ.all.Realize a (fun j => y j.castSucc)
          · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), y,
              fun _ hl => (List.not_mem_nil hl).elim,
              fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
            cases ht with
            | head =>
              have hEqSnoc : Fin.snoc (fun j : Fin k => y j.castSucc) (y (Fin.last k)) = y := by
                funext j
                refine Fin.lastCases (by simp [Fin.snoc_last])
                  (fun l => by simp [Fin.snoc_castSucc]) j
              have hz := (BoundedFormula.realize_all.mp h0) (y (Fin.last k))
              rw [hEqSnoc] at hz
              erw [RelationLit.holds_def]
              simp only [Term.realize_var, Sum.elim_inr, ↓reduceIte]
              exact (hR' y).2 hz
            | tail _ hNil => cases hNil
          · refine ⟨_, List.mem_cons_self .., y,
              fun _ hl => (List.not_mem_nil hl).elim,
              fun _ hp => (List.not_mem_nil hp).elim, fun t ht => ?_, rfl⟩
            cases ht with
            | head =>
              erw [RelationLit.holds_def]
              simp only [Term.realize_var, Bool.false_eq_true, ↓reduceIte]
              exact h0
            | tail _ hNil => cases hNil
        | tail _ hNil => cases hNil
    · exact hAxU ax hU

/-- **Tseitin compilation `Π¹₁ ⊆ Π²₁-EHORN^r ⊆ SO-EHORN^r` on all structures**:
Every `Π¹₁` formula is equivalent on ALL structures (empty, finite, and infinite) to a
`Π²₁-EHORN^r` formula. -/
theorem pi11_to_pi21EhornR {L : Language.{u, v}} {free : ℕ} (Ψ : Pi11Formula L free) :
    ∃ Φ : SOEHORNFormula L free, Φ.IsEHORNR ∧ Φ.IsPi21 ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ Ψ.Realize a := by
  let U := compileBF Ψ.matrix
  let numAll := Ψ.numRel + U.numT
  let nAx := U.axioms.length
  let numEx := nAx + 1
  let arAll : Fin numAll → ℕ := Fin.addCases Ψ.arity U.arT
  let arEx : Fin numEx → ℕ := Fin.cons 0 fun i => (U.axioms.get i).rAr
  let ar : Fin (numAll + numEx) → ℕ := Fin.append arAll arEx
  let q : Fin (numAll + numEx) → SOQuantifier := Fin.append (fun _ => .all) (fun _ => .ex)
  let mkAllP : Fin Ψ.numRel → Fin (numAll + numEx) :=
    fun j => Fin.castAdd numEx (Fin.castAdd U.numT j)
  let mkAllT : Fin U.numT → Fin (numAll + numEx) :=
    fun i => Fin.castAdd numEx (Fin.natAdd Ψ.numRel i)
  let mkExRoot : Fin (numAll + numEx) := Fin.natAdd numAll 0
  let mkExAx : Fin nAx → Fin (numAll + numEx) := fun i => Fin.natAdd numAll i.succ
  have hArP : ∀ j, Ψ.arity j = ar (mkAllP j) := fun j => by
    simp [ar, arAll, mkAllP, Fin.append_left, Fin.addCases_left]
  have hArT : ∀ i, U.arT i = ar (mkAllT i) := fun i => by
    simp [ar, arAll, mkAllT, Fin.append_left, Fin.addCases_right]
  have hArRoot : (0 : ℕ) = ar mkExRoot := by
    simp [ar, arEx, mkExRoot, Fin.append_right]
  have hArAx : ∀ i : Fin nAx, (U.axioms.get i).rAr = ar (mkExAx i) := fun i => by
    simp [ar, arEx, mkExAx, Fin.append_right]
  let rootClause : EHORNClause L ar free :=
    { width := 0, body := [], lits := []
      uLits := [⟨false, mkAllT U.root,
        fun j => Fin.elim0 (Fin.cast ((hArT U.root).symm.trans U.rootAr) j)⟩]
      head := some ⟨mkExRoot, fun j => Fin.elim0 (Fin.cast hArRoot.symm j)⟩ }
  let axClauses : List (EHORNClause L ar free) :=
    (List.finRange nAx).flatMap fun i =>
      (U.axioms.get i).branches.map fun b =>
        { width := b.width, body := [], lits := b.lits
          uLits := b.pLits.map (mapRelationLit mkAllP hArP) ++
            b.tLits.map (mapRelationLit mkAllT hArT)
          head := some ⟨mkExAx i, fun j => b.headArgs (Fin.cast (hArAx i).symm j)⟩ }
  let goalClause : EHORNClause L ar free :=
    { width := 0
      body := ⟨0, mkExRoot, fun j => Fin.elim0 (Fin.cast hArRoot.symm j)⟩ ::
        (List.finRange nAx).map fun i =>
          ⟨(U.axioms.get i).rAr, mkExAx i,
            fun j => .var (.inr (Fin.cast (hArAx i).symm j))⟩
      lits := [], uLits := [], head := none }
  let Φ : SOEHORNFormula L free :=
    { numRel := numAll + numEx, arity := ar, quant := q
      clauses := rootClause :: goalClause :: axClauses }
  have hqAllP : ∀ j, q (mkAllP j) = .all := fun j => by simp [q, mkAllP, Fin.append_left]
  have hqAllT : ∀ i, q (mkAllT i) = .all := fun i => by simp [q, mkAllT, Fin.append_left]
  have hqExRoot : q mkExRoot = .ex := by simp [q, mkExRoot, Fin.append_right]
  have hqExAx : ∀ i, q (mkExAx i) = .ex := fun i => by simp [q, mkExAx, Fin.append_right]
  have hEHORNR : Φ.IsEHORNR := by
    intro C hC
    simp only [Φ, List.mem_cons] at hC
    rcases hC with rfl | rfl | hAxC
    · refine ⟨fun _ h => (List.not_mem_nil h).elim, fun u hu => ?_, fun h hh => ?_⟩
      · rw [List.mem_singleton] at hu; subst hu; exact hqAllT U.root
      · simp only [rootClause, Option.some.injEq] at hh; subst hh; exact hqExRoot
    · refine ⟨fun α hα => ?_, fun _ hu => (List.not_mem_nil hu).elim, fun _ hh => nomatch hh⟩
      simp only [goalClause, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hα
      rcases hα with rfl | ⟨i, rfl⟩
      · exact hqExRoot
      · exact hqExAx i
    · simp only [axClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hAxC
      obtain ⟨i, b, _, rfl⟩ := hAxC
      refine ⟨fun _ h => (List.not_mem_nil h).elim, fun u hu => ?_, fun h hh => ?_⟩
      · simp only [List.mem_append, List.mem_map] at hu
        rcases hu with ⟨p, _, rfl⟩ | ⟨t, _, rfl⟩
        · exact hqAllP p.rel
        · exact hqAllT t.rel
      · simp only [Option.some.injEq] at hh; subst hh; exact hqExAx i
  have hPi21 : Φ.IsPi21 := by
    intro i j hi hj
    change q i = .all at hi; change q j = .ex at hj
    by_cases hi1 : i.val < numAll
    · by_cases hj1 : j.val < numAll
      · exfalso
        have hq : q j = .all := by
          have : j = Fin.castAdd numEx ⟨j.val, hj1⟩ := by ext; rfl
          rw [this, show q (Fin.castAdd numEx ⟨j.val, hj1⟩) = .all from Fin.append_left ..]
        rw [hq] at hj; cases hj
      · change i.val < j.val; omega
    · exfalso
      have hLt : i.val < numAll + (nAx + 1) := i.isLt
      have hq : q i = .ex := by
        have : i = Fin.natAdd numAll ⟨i.val - numAll, by omega⟩ := by ext; simp; omega
        rw [this, show q (Fin.natAdd numAll ⟨i.val - numAll, by omega⟩) = .ex from
          Fin.append_right ..]
      rw [hq] at hi; cases hi
  refine ⟨Φ, hEHORNR, hPi21, fun M _ a => ?_⟩
  rw [SOEHORNFormula.realize_def]
  rw [evalPrefix_all_append_ex q ar (fun i => by simp [q, Fin.append_left])
    (fun j => by simp [q, Fin.append_right])]
  have hSplit : (∀ P_all : RelInterp (fun i : Fin numAll => ar (Fin.castAdd numEx i)) M,
      ∃ R_ex : RelInterp (fun j : Fin numEx => ar (Fin.natAdd numAll j)) M,
        ∀ C ∈ Φ.clauses, C.Holds
          (Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all R_ex) a) ↔
      (∀ (P : RelInterp Ψ.arity M) (T : RelInterp U.arT M),
        (∀ ax ∈ U.axioms, ax.Satisfied P T a) →
        Fin.elim0 ∘ Fin.cast U.rootAr ∈ T U.root) := by
    constructor
    · intro h ΦP ΦT hAx
      let P_all : RelInterp (fun i : Fin numAll => ar (Fin.castAdd numEx i)) M :=
        Fin.addCases
          (motive := fun i => Set (Fin (ar (Fin.castAdd numEx i)) → M))
          (fun j => castPred (hArP j) (ΦP j))
          (fun i => castPred (hArT i) (ΦT i))
      obtain ⟨R_ex, hCl⟩ := h P_all
      let R_tot : RelInterp ar M :=
        Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all R_ex
      have hComapP : comapRelInterp mkAllP hArP R_tot = ΦP := by
        funext j; ext x
        dsimp only [comapRelInterp, R_tot, mkAllP]
        rw [Fin.addCases_left]
        dsimp only [P_all]
        rw [Fin.addCases_left]
        simp [castPred, Function.comp_def]
      have hComapT : comapRelInterp mkAllT hArT R_tot = ΦT := by
        funext i; ext x
        dsimp only [comapRelInterp, R_tot, mkAllT]
        rw [Fin.addCases_left]
        dsimp only [P_all]
        rw [Fin.addCases_right]
        simp [castPred, Function.comp_def]
      have hExAll : ∀ i : Fin nAx, ∀ y : Fin (U.axioms.get i).rAr → M,
          y ∘ Fin.cast (hArAx i).symm ∈ R_tot (mkExAx i) := by
        intro i y
        obtain ⟨b, hb, x, hl, hp, ht, heq⟩ := hAx _ (List.get_mem _ i) y
        have hC := hCl _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (by simp only [axClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
              exact ⟨i, b, hb, rfl⟩))) x
          (fun _ h => (List.not_mem_nil h).elim)
          (fun l hlm => hl l hlm)
          (fun u hu => by
            simp only [List.mem_append, List.mem_map] at hu
            rcases hu with ⟨p, hpm, rfl⟩ | ⟨t, htm, rfl⟩
            · rw [mapRelationLit_holds, hComapP]; exact hp p hpm
            · rw [mapRelationLit_holds, hComapT]; exact ht t htm)
        dsimp only [Option.elim] at hC
        rw [RelAtom.holds_def] at hC
        rw [← heq]
        exact hC
      have hNotRoot : Fin.elim0 ∘ Fin.cast hArRoot.symm ∈ R_tot mkExRoot → False := by
        intro hMem
        apply hCl goalClause (List.mem_cons_of_mem _ (List.mem_cons_self ..)) Fin.elim0
          (fun α hα u => by
            simp only [goalClause, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hα
            rcases hα with rfl | ⟨i, rfl⟩
            · convert hMem using 1
              funext j; exact Fin.elim0 (Fin.cast hArRoot.symm j)
            · have hu := hExAll i u
              convert hu using 1
              funext j
              simp only [Term.realize_var, Sum.elim_inr, Function.comp_apply])
          (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
      by_contra hNRoot
      apply hNotRoot
      have hRC := hCl rootClause (List.mem_cons_self ..) Fin.elim0
        (fun _ h => (List.not_mem_nil h).elim) (fun _ h => (List.not_mem_nil h).elim)
        (fun u hu => by
          rw [List.mem_singleton] at hu; subst hu
          rw [RelationLit.holds_def]
          simp only [Bool.false_eq_true, ↓reduceIte]
          intro hMem
          apply hNRoot
          have hMem' : (fun j => (Fin.elim0 (α := L.Term (Fin free ⊕ Fin 0))
              (Fin.cast ((hArT U.root).symm.trans U.rootAr) j)).realize
              (Sum.elim a Fin.elim0)) ∘ Fin.cast (hArT U.root) ∈ ΦT U.root := by
            rw [← hComapT]; exact hMem
          convert hMem' using 1
          funext j; exact Fin.elim0 (Fin.cast U.rootAr j))
      dsimp only [rootClause, Option.elim] at hRC
      rw [RelAtom.holds_def] at hRC
      convert hRC using 1
      funext j; exact Fin.elim0 (Fin.cast hArRoot.symm j)
    · intro h P_all
      let R_tot0 : RelInterp ar M :=
        Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all fun _ => ∅
      let P' := comapRelInterp mkAllP hArP R_tot0
      let T' := comapRelInterp mkAllT hArT R_tot0
      have hRootEq : ∀ P_r : RelInterp (fun j : Fin numEx => ar (Fin.natAdd numAll j)) M,
          comapRelInterp mkAllP hArP
            (Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all P_r) = P' := fun P_r => by
        funext j; ext x
        dsimp only [comapRelInterp, Set.mem_ofPred_eq, P', R_tot0, mkAllP]
        simp only [Fin.addCases_left]
      have hTEq : ∀ P_r : RelInterp (fun j : Fin numEx => ar (Fin.natAdd numAll j)) M,
          comapRelInterp mkAllT hArT
            (Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all P_r) = T' := fun P_r => by
        funext i; ext x
        dsimp only [comapRelInterp, Set.mem_ofPred_eq, T', R_tot0, mkAllT]
        simp only [Fin.addCases_left]
      by_cases hAllAx : ∀ ax ∈ U.axioms, ax.Satisfied P' T' a
      · have hRootT := h P' T' hAllAx
        let R_ex : RelInterp (fun j : Fin numEx => ar (Fin.natAdd numAll j)) M := fun j =>
          match j with
          | ⟨0, _⟩ => ∅
          | ⟨_ + 1, _⟩ => Set.univ
        let R_tot : RelInterp ar M :=
          Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all R_ex
        refine ⟨R_ex, fun C hC => ?_⟩
        simp only [Φ, List.mem_cons] at hC
        rcases hC with rfl | rfl | hAxC
        · intro _ _ _ hu
          have hu' := hu _ (List.mem_singleton.mpr rfl)
          rw [RelationLit.holds_def] at hu'
          simp only [Bool.false_eq_true, ↓reduceIte] at hu'
          exfalso; apply hu'
          have hMem : (Fin.elim0 ∘ Fin.cast U.rootAr) ∘ Fin.cast (hArT U.root).symm ∈
              R_tot (mkAllT U.root) := by
            have := hRootT; rw [← hTEq R_ex] at this; exact this
          convert hMem using 1
          funext j; exact (Fin.elim0 (Fin.cast ((hArT U.root).symm.trans U.rootAr) j))
        · intro _ hB _ _
          exfalso
          have h0 := hB _ (List.mem_cons_self ..) Fin.elim0
          have hMem : Fin.elim0 ∘ Fin.cast hArRoot.symm ∈ R_tot mkExRoot := by
            convert h0 using 1
            funext j; exact Fin.elim0 (Fin.cast hArRoot.symm j)
          have hEq : R_tot mkExRoot = ∅ := by
            dsimp only [R_tot, mkExRoot]
            rw [Fin.addCases_right]; rfl
          rw [hEq] at hMem; exact hMem
        · simp only [axClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hAxC
          obtain ⟨i, b, _, rfl⟩ := hAxC
          intro _ _ _ _
          dsimp only [Option.elim]
          rw [RelAtom.holds_def]
          have hEq : R_tot (mkExAx i) = Set.univ := by
            dsimp only [R_tot, mkExAx]
            rw [Fin.addCases_right]; rfl
          change _ ∈ R_tot (mkExAx i)
          rw [hEq]; trivial
      · push Not at hAllAx
        obtain ⟨ax, hax, hNotSat⟩ := hAllAx
        obtain ⟨i, hi⟩ := List.mem_iff_get.1 hax
        cases hi
        dsimp only [TseitinAxiom.Satisfied] at hNotSat
        push Not at hNotSat
        obtain ⟨y₀, hy₀⟩ := hNotSat
        let R_ex : RelInterp (fun j : Fin numEx => ar (Fin.natAdd numAll j)) M := fun j =>
          match j with
          | ⟨0, _⟩ => Set.univ
          | ⟨r + 1, hr⟩ =>
            if hri : r = i.val then
              {z | z ∘ Fin.cast (by
                have hri' : (⟨r, by omega⟩ : Fin nAx) = i := Fin.ext hri
                have hA := hArAx ⟨r, by omega⟩
                rw [hri'] at hA
                have hIdx : mkExAx i = Fin.natAdd numAll ⟨r + 1, hr⟩ := by
                  ext; simp [mkExAx, hri]
                rwa [hIdx] at hA) ≠ y₀}
            else Set.univ
        let R_tot : RelInterp ar M :=
          Fin.addCases (motive := fun i => Set (Fin (ar i) → M)) P_all R_ex
        refine ⟨R_ex, fun C hC => ?_⟩
        simp only [Φ, List.mem_cons] at hC
        rcases hC with rfl | rfl | hAxC
        · intro _ _ _ _
          dsimp only [rootClause, Option.elim]
          rw [RelAtom.holds_def]
          have hEq : R_tot mkExRoot = Set.univ := by
            dsimp only [R_tot, mkExRoot]
            rw [Fin.addCases_right]; rfl
          change _ ∈ R_tot mkExRoot
          rw [hEq]; trivial
        · intro _ hB _ _
          exfalso
          have hIn : (y₀ ∘ Fin.cast (hArAx i).symm) ∈ R_tot (mkExAx i) := by
            have h0 := hB _ (List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨i, List.mem_finRange i, rfl⟩)) y₀
            convert h0 using 1
            funext l
            simp only [Term.realize_var, Sum.elim_inr, Function.comp_apply]
          have hEq : R_tot (mkExAx i) = {z | z ∘ Fin.cast (hArAx i) ≠ y₀} := by
            dsimp only [R_tot, mkExAx]
            rw [Fin.addCases_right]
            dsimp only [R_ex, Fin.succ]
            simp only [↓reduceDIte]
          rw [hEq] at hIn
          apply hIn; funext l; simp only [Function.comp_apply]; rfl
        · simp only [axClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hAxC
          obtain ⟨j, b, hb, rfl⟩ := hAxC
          intro x _ hl hu
          dsimp only [Option.elim]
          rw [RelAtom.holds_def]
          by_cases hji : j = i
          · subst hji
            have hEq : R_tot (mkExAx j) = {z | z ∘ Fin.cast (hArAx j) ≠ y₀} := by
              dsimp only [R_tot, mkExAx]
              rw [Fin.addCases_right]
              dsimp only [R_ex, Fin.succ]
              simp only [↓reduceDIte]
            change _ ∈ R_tot (mkExAx j)
            rw [hEq]
            dsimp only [Set.mem_ofPred_eq]
            intro hHeadEq
            apply hy₀ b hb x
            · exact hl
            · intro p hp
              have hu' := hu _ (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
              rwa [mapRelationLit_holds, hRootEq] at hu'
            · intro t ht
              have hu' := hu _ (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
              rwa [mapRelationLit_holds, hTEq] at hu'
            · funext l
              have := congrFun hHeadEq l
              simpa [Function.comp_apply] using this
          · have hNe : j.val ≠ i.val := fun h => hji (Fin.ext h)
            have hEq : R_tot (mkExAx j) = Set.univ := by
              dsimp only [R_tot, mkExAx]
              rw [Fin.addCases_right]
              dsimp only [R_ex, Fin.succ]
              simp only [hNe, ↓reduceDIte]
            change _ ∈ R_tot (mkExAx j)
            rw [hEq]; trivial
  rw [hSplit, Pi11Formula.realize_def]
  constructor
  · intro h R
    let _ : (addRels L Ψ.arity).Structure M := @addRelsStruct L Ψ.numRel Ψ.arity M _ R
    have hComp := evalCompileBF_complete R a Ψ.matrix
    have hMem := h R (evalCompileBF R a Ψ.matrix) hComp.1
    exact (hComp.2 Fin.elim0).1 hMem
  · intro h P T hAx
    exact (compileBF_sound P a Ψ.matrix T hAx Fin.elim0).2 (h P)

/-- `Π¹₁ ⊆ SO-EHORN^r` on all structures. -/
theorem pi11_to_soEhornR {L : Language.{u, v}} {free : ℕ} (Ψ : Pi11Formula L free) :
    ∃ Φ : SOEHORNFormula L free, Φ.IsEHORNR ∧
      ∀ (M : Type w) [L.Structure M] (a : Fin free → M), Φ.Realize a ↔ Ψ.Realize a := by
  obtain ⟨Φ, hR, _, hEq⟩ := pi11_to_pi21EhornR.{u, v, w} Ψ
  exact ⟨Φ, hR, hEq⟩

end Pi11ToEHORN

end Papers.arxiv_2209_04837
