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

public import Papers.arxiv_2209_04837.ExtendedHornFinite

/-!
# Universal and Existential Prefix Reductions for `SO-EHORN^r` Clauses

This module implements the single-step quantifier reduction primitives used by `elimPrefix` in
`ExtendedHornFiniteThm.lean`:

* Universal step (`ElimAll`): `ExtClause.elimAll`, `ExtClause.elimAll_valid`,
  `ExtClause.elimAll_holds`, `liftAllFormula`, and `liftAllFormula_realize`.
* Existential step (`ElimEx`): `hasHeadZero`, `makeRestClause`, `makeDefClause`, the Horn
  intersection / antitone closure lemmas, `lfpStepOp`, and `evalExt_ex_iff_lfp`.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure Cslib.Logic.FO

universe u v w

/-! ### Part 3B: Universal Quantifier Elimination (`q 0 = .all`) -/

section ElimAll

/-- Prepend an interpretation `R₀` for index `0` before an indexed relation family `R`. -/
@[expose]
def consInterp {n : ℕ} {a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    (R₀ : Set (Fin a0 → M)) (R : RelInterp ar M) : RelInterp (Fin.cons a0 ar) M :=
  fun i =>
    if h0 : i.val = 0 then
      castPred (by
        have hi : i = 0 := Fin.ext h0
        rw [hi, Fin.cons_zero]) R₀
    else
      castPred (by
        conv_rhs => rw [show i = Fin.succ ⟨i.val - 1, by omega⟩ from
          Fin.ext (by dsimp; omega), Fin.cons_succ]) (R ⟨i.val - 1, by omega⟩)

lemma mem_consInterp_zero {n a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    (R₀ : Set (Fin a0 → M)) (R : RelInterp ar M) (f : Fin a0 → M) :
    f ∈ consInterp R₀ R 0 ↔ f ∈ R₀ :=
  Iff.rfl

lemma mem_consInterp_succ {n a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    (R₀ : Set (Fin a0 → M)) (R : RelInterp ar M) (i : Fin n) (f : Fin (ar i) → M) :
    f ∈ consInterp R₀ R i.succ ↔ f ∈ R i := by
  dsimp only [consInterp]
  split_ifs with h0
  · exact absurd h0 (by simp)
  · erw [mem_castPred]

@[simp]
lemma consInterp_zero {n a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    (R₀ : Set (Fin a0 → M)) (R : RelInterp ar M) :
    consInterp R₀ R 0 = R₀ :=
  Set.ext (mem_consInterp_zero R₀ R)

@[simp]
lemma consInterp_succ {n a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    (R₀ : Set (Fin a0 → M)) (R : RelInterp ar M) (i : Fin n) :
    consInterp R₀ R i.succ = R i :=
  Set.ext (mem_consInterp_succ R₀ R i)

lemma consInterp_le_cons {n a0 : ℕ} {ar : Fin n → ℕ} {M : Type w}
    {R₁ R₂ : Set (Fin a0 → M)} {S₁ S₂ : RelInterp ar M} (hR : R₁ ≤ R₂) (hS : S₁ ≤ S₂) :
    consInterp R₁ S₁ ≤ consInterp R₂ S₂ := fun i => by
  induction i using Fin.cases with
  | zero => simp only [consInterp_zero]; exact hR
  | succ k => simp only [consInterp_succ]; exact hS k

/-- Shift a universal-parameter literal past a newly prepended universal variable `R₀`. -/
@[expose]
def shiftULitAll {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (u : RelationLit L arU (Fin free ⊕ Fin width)) :
    RelationLit L (Fin.cons (arQ 0) arU) (Fin free ⊕ Fin width) where
  pos := u.pos
  rel := u.rel.succ
  args := u.args

lemma shiftULitAll_holds {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (R₀ : Set (Fin (arQ 0) → M)) (U : RelInterp arU M)
    (v : Fin free ⊕ Fin width → M) (u : RelationLit L arU (Fin free ⊕ Fin width)) :
    (shiftULitAll (arQ := arQ) u).Holds (consInterp R₀ U) v ↔
      u.Holds U v := by
  cases hp : u.pos
  · simp only [shiftULitAll, RelationLit.holds_def, hp, Bool.false_eq_true, ↓reduceIte]
    exact not_congr (mem_consInterp_succ R₀ U u.rel _)
  · simp only [shiftULitAll, RelationLit.holds_def, hp, ↓reduceIte]
    exact mem_consInterp_succ R₀ U u.rel _

/-- Partition a prefix universal literal into either the eliminated index `0` or the tail prefix. -/
@[expose]
def splitQULitAll {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (u : RelationLit L arQ (Fin free ⊕ Fin width)) :
    RelationLit L (Fin.cons (arQ 0) arU) (Fin free ⊕ Fin width) ⊕
      RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width) :=
  Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
      RelationLit L (Fin.cons (arQ 0) arU) (Fin free ⊕ Fin width) ⊕
        RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width))
    (fun args => .inl { pos := u.pos, rel := 0, args := args })
    (fun k args => .inr { pos := u.pos, rel := k, args := args })
    u.rel u.args

private lemma splitQULitAll_aux {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (R₀ : Set (Fin (arQ 0) → M)) (U : RelInterp arU M)
    (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M) (v : Fin free ⊕ Fin width → M)
    (pos : Bool) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width)),
      (match Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          RelationLit L (Fin.cons (arQ 0) arU) (Fin free ⊕ Fin width) ⊕
            RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width))
          (fun a => .inl { pos := pos, rel := 0, args := a })
          (fun k a => .inr { pos := pos, rel := k, args := a }) rel args with
        | .inl u' => u'.Holds (consInterp R₀ U) v
        | .inr q' => q'.Holds Q' v) ↔
        (RelationLit.mk pos rel args).Holds
          (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v := by
  intro rel
  induction rel using Fin.cases with
  | zero =>
    intro args
    cases pos
    · simp only [Fin.cases_zero, RelationLit.holds_def, Bool.false_eq_true, ↓reduceIte,
        Fin.cons_zero]
      exact not_congr (mem_consInterp_zero R₀ U _)
    · simp only [Fin.cases_zero, RelationLit.holds_def, ↓reduceIte, Fin.cons_zero]
      exact mem_consInterp_zero R₀ U _
  | succ k =>
    intro args
    cases pos <;> simp only [Fin.cases_succ, RelationLit.holds_def, ↓reduceIte,
      Bool.false_eq_true, Fin.cons_succ]

lemma splitQULitAll_holds {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (R₀ : Set (Fin (arQ 0) → M)) (U : RelInterp arU M)
    (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M) (v : Fin free ⊕ Fin width → M)
    (u : RelationLit L arQ (Fin free ⊕ Fin width)) :
    (match splitQULitAll (arU := arU) u with
      | .inl u' => u'.Holds (consInterp R₀ U) v
      | .inr q' => q'.Holds Q' v) ↔
      u.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v :=
  splitQULitAll_aux R₀ U Q' v u.pos u.rel u.args

/-- Shift a prefix body atom past index `0` (`none` if the relation is `0`). -/
@[expose]
def shiftQBodyAll {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (α : RevisedAtom L arQ (Fin free ⊕ Fin width)) :
    Option (RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)) :=
  Fin.cases (motive := fun i => (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin α.bound)) →
      Option (RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
    (fun _ => none)
    (fun k args => some { bound := α.bound, rel := k, args := args })
    α.rel α.args

private lemma shiftQBodyAll_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M]
    (R₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) (bound : ℕ) :
    ∀ (rel : Fin (nQ + 1))
      (args : Fin (arQ rel) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound))
      {α' : RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)},
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) →
          Option (RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none)
        (fun k a => some { bound := bound, rel := k, args := a })
        rel args = some α' →
      (α'.Holds Q' v ↔ (RevisedAtom.mk bound rel args).Holds
        (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v) := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro args α' h; simp at h
  | succ k =>
    intro args α' h
    simp only [Fin.cases_succ, Option.some.injEq] at h
    subst h
    rfl

lemma shiftQBodyAll_holds {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M]
    (R₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) (α : RevisedAtom L arQ (Fin free ⊕ Fin width))
    {α' : RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)}
    (hSome : shiftQBodyAll α = some α') :
    α'.Holds Q' v ↔ α.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v :=
  shiftQBodyAll_aux R₀ Q' v α.bound α.rel α.args hSome

/-- Shift an optional clause head past index `0` (`none` if `none` or index `0`). -/
@[expose]
def shiftQHeadAll {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (hd : Option (RelAtom L arQ (Fin free ⊕ Fin width))) :
    Option (RelAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)) :=
  hd.bind fun h =>
    Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
        Option (RelAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
      (fun _ => none)
      (fun k args => some { rel := k, args := args })
      h.rel h.args

private lemma shiftQHeadAll_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M]
    (R₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width)),
      rel ≠ 0 →
      ((Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          Option (RelAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none)
        (fun k a => some { rel := k, args := a })
        rel args).elim False (fun h => h.Holds Q' v) ↔
        (RelAtom.mk rel args).Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v) := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro _ hNe; exact absurd rfl hNe
  | succ k => intro args _; simp [RelAtom.holds_def]

lemma shiftQHeadAll_holds {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M]
    (R₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) (hd : Option (RelAtom L arQ (Fin free ⊕ Fin width)))
    (hNe : ∀ h, hd = some h → h.rel ≠ 0) :
    (shiftQHeadAll hd).elim False (fun h => h.Holds Q' v) ↔
      hd.elim False (fun h => h.Holds
        (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') v) := by
  cases hhd : hd with
  | none => simp [shiftQHeadAll]
  | some h => exact shiftQHeadAll_aux R₀ Q' v h.rel h.args (hNe h hhd)

/-- Move universal prefix variable `0` into the universal parameter block `U` of an `ExtClause`. -/
abbrev ExtClause.elimAll {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) :
    ExtClause L (Fin.cons (arQ 0) arU) arM (fun i : Fin nQ => arQ i.succ) free where
  width := C.width
  uLits := C.uLits.map shiftULitAll ++
    C.qULits.filterMap fun u =>
      match splitQULitAll (arU := arU) u with | .inl u' => some u' | .inr _ => none
  qULits :=
    C.qULits.filterMap fun u =>
      match splitQULitAll (arU := arU) u with | .inl _ => none | .inr q' => some q'
  lits := C.lits
  mBody := C.mBody
  qBody := C.qBody.filterMap shiftQBodyAll
  head := shiftQHeadAll C.head

private lemma splitQULitAll_valid_aux {L : Language.{u, v}} {nU nQ : ℕ}
    {arU : Fin nU → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (q : Fin (nQ + 1) → SOQuantifier) (u₀ : RelationLit L arQ (Fin free ⊕ Fin width))
    {q' : RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)}
    (hq : q u₀.rel = .all) (hSplit : splitQULitAll (arU := arU) u₀ = .inr q') :
    q q'.rel.succ = .all := by
  rcases u₀ with ⟨pos, rel, args⟩
  dsimp only [splitQULitAll] at hSplit ⊢
  dsimp only at hq
  induction rel using Fin.cases with
  | zero => simp at hSplit
  | succ k =>
    simp only [Fin.cases_succ, Sum.inr.injEq] at hSplit
    subst hSplit; exact hq

private lemma shiftQBodyAll_valid_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} (q : Fin (nQ + 1) → SOQuantifier) (bound : ℕ) :
    ∀ (rel : Fin (nQ + 1))
      (args : Fin (arQ rel) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound))
      {α' : RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)},
      q rel = .ex →
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) →
          Option (RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none) (fun k a => some { bound := bound, rel := k, args := a })
        rel args = some α' →
      q α'.rel.succ = .ex := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro args _ _ h; simp at h
  | succ k =>
    intro args α' hq h
    simp only [Fin.cases_succ, Option.some.injEq] at h
    subst h; exact hq

private lemma shiftQBodyAll_rel_zero_of_none {L : Language.{u, v}} {nQ : ℕ}
    {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ} (bound : ℕ) :
    ∀ (rel : Fin (nQ + 1))
      (args : Fin (arQ rel) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)),
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) →
          Option (RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none) (fun k a => some { bound := bound, rel := k, args := a })
        rel args = none → rel = 0 := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro _ _; rfl
  | succ k => intro _ h; simp at h

private lemma shiftQHeadAll_valid_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} (q : Fin (nQ + 1) → SOQuantifier) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width))
      {h' : RelAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)},
      q rel = .ex →
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          Option (RelAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none) (fun k a => some { rel := k, args := a }) rel args = some h' →
      q h'.rel.succ = .ex := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro args _ _ h; simp at h
  | succ k =>
    intro args h' hq h
    simp only [Fin.cases_succ, Option.some.injEq] at h
    subst h; exact hq

theorem ExtClause.elimAll_valid {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} {C : ExtClause L arU arM arQ free} (hValid : C.Valid q) :
    C.elimAll.Valid (fun i => q i.succ) := by
  refine ⟨fun u hu => ?_, fun α hα => ?_, fun h hh => ?_⟩
  · dsimp only [elimAll] at u hu
    rw [List.mem_filterMap] at hu
    obtain ⟨u₀, hu₀, hSplit⟩ := hu
    cases hs : splitQULitAll (arU := arU) u₀ with
    | inl _ => simp [hs] at hSplit
    | inr q0 =>
      simp only [hs, Option.some.injEq] at hSplit
      subst hSplit
      exact splitQULitAll_valid_aux q u₀ (hValid.1 u₀ hu₀) hs
  · dsimp only [elimAll] at α hα
    rw [List.mem_filterMap] at hα
    obtain ⟨α₀, hα₀, hShift⟩ := hα
    exact shiftQBodyAll_valid_aux q α₀.bound α₀.rel α₀.args (hValid.2.1 α₀ hα₀) hShift
  · simp only [elimAll, shiftQHeadAll] at hh
    cases hhd : C.head with
    | none => simp [hhd] at hh
    | some h₀ =>
      rw [hhd, Option.bind_some] at hh
      exact shiftQHeadAll_valid_aux q h₀.rel h₀.args (hValid.2.2 h₀ hhd) hh

theorem ExtClause.elimAll_holds {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} (hq0 : q 0 = .all)
    {C : ExtClause L arU arM arQ free} (hValid : C.Valid q)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (R₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (a : Fin free → M) :
    C.elimAll.Holds (consInterp R₀ U) S Q' a ↔
      C.Holds U S (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') a := by
  have hBodyNz : ∀ α ∈ C.qBody, α.rel ≠ 0 := fun α hα h0 => by
    have := hValid.2.1 α hα; rw [h0, hq0] at this; cases this
  have hHeadNz : ∀ h, C.head = some h → h.rel ≠ 0 := fun h hh h0 => by
    have := hValid.2.2 h hh; rw [h0, hq0] at this; cases this
  unfold Holds elimAll
  refine forall_congr' fun x => ?_
  have hQB : (∀ α ∈ C.qBody.filterMap shiftQBodyAll, α.Holds Q' (Sum.elim a x)) ↔
      (∀ α ∈ C.qBody, α.Holds
        (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') (Sum.elim a x)) := by
    constructor
    · intro h α hα
      cases hs : shiftQBodyAll α with
      | none =>
        exfalso
        exact hBodyNz α hα (shiftQBodyAll_rel_zero_of_none α.bound α.rel α.args hs)
      | some α' =>
        exact (shiftQBodyAll_holds R₀ Q' (Sum.elim a x) α hs).1
          (h α' (List.mem_filterMap.mpr ⟨α, hα, hs⟩))
    · intro h α' hα'
      obtain ⟨α, hα, hs⟩ := List.mem_filterMap.mp hα'
      exact (shiftQBodyAll_holds R₀ Q' (Sum.elim a x) α hs).2 (h α hα)
  have hQU : ((∀ u ∈ C.uLits.map shiftULitAll ++ C.qULits.filterMap
      (fun u => match splitQULitAll (arU := arU) u with | .inl u' => some u' | .inr _ => none),
      u.Holds (consInterp R₀ U) (Sum.elim a x)) ∧
      (∀ u ∈ C.qULits.filterMap
      (fun u => match splitQULitAll (arU := arU) u with | .inl _ => none | .inr q' => some q'),
      u.Holds Q' (Sum.elim a x))) ↔
      ((∀ u ∈ C.uLits, u.Holds U (Sum.elim a x)) ∧
       (∀ u ∈ C.qULits, u.Holds
         (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) R₀ Q') (Sum.elim a x))) := by
    simp only [List.mem_append, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu => (shiftULitAll_holds R₀ U _ u).1 (h1 _ (Or.inl ⟨u, hu, rfl⟩)),
        fun u hu => ?_⟩
      rw [← splitQULitAll_holds R₀ U Q' _ u]
      cases hs : splitQULitAll (arU := arU) u with
      | inl u' => exact h1 u' (Or.inr ⟨u, hu, by simp [hs]⟩)
      | inr q' => exact h2 q' ⟨u, hu, by simp [hs]⟩
    · rintro ⟨hu, hqu⟩
      refine ⟨fun u' hu' => ?_, fun q' hq' => ?_⟩
      · rcases hu' with ⟨u, hmu, rfl⟩ | ⟨u, hmu, hSplit⟩
        · exact (shiftULitAll_holds R₀ U _ u).2 (hu u hmu)
        · cases hs : splitQULitAll (arU := arU) u with
          | inl u0 =>
            simp only [hs, Option.some.injEq] at hSplit; subst hSplit
            have := (splitQULitAll_holds R₀ U Q' (Sum.elim a x) u).2 (hqu u hmu)
            simpa [hs] using this
          | inr _ => simp [hs] at hSplit
      · obtain ⟨u, hmu, hSplit⟩ := hq'
        cases hs : splitQULitAll (arU := arU) u with
        | inl _ => simp [hs] at hSplit
        | inr q0 =>
          simp only [hs, Option.some.injEq] at hSplit; subst hSplit
          have := (splitQULitAll_holds R₀ U Q' (Sum.elim a x) u).2 (hqu u hmu)
          simpa [hs] using this
  have hHd := shiftQHeadAll_holds R₀ Q' (Sum.elim a x) C.head hHeadNz
  constructor
  · intro h hm hq hl hu hqu
    have hU := hQU.2 ⟨hu, hqu⟩
    exact hHd.1 (h hm (hQB.2 hq) hl hU.1 hU.2)
  · intro h hm hq hl hu hqu
    have hU := hQU.1 ⟨hu, hqu⟩
    exact hHd.2 (h hm (hQB.1 hq) hl hU.1 hU.2)

/-- Lifts a positive Σ¹₁ formula after eliminating a universally quantified relation `Q₀`
by turning `Q₀` into a fresh existential witness relation. -/
@[expose]
def liftAllFormula {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (Ψ' : Sigma11PosFormula L free (Fin.cons a0 arU) arM) :
    Sigma11PosFormula L free arU arM where
  numEx := Ψ'.numEx + 1
  arEx := Fin.cons a0 Ψ'.arEx
  matrix :=
    substBF (fun {k} i ts =>
      if hU : i.val < nU + 1 then
        if hi0 : i.val = 0 then
          relE (nE := Ψ'.numEx + 1) (arE := Fin.cons a0 Ψ'.arEx) 0 (fun j => ts (Fin.cast (by
            have h0 : i = idxU (nU + 1) nM Ψ'.numEx 0 := Fin.ext (by simp [idxU_val, hi0])
            rw [h0, appAr3_idxU]; rfl) j))
        else
          let j' : Fin nU := ⟨i.val - 1, by omega⟩
          relU (arE := Fin.cons a0 Ψ'.arEx) j' (fun j => ts (Fin.cast (by
            have hm : i = idxU (nU + 1) nM Ψ'.numEx j'.succ :=
              Fin.ext (by simp [idxU_val, j']; omega)
            rw [hm, appAr3_idxU]; rfl) j))
      else if hM : i.val < nU + 1 + nM then
        let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
        relM (arE := Fin.cons a0 Ψ'.arEx) j' (fun j => ts (Fin.cast (by
          have hm : i = idxM (nU + 1) nM Ψ'.numEx j' := Fin.ext (by simp [idxM_val, j']; omega)
          rw [hm, appAr3_idxM]) j))
      else
        let j' : Fin Ψ'.numEx := ⟨i.val - (nU + 1 + nM), by omega⟩
        relE (nE := Ψ'.numEx + 1) (arE := Fin.cons a0 Ψ'.arEx) j'.succ (fun j => ts (Fin.cast (by
          have he : i = idxE (nU + 1) nM Ψ'.numEx j' := Fin.ext (by simp [idxE_val, j']; omega)
          rw [he, appAr3_idxE]; rfl) j)))
      Ψ'.matrix
  posInM := isPosBF_substBF (posMid (nU + 1) nM Ψ'.numEx) (posMid nU nM (Ψ'.numEx + 1)) _
    (fun {k} i ts pol hPol => by
      dsimp only
      by_cases hU : i.val < nU + 1
      · simp only [hU, ↓reduceDIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte]; exact isPosBF_relE _ _ _
        · simp only [hi0, ↓reduceDIte]; exact isPosBF_relU _ _ _
      · by_cases hM : i.val < nU + 1 + nM
        · simp only [hU, hM, ↓reduceDIte]
          have hT : pol = true := hPol ⟨Nat.le_of_not_lt hU, hM⟩
          subst hT
          exact isPosBF_relM _ _
        · simp only [hU, hM, ↓reduceDIte]
          exact isPosBF_relE _ _ _)
    Ψ'.matrix true Ψ'.posInM

private lemma mem_appInterp3_cast {nU nM nE : ℕ} {arU : Fin nU → ℕ} {arM : Fin nM → ℕ}
    {arE : Fin nE → ℕ} {M : Type w} (U : RelInterp arU M) (S : RelInterp arM M)
    (E : RelInterp arE M) {i j : Fin (nU + nM + nE)} (hij : i = j)
    (f : Fin (appAr3 arU arM arE i) → M) :
    f ∈ appInterp3 U S E i ↔
      (fun k => f (Fin.cast (congrArg (appAr3 arU arM arE) hij).symm k)) ∈
        appInterp3 U S E j := by
  subst hij; rfl

private lemma liftAllFormula_subst_realize {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (Ψ' : Sigma11PosFormula L free (Fin.cons a0 arU) arM)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (R₀ : Set (Fin a0 → M)) (E' : RelInterp Ψ'.arEx M) (a : Fin free → M) :
    @BoundedFormula.Realize _ M
      (addRelsStruct M (appInterp3 U S (consInterp R₀ E'))) _ 0
      (liftAllFormula a0 Ψ').matrix a Fin.elim0 ↔
    @BoundedFormula.Realize _ M
      (addRelsStruct M (appInterp3 (consInterp R₀ U) S E')) _ 0
      Ψ'.matrix a Fin.elim0 := by
  dsimp only [liftAllFormula]
  rw [substBF_realize (appInterp3 (consInterp R₀ U) S E')
    (appInterp3 U S (consInterp R₀ E')) a _ (fun {k} xs i ts => by
      by_cases hU : i.val < nU + 1
      · simp only [hU, ↓reduceDIte]
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceDIte, relE_realize]
          have h0 : i = idxU (nU + 1) nM Ψ'.numEx 0 := Fin.ext (by simp [idxU_val, hi0])
          rw [mem_appInterp3_cast (consInterp R₀ U) S E' h0, mem_appInterp3_idxU]
          exact (mem_consInterp_zero R₀ E' _).trans (mem_consInterp_zero R₀ U _).symm
        · simp only [hi0, ↓reduceDIte, relU_realize]
          let j' : Fin nU := ⟨i.val - 1, by omega⟩
          have hm : i = idxU (nU + 1) nM Ψ'.numEx j'.succ := Fin.ext (by simp [idxU_val, j']; omega)
          rw [mem_appInterp3_cast (consInterp R₀ U) S E' hm, mem_appInterp3_idxU]
          exact (mem_consInterp_succ R₀ U j' _).symm
      · by_cases hM : i.val < nU + 1 + nM
        · simp only [hU, hM, ↓reduceDIte, relM_realize]
          let j' : Fin nM := ⟨i.val - (nU + 1), by omega⟩
          have hm : i = idxM (nU + 1) nM Ψ'.numEx j' := Fin.ext (by simp [idxM_val, j']; omega)
          rw [mem_appInterp3_cast (consInterp R₀ U) S E' hm, mem_appInterp3_idxM]
          rfl
        · simp only [hU, hM, ↓reduceDIte, relE_realize]
          let j' : Fin Ψ'.numEx := ⟨i.val - (nU + 1 + nM), by omega⟩
          have he : i = idxE (nU + 1) nM Ψ'.numEx j' := Fin.ext (by simp [idxE_val, j']; omega)
          rw [mem_appInterp3_cast (consInterp R₀ U) S E' he, mem_appInterp3_idxE]
          exact (mem_consInterp_succ R₀ E' j' _).trans (Iff.rfl))]

theorem liftAllFormula_realize {L : Language.{u, v}} {free nU nM : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} (a0 : ℕ)
    (Ψ' : Sigma11PosFormula L free (Fin.cons a0 arU) arM)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M) (a : Fin free → M) :
    (liftAllFormula a0 Ψ').Realize U S a ↔
      ∃ R₀, Ψ'.Realize (consInterp R₀ U) S a := by
  constructor
  · rw [Sigma11PosFormula.realize_def]
    dsimp only [liftAllFormula]
    rintro ⟨E, hE⟩
    let R₀ : Set (Fin a0 → M) := castPred rfl (E 0)
    let E' : RelInterp Ψ'.arEx M := fun j => E j.succ
    have hCons : consInterp R₀ E' = E := by
      funext i
      induction i using Fin.cases with
      | zero =>
        rw [consInterp_zero]
        ext f
        dsimp only [R₀]
        erw [mem_castPred]
      | succ k => exact consInterp_succ R₀ E' k
    refine ⟨R₀, E', ?_⟩
    change @BoundedFormula.Realize _ M (addRelsStruct M (appInterp3 U S E)) _ 0
      (liftAllFormula a0 Ψ').matrix a Fin.elim0 at hE
    rw [← hCons] at hE
    exact (liftAllFormula_subst_realize a0 Ψ' U S R₀ E' a).mp hE
  · rintro ⟨R₀, E', hE'⟩
    rw [Sigma11PosFormula.realize_def]
    dsimp only [liftAllFormula]
    refine ⟨consInterp R₀ E', ?_⟩
    exact (liftAllFormula_subst_realize a0 Ψ' U S R₀ E' a).mpr hE'

end ElimAll

/-! ### Part 3C (First Half): Splitting Existential Clauses and Knaster–Tarski Fixed Point -/

section ElimExSplit

/-- Splits a revised body atom over `Q` into either a `T₀`-atom (now in `M`) or a remaining
`Q'`-atom. -/
@[expose]
def splitQBodyEx {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (α : RevisedAtom L arQ (Fin free ⊕ Fin width)) :
    RevisedAtom L (Fin.cons (arQ 0) arM) (Fin free ⊕ Fin width) ⊕
      RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width) :=
  Fin.cases (motive := fun i => (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin α.bound)) →
      RevisedAtom L (Fin.cons (arQ 0) arM) (Fin free ⊕ Fin width) ⊕
        RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width))
    (fun args => .inl { bound := α.bound, rel := 0, args := args })
    (fun k args => .inr { bound := α.bound, rel := k, args := args })
    α.rel α.args

private lemma splitQBodyEx_aux {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (T₀ : Set (Fin (arQ 0) → M)) (S : RelInterp arM M)
    (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M) (v : Fin free ⊕ Fin width → M)
    (bound : ℕ) :
    ∀ (rel : Fin (nQ + 1))
      (args : Fin (arQ rel) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)),
      (match Fin.cases (motive := fun i =>
          (Fin (arQ i) → L.Term ((Fin free ⊕ Fin width) ⊕ Fin bound)) →
          RevisedAtom L (Fin.cons (arQ 0) arM) (Fin free ⊕ Fin width) ⊕
            RevisedAtom L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width))
          (fun a => .inl { bound := bound, rel := 0, args := a })
          (fun k a => .inr { bound := bound, rel := k, args := a }) rel args with
        | .inl m => m.Holds (consInterp T₀ S) v
        | .inr q' => q'.Holds Q' v) ↔
        (RevisedAtom.mk bound rel args).Holds
          (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') v := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro args; simp [RevisedAtom.holds_def]; rfl
  | succ k => intro args; simp [RevisedAtom.holds_def]

lemma splitQBodyEx_holds {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (T₀ : Set (Fin (arQ 0) → M)) (S : RelInterp arM M)
    (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M) (v : Fin free ⊕ Fin width → M)
    (α : RevisedAtom L arQ (Fin free ⊕ Fin width)) :
    (match splitQBodyEx (arM := arM) α with
      | .inl m => m.Holds (consInterp T₀ S) v
      | .inr q' => q'.Holds Q' v) ↔
      α.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') v :=
  splitQBodyEx_aux T₀ S Q' v α.bound α.rel α.args

/-- Shifts an `M`-body atom across the newly prepended parameter relation `T₀`. -/
@[expose]
def shiftMBodyEx {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (α : RevisedAtom L arM (Fin free ⊕ Fin width)) :
    RevisedAtom L (Fin.cons (arQ 0) arM) (Fin free ⊕ Fin width) where
  bound := α.bound
  rel := α.rel.succ
  args := α.args

lemma shiftMBodyEx_holds {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    {M : Type w} [L.Structure M] (T₀ : Set (Fin (arQ 0) → M)) (S : RelInterp arM M)
    (v : Fin free ⊕ Fin width → M) (α : RevisedAtom L arM (Fin free ⊕ Fin width)) :
    (shiftMBodyEx (arQ := arQ) α).Holds
        (consInterp T₀ S) v ↔
      α.Holds S v :=
  forall_congr' fun _ => Iff.rfl

/-- Shifts a quantified-`U` literal past an existentially quantified `Q₀` (returning `none` if it
references `Q₀`). -/
@[expose]
def shiftQULitEx {L : Language.{u, v}} {nQ : ℕ}
    {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (u : RelationLit L arQ (Fin free ⊕ Fin width)) :
    Option (RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)) :=
  Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
      Option (RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
    (fun _ => none)
    (fun k args => some { pos := u.pos, rel := k, args := args })
    u.rel u.args

private lemma shiftQULitEx_aux {L : Language.{u, v}} {nQ : ℕ}
    {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ} {M : Type w} [L.Structure M]
    (T₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) (pos : Bool) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width))
      {u' : RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)},
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          Option (RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none)
        (fun k a => some { pos := pos, rel := k, args := a })
        rel args = some u' →
      (u'.Holds Q' v ↔
        (RelationLit.mk pos rel args).Holds
          (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') v) := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro _ _ h; simp at h
  | succ k =>
    intro args u' h
    simp only [Fin.cases_succ, Option.some.injEq] at h
    subst h
    cases pos <;> simp [RelationLit.holds_def]

lemma shiftQULitEx_holds {L : Language.{u, v}} {nQ : ℕ}
    {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ} {M : Type w} [L.Structure M]
    (T₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (v : Fin free ⊕ Fin width → M) (u : RelationLit L arQ (Fin free ⊕ Fin width))
    {u' : RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)}
    (hSome : shiftQULitEx u = some u') :
    u'.Holds Q' v ↔ u.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') v :=
  shiftQULitEx_aux T₀ Q' v u.pos u.rel u.args hSome

lemma shiftQULitEx_rel_zero_of_none {L : Language.{u, v}} {nQ : ℕ}
    {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ} (pos : Bool) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width)),
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          Option (RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none) (fun k a => some { pos := pos, rel := k, args := a })
        rel args = none → rel = 0 := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro _ _; rfl
  | succ k => intro _ h; simp at h

private lemma shiftQULitEx_valid_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} (q : Fin (nQ + 1) → SOQuantifier) (pos : Bool) :
    ∀ (rel : Fin (nQ + 1)) (args : Fin (arQ rel) → L.Term (Fin free ⊕ Fin width))
      {u' : RelationLit L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)},
      q rel = .all →
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin free ⊕ Fin width)) →
          Option (RelationLit L (fun j : Fin nQ => arQ j.succ) (Fin free ⊕ Fin width)))
        (fun _ => none) (fun k a => some { pos := pos, rel := k, args := a })
        rel args = some u' →
      q u'.rel.succ = .all := by
  intro rel
  induction rel using Fin.cases with
  | zero => intro _ _ _ h; simp at h
  | succ k =>
    intro args u' hq h
    simp only [Fin.cases_succ, Option.some.injEq] at h
    subst h; exact hq

private lemma splitQBodyEx_valid_aux {L : Language.{u, v}} {nM nQ : ℕ}
    {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free width : ℕ}
    (q : Fin (nQ + 1) → SOQuantifier) (α₀ : RevisedAtom L arQ (Fin free ⊕ Fin width))
    {α' : RevisedAtom L (fun i : Fin nQ => arQ i.succ) (Fin free ⊕ Fin width)}
    (hq : q α₀.rel = .ex)
    (hSplit : splitQBodyEx (arM := arM) α₀ = .inr α') :
    q α'.rel.succ = .ex := by
  rcases α₀ with ⟨bound, rel, args⟩
  dsimp only [splitQBodyEx] at hSplit ⊢
  dsimp only at hq
  induction rel using Fin.cases with
  | zero => simp at hSplit
  | succ k =>
    simp only [Fin.cases_succ, Sum.inr.injEq] at hSplit
    subst hSplit; exact hq

/-- Checks whether an extended clause has the active relation `Q₀` as its head. -/
@[expose]
def hasHeadZero {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) : Bool :=
  match C.head with
  | none => false
  | some h => h.rel.val == 0

/-- Transforms a non-`Q₀`-headed extended clause so that `Q₀` becomes the prepended fixed
parameter relation `T₀`. -/
abbrev makeRestClause {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) :
    ExtClause L arU (Fin.cons (arQ 0) arM) (fun i : Fin nQ => arQ i.succ) free where
  width := C.width
  uLits := C.uLits
  qULits := C.qULits.filterMap shiftQULitEx
  lits := C.lits
  mBody := C.mBody.map shiftMBodyEx ++
    C.qBody.filterMap fun α =>
      match splitQBodyEx (arM := arM) α with | .inl m => some m | .inr _ => none
  qBody :=
    C.qBody.filterMap fun α =>
      match splitQBodyEx (arM := arM) α with | .inl _ => none | .inr q' => some q'
  head := shiftQHeadAll C.head

theorem makeRestClause_valid {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} {C : ExtClause L arU arM arQ free} (hValid : C.Valid q) :
    (makeRestClause C).Valid (fun i => q i.succ) := by
  refine ⟨fun u hu => ?_, fun α hα => ?_, fun h hh => ?_⟩
  · dsimp only [makeRestClause] at u hu
    rw [List.mem_filterMap] at hu
    obtain ⟨u₀, hu₀, hShift⟩ := hu
    exact shiftQULitEx_valid_aux q u₀.pos u₀.rel u₀.args (hValid.1 u₀ hu₀) hShift
  · dsimp only [makeRestClause] at α hα
    rw [List.mem_filterMap] at hα
    obtain ⟨α₀, hα₀, hSplit⟩ := hα
    cases hs : splitQBodyEx (arM := arM) α₀ with
    | inl _ => simp [hs] at hSplit
    | inr q0 =>
      simp only [hs, Option.some.injEq] at hSplit
      subst hSplit
      exact splitQBodyEx_valid_aux (arM := arM) q α₀ (hValid.2.1 α₀ hα₀) hs
  · simp only [makeRestClause, shiftQHeadAll] at hh
    cases hhd : C.head with
    | none => simp [hhd] at hh
    | some h₀ =>
      rw [hhd, Option.bind_some] at hh
      exact shiftQHeadAll_valid_aux q h₀.rel h₀.args (hValid.2.2 h₀ hhd) hh

lemma makeRestClause_holds {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} (hq0 : q 0 = .ex)
    {C : ExtClause L arU arM arQ free} (hValid : C.Valid q) (hNH : hasHeadZero C = false)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (T₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (a : Fin free → M) :
    (makeRestClause C).Holds U (consInterp T₀ S) Q' a ↔
      C.Holds U S (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') a := by
  have hQUNz : ∀ u ∈ C.qULits, u.rel ≠ 0 := fun u hu h0 => by
    have := hValid.1 u hu; rw [h0, hq0] at this; cases this
  have hHeadNz : ∀ h, C.head = some h → h.rel ≠ 0 := fun h hh h0 => by
    dsimp [hasHeadZero] at hNH
    rw [hh] at hNH
    dsimp only at hNH
    rw [h0] at hNH
    simp at hNH
  rw [ExtClause.holds_def]
  dsimp only [makeRestClause]
  refine forall_congr' fun x => ?_
  have hM : ((∀ α ∈ C.mBody.map (shiftMBodyEx (arQ := arQ)) ++ C.qBody.filterMap
      (fun α => match splitQBodyEx (arM := arM) α with | .inl m => some m | .inr _ => none),
      α.Holds (consInterp T₀ S) (Sum.elim a x)) ∧
      (∀ α ∈ C.qBody.filterMap
      (fun α => match splitQBodyEx (arM := arM) α with | .inl _ => none | .inr q' => some q'),
      α.Holds Q' (Sum.elim a x))) ↔
      ((∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) ∧
       (∀ α ∈ C.qBody,
         α.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x))) := by
    simp only [List.mem_append, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun α hα => (shiftMBodyEx_holds T₀ S _ α).1 (h1 _ (Or.inl ⟨α, hα, rfl⟩)),
        fun α hα => ?_⟩
      rw [← splitQBodyEx_holds T₀ S Q' _ α]
      cases hs : splitQBodyEx (arM := arM) α with
      | inl m => exact h1 m (Or.inr ⟨α, hα, by simp [hs]⟩)
      | inr q' => exact h2 q' ⟨α, hα, by simp [hs]⟩
    · rintro ⟨hm, hq⟩
      refine ⟨fun α' hα' => ?_, fun q' hq' => ?_⟩
      · rcases hα' with ⟨α, hmα, rfl⟩ | ⟨α, hqα, hSplit⟩
        · exact (shiftMBodyEx_holds T₀ S _ α).2 (hm α hmα)
        · cases hs : splitQBodyEx (arM := arM) α with
          | inl m0 =>
            simp only [hs, Option.some.injEq] at hSplit; subst hSplit
            have := (splitQBodyEx_holds T₀ S Q' (Sum.elim a x) α).2 (hq α hqα)
            simpa [hs] using this
          | inr _ => simp [hs] at hSplit
      · obtain ⟨α, hqα, hSplit⟩ := hq'
        cases hs : splitQBodyEx (arM := arM) α with
        | inl _ => simp [hs] at hSplit
        | inr q0 =>
          simp only [hs, Option.some.injEq] at hSplit; subst hSplit
          have := (splitQBodyEx_holds T₀ S Q' (Sum.elim a x) α).2 (hq α hqα)
          simpa [hs] using this
  have hQU : (∀ u ∈ C.qULits.filterMap shiftQULitEx, u.Holds Q' (Sum.elim a x)) ↔
      (∀ u ∈ C.qULits,
        u.Holds (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x)) := by
    constructor
    · intro h u hu
      cases hs : shiftQULitEx u with
      | none =>
        exfalso
        exact hQUNz u hu (shiftQULitEx_rel_zero_of_none u.pos u.rel _ hs)
      | some u' =>
        exact (shiftQULitEx_holds T₀ Q' (Sum.elim a x) u hs).1
          (h u' (List.mem_filterMap.mpr ⟨u, hu, hs⟩))
    · intro h u' hu'
      obtain ⟨u, hu, hs⟩ := List.mem_filterMap.mp hu'
      exact (shiftQULitEx_holds T₀ Q' (Sum.elim a x) u hs).2 (h u hu)
  have hHd := shiftQHeadAll_holds T₀ Q' (Sum.elim a x) C.head hHeadNz
  constructor
  · intro h hm hq hl hu hqu
    have hm' := hM.2 ⟨hm, hq⟩
    exact hHd.1 (h hm'.1 hm'.2 hl hu (hQU.2 hqu))
  · intro h hm hq hl hu hqu
    have hm' := hM.1 ⟨hm, hq⟩
    exact hHd.2 (h hm'.1 hm'.2 hl hu (hQU.1 hqu))

/-- Transforms a `Q₀`-headed extended clause into a defining clause for tuple `z` (passed via
the extended free variables `free + arQ 0`), equating the head arguments to `z`. -/
abbrev makeDefClause {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (C : ExtClause L arU arM arQ free) :
    ExtClause L arU (Fin.cons (arQ 0) arM) (fun i : Fin nQ => arQ i.succ) (free + arQ 0) where
  width := C.width
  uLits := C.uLits.map (RelationLit.relabel (Sum.map (Fin.castAdd (arQ 0)) id))
  qULits := (C.qULits.map (RelationLit.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap
    shiftQULitEx
  lits := C.lits.map (Literal.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) ++
    match C.head with
    | none => []
    | some h =>
      Fin.cases (motive := fun i => (Fin (arQ i) → L.Term (Fin (free + arQ 0) ⊕ Fin C.width)) →
          List (Literal L (Fin (free + arQ 0) ⊕ Fin C.width)))
        (fun args => (List.finRange (arQ 0)).map fun j =>
          ⟨true, .equal (args j) (.var (.inl (Fin.natAdd free j)))⟩)
        (fun _ _ => [])
        h.rel (fun j => (h.args j).relabel (Sum.map (Fin.castAdd (arQ 0)) id))
  mBody :=
    (C.mBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).map shiftMBodyEx ++
      (C.qBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap fun α =>
        match splitQBodyEx (arM := arM) α with | .inl m => some m | .inr _ => none
  qBody := (C.qBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap fun α =>
    match splitQBodyEx (arM := arM) α with | .inl _ => none | .inr q' => some q'
  head := none

theorem makeDefClause_valid {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} {C : ExtClause L arU arM arQ free} (hValid : C.Valid q) :
    (makeDefClause C).Valid (fun i => q i.succ) := by
  refine ⟨fun u hu => ?_, fun α hα => ?_, fun h hh => by simp [makeDefClause] at hh⟩
  · dsimp only [makeDefClause] at u hu
    rw [List.mem_filterMap] at hu
    obtain ⟨u₀, hu₀, hShift⟩ := hu
    rw [List.mem_map] at hu₀
    obtain ⟨u₁, hu₁, rfl⟩ := hu₀
    exact shiftQULitEx_valid_aux q u₁.pos u₁.rel _ (hValid.1 u₁ hu₁) hShift
  · dsimp only [makeDefClause] at α hα
    rw [List.mem_filterMap] at hα
    obtain ⟨α₀, hα₀, hSplit⟩ := hα
    rw [List.mem_map] at hα₀
    obtain ⟨α₁, hα₁, rfl⟩ := hα₀
    cases hs : splitQBodyEx (arM := arM) (α₁.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) with
    | inl _ => simp [hs] at hSplit
    | inr q0 =>
      simp only [hs, Option.some.injEq] at hSplit
      subst hSplit
      exact splitQBodyEx_valid_aux (arM := arM) q _ (hValid.2.1 α₁ hα₁) hs

private lemma makeDefClause_eqLits_aux {L : Language.{u, v}} {nQ : ℕ} {arQ : Fin (nQ + 1) → ℕ}
    {free width : ℕ} {M : Type w} [L.Structure M] (a : Fin free → M) (z : Fin (arQ 0) → M)
    (x : Fin width → M) :
    ∀ (args : Fin (arQ 0) → L.Term (Fin free ⊕ Fin width)),
      (∀ l ∈ (List.finRange (arQ 0)).map (fun j =>
        (⟨true, .equal ((args j).relabel (Sum.map (Fin.castAdd (arQ 0)) id))
          (.var (.inl (Fin.natAdd free j)))⟩ :
          Literal L (Fin (free + arQ 0) ⊕ Fin width))),
        l.Realize (Sum.elim (Fin.append a z) x)) ↔
      (fun j => (args j).realize (Sum.elim a x)) = z := by
  intro args
  have hComp : Sum.elim (Fin.append a z) x ∘ Sum.map (Fin.castAdd (arQ 0)) id = Sum.elim a x := by
    funext s; cases s with | inl i => simp [Fin.append_left] | inr j => rfl
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, Literal.realize_mk, AtomFormula.realize_equal, ↓reduceIte,
    Term.realize_relabel, hComp, Term.realize_var, Sum.elim_inl, Fin.append_right]
  exact ⟨fun h => funext h, fun h j => congrFun h j⟩

lemma makeDefClause_head_eq_cond {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} (hq0 : q 0 = .ex)
    (cs : List (ExtClause L arU arM arQ free)) (hValid : ∀ C ∈ cs, C.Valid q)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (T₀ : Set (Fin (arQ 0) → M)) (Q' : RelInterp (fun i : Fin nQ => arQ i.succ) M)
    (a : Fin free → M) :
    ((∀ C ∈ cs.filter (!hasHeadZero ·),
        (makeRestClause C).Holds U
          (consInterp T₀ S) Q' a) ∧
     (∀ z ∉ T₀, ∀ C ∈ cs.filter hasHeadZero,
        (makeDefClause C).Holds U
          (consInterp T₀ S) Q' (Fin.append a z))) ↔
      (∀ C ∈ cs, C.Holds U S (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') a) := by
  have hDefEquiv : ∀ C ∈ cs, hasHeadZero C = true → ∀ z : Fin (arQ 0) → M,
      (makeDefClause C).Holds U (consInterp T₀ S) Q' (Fin.append a z) ↔
      ∀ x : Fin C.width → M,
        (∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) →
        (∀ α ∈ C.qBody, α.Holds
          (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x)) →
        (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) →
        (∀ u ∈ C.uLits, u.Holds U (Sum.elim a x)) →
        (∀ u ∈ C.qULits, u.Holds
          (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x)) →
        ∃ hd : RelAtom L arQ (Fin free ⊕ Fin C.width), C.head = some hd ∧
          ¬ ∃ h0 : hd.rel = 0,
            (fun j =>
              (hd.args (Fin.cast (congrArg arQ h0).symm j)).realize (Sum.elim a x)) = z := by
    intro C hC hHz z
    cases hhd : C.head with
    | none => simp [hasHeadZero, hhd] at hHz
    | some hd =>
      have hh0 : hd.rel = 0 := Fin.ext (by simpa [hasHeadZero, hhd] using hHz)
      have hQUNz : ∀ u ∈ C.qULits, u.rel ≠ 0 := fun u hu h0 => by
        have := (hValid C hC).1 u hu; rw [h0, hq0] at this; cases this
      have hComp : ∀ x : Fin C.width → M,
          Sum.elim (Fin.append a z) x ∘ Sum.map (Fin.castAdd (arQ 0)) id = Sum.elim a x := by
        intro x; funext s; cases s with | inl i => simp [Fin.append_left] | inr j => rfl
      rw [ExtClause.holds_def]
      dsimp only [makeDefClause]
      refine forall_congr' fun x => ?_
      have hM : ((∀ α ∈ (C.mBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).map
              shiftMBodyEx ++
            (C.qBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap
              (fun α => match splitQBodyEx (arM := arM) α with | .inl m => some m | .inr _ => none),
            α.Holds (consInterp T₀ S) (Sum.elim (Fin.append a z) x)) ∧
          (∀ α ∈ (C.qBody.map (RevisedAtom.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap
              (fun α => match splitQBodyEx (arM := arM) α with
                | .inl _ => none | .inr q' => some q'),
            α.Holds Q' (Sum.elim (Fin.append a z) x))) ↔
          ((∀ α ∈ C.mBody, α.Holds S (Sum.elim a x)) ∧
           (∀ α ∈ C.qBody, α.Holds
             (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x))) := by
        simp only [List.mem_append, List.mem_map, List.mem_filterMap]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun α hα => ?_, fun α hα => ?_⟩
          · have := (shiftMBodyEx_holds T₀ S _ _).1 (h1 _ (Or.inl ⟨_, ⟨α, hα, rfl⟩, rfl⟩))
            rwa [RevisedAtom.holds_relabel, hComp] at this
          · have hR := splitQBodyEx_holds T₀ S Q' (Sum.elim (Fin.append a z) x)
              (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id))
            rw [RevisedAtom.holds_relabel, hComp] at hR
            rw [← hR]
            cases hs : splitQBodyEx (arM := arM)
                (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) with
            | inl m => exact h1 m (Or.inr ⟨_, ⟨α, hα, rfl⟩, by simp [hs]⟩)
            | inr q' => exact h2 q' ⟨_, ⟨α, hα, rfl⟩, by simp [hs]⟩
        · rintro ⟨hm, hq⟩
          refine ⟨fun α' hα' => ?_, fun q' hq' => ?_⟩
          · rcases hα' with ⟨_, ⟨α, hα, rfl⟩, rfl⟩ | ⟨_, ⟨α, hα, rfl⟩, hSplit⟩
            · rw [shiftMBodyEx_holds, RevisedAtom.holds_relabel, hComp]; exact hm α hα
            · cases hs : splitQBodyEx (arM := arM)
                  (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) with
              | inl m0 =>
                simp only [hs, Option.some.injEq] at hSplit; subst hSplit
                have := (splitQBodyEx_holds T₀ S Q' (Sum.elim (Fin.append a z) x)
                  (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).2
                  (by rw [RevisedAtom.holds_relabel, hComp]; exact hq α hα)
                simpa [hs] using this
              | inr _ => simp [hs] at hSplit
          · obtain ⟨_, ⟨α, hα, rfl⟩, hSplit⟩ := hq'
            cases hs : splitQBodyEx (arM := arM)
                (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) with
            | inl _ => simp [hs] at hSplit
            | inr q0 =>
              simp only [hs, Option.some.injEq] at hSplit; subst hSplit
              have := (splitQBodyEx_holds T₀ S Q' (Sum.elim (Fin.append a z) x)
                (α.relabel (Sum.map (Fin.castAdd (arQ 0)) id))).2
                (by rw [RevisedAtom.holds_relabel, hComp]; exact hq α hα)
              simpa [hs] using this
      have hQU : (∀ u ∈ (C.qULits.map (RelationLit.relabel
            (Sum.map (Fin.castAdd (arQ 0)) id))).filterMap shiftQULitEx,
            u.Holds Q' (Sum.elim (Fin.append a z) x)) ↔
          (∀ u ∈ C.qULits, u.Holds
            (Fin.cons (α := fun i => Set (Fin (arQ i) → M)) T₀ Q') (Sum.elim a x)) := by
        simp only [List.mem_filterMap, List.mem_map]
        constructor
        · intro h u hu
          cases hs : shiftQULitEx (u.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) with
          | none =>
            exfalso
            exact hQUNz u hu (shiftQULitEx_rel_zero_of_none u.pos u.rel _ hs)
          | some u' =>
            have := (shiftQULitEx_holds T₀ Q' (Sum.elim (Fin.append a z) x)
              (u.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) hs).1
              (h u' ⟨_, ⟨u, hu, rfl⟩, hs⟩)
            rwa [RelationLit.holds_relabel, hComp] at this
        · intro h u' ⟨_, ⟨u, hu, rfl⟩, hs⟩
          rw [shiftQULitEx_holds T₀ Q' (Sum.elim (Fin.append a z) x) _ hs,
            RelationLit.holds_relabel, hComp]
          exact h u hu
      have hU : (∀ u ∈ C.uLits.map (RelationLit.relabel (Sum.map (Fin.castAdd (arQ 0)) id)),
            u.Holds U (Sum.elim (Fin.append a z) x)) ↔
          (∀ u ∈ C.uLits, u.Holds U (Sum.elim a x)) := by
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          RelationLit.holds_relabel, hComp]
      have hL : (∀ l ∈ C.lits.map (Literal.relabel (Sum.map (Fin.castAdd (arQ 0)) id)),
            l.Realize (Sum.elim (Fin.append a z) x)) ↔
          (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) := by
        simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
          Literal.realize_relabel, hComp]
      have hEqLit : (∀ l ∈ Fin.cases (motive := fun i =>
            (Fin (arQ i) → L.Term (Fin (free + arQ 0) ⊕ Fin C.width)) →
            List (Literal L (Fin (free + arQ 0) ⊕ Fin C.width)))
            (fun args => (List.finRange (arQ 0)).map fun j =>
              ⟨true, .equal (args j) (.var (.inl (Fin.natAdd free j)))⟩)
            (fun _ _ => []) hd.rel
            (fun j => (hd.args j).relabel (Sum.map (Fin.castAdd (arQ 0)) id)),
            l.Realize (Sum.elim (Fin.append a z) x)) ↔
          (fun j => (hd.args (Fin.cast (congrArg arQ hh0).symm j)).realize (Sum.elim a x)) = z := by
        rcases hd with ⟨hdRel, hdArgs⟩
        dsimp only at hh0
        subst hh0
        exact makeDefClause_eqLits_aux a z x hdArgs
      rw [hhd]
      dsimp only [Option.elim]
      have hLitsAll : (∀ l ∈ C.lits.map (Literal.relabel (Sum.map (Fin.castAdd (arQ 0)) id)) ++
            Fin.cases (motive := fun i =>
              (Fin (arQ i) → L.Term (Fin (free + arQ 0) ⊕ Fin C.width)) →
              List (Literal L (Fin (free + arQ 0) ⊕ Fin C.width)))
              (fun args => (List.finRange (arQ 0)).map fun j =>
                ⟨true, .equal (args j) (.var (.inl (Fin.natAdd free j)))⟩)
              (fun _ _ => []) hd.rel
              (fun j => (hd.args j).relabel (Sum.map (Fin.castAdd (arQ 0)) id)),
            l.Realize (Sum.elim (Fin.append a z) x)) ↔
          (∀ l ∈ C.lits, l.Realize (Sum.elim a x)) ∧
          (fun j => (hd.args (Fin.cast (congrArg arQ hh0).symm j)).realize (Sum.elim a x)) = z := by
        constructor
        · intro h
          refine ⟨hL.1 fun l hl => h l (List.mem_append_left _ hl),
            hEqLit.1 fun l hl => h l (List.mem_append_right _ hl)⟩
        · rintro ⟨h1, h2⟩ l hl
          rcases List.mem_append.mp hl with hl1 | hl2
          · exact hL.2 h1 l hl1
          · exact hEqLit.2 h2 l hl2
      constructor
      · intro h hm hq hl hu hqu
        refine ⟨hd, rfl, fun ⟨_, hEq⟩ => ?_⟩
        have hm' := hM.2 ⟨hm, hq⟩
        exact h hm'.1 hm'.2 (hLitsAll.2 ⟨hl, hEq⟩) (hU.2 hu) (hQU.2 hqu)
      · intro h hm hq hl hu hqu
        have hm' := hM.1 ⟨hm, hq⟩
        obtain ⟨hd', hhd', hNeq⟩ := h hm'.1 hm'.2 (hLitsAll.1 hl).1 (hU.1 hu) (hQU.1 hqu)
        simp only [Option.some.injEq] at hhd'
        subst hhd'
        exact hNeq ⟨hh0, (hLitsAll.1 hl).2⟩
  constructor
  · rintro ⟨hRest, hDef⟩ C hC
    by_cases hz : hasHeadZero C = true
    · intro x hm hq hl hu hqu
      cases hhd : C.head with
      | none => simp [hasHeadZero, hhd] at hz
      | some hd =>
        have hRel0 : hd.rel = 0 := Fin.ext (by simpa [hasHeadZero, hhd] using hz)
        dsimp only [Option.elim]
        rw [RelAtom.holds_def]
        by_contra hNotMem
        let z : Fin (arQ 0) → M := fun j =>
          (hd.args (Fin.cast (congrArg arQ hRel0).symm j)).realize (Sum.elim a x)
        have hzNot : z ∉ T₀ := by
          intro hzMem; apply hNotMem
          rcases hd with ⟨hdRel, hdArgs⟩
          dsimp only at hRel0
          subst hRel0
          exact hzMem
        have hDC := (hDefEquiv C hC hz z).1
          (hDef z hzNot C (List.mem_filter.mpr ⟨hC, hz⟩)) x hm hq hl hu hqu
        obtain ⟨hd', hhd', hNeq⟩ := hDC
        rw [hhd, Option.some.injEq] at hhd'
        subst hhd'
        exact hNeq ⟨hRel0, rfl⟩
    · have hFalse : hasHeadZero C = false := Bool.eq_false_iff.mpr hz
      exact (makeRestClause_holds hq0 (hValid C hC) hFalse U S T₀ Q' a).1
        (hRest C (List.mem_filter.mpr ⟨hC, by simp [hFalse]⟩))
  · intro hAll
    refine ⟨fun C hC => ?_, fun z hz C hC => ?_⟩
    · rw [List.mem_filter] at hC
      have hFalse : hasHeadZero C = false := by simpa using hC.2
      exact (makeRestClause_holds hq0 (hValid C hC.1) hFalse U S T₀ Q' a).2 (hAll C hC.1)
    · rw [List.mem_filter] at hC
      rw [hDefEquiv C hC.1 hC.2 z]
      intro x hm hq hl hu hqu
      have hHd := hAll C hC.1 x hm hq hl hu hqu
      cases hhd : C.head with
      | none => simp [hasHeadZero, hhd] at hC
      | some hd =>
        refine ⟨hd, rfl, fun ⟨hRel0, hEq⟩ => ?_⟩
        apply hz
        rw [← hEq]
        rw [hhd] at hHd
        dsimp only [Option.elim] at hHd
        rw [RelAtom.holds_def] at hHd
        rcases hd with ⟨hdRel, hdArgs⟩
        dsimp only at hRel0
        subst hRel0
        exact hHd

lemma extClauseList_inter {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {q : Fin nQ → SOQuantifier} {cs : List (ExtClause L arU arM arQ free)}
    (hValid : ∀ C ∈ cs, C.Valid q) {M : Type w} [L.Structure M]
    (U : RelInterp arU M) (S : RelInterp arM M) (a : Fin free → M)
    {ι : Type*} (R R₀ : RelInterp arQ M) (Rf : ι → RelInterp arQ M)
    (hAll : ∀ k, q k = .all → R₀ k = R k ∧ ∀ i, Rf i k = R k)
    (hEx : ∀ k, q k = .ex → R k = R₀ k ∩ ⋂ i, Rf i k)
    (hB₀ : ∀ C ∈ cs, C.Holds U S R₀ a)
    (hBf : ∀ i, ∀ C ∈ cs, C.Holds U S (Rf i) a) :
    ∀ C ∈ cs, C.Holds U S R a := by
  intro C hC x hm hq hl hu hqu
  have hSub₀ : ∀ α ∈ C.qBody, α.Holds R₀ (Sum.elim a x) := fun α hα y => by
    have hy := hq α hα y
    rw [hEx α.rel ((hValid C hC).2.1 α hα)] at hy
    exact hy.1
  have hSubf : ∀ i, ∀ α ∈ C.qBody, α.Holds (Rf i) (Sum.elim a x) := fun i α hα y => by
    have hy := hq α hα y
    rw [hEx α.rel ((hValid C hC).2.1 α hα)] at hy
    exact Set.mem_iInter.mp hy.2 i
  have hQ₀ : ∀ u ∈ C.qULits, u.Holds R₀ (Sum.elim a x) := fun u hu => by
    have heq := (hAll u.rel ((hValid C hC).1 u hu)).1
    have := hqu u hu
    cases hp : u.pos <;> simpa [RelationLit.holds_def, hp, heq] using this
  have hQf : ∀ i, ∀ u ∈ C.qULits, u.Holds (Rf i) (Sum.elim a x) := fun i u hu => by
    have heq := (hAll u.rel ((hValid C hC).1 u hu)).2 i
    have := hqu u hu
    cases hp : u.pos <;> simpa [RelationLit.holds_def, hp, heq] using this
  have hHd₀ := hB₀ C hC x hm hSub₀ hl hu hQ₀
  cases hhd : C.head with
  | none => rw [hhd] at hHd₀; exact hHd₀
  | some hd =>
    rw [hhd] at hHd₀
    dsimp only [Option.elim] at hHd₀ ⊢
    rw [RelAtom.holds_def] at hHd₀ ⊢
    rw [hEx hd.rel ((hValid C hC).2.2 hd hhd)]
    refine ⟨hHd₀, Set.mem_iInter.mpr fun i => ?_⟩
    have hHdi := hBf i C hC x hm (hSubf i) hl hu (hQf i)
    rw [hhd] at hHdi
    exact hHdi

lemma extClauseList_anti_ex {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin nQ → ℕ} {free : ℕ}
    {q : Fin nQ → SOQuantifier} {C : ExtClause L arU arM arQ free} (hValid : C.Valid q)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) (hNoHead : C.head = none)
    {Q₁ Q₂ : RelInterp arQ M}
    (hAll : ∀ k, q k = .all → Q₁ k = Q₂ k) (hEx : ∀ k, q k = .ex → Q₁ k ⊆ Q₂ k) :
    C.Holds U S Q₂ a → C.Holds U S Q₁ a := by
  intro h x hm hq hl hu hqu
  have hq' : ∀ α ∈ C.qBody, α.Holds Q₂ (Sum.elim a x) := fun α hα y =>
    hEx α.rel (hValid.2.1 α hα) (hq α hα y)
  have hqu' : ∀ u ∈ C.qULits, u.Holds Q₂ (Sum.elim a x) := fun u hu => by
    have heq := hAll u.rel (hValid.1 u hu)
    have := hqu u hu
    cases hp : u.pos <;> simpa [RelationLit.holds_def, hp, heq] using this
  have hFalse := h x hm hq' hl hu hqu'
  rw [hNoHead] at hFalse ⊢
  exact hFalse

/-- The monotone immediate-consequence operator on tuples of arity `arQ 0` induced by the
`Q₀`-headed and remaining extended clauses of a prefix-extended Horn conjunction. -/
@[expose]
noncomputable def lfpStepOp {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (q : Fin (nQ + 1) → SOQuantifier) (cs : List (ExtClause L arU arM arQ free))
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) : Set (Fin (arQ 0) → M) →o Set (Fin (arQ 0) → M) where
  toFun T₀ :=
    {z | ¬ evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
      (∀ C ∈ cs.filter (!hasHeadZero ·),
        (makeRestClause C).Holds U
          (consInterp T₀ S) Q' a) ∧
      (∀ C ∈ cs.filter hasHeadZero,
        (makeDefClause C).Holds U
          (consInterp T₀ S) Q' (Fin.append a z))}
  monotone' T₁ T₂ hSub z hz hEval := by
    apply hz
    have hConsSub : consInterp T₁ S ≤ consInterp T₂ S :=
      consInterp_le_cons hSub le_rfl
    refine evalPrefix_mono _ _ (fun Q' ⟨hR, hD⟩ => ⟨fun C hC => ?_, fun C hC => ?_⟩) hEval
    · exact ExtClause.Holds.anti_S _ U hConsSub Q' a (hR C hC)
    · exact ExtClause.Holds.anti_S _ U hConsSub Q' (Fin.append a z) (hD C hC)

theorem mem_lfpStepOp {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    (q : Fin (nQ + 1) → SOQuantifier) (cs : List (ExtClause L arU arM arQ free))
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) (T₀ : Set (Fin (arQ 0) → M)) (z : Fin (arQ 0) → M) :
    z ∈ lfpStepOp q cs U S a T₀ ↔
      ¬ evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
        (∀ C ∈ cs.filter (!hasHeadZero ·),
          (makeRestClause C).Holds U (consInterp T₀ S) Q' a) ∧
        (∀ C ∈ cs.filter hasHeadZero,
          (makeDefClause C).Holds U (consInterp T₀ S) Q' (Fin.append a z)) :=
  Iff.rfl

theorem evalExt_ex_iff_lfp {L : Language.{u, v}} {nU nM nQ : ℕ}
    {arU : Fin nU → ℕ} {arM : Fin nM → ℕ} {arQ : Fin (nQ + 1) → ℕ} {free : ℕ}
    {q : Fin (nQ + 1) → SOQuantifier} (hq0 : q 0 = .ex)
    (cs : List (ExtClause L arU arM arQ free)) (hValid : ∀ C ∈ cs, C.Valid q)
    {M : Type w} [L.Structure M] (U : RelInterp arU M) (S : RelInterp arM M)
    (a : Fin free → M) :
    evalExt q arQ cs U S a ↔
      evalExt (fun i => q i.succ) (fun i => arQ i.succ)
        ((cs.filter (!hasHeadZero ·)).map makeRestClause)
        U (consInterp
          (OrderHom.lfp (lfpStepOp q cs U S a)) S) a := by
  let F := lfpStepOp q cs U S a
  let rest := (cs.filter (!hasHeadZero ·)).map makeRestClause
  let defs := (cs.filter hasHeadZero).map makeDefClause
  have hValidR : ∀ C ∈ rest, C.Valid (fun i => q i.succ) := by
    intro C hC; obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact makeRestClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
  have hValidD : ∀ C ∈ defs, C.Valid (fun i => q i.succ) := by
    intro C hC; obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    exact makeDefClause_valid (hValid C₀ (List.mem_filter.mp hC₀).1)
  change (evalPrefix q arQ fun Q => ∀ C ∈ cs, C.Holds U S Q a) ↔
    evalExt (fun i => q i.succ) (fun i => arQ i.succ) rest U
      (consInterp (OrderHom.lfp F) S) a
  rw [evalPrefix_succ, hq0]
  constructor
  · rintro ⟨R₀, hR₀⟩
    have hPre : F R₀ ⊆ R₀ := by
      intro z hz
      by_contra hzNot
      apply hz
      refine evalPrefix_mono _ _ (fun Q' hAll => ?_) hR₀
      have hCond := (makeDefClause_head_eq_cond hq0 cs hValid U S R₀ Q' a).2 hAll
      exact ⟨fun C hC => hCond.1 C hC, fun C hC => hCond.2 z hzNot C hC⟩
    have hConsSub : consInterp (OrderHom.lfp F) S ≤ consInterp R₀ S :=
      consInterp_le_cons (OrderHom.lfp_le F hPre) le_rfl
    refine evalPrefix_mono _ _ (fun Q' hAll C hC => ?_) hR₀
    obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
    rw [List.mem_filter] at hC₀
    have hCond := (makeDefClause_head_eq_cond hq0 cs hValid U S R₀ Q' a).2 hAll
    exact ExtClause.Holds.anti_S _ U hConsSub Q' a (hCond.1 C₀ (List.mem_filter.mpr hC₀))
  · intro hRestLfp
    let L₀ := OrderHom.lfp F
    have hLfp : F L₀ = L₀ := F.map_lfp
    have hNotZ : ∀ z : {z : Fin (arQ 0) → M // z ∉ L₀},
        evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
          (∀ C ∈ rest, C.Holds U
            (consInterp L₀ S) Q' a) ∧
          (∀ C ∈ defs, C.Holds U
            (consInterp L₀ S) Q' (Fin.append a z.1)) := by
      intro ⟨z, hz⟩
      have hzF : evalPrefix (fun i => q i.succ) (fun i => arQ i.succ) fun Q' =>
          (∀ C ∈ cs.filter (!hasHeadZero ·),
            (makeRestClause C).Holds U (consInterp L₀ S) Q' a) ∧
          (∀ C ∈ cs.filter hasHeadZero,
            (makeDefClause C).Holds U (consInterp L₀ S) Q' (Fin.append a z)) := by
        have : z ∉ F L₀ := by rwa [hLfp]
        simpa [F, lfpStepOp] using this
      refine evalPrefix_mono _ _ (fun Q' ⟨hR, hD⟩ => ⟨?_, ?_⟩) hzF
      · intro C hC; obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hR C₀ hC₀
      · intro C hC; obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC; exact hD C₀ hC₀
    have hHorn := evalPrefix_horn_inter (fun i => q i.succ) (fun i => arQ i.succ)
      (fun Q' => ∀ C ∈ rest, C.Holds U
        (consInterp L₀ S) Q' a)
      (fun (z : {z : Fin (arQ 0) → M // z ∉ L₀}) Q' =>
        ∀ C ∈ defs, C.Holds U
          (consInterp L₀ S) Q' (Fin.append a z.1))
      (fun R R₀ Rf hAll hEx hB₀ hBf => extClauseList_inter hValidR U
        (consInterp L₀ S) a R R₀ Rf
        hAll hEx hB₀ hBf)
      (fun z Q₁ Q₂ hAll hEx hQ₂ C hC => by
        have hNoHd : C.head = none := by
          obtain ⟨C₀, _, rfl⟩ := List.mem_map.mp hC; rfl
        exact extClauseList_anti_ex (hValidD C hC) U
          (consInterp L₀ S)
          (Fin.append a z.1) hNoHd hAll hEx (hQ₂ C hC))
      hRestLfp hNotZ
    refine ⟨L₀, evalPrefix_mono _ _ (fun Q' ⟨hR, hD⟩ => ?_) hHorn⟩
    rw [← makeDefClause_head_eq_cond hq0 cs hValid U S L₀ Q' a]
    refine ⟨fun C hC => hR _ (List.mem_map.mpr ⟨C, hC, rfl⟩),
      fun z hz C hC => hD ⟨z, hz⟩ _ (List.mem_map.mpr ⟨C, hC, rfl⟩)⟩

end ElimExSplit

end Papers.arxiv_2209_04837
