/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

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

public import Papers.arxiv_2209_04837.MultiIFP

/-!
# Lockstep Entry-Order Unnesting and `FO(LFP) ⊆ MultiIFP`

This module completes Stage 1 of the proof of Theorem 2 (`DATALOG^r ≡ S-DATALOG^r ≡ FO(LFP)` on
finite structures): compiling every checked `FO(LFP)` formula (`Cslib.Logic.FO.LFP.Formula`) into
a single simultaneous inflationary first-order fixed-point system `MultiIFP` on finite structures.

To unnest an outer least-fixed-point binder `LFP_{X, x} φ(X, x)` whose body is already given by a
`MultiIFP` system `S` over `(X, ·)`, we use **lockstep entry-order unnesting**:
* `X(a)` collects tuples entering the outer LFP stages `X^0 ⊂ X^1 ⊂ ⋯`.
* `LtX(a', a)` records that `a'` entered `X` strictly earlier than `a`.
* The currently maximal elements `Max(a) ↔ X(a) ∧ ∀ b, ¬ LtX(a, b)` are precisely the newest
  outer stage `X^t \ X^{t-1}`.
* `Y0_j(x, z)` computes the inner `MultiIFP` fixpoint for `X = ⊥`; `Y_j(a, x, z)` computes the
  inner `MultiIFP` fixpoint for `X = X^t`, stamped by every maximal element `a ∈ X^t \ X^{t-1}`
  so that each new outer stage `t + 1` starts fresh at `⊥` for all newly entering maximal `a`.
* `X` advances to `X^{t+1}` only when every `Y_j(a, x, ·)` (for maximal `a`) has stabilized.

This works uniformly on all finite structures, including empty and singleton domains.

## Main results

* `Papers.arxiv_2209_04837.foLFP_to_multiIFP`: every checked `FO(LFP)` formula in empty relation
  context is equivalent on all finite structures to a `MultiIFP` system.
-/

public section

universe u v w

open FirstOrder Language Cslib.Logic.FO

namespace Papers.arxiv_2209_04837

/-! ### Part 1: Index Layout and Subformulas for Lockstep Entry-Order Unnesting -/

section LockstepDefs

variable {L : Language.{u, v}} {Γ : List ℕ} {α : Type} {k m : ℕ}

/-- Arity vector for the `(m + m) + 2` relations of the lockstep unnesting system:
* `0 .. m-1`: `Y0_j(x, z)` of arity `k + ar j`
* `m .. 2m-1`: `Y_j(a, x, z)` of arity `(k + k) + ar j`
* `2m`: `LtX(a', a)` of arity `k + k`
* `2m + 1`: `X(a)` of arity `k`. -/
private abbrev lockArity (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) : Fin ((m + m) + 2) → ℕ :=
  Fin.snoc (Fin.snoc (Fin.append (fun j => k + ar j) (fun j => (k + k) + ar j)) (k + k)) k

private abbrev idxY0 {m : ℕ} (j : Fin m) : Fin ((m + m) + 2) :=
  (Fin.castAdd m j).castSucc.castSucc

private abbrev idxY {m : ℕ} (j : Fin m) : Fin ((m + m) + 2) :=
  (Fin.natAdd m j).castSucc.castSucc

private abbrev idxLtX (m : ℕ) : Fin ((m + m) + 2) :=
  (Fin.last (m + m)).castSucc

private abbrev idxX (m : ℕ) : Fin ((m + m) + 2) :=
  Fin.last (m + m + 1)

private theorem lockArity_idxY0 (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) (j : Fin m) :
    lockArity k ar (idxY0 j) = k + ar j := by
  simp only [lockArity, idxY0, Fin.snoc_castSucc, Fin.append_left]

private theorem lockArity_idxY (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) (j : Fin m) :
    lockArity k ar (idxY j) = (k + k) + ar j := by
  simp only [lockArity, idxY, Fin.snoc_castSucc, Fin.append_right]

private theorem lockArity_idxLtX (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    lockArity k ar (idxLtX m) = k + k := by
  have h1 := Fin.snoc_castSucc (α := fun _ => ℕ) k
    (Fin.snoc (Fin.append (fun j => k + ar j) (fun j => (k + k) + ar j)) (k + k)) (Fin.last (m + m))
  have h2 := Fin.snoc_last (α := fun _ => ℕ) (k + k)
    (Fin.append (fun j => k + ar j) (fun j => (k + k) + ar j))
  exact h1.trans h2

private theorem lockArity_idxX (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    lockArity k ar (idxX m) = k :=
  Fin.snoc_last (α := fun _ => ℕ) k _

private abbrev lockLang (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    Language.{u, v} :=
  addRels (addRelList L Γ) (lockArity k ar)

private abbrev lockCastF (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    ∀ n, (addRels (addRelList L (k :: Γ)) ar).Functions n → (lockLang L Γ k ar).Functions n :=
  fun _ f => f

private abbrev lockRelX (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    (lockLang L Γ k ar).Relations k :=
  .inr ⟨⟨idxX m, lockArity_idxX k ar⟩⟩

private abbrev lockRelLtX (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    (lockLang L Γ k ar).Relations (k + k) :=
  .inr ⟨⟨idxLtX m, lockArity_idxLtX k ar⟩⟩

private abbrev lockRelY0 (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ)
    (j : Fin m) : (lockLang L Γ k ar).Relations (k + ar j) :=
  .inr ⟨⟨idxY0 j, lockArity_idxY0 k ar j⟩⟩

private abbrev lockRelY (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ)
    (j : Fin m) : (lockLang L Γ k ar).Relations ((k + k) + ar j) :=
  .inr ⟨⟨idxY j, lockArity_idxY k ar j⟩⟩

/-- `Max(a)` with free variable `a : Fin k`: `X(a) ∧ ∀ b, ¬ LtX(a, b)`. -/
private def lockMaxForm (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    (lockLang L Γ k ar).Formula (Fin k) :=
  Relations.formula (L := lockLang L Γ k ar) (lockRelX L Γ k ar) (fun p => .var p) ⊓
    foAllFin k (∼(Relations.formula (L := lockLang L Γ k ar) (lockRelLtX L Γ k ar)
      (Fin.append (fun p => .var (.inl p)) (fun q => .var (.inr q)))))

/-- Relation substitution for stage 0: `X := ⊥`, `Y_j(z) := Y0_j(x, z)`. -/
private def lockRelDef0 (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    ∀ {l}, (addRels (addRelList L (k :: Γ)) ar).Relations l →
      (lockLang L Γ k ar).Formula (Fin k ⊕ Fin l)
  | _, .inl (.inl r₀) =>
      Relations.formula (L := lockLang L Γ k ar) (.inl (.inl r₀)) (fun p => .var (.inr p))
  | _, .inl (.inr ⟨.here⟩) => ⊥
  | _, .inl (.inr ⟨.there r'⟩) =>
      Relations.formula (L := lockLang L Γ k ar) (.inl (.inr ⟨r'⟩)) (fun p => .var (.inr p))
  | _, .inr ⟨⟨j, hj⟩⟩ =>
      Relations.formula (L := lockLang L Γ k ar) (lockRelY0 L Γ k ar j)
        (Fin.append (fun p => .var (.inl p)) (fun q => .var (.inr (Fin.cast hj q))))

/-- Relation substitution for stage `t ≥ 1`: `X := relX`, `Y_j(z) := Y_j(a, x, z)`. -/
private def lockRelDef1 (L : Language.{u, v}) (Γ : List ℕ) (k : ℕ) {m : ℕ} (ar : Fin m → ℕ) :
    ∀ {l}, (addRels (addRelList L (k :: Γ)) ar).Relations l →
      (lockLang L Γ k ar).Formula ((Fin k ⊕ Fin k) ⊕ Fin l)
  | _, .inl (.inl r₀) =>
      Relations.formula (L := lockLang L Γ k ar) (.inl (.inl r₀)) (fun p => .var (.inr p))
  | _, .inl (.inr ⟨.here⟩) =>
      Relations.formula (L := lockLang L Γ k ar) (lockRelX L Γ k ar) (fun p => .var (.inr p))
  | _, .inl (.inr ⟨.there r'⟩) =>
      Relations.formula (L := lockLang L Γ k ar) (.inl (.inr ⟨r'⟩)) (fun p => .var (.inr p))
  | _, .inr ⟨⟨j, hj⟩⟩ =>
      Relations.formula (L := lockLang L Γ k ar) (lockRelY L Γ k ar j)
        (Fin.append
          (Fin.append (fun p => .var (.inl (.inl p))) (fun p => .var (.inl (.inr p))))
          (fun q => .var (.inr (Fin.cast hj q))))

private def lockSigma0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) (j : Fin S.numRel) :
    (lockLang L Γ k S.arity).Formula (α ⊕ Fin (k + S.arity j)) :=
  Formula.relabel
    (fun s : Fin k ⊕ ((α ⊕ Fin k) ⊕ Fin (S.arity j)) => match s with
      | .inl p => .inr (Fin.castAdd (S.arity j) p)
      | .inr (.inl (.inl a)) => .inl a
      | .inr (.inl (.inr p)) => .inr (Fin.castAdd (S.arity j) p)
      | .inr (.inr q) => .inr (Fin.natAdd k q))
    (substRels (lockCastF L Γ k S.arity) (lockRelDef0 L Γ k S.arity) (S.stepForm j))

private def lockSigma1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) (j : Fin S.numRel) :
    (lockLang L Γ k S.arity).Formula (α ⊕ Fin ((k + k) + S.arity j)) :=
  Formula.relabel
    (fun s : (Fin k ⊕ Fin k) ⊕ ((α ⊕ Fin k) ⊕ Fin (S.arity j)) => match s with
      | .inl (.inl p) => .inr (Fin.castAdd (S.arity j) (Fin.castAdd k p))
      | .inl (.inr p) => .inr (Fin.castAdd (S.arity j) (Fin.natAdd k p))
      | .inr (.inl (.inl a)) => .inl a
      | .inr (.inl (.inr p)) => .inr (Fin.castAdd (S.arity j) (Fin.natAdd k p))
      | .inr (.inr q) => .inr (Fin.natAdd (k + k) q))
    (substRels (lockCastF L Γ k S.arity) (lockRelDef1 L Γ k S.arity) (S.stepForm j))

private def lockTau0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) :
    (lockLang L Γ k S.arity).Formula (α ⊕ Fin k) :=
  Formula.relabel
    (fun s : Fin k ⊕ (α ⊕ Fin k) => match s with
      | .inl p => .inr p
      | .inr (.inl a) => .inl a
      | .inr (.inr p) => .inr p)
    (substRels (lockCastF L Γ k S.arity) (lockRelDef0 L Γ k S.arity) S.postForm)

private def lockTau1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) :
    (lockLang L Γ k S.arity).Formula ((α ⊕ Fin k) ⊕ Fin k) :=
  Formula.relabel
    (fun s : (Fin k ⊕ Fin k) ⊕ (α ⊕ Fin k) => match s with
      | .inl (.inl p) => .inr p
      | .inl (.inr p) => .inl (.inr p)
      | .inr (.inl a) => .inl (.inl a)
      | .inr (.inr p) => .inl (.inr p))
    (substRels (lockCastF L Γ k S.arity) (lockRelDef1 L Γ k S.arity) S.postForm)

private def lockXEmpty (L : Language.{u, v}) (Γ : List ℕ) (α : Type) (k : ℕ) {m : ℕ}
    (ar : Fin m → ℕ) : (lockLang L Γ k ar).Formula α :=
  foAllFin k (∼(Relations.formula (L := lockLang L Γ k ar) (lockRelX L Γ k ar)
    (fun p => .var (.inr p))))

private def lockReady0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) :
    (lockLang L Γ k S.arity).Formula α :=
  foConjList ((List.finRange S.numRel).map fun j =>
    foAllFin (k + S.arity j)
      (lockSigma0 S j ⟹
        Relations.formula (L := lockLang L Γ k S.arity) (lockRelY0 L Γ k S.arity j)
          (fun p => .var (.inr p))))

private def lockReady1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) :
    (lockLang L Γ k S.arity).Formula α :=
  foAllFin k (Formula.relabel Sum.inr (lockMaxForm L Γ k S.arity) ⟹
    foConjList ((List.finRange S.numRel).map fun j =>
      foAllFin (k + S.arity j)
        (Formula.relabel
          (fun s : α ⊕ Fin ((k + k) + S.arity j) => match s with
            | .inl a => .inl (.inl a)
            | .inr p =>
                Fin.addCases (m := k + k) (n := S.arity j)
                  (fun ab => Fin.addCases (m := k) (n := k) (fun p₁ => .inl (.inr p₁))
                    (fun p₂ => .inr (Fin.castAdd (S.arity j) p₂)) ab)
                  (fun q => .inr (Fin.natAdd k q)) p)
          (lockSigma1 S j) ⟹
          Relations.formula (L := lockLang L Γ k S.arity) (lockRelY L Γ k S.arity j)
            (Fin.append
              (Fin.append (fun p => .var (.inl (.inr p)))
                (fun p => .var (.inr (Fin.castAdd (S.arity j) p))))
              (fun q => .var (.inr (Fin.natAdd k q)))))))

private def lockReadyAndHolds (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k)) :
    (lockLang L Γ k S.arity).Formula (α ⊕ Fin k) :=
  ((Formula.relabel Sum.inl (lockXEmpty L Γ α k S.arity) ⊓
    Formula.relabel Sum.inl (lockReady0 S)) ⊓ lockTau0 S) ⊔
  ((∼(Formula.relabel Sum.inl (lockXEmpty L Γ α k S.arity)) ⊓
    Formula.relabel Sum.inl (lockReady1 S)) ⊓
    foExFin k (Formula.relabel Sum.inr (lockMaxForm L Γ k S.arity) ⊓ lockTau1 S))

/-- Lockstep entry-order unnesting of a `MultiIFP` over `addRelList L (k :: Γ)` with variables
`α ⊕ Fin k` into a `MultiIFP` over `addRelList L Γ` with variables `α`, computing the least fixed
point at term arguments `args : Fin k → L.Term α`. -/
private abbrev multiIFP_lfp (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    (args : Fin k → L.Term α) : MultiIFP (addRelList L Γ) α :=
  let ar := lockArity k S.arity
  let stepX := lockReadyAndHolds S
  let stepLtX : (lockLang L Γ k S.arity).Formula (α ⊕ Fin (k + k)) :=
    Relations.formula (L := lockLang L Γ k S.arity) (lockRelX L Γ k S.arity)
      (fun p => .var (.inr (Fin.castAdd k p))) ⊓
    ∼(Relations.formula (L := lockLang L Γ k S.arity) (lockRelX L Γ k S.arity)
      (fun p => .var (.inr (Fin.natAdd k p)))) ⊓
    Formula.relabel (Sum.map id (Fin.natAdd k)) (lockReadyAndHolds S)
  let stepY (j : Fin S.numRel) : (lockLang L Γ k S.arity).Formula (α ⊕ Fin ((k + k) + S.arity j)) :=
    Formula.relabel (fun p => .inr (Fin.castAdd (S.arity j) (Fin.castAdd k p)))
      (lockMaxForm L Γ k S.arity) ⊓ lockSigma1 S j
  { numRel := (S.numRel + S.numRel) + 2
    arity := ar
    stepForm := Fin.lastCases (motive := fun i => (lockLang L Γ k S.arity).Formula (α ⊕ Fin (ar i)))
      (Formula.relabel (Sum.map id (Fin.cast (lockArity_idxX k S.arity).symm)) stepX)
      (Fin.lastCases
        (motive := fun i => (lockLang L Γ k S.arity).Formula (α ⊕ Fin (ar i.castSucc)))
        (Formula.relabel (Sum.map id (Fin.cast (lockArity_idxLtX k S.arity).symm)) stepLtX)
        (Fin.addCases
          (motive := fun i => (lockLang L Γ k S.arity).Formula (α ⊕ Fin (ar i.castSucc.castSucc)))
          (fun j => Formula.relabel (Sum.map id (Fin.cast (lockArity_idxY0 k S.arity j).symm))
            (lockSigma0 S j))
          (fun j => Formula.relabel (Sum.map id (Fin.cast (lockArity_idxY k S.arity j).symm))
            (stepY j))))
    postForm := Relations.formula (L := lockLang L Γ k S.arity) (lockRelX L Γ k S.arity)
      (fun p => (addRelsInl (addRelList L Γ) ar).onTerm ((addRelListInl L Γ).onTerm (args p))) }

end LockstepDefs

/-! ### Part 2: Modular Realization Lemmas for Lockstep Subformulas -/

section LockstepSemantics

variable {L : Language.{u, v}} {Γ : List ℕ} {α : Type} {k : ℕ}

private def lockGetX {m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (R : RelInterp (lockArity k ar) M) : Set (Fin k → M) :=
  {a | (a ∘ Fin.cast (lockArity_idxX k ar)) ∈ R (idxX m)}

private def lockGetLtX {m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (R : RelInterp (lockArity k ar) M) : Set (Fin (k + k) → M) :=
  {ab | (ab ∘ Fin.cast (lockArity_idxLtX k ar)) ∈ R (idxLtX m)}

private def lockGetY0 {m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (R : RelInterp (lockArity k ar) M) (x : Fin k → M) : RelInterp ar M :=
  fun j => {z | (Fin.append x z ∘ Fin.cast (lockArity_idxY0 k ar j)) ∈ R (idxY0 j)}

private def lockGetY {m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (R : RelInterp (lockArity k ar) M) (a x : Fin k → M) : RelInterp ar M :=
  fun j => {z | (Fin.append (Fin.append a x) z ∘ Fin.cast (lockArity_idxY k ar j)) ∈ R (idxY j)}

private def lockIsMax {m : ℕ} {ar : Fin m → ℕ} {M : Type w}
    (R : RelInterp (lockArity k ar) M) (a : Fin k → M) : Prop :=
  a ∈ lockGetX R ∧ ∀ b : Fin k → M, Fin.append a b ∉ lockGetLtX R

private abbrev lockStruct {m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (R : RelInterp (lockArity k ar) M) :
    (lockLang L Γ k ar).Structure M :=
  @addRelsStruct (addRelList L Γ) _ (lockArity k ar) M (addRelListStruct M ρ) R

private theorem fin_split_append {β : Type*} {m n : ℕ} (f : Fin (m + n) → β) :
    f = Fin.append (f ∘ Fin.castAdd n) (f ∘ Fin.natAdd m) := by
  funext i
  refine Fin.addCases (m := m) (n := n) (fun p => by simp [Fin.append_left])
    (fun q => by simp [Fin.append_right]) i

private theorem fin_map_append {β γ : Type*} {m n : ℕ} (g : β → γ)
    (u : Fin m → β) (v : Fin n → β) :
    (fun i => g (Fin.append u v i)) = Fin.append (fun p => g (u p)) (fun q => g (v q)) := by
  funext i
  refine Fin.addCases (m := m) (n := n) (fun p => by simp [Fin.append_left])
    (fun q => by simp [Fin.append_right]) i

private theorem realize_relAtom {L' : Language.{u, v}} {γ : Type} {l : ℕ}
    {M : Type w} [L'.Structure M] (r : L'.Relations l) (ts : Fin l → L'.Term γ) (v : γ → M) :
    (Relations.formula r ts).Realize v ↔ Structure.RelMap r (fun i => (ts i).realize v) := by
  simp only [Relations.formula, Relations.boundedFormula, Formula.Realize, BoundedFormula.Realize,
    Term.realize_relabel]
  rfl

private theorem realize_lockMaxForm {m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (R : RelInterp (lockArity k ar) M) (a : Fin k → M) :
    @Formula.Realize (lockLang L Γ k ar) M (lockStruct ρ R) _ (lockMaxForm L Γ k ar) a ↔
      lockIsMax R a := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  simp only [lockMaxForm, Formula.realize_inf, realize_foAllFin, Formula.realize_not,
    realize_relAtom, Term.realize_var]
  refine and_congr Iff.rfl (forall_congr' fun b => not_congr ?_)
  have happ : (fun i : Fin (k + k) => @Term.realize (lockLang L Γ k ar) M _ _ (Sum.elim a b)
      (Fin.append (fun p => Term.var (Sum.inl p)) (fun q => Term.var (Sum.inr q)) i)) =
      Fin.append a b :=
    fin_map_append (@Term.realize (lockLang L Γ k ar) M _ _ (Sum.elim a b)) _ _
  rw [happ]; rfl

private theorem realize_lockRelDef0 {m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (R : RelInterp (lockArity k ar) M) (x : Fin k → M) {l : ℕ}
    (r : (addRels (addRelList L (k :: Γ)) ar).Relations l) (xs : Fin l → M) :
    @Formula.Realize (lockLang L Γ k ar) M (lockStruct ρ R) _
      (lockRelDef0 L Γ k ar r) (Sum.elim x xs) ↔
    @Structure.RelMap _ M
      (@addRelsStruct _ _ ar M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
        (lockGetY0 R x)) l r xs := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  cases r with
  | inl r' =>
      cases r' with
      | inl r₀ => simp only [lockRelDef0]; rfl
      | inr u =>
          rcases u with ⟨u⟩
          cases u with
          | here =>
              simp only [lockRelDef0, Formula.realize_bot, false_iff]
              change ¬ (xs ∈ (⊥ : Set (Fin k → M)))
              exact fun h => h
          | there r₁ => simp only [lockRelDef0]; rfl
  | inr u =>
      rcases u with ⟨⟨j, hj⟩⟩; subst hj
      simp only [lockRelDef0, realize_relAtom]
      have happ : (fun i : Fin (k + ar j) => @Term.realize (lockLang L Γ k ar) M _ _
          (Sum.elim x xs) (Fin.append (fun p => Term.var (Sum.inl p))
            (fun q => Term.var (Sum.inr (Fin.cast rfl q))) i)) = Fin.append x xs :=
        fin_map_append (@Term.realize (lockLang L Γ k ar) M _ _ (Sum.elim x xs)) _ _
      rw [happ]; rfl

private theorem realize_lockRelDef1 {m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (R : RelInterp (lockArity k ar) M) (a x : Fin k → M) {l : ℕ}
    (r : (addRels (addRelList L (k :: Γ)) ar).Relations l) (xs : Fin l → M) :
    @Formula.Realize (lockLang L Γ k ar) M (lockStruct ρ R) _
      (lockRelDef1 L Γ k ar r) (Sum.elim (Sum.elim a x) xs) ↔
    @Structure.RelMap _ M
      (@addRelsStruct _ _ ar M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
        (lockGetY R a x)) l r xs := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  cases r with
  | inl r' =>
      cases r' with
      | inl r₀ => simp only [lockRelDef1]; rfl
      | inr u =>
          rcases u with ⟨u⟩
          cases u with
          | here => simp only [lockRelDef1, realize_relAtom, Term.realize_var]; rfl
          | there r₁ => simp only [lockRelDef1]; rfl
  | inr u =>
      rcases u with ⟨⟨j, hj⟩⟩; subst hj
      simp only [lockRelDef1, realize_relAtom]
      have happ1 : (fun i : Fin (k + k) => @Term.realize (lockLang L Γ k ar) M _ _
          (Sum.elim (Sum.elim a x) xs)
          (Fin.append (fun p => Term.var (Sum.inl (Sum.inl p)))
            (fun p => Term.var (Sum.inl (Sum.inr p))) i)) = Fin.append a x :=
        fin_map_append (@Term.realize (lockLang L Γ k ar) M _ _ (Sum.elim (Sum.elim a x) xs)) _ _
      have happ : (fun i : Fin ((k + k) + ar j) => @Term.realize (lockLang L Γ k ar) M _ _
          (Sum.elim (Sum.elim a x) xs) (Fin.append
            (Fin.append (fun p => Term.var (Sum.inl (Sum.inl p)))
              (fun p => Term.var (Sum.inl (Sum.inr p))))
            (fun q => Term.var (Sum.inr (Fin.cast rfl q))) i)) =
          Fin.append (Fin.append a x) xs := by
        rw [fin_map_append (@Term.realize (lockLang L Γ k ar) M _ _ (Sum.elim (Sum.elim a x) xs)),
          happ1]
        rfl
      rw [happ]; rfl

private theorem realize_lockSigma0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) (j : Fin S.numRel)
    (x : Fin k → M) (z : Fin (S.arity j) → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _
      (lockSigma0 S j) (Sum.elim v (Fin.append x z)) ↔
    @Formula.Realize _ M
      (@addRelsStruct _ _ S.arity M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
        (lockGetY0 R x)) _ (S.stepForm j) (Sum.elim (Sum.elim v x) z) := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockSigma0, Formula.realize_relabel]
  have harg : Sum.elim v (Fin.append x z) ∘
      (fun s : Fin k ⊕ ((α ⊕ Fin k) ⊕ Fin (S.arity j)) => match s with
        | .inl p => Sum.inr (Fin.castAdd (S.arity j) p)
        | .inr (.inl (.inl a)) => Sum.inl a
        | .inr (.inl (.inr p)) => Sum.inr (Fin.castAdd (S.arity j) p)
        | .inr (.inr q) => Sum.inr (Fin.natAdd k q)) =
      Sum.elim x (Sum.elim (Sum.elim v x) z) := by
    funext s
    rcases s with p | ((a | p) | q)
    · simp [Fin.append_left]
    · rfl
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  rw [harg]
  exact @realize_substRels (addRels (addRelList L (k :: Γ)) S.arity) (lockLang L Γ k S.arity) _ _ M
    (@addRelsStruct (addRelList L (k :: Γ)) _ S.arity M
      (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (lockGetY0 R x))
    (lockStruct ρ R) (lockCastF L Γ k S.arity) (fun _ _ => rfl) (lockRelDef0 L Γ k S.arity) x
    (realize_lockRelDef0 ρ R x) (Sum.elim (Sum.elim v x) z) 0 (S.stepForm j) default

private theorem realize_lockSigma1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) (j : Fin S.numRel)
    (a x : Fin k → M) (z : Fin (S.arity j) → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _
      (lockSigma1 S j) (Sum.elim v (Fin.append (Fin.append a x) z)) ↔
    @Formula.Realize _ M
      (@addRelsStruct _ _ S.arity M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
        (lockGetY R a x)) _ (S.stepForm j) (Sum.elim (Sum.elim v x) z) := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockSigma1, Formula.realize_relabel]
  have harg : Sum.elim v (Fin.append (Fin.append a x) z) ∘
      (fun s : (Fin k ⊕ Fin k) ⊕ ((α ⊕ Fin k) ⊕ Fin (S.arity j)) => match s with
        | .inl (.inl p) => Sum.inr (Fin.castAdd (S.arity j) (Fin.castAdd k p))
        | .inl (.inr p) => Sum.inr (Fin.castAdd (S.arity j) (Fin.natAdd k p))
        | .inr (.inl (.inl c)) => Sum.inl c
        | .inr (.inl (.inr p)) => Sum.inr (Fin.castAdd (S.arity j) (Fin.natAdd k p))
        | .inr (.inr q) => Sum.inr (Fin.natAdd (k + k) q)) =
      Sum.elim (Sum.elim a x) (Sum.elim (Sum.elim v x) z) := by
    funext s
    rcases s with (p | p) | ((c | p) | q)
    · simp [Fin.append_left]
    · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl, Fin.append_left, Fin.append_right]
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl, Fin.append_left, Fin.append_right]
    · simp [Fin.append_right]
  rw [harg]
  exact @realize_substRels (addRels (addRelList L (k :: Γ)) S.arity) (lockLang L Γ k S.arity) _ _ M
    (@addRelsStruct (addRelList L (k :: Γ)) _ S.arity M
      (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ)) (lockGetY R a x))
    (lockStruct ρ R) (lockCastF L Γ k S.arity) (fun _ _ => rfl) (lockRelDef1 L Γ k S.arity)
    (Sum.elim a x) (realize_lockRelDef1 ρ R a x)
    (Sum.elim (Sum.elim v x) z) 0 (S.stepForm j) default

private theorem realize_lockTau0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) (x : Fin k → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _
      (lockTau0 S) (Sum.elim v x) ↔
    @Formula.Realize _ M
      (@addRelsStruct _ _ S.arity M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
        (lockGetY0 R x)) _ S.postForm (Sum.elim v x) := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockTau0, Formula.realize_relabel]
  have harg : Sum.elim v x ∘
      (fun s : Fin k ⊕ (α ⊕ Fin k) => match s with
        | .inl p => Sum.inr p
        | .inr (.inl c) => Sum.inl c
        | .inr (.inr p) => Sum.inr p) = Sum.elim x (Sum.elim v x) := by
    funext s; rcases s with p | (c | p) <;> rfl
  rw [harg]
  exact @realize_substRels (addRels (addRelList L (k :: Γ)) S.arity) (lockLang L Γ k S.arity) _ _ M
    (@addRelsStruct (addRelList L (k :: Γ)) _ S.arity M
      (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (lockGetY0 R x))
    (lockStruct ρ R) (lockCastF L Γ k S.arity) (fun _ _ => rfl) (lockRelDef0 L Γ k S.arity) x
    (realize_lockRelDef0 ρ R x) (Sum.elim v x) 0 S.postForm default

private theorem realize_lockTau1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) (x a : Fin k → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _
      (lockTau1 S) (Sum.elim (Sum.elim v x) a) ↔
    @Formula.Realize _ M
      (@addRelsStruct _ _ S.arity M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
        (lockGetY R a x)) _ S.postForm (Sum.elim v x) := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockTau1, Formula.realize_relabel]
  have harg : Sum.elim (Sum.elim v x) a ∘
      (fun s : (Fin k ⊕ Fin k) ⊕ (α ⊕ Fin k) => match s with
        | .inl (.inl p) => Sum.inr p
        | .inl (.inr p) => Sum.inl (Sum.inr p)
        | .inr (.inl c) => Sum.inl (Sum.inl c)
        | .inr (.inr p) => Sum.inl (Sum.inr p)) =
      Sum.elim (Sum.elim a x) (Sum.elim v x) := by
    funext s; rcases s with (p | p) | (c | p) <;> rfl
  rw [harg]
  exact @realize_substRels (addRels (addRelList L (k :: Γ)) S.arity) (lockLang L Γ k S.arity) _ _ M
    (@addRelsStruct (addRelList L (k :: Γ)) _ S.arity M
      (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ)) (lockGetY R a x))
    (lockStruct ρ R) (lockCastF L Γ k S.arity) (fun _ _ => rfl) (lockRelDef1 L Γ k S.arity)
    (Sum.elim a x) (realize_lockRelDef1 ρ R a x) (Sum.elim v x) 0 S.postForm default

private theorem realize_lockXEmpty {m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (ρ : Operator.RelEnv Γ M) (R : RelInterp (lockArity k ar) M) (v : α → M) :
    @Formula.Realize (lockLang L Γ k ar) M (lockStruct ρ R) _ (lockXEmpty L Γ α k ar) v ↔
      lockGetX R = ⊥ := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockXEmpty, realize_foAllFin]
  simp only [Formula.realize_not, realize_relAtom, Term.realize_var]
  constructor
  · intro h; ext a; simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]; exact h a
  · intro h a ha
    have ha' : a ∈ lockGetX R := ha
    rw [h] at ha'; exact ha'

private theorem realize_lockReady0 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _ (lockReady0 S) v ↔
    ∀ x : Fin k → M,
      @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x)
        (lockGetY0 R x) = lockGetY0 R x := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockReady0, realize_foConjList]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, realize_foAllFin, Formula.realize_imp, realize_relAtom,
    Term.realize_var]
  constructor
  · intro h x; funext j; ext z
    refine ⟨fun hz => hz.elim id fun hs => ?_, Or.inl⟩
    exact h j (Fin.append x z) ((realize_lockSigma0 S ρ R v j x z).mpr hs)
  · intro h j xz hxz
    rw [fin_split_append xz] at hxz ⊢
    have hs := (realize_lockSigma0 S ρ R v j _ _).mp hxz
    have heq := congrFun (h (xz ∘ Fin.castAdd (S.arity j))) j
    have hmem : (xz ∘ Fin.natAdd k) ∈
        @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
          (Sum.elim v (xz ∘ Fin.castAdd (S.arity j)))
          (lockGetY0 R (xz ∘ Fin.castAdd (S.arity j))) j := Or.inr hs
    rwa [heq] at hmem

private theorem realize_lockReady1 (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _ (lockReady1 S) v ↔
    ∀ a : Fin k → M, lockIsMax R a → ∀ x : Fin k → M,
      @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
        (Sum.elim v x) (lockGetY R a x) = lockGetY R a x := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  rw [lockReady1, realize_foAllFin]
  refine forall_congr' fun a => ?_
  rw [Formula.realize_imp, Formula.realize_relabel]
  have hma : (Sum.elim v a ∘ Sum.inr) = a := rfl
  rw [hma, realize_lockMaxForm ρ R a]
  refine imp_congr_right fun _ => ?_
  rw [realize_foConjList]
  simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, realize_foAllFin, Formula.realize_imp, realize_relAtom]
  have harg_eq : ∀ (j : Fin S.numRel) (x : Fin k → M) (z : Fin (S.arity j) → M),
      (Sum.elim (Sum.elim v a) (Fin.append x z) ∘
        (fun s : α ⊕ Fin ((k + k) + S.arity j) => match s with
          | .inl c => Sum.inl (Sum.inl c)
          | .inr p =>
              Fin.addCases (m := k + k) (n := S.arity j)
                (fun ab => Fin.addCases (m := k) (n := k) (fun p₁ => Sum.inl (Sum.inr p₁))
                  (fun p₂ => Sum.inr (Fin.castAdd (S.arity j) p₂)) ab)
                (fun q => Sum.inr (Fin.natAdd k q)) p)) =
      Sum.elim v (Fin.append (Fin.append a x) z) := fun j x z => by
    funext s
    cases s with
    | inl c => rfl
    | inr p =>
        simp only [Function.comp_apply]
        refine Fin.addCases (m := k + k) (n := S.arity j) (fun ab => ?_) (fun q => ?_) p
        · simp only [Fin.addCases_left, Sum.elim_inr, Fin.append_left]
          refine Fin.addCases (m := k) (n := k) (fun p₁ => by simp [Fin.append_left]) (fun p₂ => ?_)
            ab
          rw [Fin.addCases_right, Fin.append_right]
          simp [Fin.append_left]
        · simp [Fin.addCases_right, Fin.append_right]
  have hrhs_eq : ∀ (j : Fin S.numRel) (x : Fin k → M) (z : Fin (S.arity j) → M),
      (fun p => @Term.realize (lockLang L Γ k S.arity) M _ _
        (Sum.elim (Sum.elim v a) (Fin.append x z))
        (Fin.append
          (Fin.append (fun p => Term.var (Sum.inl (Sum.inr p)))
            (fun p => Term.var (Sum.inr (Fin.castAdd (S.arity j) p))))
          (fun q => Term.var (Sum.inr (Fin.natAdd k q))) p)) =
      Fin.append (Fin.append a x) z := fun j x z => by
    have h1 : (fun p : Fin (k + k) => @Term.realize (lockLang L Γ k S.arity) M _ _
        (Sum.elim (Sum.elim v a) (Fin.append x z))
        (Fin.append (fun p => Term.var (Sum.inl (Sum.inr p)))
          (fun p => Term.var (Sum.inr (Fin.castAdd (S.arity j) p))) p)) = Fin.append a x := by
      rw [fin_map_append]
      congr 1; funext p; simp [Fin.append_left]
    rw [fin_map_append, h1]
    congr 1; funext q; simp [Fin.append_right]
  constructor
  · intro h x; funext j; ext z
    refine ⟨fun hz => hz.elim id fun hs => ?_, Or.inl⟩
    have h' := h j (Fin.append x z)
    rw [Formula.realize_relabel, harg_eq j x z, realize_lockSigma1 S ρ R v j a x z] at h'
    have h'' := h' hs
    rw [hrhs_eq j x z] at h''
    exact h''
  · intro h j xz hxz
    have hsplit : xz = Fin.append (xz ∘ Fin.castAdd (S.arity j)) (xz ∘ Fin.natAdd k) := by
      funext p
      refine Fin.addCases (m := k) (n := S.arity j) (fun p₁ => by simp [Fin.append_left])
        (fun p₂ => by simp [Fin.append_right]) p
    rw [hsplit] at hxz ⊢
    rw [Formula.realize_relabel, harg_eq j _ _, realize_lockSigma1 S ρ R v j a _ _] at hxz
    have heq := congrFun (h (xz ∘ Fin.castAdd (S.arity j))) j
    have hmem : (xz ∘ Fin.natAdd k) ∈
        @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
          (Sum.elim v (xz ∘ Fin.castAdd (S.arity j)))
          (lockGetY R a (xz ∘ Fin.castAdd (S.arity j))) j := Or.inr hxz
    rw [heq] at hmem
    rw [hrhs_eq j _ _]
    exact hmem

private theorem realize_lockReadyAndHolds (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    {M : Type w} [L.Structure M] (ρ : Operator.RelEnv Γ M)
    (R : RelInterp (lockArity k S.arity) M) (v : α → M) (x : Fin k → M) :
    @Formula.Realize (lockLang L Γ k S.arity) M (lockStruct ρ R) _
      (lockReadyAndHolds S) (Sum.elim v x) ↔
    (lockGetX R = ⊥ ∧
      (∀ x', @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
        (Sum.elim v x') (lockGetY0 R x') = lockGetY0 R x') ∧
      @Formula.Realize _ M (@addRelsStruct _ _ S.arity M
        (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (lockGetY0 R x)) _
        S.postForm (Sum.elim v x)) ∨
    (lockGetX R ≠ ⊥ ∧
      (∀ a, lockIsMax R a → ∀ x',
        @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
          (Sum.elim v x') (lockGetY R a x') = lockGetY R a x') ∧
      ∃ a, lockIsMax R a ∧
        @Formula.Realize _ M (@addRelsStruct _ _ S.arity M
          (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ)) (lockGetY R a x)) _
          S.postForm (Sum.elim v x)) := by
  let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
  simp only [lockReadyAndHolds, Formula.realize_sup, Formula.realize_inf, Formula.realize_not,
    Formula.realize_relabel, realize_foExFin]
  have hl : Sum.elim v x ∘ Sum.inl = v := rfl
  rw [hl, realize_lockXEmpty ρ R v, realize_lockReady0 S ρ R v, realize_lockReady1 S ρ R v,
    realize_lockTau0 S ρ R v x]
  refine or_congr and_assoc (and_assoc.trans (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  refine exists_congr fun a => ?_
  have hr : Sum.elim (Sum.elim v x) a ∘ Sum.inr = a := rfl
  rw [hr, realize_lockMaxForm ρ R a, realize_lockTau1 S ρ R v x a]

/-- Semantic correctness of lockstep entry-order unnesting on all finite structures. -/
private theorem realize_multiIFP_lfp
    (S : MultiIFP (addRelList L (k :: Γ)) (α ⊕ Fin k))
    (args : Fin k → L.Term α)
    (F : ∀ (M : Type w) [L.Structure M], Operator.RelEnv Γ M → (α → M) →
      Set (Fin k → M) →o Set (Fin k → M))
    (hS : ∀ (M : Type w) [L.Structure M] [Finite M] (ρ : Operator.RelEnv Γ M)
      (X : Set (Fin k → M)) (v : α → M) (x : Fin k → M),
      @MultiIFP.Realize _ _ S M (addRelListStruct M (Operator.RelEnv.cons X ρ)) (Sum.elim v x) ↔
        x ∈ F M ρ v X)
    {M : Type w} [inst : L.Structure M] [Finite M] (ρ : Operator.RelEnv Γ M) (v : α → M) :
    @MultiIFP.Realize _ _ (multiIFP_lfp S args) M (addRelListStruct M ρ) v ↔
      (fun p => (args p).realize v) ∈ (F M ρ v).lfp := by
  classical
  let instBase : (addRelList L Γ).Structure M := addRelListStruct M ρ
  let T := multiIFP_lfp S args
  let isReady0 (R : RelInterp (lockArity k S.arity) M) : Prop :=
    ∀ x : Fin k → M,
      @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x)
        (lockGetY0 R x) = lockGetY0 R x
  let isReady1 (R : RelInterp (lockArity k S.arity) M) : Prop :=
    ∀ a : Fin k → M, lockIsMax R a → ∀ x : Fin k → M,
      @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
        (Sum.elim v x) (lockGetY R a x) = lockGetY R a x
  let evalPost (X : Set (Fin k → M)) (Y : RelInterp S.arity M) (x : Fin k → M) : Prop :=
    @Formula.Realize _ M (@addRelsStruct _ _ S.arity M
      (addRelListStruct M (Operator.RelEnv.cons X ρ)) Y) _ S.postForm (Sum.elim v x)
  have hstep_char : ∀ R : RelInterp (lockArity k S.arity) M,
      let R' := @MultiIFP.step _ _ T M instBase v R
      let holds (x : Fin k → M) : Prop :=
        (lockGetX R = ⊥ ∧ isReady0 R ∧ evalPost ⊥ (lockGetY0 R x) x) ∨
        (lockGetX R ≠ ⊥ ∧ isReady1 R ∧
          ∃ a, lockIsMax R a ∧ evalPost (lockGetX R) (lockGetY R a x) x)
      (∀ x, x ∈ lockGetX R' ↔ x ∈ lockGetX R ∨ holds x) ∧
      (∀ a' a, Fin.append a' a ∈ lockGetLtX R' ↔
        Fin.append a' a ∈ lockGetLtX R ∨ (a' ∈ lockGetX R ∧ a ∉ lockGetX R ∧ holds a)) ∧
      (∀ x, lockGetY0 R' x =
        @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
          (Sum.elim v x) (lockGetY0 R x)) ∧
      (∀ a x, lockGetY R' a x =
        if lockIsMax R a then
          @MultiIFP.step _ _ S M (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ))
            (Sum.elim v x) (lockGetY R a x)
        else lockGetY R a x) := by
    intro R
    let _ := lockStruct (L := L) (Γ := Γ) (k := k) ρ R
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x
      refine or_congr Iff.rfl ?_
      change (T.stepForm (idxX S.numRel)).Realize
          (Sum.elim v (x ∘ Fin.cast (lockArity_idxX k S.arity))) ↔ _
      simp only [T, multiIFP_lfp, idxX, Fin.lastCases_last, Formula.realize_relabel]
      have harg : Sum.elim v (x ∘ Fin.cast (lockArity_idxX k S.arity)) ∘
          Sum.map id (Fin.cast (lockArity_idxX k S.arity).symm) = Sum.elim v x := by
        funext s; cases s with | inl _ => rfl | inr _ => simp
      rw [harg]
      exact realize_lockReadyAndHolds S ρ R v x
    · intro a' a
      refine or_congr Iff.rfl ?_
      change (T.stepForm (idxLtX S.numRel)).Realize
          (Sum.elim v (Fin.append a' a ∘ Fin.cast (lockArity_idxLtX k S.arity))) ↔ _
      simp only [T, multiIFP_lfp, idxLtX, Fin.lastCases_castSucc, Fin.lastCases_last,
        Formula.realize_relabel]
      have harg : Sum.elim v (Fin.append a' a ∘ Fin.cast (lockArity_idxLtX k S.arity)) ∘
          Sum.map id (Fin.cast (lockArity_idxLtX k S.arity).symm) =
          Sum.elim v (Fin.append a' a) := by
        funext s; cases s with | inl _ => rfl | inr _ => simp
      rw [harg]
      simp only [Formula.realize_inf, Formula.realize_not, Formula.realize_relabel,
        realize_relAtom, Term.realize_var]
      have h1 : (fun p : Fin k => Sum.elim v (Fin.append a' a) (.inr (Fin.castAdd k p))) = a' :=
        funext fun p => Fin.append_left a' a p
      have h2 : (fun p : Fin k => Sum.elim v (Fin.append a' a) (.inr (Fin.natAdd k p))) = a :=
        funext fun p => Fin.append_right a' a p
      have h3 : Sum.elim v (Fin.append a' a) ∘ Sum.map id (Fin.natAdd k) = Sum.elim v a := by
        funext s; cases s with | inl _ => rfl | inr p => exact Fin.append_right a' a p
      rw [h1, h2, h3, realize_lockReadyAndHolds S ρ R v a]
      change ((a' ∈ lockGetX R ∧ a ∉ lockGetX R) ∧ _) ↔ _
      tauto
    · intro x; funext j; ext z
      refine or_congr Iff.rfl ?_
      change (T.stepForm (idxY0 j)).Realize
          (Sum.elim v (Fin.append x z ∘ Fin.cast (lockArity_idxY0 k S.arity j))) ↔ _
      simp only [T, multiIFP_lfp, idxY0, Fin.lastCases_castSucc, Fin.addCases_left,
        Formula.realize_relabel]
      have harg : Sum.elim v (Fin.append x z ∘ Fin.cast (lockArity_idxY0 k S.arity j)) ∘
          Sum.map id (Fin.cast (lockArity_idxY0 k S.arity j).symm) =
          Sum.elim v (Fin.append x z) := by
        funext s; cases s with | inl _ => rfl | inr _ => simp
      rw [harg]
      exact realize_lockSigma0 S ρ R v j x z
    · intro a x; funext j; ext z
      have hstepY : (T.stepForm (idxY j)).Realize
          (Sum.elim v (Fin.append (Fin.append a x) z ∘ Fin.cast (lockArity_idxY k S.arity j))) ↔
          lockIsMax R a ∧ @Formula.Realize _ M (@addRelsStruct _ _ S.arity M
            (addRelListStruct M (Operator.RelEnv.cons (lockGetX R) ρ)) (lockGetY R a x)) _
            (S.stepForm j) (Sum.elim (Sum.elim v x) z) := by
        simp only [T, multiIFP_lfp, idxY, Fin.lastCases_castSucc, Fin.addCases_right,
          Formula.realize_relabel]
        have harg : Sum.elim v (Fin.append (Fin.append a x) z ∘
            Fin.cast (lockArity_idxY k S.arity j)) ∘
            Sum.map id (Fin.cast (lockArity_idxY k S.arity j).symm) =
            Sum.elim v (Fin.append (Fin.append a x) z) := by
          funext s; cases s with | inl _ => rfl | inr _ => simp
        rw [harg, Formula.realize_inf, Formula.realize_relabel]
        have hpa : Sum.elim v (Fin.append (Fin.append a x) z) ∘
            (fun p : Fin k => Sum.inr (Fin.castAdd (S.arity j) (Fin.castAdd k p))) = a := by
          funext p; simp [Fin.append_left]
        rw [hpa, realize_lockMaxForm ρ R a, realize_lockSigma1 S ρ R v j a x z]
      by_cases hm : lockIsMax R a
      · simp only [hm, ↓reduceIte]
        refine or_congr Iff.rfl ?_
        exact hstepY.trans (and_iff_right hm)
      · simp only [hm, ↓reduceIte]
        refine ⟨fun h => h.elim id fun h' => absurd (hstepY.mp h').1 hm, Or.inl⟩
  -- Lockstep invariant relating `T.stage` to `(F M ρ v)^[t] ⊥`
  let Fv := F M ρ v
  let outerStage (t : ℕ) : Set (Fin k → M) := (Fv^[t]) ⊥
  have houter_mono : Monotone outerStage :=
    Fv.monotone.monotone_iterate_of_le_map bot_le
  have houter_le_lfp : ∀ t, outerStage t ⊆ Fv.lfp := fun t => Fv.iterate_bot_le_lfp t
  let Inv (s : ℕ) : Prop :=
    let R := @MultiIFP.stage _ _ T M instBase v s
    ∃ t u : ℕ,
      lockGetX R = outerStage t ∧
      (t = 0 →
        lockGetLtX R = ⊥ ∧
        (∀ x, lockGetY0 R x =
          @MultiIFP.stage _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
            (Sum.elim v x) u) ∧
        (∀ a x, lockGetY R a x = ⊥)) ∧
      (0 < t →
        outerStage (t - 1) ≠ outerStage t ∧
        (∀ a' a, Fin.append a' a ∈ lockGetLtX R → a' ∈ outerStage t ∧ a ∈ outerStage t) ∧
        (∀ a, lockIsMax R a ↔ a ∈ outerStage t ∧ a ∉ outerStage (t - 1)) ∧
        (∀ a, lockIsMax R a → ∀ x, lockGetY R a x =
          @MultiIFP.stage _ _ S M (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ))
            (Sum.elim v x) u) ∧
        (∀ a, a ∉ outerStage t → ∀ x, lockGetY R a x = ⊥))
  have hInv : ∀ s, Inv s := by
    intro s
    induction s with
    | zero =>
        refine ⟨0, 0, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
        · ext a; exact Iff.rfl
        · ext ab; exact Iff.rfl
        · intro x; funext j; ext z; exact Iff.rfl
        · intro a x; funext j; ext z; exact Iff.rfl
    | succ s ih =>
        let R := @MultiIFP.stage _ _ T M instBase v s
        let R' := @MultiIFP.step _ _ T M instBase v R
        change ∃ t u : ℕ,
          lockGetX R' = outerStage t ∧
          (t = 0 →
            lockGetLtX R' = ⊥ ∧
            (∀ x, lockGetY0 R' x =
              @MultiIFP.stage _ _ S M (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ))
                (Sum.elim v x) u) ∧
            (∀ a x, lockGetY R' a x = ⊥)) ∧
          (0 < t →
            outerStage (t - 1) ≠ outerStage t ∧
            (∀ a' a, Fin.append a' a ∈ lockGetLtX R' → a' ∈ outerStage t ∧ a ∈ outerStage t) ∧
            (∀ a, lockIsMax R' a ↔ a ∈ outerStage t ∧ a ∉ outerStage (t - 1)) ∧
            (∀ a, lockIsMax R' a → ∀ x, lockGetY R' a x =
              @MultiIFP.stage _ _ S M (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ))
                (Sum.elim v x) u) ∧
            (∀ a, a ∉ outerStage t → ∀ x, lockGetY R' a x = ⊥))
        obtain ⟨t, u, hX, h0, hpos⟩ := ih
        obtain ⟨hX', hLtX', hY0', hY'⟩ := hstep_char R
        by_cases ht : t = 0
        · subst ht
          obtain ⟨hLt0, hY0_u, hY_bot⟩ := h0 rfl
          have hXbot : lockGetX R = ⊥ := hX
          by_cases hR0 : isReady0 R
          · have heval0 : ∀ x, evalPost ⊥ (lockGetY0 R x) x ↔ x ∈ outerStage 1 := fun x => by
              have hfix0 : @MultiIFP.fixpoint _ _ S M
                  (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x) =
                  lockGetY0 R x := by
                rw [hY0_u x]
                exact @MultiIFP.fixpoint_eq_stage_of_step_eq _ _ S M
                  (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x) u
                  (by rw [← hY0_u x]; exact hR0 x)
              have hreal := hS M ρ ⊥ v x
              simp only [MultiIFP.realize_def] at hreal
              rw [hfix0] at hreal
              exact hreal
            have hX'1 : lockGetX R' = outerStage 1 := by
              ext x; rw [hX' x]; dsimp only; rw [hXbot]
              simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, false_or, ne_eq,
                not_true_eq_false, false_and, or_false, true_and, hR0]
              exact heval0 x
            have hLtX'0 : lockGetLtX R' = ⊥ := by
              ext ab
              rw [fin_split_append ab, hLtX']; dsimp only; rw [hLt0, hXbot]
              simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, false_and, or_self]
            have hY'bot : ∀ a x, lockGetY R' a x = ⊥ := fun a x => by
              rw [hY' a x]
              have hnotmax : ¬ lockIsMax R a := fun hm => by
                have h1 := hm.1; rw [hXbot] at h1; exact h1
              simp only [hnotmax, ↓reduceIte]
              exact hY_bot a x
            by_cases h10 : outerStage 0 = outerStage 1
            · refine ⟨0, u + 1, ?_, fun _ => ⟨hLtX'0, ?_, hY'bot⟩,
                fun h => absurd h (Nat.lt_irrefl 0)⟩
              · rw [hX'1, ← h10]
              · intro x; rw [hY0' x, hY0_u x]; rfl
            · refine ⟨1, 0, hX'1, fun h => absurd h (by omega), fun _ => ⟨h10, ?_, ?_, ?_, ?_⟩⟩
              · intro a' a hab; rw [hLtX'0] at hab; exact hab.elim
              · intro a
                change (a ∈ lockGetX R' ∧ ∀ b, Fin.append a b ∉ lockGetLtX R') ↔
                  a ∈ outerStage 1 ∧ a ∉ outerStage 0
                rw [hX'1, hLtX'0]
                simp only [outerStage, Set.bot_eq_empty, Set.mem_empty_iff_false, not_false_eq_true,
                  implies_true, and_true, Function.iterate_zero, id_eq]
              · intro a _ x; exact hY'bot a x
              · intro a _ x; exact hY'bot a x
          · refine ⟨0, u + 1, ?_, fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
            · ext x; rw [hX' x]; dsimp only; rw [hXbot]
              simp only [outerStage, Function.iterate_zero, id_eq, Set.bot_eq_empty,
                Set.mem_empty_iff_false, ne_eq, not_true_eq_false, false_and, or_self, true_and,
                hR0]
            · ext ab
              rw [fin_split_append ab, hLtX']; dsimp only; rw [hLt0, hXbot]
              simp only [Set.bot_eq_empty, Set.mem_empty_iff_false, false_and, or_self]
            · intro x; rw [hY0' x, hY0_u x]; rfl
            · intro a x; rw [hY' a x]
              have hnotmax : ¬ lockIsMax R a := fun hm => by
                have h1 := hm.1; rw [hXbot] at h1; exact h1
              simp only [hnotmax, ↓reduceIte]
              exact hY_bot a x
        · have htpos : 0 < t := Nat.pos_of_ne_zero ht
          obtain ⟨hne_prev, hLt_sub, hmax_iff, hY_max, hY_out⟩ := hpos htpos
          have hXne : lockGetX R ≠ ⊥ := by
            intro hbot
            exact hne_prev (le_antisymm (houter_mono (Nat.sub_le t 1))
              (by rw [← hX, hbot]; exact bot_le))
          have hexMax : ∃ a, lockIsMax R a := by
            by_contra hno; push Not at hno
            apply hne_prev
            refine le_antisymm (houter_mono (Nat.sub_le t 1)) fun a ha => ?_
            by_contra hnot
            exact hno a ((hmax_iff a).mpr ⟨ha, hnot⟩)
          by_cases hR1 : isReady1 R
          · have heval1 : ∀ a, lockIsMax R a → ∀ x, evalPost (lockGetX R) (lockGetY R a x) x ↔
                x ∈ outerStage (t + 1) := fun a ha x => by
              have hfix1 : @MultiIFP.fixpoint _ _ S M
                  (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ)) (Sum.elim v x) =
                  lockGetY R a x := by
                rw [hY_max a ha x]
                exact @MultiIFP.fixpoint_eq_stage_of_step_eq _ _ S M
                  (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ)) (Sum.elim v x) u
                  (by rw [← hY_max a ha x, ← hX]; exact hR1 a ha x)
              have hreal := hS M ρ (outerStage t) v x
              simp only [MultiIFP.realize_def] at hreal
              rw [hfix1] at hreal
              rw [hX]
              exact hreal.trans (by
                change x ∈ Fv ((Fv^[t]) ⊥) ↔ x ∈ (Fv^[t + 1]) ⊥
                rw [Function.iterate_succ_apply'])
            have hholds_iff : ∀ x,
                ((lockGetX R = ⊥ ∧ isReady0 R ∧ evalPost ⊥ (lockGetY0 R x) x) ∨
                 (lockGetX R ≠ ⊥ ∧ isReady1 R ∧
                  ∃ a, lockIsMax R a ∧ evalPost (lockGetX R) (lockGetY R a x) x)) ↔
                x ∈ outerStage (t + 1) := fun x => by
              constructor
              · rintro (⟨hbot, _⟩ | ⟨_, _, a, ha, hx⟩)
                · exact absurd hbot hXne
                · exact (heval1 a ha x).mp hx
              · intro hx
                obtain ⟨a, ha⟩ := hexMax
                exact Or.inr ⟨hXne, hR1, a, ha, (heval1 a ha x).mpr hx⟩
            have hX'next : lockGetX R' = outerStage (t + 1) := by
              ext x; rw [hX' x]; dsimp only; rw [hholds_iff x, hX]
              exact ⟨fun h => h.elim (fun hx => houter_mono (Nat.le_succ t) hx) id, Or.inr⟩
            by_cases hst : outerStage t = outerStage (t + 1)
            · have hLt_eq : lockGetLtX R' = lockGetLtX R := by
                ext ab
                rw [fin_split_append ab, hLtX']; dsimp only; rw [hholds_iff, hX, ← hst]
                tauto
              refine ⟨t, u + 1, ?_, fun h => absurd h ht, fun _ => ⟨hne_prev, ?_, ?_, ?_, ?_⟩⟩
              · rw [hX'next, ← hst]
              · intro a' a hab; rw [hLt_eq] at hab; exact hLt_sub a' a hab
              · intro a
                have hX't : lockGetX R' = lockGetX R := by rw [hX'next, ← hst, hX]
                have hmax_eq : lockIsMax R' a ↔ lockIsMax R a := by
                  simp only [lockIsMax, hX't, hLt_eq]
                exact hmax_eq.trans (hmax_iff a)
              · intro a ha x
                have hX't : lockGetX R' = lockGetX R := by rw [hX'next, ← hst, hX]
                have haR : lockIsMax R a := by
                  simpa only [lockIsMax, hX't, hLt_eq] using ha
                rw [hY' a x]
                simp only [haR, ↓reduceIte]
                rw [hX, hY_max a haR x]; rfl
              · intro a ha x
                have hnotmax : ¬ lockIsMax R a := fun hm => ha (hX ▸ hm.1)
                rw [hY' a x]
                simp only [hnotmax, ↓reduceIte]
                exact hY_out a ha x
            · have hnew : ∃ b, b ∈ outerStage (t + 1) ∧ b ∉ outerStage t := by
                by_contra hno; push Not at hno
                exact hst (le_antisymm (houter_mono (Nat.le_succ t)) hno)
              refine ⟨t + 1, 0, hX'next, fun h => absurd h (by omega), fun _ =>
                ⟨hst, ?_, ?_, ?_, ?_⟩⟩
              · intro a' a hab
                rw [hLtX'] at hab; dsimp only at hab; rw [hholds_iff a, hX] at hab
                rcases hab with hab | ⟨ha', _, ha⟩
                · exact ⟨houter_mono (Nat.le_succ t) (hLt_sub a' a hab).1,
                         houter_mono (Nat.le_succ t) (hLt_sub a' a hab).2⟩
                · exact ⟨houter_mono (Nat.le_succ t) ha', ha⟩
              · intro a
                simp only [lockIsMax, hX'next, Nat.add_sub_cancel]
                constructor
                · rintro ⟨ha, hno⟩
                  refine ⟨ha, fun hat => ?_⟩
                  obtain ⟨b, hb1, hb0⟩ := hnew
                  exact hno b ((hLtX' a b).mpr (Or.inr ⟨hX.symm ▸ hat, hX.symm ▸ hb0,
                    (hholds_iff b).mpr hb1⟩))
                · rintro ⟨ha1, ha0⟩
                  refine ⟨ha1, fun b hab => ?_⟩
                  rw [hLtX'] at hab; dsimp only at hab; rw [hholds_iff b, hX] at hab
                  rcases hab with hab | ⟨hat, _, _⟩
                  · exact ha0 (hLt_sub a b hab).1
                  · exact ha0 hat
              · intro a ha x
                have ha0 : a ∉ outerStage t := by
                  intro hat
                  obtain ⟨b, hb1, hb0⟩ := hnew
                  exact ha.2 b ((hLtX' a b).mpr (Or.inr ⟨hX.symm ▸ hat, hX.symm ▸ hb0,
                    (hholds_iff b).mpr hb1⟩))
                have hnotmax : ¬ lockIsMax R a := fun hm => ha0 (hX ▸ hm.1)
                rw [hY' a x]
                simp only [hnotmax, ↓reduceIte]
                exact hY_out a ha0 x
              · intro a ha x
                have ha0 : a ∉ outerStage t := fun hat => ha (houter_mono (Nat.le_succ t) hat)
                have hnotmax : ¬ lockIsMax R a := fun hm => ha0 (hX ▸ hm.1)
                rw [hY' a x]
                simp only [hnotmax, ↓reduceIte]
                exact hY_out a ha0 x
          · have hX'eq : lockGetX R' = outerStage t := by
              ext x; rw [hX' x]; dsimp only
              simp only [hR1, false_and, and_false, or_false]
              rw [hX]
              exact ⟨fun h => h.elim id fun h' => absurd (hX.symm ▸ h'.1) hXne, Or.inl⟩
            have hLtX'eq : lockGetLtX R' = lockGetLtX R := by
              ext ab
              let a' : Fin k → M := fun p => ab (Fin.castAdd k p)
              let a : Fin k → M := fun p => ab (Fin.natAdd k p)
              have hab : ab = Fin.append a' a := fin_split_append ab
              rw [hab, hLtX' a' a]; dsimp only
              simp only [hR1, false_and, and_false, or_false]
              exact ⟨fun h => h.elim id fun h' => absurd h'.2.2.1 hXne, Or.inl⟩
            have hmax' : ∀ a, lockIsMax R' a ↔ lockIsMax R a := fun a => by
              have hX'r : lockGetX R' = lockGetX R := by rw [hX'eq, hX]
              simp only [lockIsMax, hX'r, hLtX'eq]
            refine ⟨t, u + 1, hX'eq, fun h => absurd h ht, fun _ => ⟨hne_prev, ?_, ?_, ?_, ?_⟩⟩
            · intro a' a hab; rw [hLtX'eq] at hab; exact hLt_sub a' a hab
            · intro a; rw [hmax' a]; exact hmax_iff a
            · intro a ha x
              have haR := (hmax' a).mp ha
              rw [hY' a x]
              simp only [haR, ↓reduceIte]
              rw [hX, hY_max a haR x]; rfl
            · intro a ha x
              have hnotmax : ¬ lockIsMax R a := fun hm => ha (hX ▸ hm.1)
              rw [hY' a x]
              simp only [hnotmax, ↓reduceIte]
              exact hY_out a ha x
  -- Deduce `lockGetX (T.fixpoint M v) = Fv.lfp`
  have hfixX : lockGetX (@MultiIFP.fixpoint _ _ T M instBase v) = Fv.lfp := by
    let Rf := @MultiIFP.fixpoint _ _ T M instBase v
    let N := @MultiIFP.finiteBound _ _ T M _
    have hRf_eq : Rf = @MultiIFP.stage _ _ T M instBase v N :=
      (@MultiIFP.stage_eq_fixpoint_of_finite _ _ T M instBase _ v).symm
    have hRf_fix : @MultiIFP.step _ _ T M instBase v Rf = Rf := by
      rw [hRf_eq]; exact @MultiIFP.step_stage_finiteBound _ _ T M instBase _ v
    obtain ⟨t, u, hXt, h0, hpos⟩ := hInv N
    rw [← hRf_eq] at hXt h0 hpos
    obtain ⟨hX', _, hY0', hY'⟩ := hstep_char Rf
    refine le_antisymm ?_ ?_
    · rw [hXt]; exact houter_le_lfp t
    · refine Fv.lfp_le ?_
      by_cases ht : t = 0
      · subst ht
        obtain ⟨_, hY0_u, _⟩ := h0 rfl
        have hR0 : isReady0 Rf := fun x => by rw [← hY0' x, hRf_fix]
        intro x hx
        have hfix0 : @MultiIFP.fixpoint _ _ S M
            (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x) = lockGetY0 Rf x := by
          rw [hY0_u x]
          exact @MultiIFP.fixpoint_eq_stage_of_step_eq _ _ S M
            (addRelListStruct M (Operator.RelEnv.cons ⊥ ρ)) (Sum.elim v x) u
            (by rw [← hY0_u x]; exact hR0 x)
        have hreal := hS M ρ ⊥ v x
        simp only [MultiIFP.realize_def] at hreal
        rw [hfix0] at hreal
        have hx0 : x ∈ Fv ⊥ := by
          change x ∈ Fv (lockGetX Rf) at hx
          rwa [hXt] at hx
        have hx' : evalPost ⊥ (lockGetY0 Rf x) x := hreal.mpr hx0
        have hmem := (hX' x).mpr (Or.inr (Or.inl ⟨hXt, hR0, hx'⟩))
        rwa [hRf_fix] at hmem
      · have htpos : 0 < t := Nat.pos_of_ne_zero ht
        obtain ⟨hne_prev, _, hmax_iff, hY_max, _⟩ := hpos htpos
        have hXne : lockGetX Rf ≠ ⊥ := by
          intro hbot
          exact hne_prev (le_antisymm (houter_mono (Nat.sub_le t 1))
            (by rw [← hXt, hbot]; exact bot_le))
        have hexMax : ∃ a, lockIsMax Rf a := by
          by_contra hno; push Not at hno
          apply hne_prev
          refine le_antisymm (houter_mono (Nat.sub_le t 1)) fun a ha => ?_
          by_contra hnot
          exact hno a ((hmax_iff a).mpr ⟨ha, hnot⟩)
        have hR1 : isReady1 Rf := fun a ha x => by
          have hy := hY' a x
          simp only [ha, ↓reduceIte, hRf_fix] at hy
          exact hy.symm
        intro x hx
        obtain ⟨a, ha⟩ := hexMax
        have hfix1 : @MultiIFP.fixpoint _ _ S M
            (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ)) (Sum.elim v x) =
            lockGetY Rf a x := by
          rw [hY_max a ha x]
          exact @MultiIFP.fixpoint_eq_stage_of_step_eq _ _ S M
            (addRelListStruct M (Operator.RelEnv.cons (outerStage t) ρ)) (Sum.elim v x) u
            (by rw [← hY_max a ha x, ← hXt]; exact hR1 a ha x)
        have hreal := hS M ρ (outerStage t) v x
        simp only [MultiIFP.realize_def] at hreal
        rw [hfix1] at hreal
        have hxt : x ∈ Fv (outerStage t) := by
          change x ∈ Fv (lockGetX Rf) at hx
          rwa [hXt] at hx
        have hx' : evalPost (lockGetX Rf) (lockGetY Rf a x) x := by
          rw [hXt]; exact hreal.mpr hxt
        have hmem := (hX' x).mpr (Or.inr (Or.inr ⟨hXne, hR1, a, ha, hx'⟩))
        rwa [hRf_fix] at hmem
  -- Evaluate `T.postForm`
  let instFix : (lockLang L Γ k S.arity).Structure M :=
    lockStruct ρ (@MultiIFP.fixpoint _ _ T M instBase v)
  let _ := instFix
  let _ := addRelListInl_isExpansionOn (L := L) (Γ := Γ) M ρ
  let _ := addRelsInl_isExpansionOn (L := addRelList L Γ) (ar := lockArity k S.arity) M
    (@MultiIFP.fixpoint _ _ T M instBase v)
  have hargs : (fun p => @Term.realize (lockLang L Γ k S.arity) M instFix _ v
      ((addRelsInl (addRelList L Γ) (lockArity k S.arity)).onTerm
        ((addRelListInl L Γ).onTerm (args p)))) =
      fun p => (args p).realize v := by
    funext p
    rw [LHom.realize_onTerm (addRelsInl (addRelList L Γ) (lockArity k S.arity)),
        LHom.realize_onTerm (addRelListInl L Γ)]
  change (Relations.formula (L := lockLang L Γ k S.arity) (lockRelX L Γ k S.arity)
      (fun p => (addRelsInl (addRelList L Γ) (lockArity k S.arity)).onTerm
        ((addRelListInl L Γ).onTerm (args p)))).Realize v ↔ _
  rw [realize_relAtom, hargs]
  change (fun p => (args p).realize v) ∈ lockGetX (@MultiIFP.fixpoint _ _ T M instBase v) ↔ _
  rw [hfixX]

end LockstepSemantics

/-! ### Part 3: Compiling Arbitrary Checked `FO(LFP)` Formulas into `MultiIFP` -/

section CompileLFP

private theorem rawLFP_to_multiIFP {L : Language.{u, v}} :
    {Γ : List ℕ} → {α : Type} → (φ : LFP.RawFormula L Γ α) →
    φ.wellFormed LFP.policy = true →
    ∃ S : MultiIFP (addRelList L Γ) α,
      ∀ (M : Type w) [L.Structure M] [Finite M] (ρ : Operator.RelEnv Γ M) (v : α → M),
        @MultiIFP.Realize _ _ S M (addRelListStruct M ρ) v ↔
          φ.Realize LFP.interpretation ρ v
  | Γ, α, .ofFO ψ, _ => by
      refine ⟨multiIFP_ofFO ((addRelListInl L Γ).onFormula ψ), fun M _ _ ρ v => ?_⟩
      simp only [Operator.Formula.Realize]
      let _ : (addRelList L Γ).Structure M := addRelListStruct (L := L) M ρ
      have _ := addRelListInl_isExpansionOn (L := L) (Γ := Γ) M ρ
      exact (@realize_multiIFP_ofFO (addRelList L Γ) α _ M (addRelListStruct (L := L) M ρ) v).trans
        (LHom.realize_onFormula (addRelListInl L Γ) ψ)
  | Γ, α, .rel (k := k) r args, _ => by
      let rSym : (addRelList L Γ).Relations k := .inr ⟨r⟩
      refine ⟨multiIFP_ofFO (Relations.formula (L := addRelList L Γ) rSym
          (fun j => (addRelListInl L Γ).onTerm (args j))), fun M _ _ ρ v => ?_⟩
      simp only [Operator.Formula.Realize]
      let _ : (addRelList L Γ).Structure M := addRelListStruct (L := L) M ρ
      have _ := addRelListInl_isExpansionOn (L := L) (Γ := Γ) M ρ
      refine (@realize_multiIFP_ofFO (addRelList L Γ) α _ M
        (addRelListStruct (L := L) M ρ) v).trans ?_
      refine (@realize_relAtom (addRelList L Γ) α k M (addRelListStruct (L := L) M ρ) rSym
        (fun j => (addRelListInl L Γ).onTerm (args j)) v).trans ?_
      have hargs : (fun j => @Term.realize (addRelList L Γ) M (addRelListStruct (L := L) M ρ) _ v
          ((addRelListInl L Γ).onTerm (args j))) = fun j => (args j).realize v := by
        funext j; exact LHom.realize_onTerm (addRelListInl L Γ) (args j) v
      rw [hargs]; rfl
  | Γ, α, .neg ψ, hwf => by
      obtain ⟨S, hS⟩ := rawLFP_to_multiIFP ψ hwf
      refine ⟨multiIFP_neg S, fun M _ _ ρ v => ?_⟩
      simp only [Operator.Formula.Realize]
      exact (@realize_multiIFP_neg (addRelList L Γ) α S M (addRelListStruct M ρ) v).trans
        (not_congr (hS M ρ v))
  | Γ, α, .conj ψ₁ ψ₂, hwf => by
      simp only [Operator.Formula.wellFormed, Bool.and_eq_true] at hwf
      obtain ⟨S₁, hS₁⟩ := rawLFP_to_multiIFP ψ₁ hwf.1
      obtain ⟨S₂, hS₂⟩ := rawLFP_to_multiIFP ψ₂ hwf.2
      refine ⟨multiIFP_conj S₁ S₂, fun M _ _ ρ v => ?_⟩
      simp only [Operator.Formula.Realize]
      exact (@realize_multiIFP_conj (addRelList L Γ) α S₁ S₂ M (addRelListStruct M ρ) v).trans
        (and_congr (hS₁ M ρ v) (hS₂ M ρ v))
  | Γ, α, .ex ψ, hwf => by
      obtain ⟨S, hS⟩ := rawLFP_to_multiIFP ψ hwf
      refine ⟨multiIFP_ex S, fun M _ _ ρ v => ?_⟩
      simp only [Operator.Formula.Realize]
      exact (@realize_multiIFP_ex (addRelList L Γ) α S M (addRelListStruct M ρ) v).trans
        (exists_congr fun y => hS M ρ (Option.elim · y v))
  | Γ, α, .op k body args, hwf => by
      have hbody_eq : (fun _ : Fin 1 => body 0) = body := by
        funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi; rfl
      have hwf' : (LFP.lfp (body 0) args).wellFormed LFP.policy = true := by
        simpa only [LFP.lfp, hbody_eq] using hwf
      obtain ⟨hwf0, hpos0⟩ := (LFP.wellFormed_lfp (body 0) args).mp hwf'
      obtain ⟨S, hS⟩ := rawLFP_to_multiIFP (body 0) hwf0
      let F : ∀ (M : Type w) [L.Structure M] (ρ : Operator.RelEnv Γ M) (v : α → M),
          Set (Fin k → M) →o Set (Fin k → M) :=
        fun M _ ρ v => LFP.stepHom (body 0) hpos0 ρ v
      refine ⟨multiIFP_lfp S args, fun M inst _ ρ v => ?_⟩
      have hT := realize_multiIFP_lfp S args F
        (fun M' inst' _ ρ' X v' x => (hS M' (Operator.RelEnv.cons X ρ') (Sum.elim v' x))) ρ v
      refine hT.trans ?_
      rw [← LFP.realize_lfp (body 0) hpos0 args ρ v]
      simp only [LFP.lfp, hbody_eq]

/-- **Stage 1 (`FO(LFP) ⊆ MultiIFP` on finite structures)**: Every checked `FO(LFP)` formula in
empty relation context is equivalent on all finite structures to a simultaneous inflationary
first-order fixed-point system `MultiIFP L (Fin free)`. -/
theorem foLFP_to_multiIFP {L : Language.{u, v}} {free : ℕ}
    (φ : LFP.Formula L [] (Fin free)) :
    ∃ S : MultiIFP L (Fin free),
      ∀ (M : Type w) [L.Structure M] [Finite M] (v : Fin free → M),
        S.Realize v ↔ φ.Realize Operator.RelEnv.empty v := by
  obtain ⟨S, hS⟩ := rawLFP_to_multiIFP.{u, v, w} φ.val φ.property
  refine ⟨S.mapLang (addRelListNilHom L), fun M inst _ v => ?_⟩
  exact (@MultiIFP.realize_mapLang (Fin free) (addRelList L []) L (addRelListNilHom L) S M
      (addRelListStruct M Operator.RelEnv.empty) inst
      (addRelListNilHom_isExpansionOn (L := L) M Operator.RelEnv.empty) v).trans
    (hS M Operator.RelEnv.empty v)

end CompileLFP

end Papers.arxiv_2209_04837
