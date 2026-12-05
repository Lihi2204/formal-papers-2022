module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2210_02216.Semantics

/-!
# First-Order Correspondence Language $\mathcal{L}^{1}$ and Refined Regular Open Translation

This module formalizes Sections 5.2–5.3 of `arXiv:2210.02216` directly on Mathlib's canonical
`FirstOrder.Language` framework (`Mathlib.ModelTheory.Syntax` and `Mathlib.ModelTheory.Semantics`):
the first-order correspondence languages $\mathcal{L}^{1}$ and $\mathcal{L}^{1}_{\mathrm{frame}}$,
their canonical model and frame structures, the syntactic closure combinators `ro12FO` and
`ro12FrameFO`, the refined regular open translation $ST_x$, and Tarskian adequacy
(`aprop:translation`).

## Main declarations

- `Papers.arxiv_2210_02216.FMBinRel`, `Papers.arxiv_2210_02216.fmCorrespondenceLang`,
  `Papers.arxiv_2210_02216.fmFrameLang`: the first-order correspondence language
  $\mathcal{L}^{1}$ (unary predicates $P_p$ for $p \in P$ and binary relations $\le_1, \le_2, R$)
  and its pure frame sublanguage $\mathcal{L}^{1}_{\mathrm{frame}}$.
- `Papers.arxiv_2210_02216.FMModel.toFirstOrderStructure`,
  `Papers.arxiv_2210_02216.FMModalFrame.toFirstOrderStructure`: canonical first-order
  structures on modal FM models and modal FM frames.
- `Papers.arxiv_2210_02216.ro12FO`, `Papers.arxiv_2210_02216.ro12FrameFO`: syntactic
  refined regular open closure combinators $\mathsf{RO}^{12}_x(\alpha(x))$ as genuine
  `FirstOrder.Language.BoundedFormula` combinators.
- `Papers.arxiv_2210_02216.Formula.standardTranslation`,
  `Papers.arxiv_2210_02216.Inequality.standardTranslation`,
  `Papers.arxiv_2210_02216.QuasiInequality.standardTranslation`: refined regular open standard
  translation into `FirstOrder.Language.BoundedFormula`.
- `Papers.arxiv_2210_02216.Formula.realize_standardTranslation_iff`,
  `Papers.arxiv_2210_02216.Formula.globallyTrue_iff_realize_forall_standardTranslation`,
  `Papers.arxiv_2210_02216.Inequality.globallyTrue_iff_realize_standardTranslation`,
  `Papers.arxiv_2210_02216.QuasiInequality.globallyTrue_iff_realize_standardTranslation`:
  Tarskian adequacy for formulas, global truth, inequalities, and quasi-inequalities.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 5.2 (, lines 413–424): `FMBinRel`,
  `fmCorrespondenceLang`, `fmFrameLang`, `FMModel.toFirstOrderStructure`,
  `FMModalFrame.toFirstOrderStructure`.
- Section 5.3 (, lines 425–467): `ro12FO`,
  `Formula.standardTranslation`, `Inequality.standardTranslation`,
  `QuasiInequality.standardTranslation`, and Proposition .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02216

open FirstOrder FirstOrder.Language

universe u v w

/-! ### First-order correspondence signature $\mathcal{L}^{1}$ -/

/-- The three binary relation symbols $\le_1$, $\le_2$, and $R$ of the correspondence language
$\mathcal{L}^{1}$. -/
inductive FMBinRel : Type
  | le1
  | le2
  | acc
  deriving DecidableEq

/-- The first-order correspondence language $\mathcal{L}^{1}$ for modal FM models over
propositional variables `P`: no function symbols, unary predicate symbols `P_p` for `p : P`, and
three binary relation symbols `≤₁`, `≤₂`, `R` (`FMBinRel`). Individual nominal variables are
carried as free/quantified first-order variables so they can be bound by `∀` and `∃`. -/
@[expose] def fmCorrespondenceLang (P : Type u) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ PEmpty
  Relations
    | 1 => P
    | 2 => ULift.{u} FMBinRel
    | _ => PEmpty

/-- Pure first-order frame language $\mathcal{L}^{1}_{\mathrm{frame}}$ with no propositional
predicate symbols, containing only the three binary relations `≤₁`, `≤₂`, and `R`. -/
@[expose] def fmFrameLang : FirstOrder.Language.{0, 0} where
  Functions := fun _ ↦ PEmpty
  Relations
    | 2 => FMBinRel
    | _ => PEmpty

/-- Unary predicate symbol $P_p$ in `fmCorrespondenceLang P`. -/
abbrev fmPropRel {P : Type u} (p : P) : (fmCorrespondenceLang P).Relations 1 := p

/-- Binary relation symbol in `fmCorrespondenceLang P`. -/
abbrev fmBinRel {P : Type u} (r : FMBinRel) : (fmCorrespondenceLang P).Relations 2 :=
  ULift.up r

/-- Canonical first-order `(fmCorrespondenceLang P)`-structure associated to a modal FM model
`M : FMModel X P N`, interpreting $P_p$ as `M.val.propVal p` and `≤₁`, `≤₂`, `R` as the frame
relations. -/
@[instance_reducible]
def FMModel.toFirstOrderStructure {X : Type w} {P : Type u} {N : Type v}
    (M : FMModel X P N) : (fmCorrespondenceLang P).Structure X where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 1, p => xs 0 ∈ (M.val.propVal p).1
    | 2, ULift.up .le1 => M.frame.le1 (xs 0) (xs 1)
    | 2, ULift.up .le2 => M.frame.le2 (xs 0) (xs 1)
    | 2, ULift.up .acc => (xs 0, xs 1) ∈ M.frame.rel
    | 0, r => r.elim
    | _ + 3, r => r.elim

@[simp]
lemma FMModel.toFirstOrderStructure_relMap_one {X : Type w} {P : Type u} {N : Type v}
    (M : FMModel X P N) (p : P) (xs : Fin 1 → X) :
    @Structure.RelMap (fmCorrespondenceLang P) X M.toFirstOrderStructure 1 (fmPropRel p) xs ↔
      xs 0 ∈ (M.val.propVal p).1 := Iff.rfl

@[simp]
lemma FMModel.toFirstOrderStructure_relMap_two {X : Type w} {P : Type u} {N : Type v}
    (M : FMModel X P N) (r : FMBinRel) (xs : Fin 2 → X) :
    @Structure.RelMap (fmCorrespondenceLang P) X M.toFirstOrderStructure 2 (fmBinRel r) xs ↔
      match r with
      | .le1 => M.frame.le1 (xs 0) (xs 1)
      | .le2 => M.frame.le2 (xs 0) (xs 1)
      | .acc => (xs 0, xs 1) ∈ M.frame.rel := by
  cases r <;> rfl

/-- Canonical first-order `fmFrameLang`-structure associated to a modal FM frame
`F : FMModalFrame X`, interpreting `≤₁`, `≤₂`, and `R` as the frame relations. -/
@[instance_reducible]
def FMModalFrame.toFirstOrderStructure {X : Type w} (F : FMModalFrame X) :
    fmFrameLang.Structure X where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} r xs ↦ match n, r with
    | 2, .le1 => F.le1 (xs 0) (xs 1)
    | 2, .le2 => F.le2 (xs 0) (xs 1)
    | 2, .acc => (xs 0, xs 1) ∈ F.rel
    | 0, r => r.elim
    | 1, r => r.elim
    | _ + 3, r => r.elim

@[simp]
lemma FMModalFrame.toFirstOrderStructure_relMap_two {X : Type w} (F : FMModalFrame X)
    (r : FMBinRel) (xs : Fin 2 → X) :
    @Structure.RelMap fmFrameLang X F.toFirstOrderStructure 2 r xs ↔
      match r with
      | .le1 => F.le1 (xs 0) (xs 1)
      | .le2 => F.le2 (xs 0) (xs 1)
      | .acc => (xs 0, xs 1) ∈ F.rel := by
  cases r <;> rfl

/-! ### Bounded-formula atomic and combinator helpers -/

section BoundedHelpers

variable {P : Type u} {α : Type v}

/-- Atomic binary relation formula `r(t₁, t₂)` in `(fmCorrespondenceLang P).BoundedFormula α n`. -/
def fmRelAtom {n : ℕ} (r : FMBinRel)
    (t₁ t₂ : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) :
    (fmCorrespondenceLang P).BoundedFormula α n :=
  Relations.boundedFormula₂ (L := fmCorrespondenceLang P) (fmBinRel r) t₁ t₂

/-- Atomic unary predicate formula `P_p(t)` in `(fmCorrespondenceLang P).BoundedFormula α n`. -/
def fmPropAtom {n : ℕ} (p : P) (t : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) :
    (fmCorrespondenceLang P).BoundedFormula α n :=
  Relations.boundedFormula₁ (L := fmCorrespondenceLang P) (fmPropRel p) t

/-- Binary relation symbol in `fmFrameLang`. -/
abbrev fmFrameBinRel (r : FMBinRel) : fmFrameLang.Relations 2 := r

/-- Atomic binary relation formula `r(t₁, t₂)` in `fmFrameLang.BoundedFormula α n`. -/
def fmFrameRelAtom {n : ℕ} (r : FMBinRel)
    (t₁ t₂ : fmFrameLang.Term (α ⊕ Fin n)) :
    fmFrameLang.BoundedFormula α n :=
  Relations.boundedFormula₂ (L := fmFrameLang) (fmFrameBinRel r) t₁ t₂

/-- Bound variable term `&k` in `L.Term (α ⊕ Fin n)`. -/
abbrev bvar {L : FirstOrder.Language} {n : ℕ} (k : Fin n) : L.Term (α ⊕ Fin n) :=
  Term.var (Sum.inr k)

/-- Free variable term `a` in `L.Term (α ⊕ Fin n)`. -/
abbrev fvar {L : FirstOrder.Language} {n : ℕ} (a : α) : L.Term (α ⊕ Fin n) :=
  Term.var (Sum.inl a)

@[simp]
lemma realize_fmPropAtom {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ} (p : P)
    (t : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (fmPropAtom p t) v xs ↔
      @Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t ∈
        (M.val.propVal p).1 := by
  let _ := M.toFirstOrderStructure
  rw [fmPropAtom, @BoundedFormula.realize_rel₁ (fmCorrespondenceLang P),
    FMModel.toFirstOrderStructure_relMap_one]
  rfl

private lemma realize_fmRelAtom {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ}
    (r : FMBinRel) (t₁ t₂ : (fmCorrespondenceLang P).Term (α ⊕ Fin n))
    (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (fmRelAtom r t₁ t₂) v xs ↔
      match r with
      | .le1 => M.frame.le1
          (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁)
          (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂)
      | .le2 => M.frame.le2
          (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁)
          (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂)
      | .acc =>
          (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁,
           @Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂)
            ∈ M.frame.rel := by
  let _ := M.toFirstOrderStructure
  rw [fmRelAtom, @BoundedFormula.realize_rel₂ (fmCorrespondenceLang P),
    FMModel.toFirstOrderStructure_relMap_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp]
lemma realize_fmRelAtom_le1 {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ}
    (t₁ t₂ : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (fmRelAtom .le1 t₁ t₂) v xs ↔
      M.frame.le1
        (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁)
        (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂) :=
  realize_fmRelAtom M .le1 t₁ t₂ v xs

@[simp]
lemma realize_fmRelAtom_le2 {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ}
    (t₁ t₂ : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (fmRelAtom .le2 t₁ t₂) v xs ↔
      M.frame.le2
        (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁)
        (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂) :=
  realize_fmRelAtom M .le2 t₁ t₂ v xs

@[simp]
lemma realize_fmRelAtom_acc {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ}
    (t₁ t₂ : (fmCorrespondenceLang P).Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (fmRelAtom .acc t₁ t₂) v xs ↔
      (@Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₁,
       @Term.realize (fmCorrespondenceLang P) X M.toFirstOrderStructure _ (Sum.elim v xs) t₂) ∈
        M.frame.rel :=
  realize_fmRelAtom M .acc t₁ t₂ v xs

private lemma realize_fmFrameRelAtom {X : Type w} (F : FMModalFrame X) {n : ℕ}
    (r : FMBinRel) (t₁ t₂ : fmFrameLang.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α n
        (fmFrameRelAtom r t₁ t₂) v xs ↔
      match r with
      | .le1 => F.le1
          (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁)
          (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂)
      | .le2 => F.le2
          (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁)
          (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂)
      | .acc =>
          (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁,
           @Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂) ∈ F.rel := by
  let _ := F.toFirstOrderStructure
  rw [fmFrameRelAtom, @BoundedFormula.realize_rel₂ fmFrameLang X F.toFirstOrderStructure α n
      v xs (fmFrameBinRel r) t₁ t₂,
    FMModalFrame.toFirstOrderStructure_relMap_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

@[simp]
lemma realize_fmFrameRelAtom_le1 {X : Type w} (F : FMModalFrame X) {n : ℕ}
    (t₁ t₂ : fmFrameLang.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α n
        (fmFrameRelAtom .le1 t₁ t₂) v xs ↔
      F.le1
        (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁)
        (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂) :=
  realize_fmFrameRelAtom F .le1 t₁ t₂ v xs

@[simp]
lemma realize_fmFrameRelAtom_le2 {X : Type w} (F : FMModalFrame X) {n : ℕ}
    (t₁ t₂ : fmFrameLang.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α n
        (fmFrameRelAtom .le2 t₁ t₂) v xs ↔
      F.le2
        (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁)
        (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂) :=
  realize_fmFrameRelAtom F .le2 t₁ t₂ v xs

@[simp]
lemma realize_fmFrameRelAtom_acc {X : Type w} (F : FMModalFrame X) {n : ℕ}
    (t₁ t₂ : fmFrameLang.Term (α ⊕ Fin n)) (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α n
        (fmFrameRelAtom .acc t₁ t₂) v xs ↔
      (@Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₁,
       @Term.realize fmFrameLang X F.toFirstOrderStructure _ (Sum.elim v xs) t₂) ∈ F.rel :=
  realize_fmFrameRelAtom F .acc t₁ t₂ v xs

/-- Shift bound-variable indices `≥ n` upward by `2` to insert two fresh binders before `z'`. -/
def shiftTwo (n k : ℕ) (j : Fin k) : Fin (k + 2) :=
  if j.1 < n then ⟨j.1, by omega⟩ else ⟨j.1 + 2, by omega⟩

/-- Lift a bounded formula across two inserted binders at positions `n` and `n + 1`. -/
def liftTwo {L : FirstOrder.Language} (n : ℕ) {k : ℕ} (φ : L.BoundedFormula α k) :
    L.BoundedFormula α (k + 2) :=
  φ.mapTermRel (g := fun m ↦ m + 2)
    (fun m ↦ Term.relabel (Sum.map id (shiftTwo n m))) (fun _ r ↦ r) (fun _ ↦ id)

/-- Syntactic refined regular open closure $\mathsf{RO}^{12}_x(\alpha(x))$ in
`(fmCorrespondenceLang P).BoundedFormula α n`: given `x : Fin n` and a formula `body` in context
`n + 1` (with bound variable `Fin.last n` representing the fresh variable `z'`), produces
`∀ y, x ≤₁ y → ∃ z, y ≤₂ z ∧ ∃ z', z' ≤₁ z ∧ body(z')`. -/
def ro12FO {n : ℕ} (x : Fin n)
    (body : (fmCorrespondenceLang P).BoundedFormula α (n + 1)) :
    (fmCorrespondenceLang P).BoundedFormula α n :=
  let y : Fin (n + 1) := Fin.last n
  let x1 : Fin (n + 1) := x.castSucc
  let z : Fin (n + 2) := Fin.last (n + 1)
  let y2 : Fin (n + 2) := y.castSucc
  let z' : Fin (n + 3) := Fin.last (n + 2)
  let z3 : Fin (n + 3) := z.castSucc
  (fmRelAtom .le1 (bvar x1) (bvar y) ⟹
    (fmRelAtom .le2 (bvar y2) (bvar z) ⊓
      (fmRelAtom .le1 (bvar z') (bvar z3) ⊓ liftTwo n body).ex).ex).all

/-- Syntactic refined regular open closure in the pure frame language `fmFrameLang`. -/
def ro12FrameFO {n : ℕ} (x : Fin n)
    (body : fmFrameLang.BoundedFormula α (n + 1)) :
    fmFrameLang.BoundedFormula α n :=
  let y : Fin (n + 1) := Fin.last n
  let x1 : Fin (n + 1) := x.castSucc
  let z : Fin (n + 2) := Fin.last (n + 1)
  let y2 : Fin (n + 2) := y.castSucc
  let z' : Fin (n + 3) := Fin.last (n + 2)
  let z3 : Fin (n + 3) := z.castSucc
  (fmFrameRelAtom .le1 (bvar x1) (bvar y) ⟹
    (fmFrameRelAtom .le2 (bvar y2) (bvar z) ⊓
      (fmFrameRelAtom .le1 (bvar z') (bvar z3) ⊓ liftTwo n body).ex).ex).all

/-- Helper lemma: realizing `liftTwo n φ` agrees with `φ` under matching variable contexts. -/
private lemma realize_liftTwo_gen {L : FirstOrder.Language} {X : Type w} [L.Structure X]
    {n : ℕ} {v : α → X} :
    ∀ {m : ℕ} (_hm : n ≤ m) (ψ : L.BoundedFormula α m) (xs' : Fin m → X) (xs'' : Fin (m + 2) → X),
      (∀ j : Fin m, xs'' (shiftTwo n m j) = xs' j) →
      ((liftTwo n ψ).Realize v xs'' ↔ ψ.Realize v xs') := by
  intro m hm ψ
  induction ψ with
  | falsum => intro _ _ _; rfl
  | @equal m' t₁ t₂ =>
    intro xs' xs'' hmatch
    simp only [liftTwo, BoundedFormula.mapTermRel, BoundedFormula.Realize]
    have hterm : ∀ t : L.Term (α ⊕ Fin m'),
        (Term.relabel (Sum.map id (shiftTwo n m')) t).realize (Sum.elim v xs'') =
        t.realize (Sum.elim v xs') := by
      intro t
      rw [Term.realize_relabel]
      congr 1
      ext s
      cases s with
      | inl a => rfl
      | inr j => exact hmatch j
    rw [hterm t₁, hterm t₂]
  | @rel m' l' r ts =>
    intro xs' xs'' hmatch
    simp only [liftTwo, BoundedFormula.mapTermRel, BoundedFormula.Realize]
    have hterm : ∀ t : L.Term (α ⊕ Fin m'),
        (Term.relabel (Sum.map id (shiftTwo n m')) t).realize (Sum.elim v xs'') =
        t.realize (Sum.elim v xs') := by
      intro t
      rw [Term.realize_relabel]
      congr 1
      ext s
      cases s with
      | inl a => rfl
      | inr j => exact hmatch j
    have hts : (fun i ↦ (Term.relabel (Sum.map id (shiftTwo n m')) (ts i)).realize
        (Sum.elim v xs'')) = fun i ↦ (ts i).realize (Sum.elim v xs') := by
      funext i; exact hterm (ts i)
    simp only [hts]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro xs' xs'' hmatch
    change ((liftTwo n φ₁).Realize v xs'' → (liftTwo n φ₂).Realize v xs'') ↔
      (φ₁.Realize v xs' → φ₂.Realize v xs')
    rw [ih₁ hm _ _ hmatch, ih₂ hm _ _ hmatch]
  | @all m' ψ ih =>
    intro xs' xs'' hmatch
    change (∀ a, (liftTwo n ψ).Realize v (Fin.snoc xs'' a)) ↔
      (∀ a, ψ.Realize v (Fin.snoc xs' a))
    refine forall_congr' fun a ↦ ih (Nat.le_succ_of_le hm) (Fin.snoc xs' a) (Fin.snoc xs'' a)
      fun j ↦ ?_
    cases j using Fin.lastCases with
    | last =>
      have hnot : ¬ m' < n := Nat.not_lt.mpr hm
      have hsh : shiftTwo n (m' + 1) (Fin.last m') = Fin.last (m' + 2) := by
        ext; simp [shiftTwo, hnot]
      rw [hsh, Fin.snoc_last, Fin.snoc_last]
    | cast i =>
      by_cases hi : i.1 < n
      · have hsh1 : shiftTwo n (m' + 1) i.castSucc = (shiftTwo n m' i).castSucc := by
          ext; simp [shiftTwo, hi]
        rw [hsh1, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hmatch i
      · have hsh2 : shiftTwo n (m' + 1) i.castSucc = (shiftTwo n m' i).castSucc := by
          ext; simp [shiftTwo, hi]
        rw [hsh2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hmatch i

/-- Realization of `liftTwo n φ` when `xs` is extended by `(y, z, z')` on the left vs `z'` on the
right. -/
private lemma realize_liftTwo {L : FirstOrder.Language} {X : Type w} [L.Structure X]
    {n : ℕ} {v : α → X} (φ : L.BoundedFormula α (n + 1))
    (xs : Fin n → X) (y z z' : X) :
    (liftTwo n φ).Realize v (Fin.snoc (Fin.snoc (Fin.snoc xs y) z) z') ↔
      φ.Realize v (Fin.snoc xs z') := by
  refine realize_liftTwo_gen (Nat.le_succ n) φ (Fin.snoc xs z') _ fun j ↦ ?_
  cases j using Fin.lastCases with
  | last =>
    have hsh : shiftTwo n (n + 1) (Fin.last n) = Fin.last (n + 2) := by
      ext; simp [shiftTwo]
    rw [hsh, Fin.snoc_last, Fin.snoc_last]
  | cast i =>
    have hsh : shiftTwo n (n + 1) i.castSucc = i.castSucc.castSucc.castSucc := by
      ext; simp [shiftTwo, i.isLt]
    rw [hsh, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Realization of `ro12FO` in `M.toFirstOrderStructure`:
$\mathbb{M} \models \mathsf{RO}^{12}_x(\alpha(x))[xs] \iff
\forall y \ge_1 xs(x),\ \exists z \ge_2 y,\ \exists z' \le_1 z,\ \mathbb{M} \models \alpha[xs, z']$.
-/
theorem realize_ro12FO {X : Type w} {N : Type*} (M : FMModel X P N) {n : ℕ}
    (x : Fin n) (body : (fmCorrespondenceLang P).BoundedFormula α (n + 1))
    (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α n
        (ro12FO x body) v xs ↔
      ∀ y, M.frame.le1 (xs x) y → ∃ z, M.frame.le2 y z ∧
        ∃ z', M.frame.le1 z' z ∧
          @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure α (n + 1)
            body v (Fin.snoc xs z') := by
  let _ := M.toFirstOrderStructure
  simp only [ro12FO, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fmRelAtom_le1,
    realize_fmRelAtom_le2, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h y hy
    obtain ⟨z, hyz, z', hz'z, hb⟩ := h y hy
    exact ⟨z, hyz, z', hz'z, (realize_liftTwo body xs y z z').mp hb⟩
  · intro h y hy
    obtain ⟨z, hyz, z', hz'z, hb⟩ := h y hy
    exact ⟨z, hyz, z', hz'z, (realize_liftTwo body xs y z z').mpr hb⟩

/-- Realization of `ro12FrameFO` in `F.toFirstOrderStructure`. -/
theorem realize_ro12FrameFO {X : Type w} (F : FMModalFrame X) {n : ℕ}
    (x : Fin n) (body : fmFrameLang.BoundedFormula α (n + 1))
    (v : α → X) (xs : Fin n → X) :
    @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α n
        (ro12FrameFO x body) v xs ↔
      ∀ y, F.le1 (xs x) y → ∃ z, F.le2 y z ∧
        ∃ z', F.le1 z' z ∧
          @BoundedFormula.Realize fmFrameLang X F.toFirstOrderStructure α (n + 1)
            body v (Fin.snoc xs z') := by
  let _ := F.toFirstOrderStructure
  simp only [ro12FrameFO, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fmFrameRelAtom_le1,
    realize_fmFrameRelAtom_le2, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h y hy
    obtain ⟨z, hyz, z', hz'z, hb⟩ := h y hy
    exact ⟨z, hyz, z', hz'z, (realize_liftTwo body xs y z z').mp hb⟩
  · intro h y hy
    obtain ⟨z, hyz, z', hz'z, hb⟩ := h y hy
    exact ⟨z, hyz, z', hz'z, (realize_liftTwo body xs y z z').mpr hb⟩

end BoundedHelpers

/-! ### Refined regular open translation $ST_x$ -/

section StandardTranslation

variable {P : Type u} {N : Type v}

/-- The refined regular open translation $ST_x(\varphi)$ of an $\mathcal{L}^{+}$-formula into
`(fmCorrespondenceLang P).BoundedFormula N n` at bound variable `x : Fin n`. -/
def Formula.standardTranslation :
    ∀ {n : ℕ}, Fin n → Formula P N → (fmCorrespondenceLang P).BoundedFormula N n
  | _, x, .prop p => fmPropAtom p (bvar x)
  | _, x, .bot => ∼(bvar x =' bvar x)
  | _, x, .top => bvar x =' bvar x
  | n, x, .nom i => ro12FO x (fvar i =' bvar (Fin.last n))
  | _, x, .and φ ψ => φ.standardTranslation x ⊓ ψ.standardTranslation x
  | n, x, .or φ ψ =>
      let y : Fin (n + 1) := Fin.last n
      let z : Fin (n + 2) := Fin.last (n + 1)
      (fmRelAtom .le1 (bvar x.castSucc) (bvar y) ⟹
        (fmRelAtom .le2 (bvar y.castSucc) (bvar z) ⊓
          (φ.standardTranslation z ⊔ ψ.standardTranslation z)).ex).all
  | n, x, .imp φ ψ =>
      let y : Fin (n + 1) := Fin.last n
      (fmRelAtom .le1 (bvar x.castSucc) (bvar y) ⟹
        (φ.standardTranslation y ⟹ ψ.standardTranslation y)).all
  | n, x, .box φ =>
      let y : Fin (n + 1) := Fin.last n
      (fmRelAtom .acc (bvar x.castSucc) (bvar y) ⟹ φ.standardTranslation y).all
  | n, x, .blackDia φ =>
      let z' : Fin (n + 1) := Fin.last n
      let y : Fin (n + 2) := Fin.last (n + 1)
      ro12FO x ((fmRelAtom .acc (bvar y) (bvar z'.castSucc) ⊓ φ.standardTranslation y).ex)

@[simp] lemma Formula.standardTranslation_prop {n : ℕ} (x : Fin n) (p : P) :
    (Formula.prop p : Formula P N).standardTranslation x = fmPropAtom p (bvar x) := by rfl
@[simp] lemma Formula.standardTranslation_bot {n : ℕ} (x : Fin n) :
    (Formula.bot : Formula P N).standardTranslation x = ∼(bvar x =' bvar x) := by rfl
@[simp] lemma Formula.standardTranslation_top {n : ℕ} (x : Fin n) :
    (Formula.top : Formula P N).standardTranslation x = (bvar x =' bvar x) := by rfl
@[simp] lemma Formula.standardTranslation_nom {n : ℕ} (x : Fin n) (i : N) :
    (Formula.nom i : Formula P N).standardTranslation x =
      ro12FO x (fvar i =' bvar (Fin.last n)) := by rfl
@[simp] lemma Formula.standardTranslation_and {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.and ψ).standardTranslation x = φ.standardTranslation x ⊓ ψ.standardTranslation x := by rfl
@[simp] lemma Formula.standardTranslation_or {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.or ψ).standardTranslation x =
      (fmRelAtom .le1 (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        (fmRelAtom .le2 (bvar (Fin.last n).castSucc) (bvar (Fin.last (n + 1))) ⊓
          (φ.standardTranslation (Fin.last (n + 1)) ⊔
            ψ.standardTranslation (Fin.last (n + 1)))).ex).all := by rfl
@[simp] lemma Formula.standardTranslation_imp {n : ℕ} (x : Fin n) (φ ψ : Formula P N) :
    (φ.imp ψ).standardTranslation x =
      (fmRelAtom .le1 (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        (φ.standardTranslation (Fin.last n) ⟹
          ψ.standardTranslation (Fin.last n))).all := by rfl
@[simp] lemma Formula.standardTranslation_box {n : ℕ} (x : Fin n) (φ : Formula P N) :
    φ.box.standardTranslation x =
      (fmRelAtom .acc (bvar x.castSucc) (bvar (Fin.last n)) ⟹
        φ.standardTranslation (Fin.last n)).all := by rfl
@[simp] lemma Formula.standardTranslation_blackDia {n : ℕ} (x : Fin n) (φ : Formula P N) :
    φ.blackDia.standardTranslation x =
      ro12FO x ((fmRelAtom .acc (bvar (Fin.last (n + 1))) (bvar (Fin.last n).castSucc) ⊓
        φ.standardTranslation (Fin.last (n + 1))).ex) := by rfl

/-- Refined regular open translation of an inequality:
$ST(\varphi \le \psi) := \forall x\, (ST_x(\varphi) \to ST_x(\psi))$. -/
def Inequality.standardTranslation (ineq : Inequality P N) :
    (fmCorrespondenceLang P).Formula N :=
  (ineq.lhs.standardTranslation (Fin.last 0) ⟹
    ineq.rhs.standardTranslation (Fin.last 0)).all

/-- Definitional expansion of `Inequality.standardTranslation`. -/
lemma Inequality.standardTranslation_def (ineq : Inequality P N) :
    ineq.standardTranslation =
      (ineq.lhs.standardTranslation (Fin.last 0) ⟹
        ineq.rhs.standardTranslation (Fin.last 0)).all := by rfl

/-- Conjunction of a list of first-order formulas. -/
def bigAndFO {L : FirstOrder.Language} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => BoundedFormula.falsum.not
  | [φ] => φ
  | φ :: ψ :: rest => φ ⊓ bigAndFO (ψ :: rest)

/-- Realization of `bigAndFO`. -/
lemma realize_bigAndFO {L : FirstOrder.Language} {X : Type w} [L.Structure X]
    {α : Type*} {n : ℕ} (l : List (L.BoundedFormula α n)) (v : α → X) (xs : Fin n → X) :
    (bigAndFO l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  match l with
  | [] => simp [bigAndFO, BoundedFormula.Realize]
  | [φ] => simp [bigAndFO]
  | φ :: ψ :: rest =>
    simp only [bigAndFO, BoundedFormula.realize_inf, List.mem_cons, forall_eq_or_imp]
    rw [realize_bigAndFO (ψ :: rest) v xs]
    simp

/-- Refined regular open translation of a quasi-inequality:
$ST(\bigamp_{j=1}^m (\varphi_j \le \psi_j) \Rightarrow \varphi \le \psi) :=
\bigwedge_{j=1}^m ST(\varphi_j \le \psi_j) \to ST(\varphi \le \psi)$. -/
def QuasiInequality.standardTranslation (q : QuasiInequality P N) :
    (fmCorrespondenceLang P).Formula N :=
  bigAndFO (q.premises.map Inequality.standardTranslation) ⟹ q.concl.standardTranslation

/-- Definitional expansion of `QuasiInequality.standardTranslation`. -/
lemma QuasiInequality.standardTranslation_def (q : QuasiInequality P N) :
    q.standardTranslation =
      (bigAndFO (q.premises.map Inequality.standardTranslation) ⟹
        q.concl.standardTranslation) := by rfl

/-- For any modal FM model $\mathbb{M}$, any world assignment, and any
$\mathcal{L}^{+}$-formula $\varphi$,
$\mathbb{M}, xs(x) \Vdash \varphi \iff \mathbb{M} \models ST_x(\varphi)[xs]$. -/
theorem Formula.realize_standardTranslation_iff {X : Type w} (M : FMModel X P N) :
    ∀ (φ : Formula P N) {n : ℕ} (x : Fin n) (xs : Fin n → X),
      @BoundedFormula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure N n
          (φ.standardTranslation x) M.val.nomPoint xs ↔ φ.Satisfies M (xs x) := by
  intro φ
  induction φ with
  | prop p =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, realize_fmPropAtom, Term.realize_var, Sum.elim_inr,
      Formula.satisfies_prop]
  | bot =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      not_true_eq_false, Formula.satisfies_bot]
  | top =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_bdEqual, Formula.satisfies_top]
  | nom i =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    rw [standardTranslation, realize_ro12FO]
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
      Fin.snoc_last, Formula.satisfies_nom]
    exact ⟨fun h v hv ↦ let ⟨u, hvu, hiu⟩ := h v hv; ⟨u, hvu, by simpa [eq_comm] using hiu⟩,
      fun h v hv ↦ let ⟨u, hvu, hiu⟩ := h v hv; ⟨u, hvu, by simpa [eq_comm] using hiu⟩⟩
  | and φ ψ ihφ ihψ =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_inf, ihφ, ihψ, Formula.satisfies_and]
  | or φ ψ ihφ ihψ =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
      realize_fmRelAtom_le1, realize_fmRelAtom_le2, Term.realize_var, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last, ihφ, ihψ, Formula.satisfies_or]
  | imp φ ψ ihφ ihψ =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_fmRelAtom_le1, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
      ihφ, ihψ, Formula.satisfies_imp]
  | box φ ih =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    simp only [standardTranslation, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_fmRelAtom_acc, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last,
      ih, Formula.satisfies_box]
  | blackDia φ ih =>
    intro n x xs
    let _ := M.toFirstOrderStructure
    rw [standardTranslation, realize_ro12FO]
    simp only [BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_fmRelAtom_acc,
      Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, ih,
      Formula.satisfies_blackDia]

/-- Global truth translation adequacy:
$\mathbb{M} \Vdash \varphi \iff \mathbb{M} \models \forall x\, ST_x(\varphi)$. -/
theorem Formula.globallyTrue_iff_realize_forall_standardTranslation {X : Type w}
    (M : FMModel X P N) (φ : Formula P N) :
    φ.GloballyTrue M ↔
      @FirstOrder.Language.Formula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure N
        (φ.standardTranslation (Fin.last 0)).all M.val.nomPoint := by
  let _ := M.toFirstOrderStructure
  rw [Formula.globallyTrue_iff, FirstOrder.Language.Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun w ↦ ?_
  have h := φ.realize_standardTranslation_iff M (Fin.last 0) (Fin.snoc Fin.elim0 w)
  rw [Fin.snoc_last] at h
  exact h.symm

/-- Inequality translation adequacy:
$\mathbb{M} \Vdash \mathsf{Ineq} \iff \mathbb{M} \models ST(\mathsf{Ineq})$. -/
theorem Inequality.globallyTrue_iff_realize_standardTranslation {X : Type w}
    (M : FMModel X P N) (ineq : Inequality P N) :
    ineq.GloballyTrue M ↔
      @FirstOrder.Language.Formula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure N
        ineq.standardTranslation M.val.nomPoint := by
  let _ := M.toFirstOrderStructure
  rw [Inequality.globallyTrue_iff, Inequality.standardTranslation,
    FirstOrder.Language.Formula.Realize, BoundedFormula.realize_all]
  refine forall_congr' fun w ↦ ?_
  rw [BoundedFormula.realize_imp, Formula.realize_standardTranslation_iff,
    Formula.realize_standardTranslation_iff, Fin.snoc_last]

/-- Quasi-inequality translation adequacy:
$\mathbb{M} \Vdash \mathsf{Quasi} \iff \mathbb{M} \models ST(\mathsf{Quasi})$. -/
theorem QuasiInequality.globallyTrue_iff_realize_standardTranslation {X : Type w}
    (M : FMModel X P N) (q : QuasiInequality P N) :
    q.GloballyTrue M ↔
      @FirstOrder.Language.Formula.Realize (fmCorrespondenceLang P) X M.toFirstOrderStructure N
        q.standardTranslation M.val.nomPoint := by
  let _ := M.toFirstOrderStructure
  rw [QuasiInequality.globallyTrue_iff, QuasiInequality.standardTranslation,
    FirstOrder.Language.Formula.Realize, BoundedFormula.realize_imp, realize_bigAndFO]
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h hprems
    exact (q.concl.globallyTrue_iff_realize_standardTranslation M).mp
      (h fun ineq hineq ↦ (ineq.globallyTrue_iff_realize_standardTranslation M).mpr
        (hprems ineq hineq))
  · intro h hprems
    exact (q.concl.globallyTrue_iff_realize_standardTranslation M).mpr
      (h fun ineq hineq ↦ (ineq.globallyTrue_iff_realize_standardTranslation M).mp
        (hprems ineq hineq))

end StandardTranslation

end Papers.arxiv_2210_02216
