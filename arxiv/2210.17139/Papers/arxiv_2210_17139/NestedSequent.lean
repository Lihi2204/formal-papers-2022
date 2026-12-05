module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v1),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Papers.arxiv_2210_17139.SequentDefs

/-!
# Nested Sequent Calculi and Labeled Tree Translations

Formalizes Section 5 foundations (nested sequents, contexts, output pruning, propagation graphs
$PG_w(\Sigma)$, the nested sequent calculus $\mathbf{N}^*_\Sigma(\mathcal{A})$, labeled tree
sequents, and translations $\mathfrak{L}_w$ and $\mathfrak{N}$) of Tim S. Lyon, *"Nested Sequents
for Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v1`), under standard
Lean axioms.

## Main declarations
* `Papers.arxiv_2210_17139.LHSSeq`, `Papers.arxiv_2210_17139.FullSeq`,
  `Papers.arxiv_2210_17139.OutputCtx`, `Papers.arxiv_2210_17139.InputCtx`,
  `Papers.arxiv_2210_17139.FullSeq.prune`: Nested sequents, contexts, and output pruning.
* `Papers.arxiv_2210_17139.NCalcDerivAt`, `Papers.arxiv_2210_17139.NCalcFormulaDeriv`: The
  nested sequent calculus $\mathbf{N}^*_\Sigma(\mathcal{A})$ and its propagation graphs.
* `Papers.arxiv_2210_17139.toLabeledTree`, `Papers.arxiv_2210_17139.toNestedSeq`: Translations
  $\mathfrak{L}_w$ and $\mathfrak{N}_w$ between nested sequents and labeled tree sequents.

## Source correspondence
* Syntax, contexts, pruning, Example (`body-5.tex:6-31`) -> `LHSSeq`, `FullSeq`, `OutputCtx`,
  `InputCtx`, `FullSeq.prune`, `InputCtx.prune`, `example3_illTyped_outCounts`,
  `example3_wellTyped_fills`
* `def:propagation-graph`, `fig:nested-calculus` (`body-5.tex:40-185`) -> `NestedPropGraph`,
  `IsLHSPropGraph`, `IsNestedPropGraph`, `PlaceOutAt`, `AddInpLHS`, `AddInpAt`, `NCalcDerivAt`,
  `NCalcDerivLe`, `NCalcDeriv`, `NCalcFormulaDeriv`
* Labeled tree sequents & $\mathfrak{L}, \mathfrak{N}$ (`body-5.tex:191-238`) -> `IsRelTree`,
  `IsLabeledTreeSeq`, `RelatesLHSTree`, `RelatesNestedTree`, `toLabeledTree`, `toNestedSeq`

## Formalization Notes
None.
-/
public section
namespace Papers.arxiv_2210_17139
universe u v
private inductive RawLHS (P : Type u) (α : Type v) : Type (max u v)
  | zero | inp (A : Formula P α) | nest (x : ModalChar α) (sub : RawLHS P α)
  | add (d₁ d₂ : RawLHS P α)
private inductive RawLHSEquiv {P : Type u} {α : Type v} : RawLHS P α → RawLHS P α → Prop
  | refl (d : RawLHS P α) : RawLHSEquiv d d
  | symm {d₁ d₂ : RawLHS P α} : RawLHSEquiv d₁ d₂ → RawLHSEquiv d₂ d₁
  | trans {d₁ d₂ d₃ : RawLHS P α} : RawLHSEquiv d₁ d₂ → RawLHSEquiv d₂ d₃ → RawLHSEquiv d₁ d₃
  | add_assoc (a b c : RawLHS P α) : RawLHSEquiv (.add (.add a b) c) (.add a (.add b c))
  | add_comm (a b : RawLHS P α) : RawLHSEquiv (.add a b) (.add b a)
  | zero_add (a : RawLHS P α) : RawLHSEquiv (.add .zero a) a
  | nest_congr (x : ModalChar α) {d₁ d₂ : RawLHS P α} :
      RawLHSEquiv d₁ d₂ → RawLHSEquiv (.nest x d₁) (.nest x d₂)
  | add_congr {a₁ a₂ b₁ b₂ : RawLHS P α} :
      RawLHSEquiv a₁ a₂ → RawLHSEquiv b₁ b₂ → RawLHSEquiv (.add a₁ b₁) (.add a₂ b₂)
private def rawLHSSetoid (P : Type u) (α : Type v) : Setoid (RawLHS P α) :=
  ⟨RawLHSEquiv, .refl, .symm, .trans⟩
/-- An LHS-sequent $\Delta$, modeled as a tree of multisets of input formulas and nestings. -/
def LHSSeq (P : Type u) (α : Type v) : Type (max u v) := Quotient (rawLHSSetoid P α)
/-- Empty LHS-sequent $\emptyset$. -/
def LHSSeq.zero {P : Type u} {α : Type v} : LHSSeq P α := Quotient.mk (rawLHSSetoid P α) .zero
/-- Multiset composition $\Delta_1, \Delta_2$ of two LHS-sequents. -/
def LHSSeq.add {P : Type u} {α : Type v} (Δ₁ Δ₂ : LHSSeq P α) : LHSSeq P α :=
  Quotient.liftOn₂ (s₁ := rawLHSSetoid P α) (s₂ := rawLHSSetoid P α) Δ₁ Δ₂
    (fun d₁ d₂ => Quotient.mk (rawLHSSetoid P α) (.add d₁ d₂))
    fun _ _ _ _ h₁ h₂ => Quotient.sound (.add_congr h₁ h₂)
/-- Singleton input formula $A^\bullet$ as an LHS-sequent. -/
def LHSSeq.inp {P : Type u} {α : Type v} (A : Formula P α) : LHSSeq P α :=
  Quotient.mk (rawLHSSetoid P α) (.inp A)
/-- Character-indexed nested LHS-sequent $(x)[\Delta]$. -/
def LHSSeq.nest {P : Type u} {α : Type v} (x : ModalChar α) (Δ : LHSSeq P α) : LHSSeq P α :=
  Quotient.liftOn (s := rawLHSSetoid P α) Δ (fun d => Quotient.mk (rawLHSSetoid P α) (.nest x d))
    fun _ _ h => Quotient.sound (.nest_congr x h)
instance instAddCommMonoidLHSSeq {P : Type u} {α : Type v} : AddCommMonoid (LHSSeq P α) where
  add := LHSSeq.add
  zero := LHSSeq.zero
  nsmul := @nsmulRec _ ⟨LHSSeq.zero⟩ ⟨LHSSeq.add⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_assoc := by
    intro a b c; exact Quotient.inductionOn₃ (s₁ := rawLHSSetoid P α) (s₂ := rawLHSSetoid P α)
      (s₃ := rawLHSSetoid P α) a b c fun _ _ _ => Quotient.sound (.add_assoc _ _ _)
  zero_add := by
    intro a; exact Quotient.inductionOn (s := rawLHSSetoid P α) a fun _ =>
      Quotient.sound (.zero_add _)
  add_zero := by
    intro a; exact Quotient.inductionOn (s := rawLHSSetoid P α) a fun _ =>
      Quotient.sound (.trans (.add_comm _ _) (.zero_add _))
  add_comm := by
    intro a b; exact Quotient.inductionOn₂ (s₁ := rawLHSSetoid P α) (s₂ := rawLHSSetoid P α) a b
      fun _ _ => Quotient.sound (.add_comm _ _)
/-- Structural induction principle for `LHSSeq P α` generated by `0`, `inp`, `nest`, and `+`. -/
theorem LHSSeq.induction_on {P : Type u} {α : Type v} {motive : LHSSeq P α → Prop}
    (Δ : LHSSeq P α) (zero : motive 0) (inp : ∀ A, motive (.inp A))
    (nest : ∀ x Δ, motive Δ → motive (.nest x Δ))
    (add : ∀ Δ₁ Δ₂, motive Δ₁ → motive Δ₂ → motive (Δ₁ + Δ₂)) : motive Δ := by
  refine Quotient.inductionOn (s := rawLHSSetoid P α) Δ fun d => ?_
  induction d with
  | zero => exact zero
  | inp A => exact inp A | nest x _ ih => exact nest x _ ih | add _ _ h₁ h₂ => exact add _ _ h₁ h₂
private def rawLHSFold {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) : RawLHS P α → M
  | .zero => 0 | .inp A => fi A | .nest x d => fn x (Quotient.mk (rawLHSSetoid P α) d)
  | .add d₁ d₂ => rawLHSFold fi fn d₁ + rawLHSFold fi fn d₂
private theorem rawLHSFold_congr {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) {d₁ d₂ : RawLHS P α}
    (h : RawLHSEquiv d₁ d₂) : rawLHSFold fi fn d₁ = rawLHSFold fi fn d₂ := by
  induction h with
  | refl => rfl | symm _ ih => exact ih.symm | trans _ _ h₁ h₂ => exact h₁.trans h₂
  | add_assoc _ _ _ => exact add_assoc _ _ _ | add_comm _ _ => exact add_comm _ _
  | zero_add _ => exact zero_add _ | nest_congr x h' => exact congrArg (fn x) (Quotient.sound h')
  | add_congr _ _ h₁ h₂ => exact congrArg₂ (· + ·) h₁ h₂
private def lhsSeqFoldFun {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) (Δ : LHSSeq P α) : M :=
  Quotient.liftOn (s := rawLHSSetoid P α) Δ (rawLHSFold fi fn) fun _ _ h => rawLHSFold_congr fi fn h
/-- Additive monoid homomorphism folding `LHSSeq P α` via `fi` on inputs and `fn` on nestings. -/
def LHSSeq.fold {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) : LHSSeq P α →+ M where
  toFun := lhsSeqFoldFun fi fn
  map_zero' := by rfl
  map_add' := by
    intro a b; exact Quotient.inductionOn₂ (s₁ := rawLHSSetoid P α) (s₂ := rawLHSSetoid P α) a b
      fun _ _ => rfl
@[simp] theorem LHSSeq.fold_inp {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) (A : Formula P α) :
    LHSSeq.fold fi fn (.inp A) = fi A := Eq.trans rfl rfl
@[simp] theorem LHSSeq.fold_nest {P : Type u} {α : Type v} {M : Type*} [AddCommMonoid M]
    (fi : Formula P α → M) (fn : ModalChar α → LHSSeq P α → M) (x : ModalChar α)
    (Δ : LHSSeq P α) : LHSSeq.fold fi fn (.nest x Δ) = fn x Δ :=
  Quotient.inductionOn (s := rawLHSSetoid P α) Δ fun _ => Eq.trans rfl rfl
end Papers.arxiv_2210_17139
end
@[expose] public section
namespace Papers.arxiv_2210_17139
/-- Full nested sequent $\Sigma$, containing an LHS-sequent at every node and a unique output
formula $A^\circ$ along a spine from the root. -/
inductive FullSeq (P α : Type*) : Type _
  | here (lhs : LHSSeq P α) (out : Formula P α)
  | step (lhs : LHSSeq P α) (x : ModalChar α) (sub : FullSeq P α)
/-- Full nested sequent $A^\circ$ consisting solely of a single output formula at the root. -/
def FullSeq.ofFormula {P α : Type*} (A : Formula P α) : FullSeq P α := .here 0 A
/-- Output pruning $\Sigma^\downarrow$ deleting the unique output formula to an LHS-sequent. -/
def FullSeq.prune {P α : Type*} : FullSeq P α → LHSSeq P α
  | .here Δ _ => Δ | .step Δ x S => Δ + .nest x S.prune
@[simp] theorem FullSeq.prune_here {P α : Type*} (Δ : LHSSeq P α) (A : Formula P α) :
    (FullSeq.here Δ A).prune = Δ := rfl
@[simp] theorem FullSeq.prune_step {P α : Type*} (Δ : LHSSeq P α) (x : ModalChar α)
    (S : FullSeq P α) : (FullSeq.step Δ x S).prune = Δ + .nest x S.prune := rfl
/-- Single-hole context inside an LHS-sequent. -/
inductive LHSCtx (P α : Type*) : Type _
  | hole (lhs : LHSSeq P α) | step (lhs : LHSSeq P α) (x : ModalChar α) (sub : LHSCtx P α)
/-- Fill the hole of an `LHSCtx` with an LHS-sequent $\Delta$. -/
def LHSCtx.fill {P α : Type*} : LHSCtx P α → LHSSeq P α → LHSSeq P α
  | .hole Δ₀, Δ => Δ₀ + Δ | .step Δ₀ x C, Δ => Δ₀ + .nest x (C.fill Δ)
/-- Single-hole output context $\Sigma\{\ \}$, expecting an RHS/full sequent at its hole. -/
inductive OutputCtx (P α : Type*) : Type _
  | hole (lhs : LHSSeq P α) | step (lhs : LHSSeq P α) (x : ModalChar α) (sub : OutputCtx P α)
/-- Fill an output context $\Sigma\{\ \}$ with a full nested sequent $\Sigma'$. -/
def OutputCtx.fillFull {P α : Type*} : OutputCtx P α → FullSeq P α → FullSeq P α
  | .hole Δ₀, .here Δ A => .here (Δ₀ + Δ) A | .hole Δ₀, .step Δ x S => .step (Δ₀ + Δ) x S
  | .step Δ₀ x C, S => .step Δ₀ x (C.fillFull S)
/-- Fill an output context $\Sigma\{\ \}$ with $\Delta$ and output formula $A^\circ$. -/
def OutputCtx.fillOut {P α : Type*} (C : OutputCtx P α) (Δ : LHSSeq P α)
    (A : Formula P α) : FullSeq P α := C.fillFull (.here Δ A)
/-- Fill an output context $\Sigma\{\ \}$ with an LHS-sequent $\Delta$. -/
def OutputCtx.fillLHS {P α : Type*} : OutputCtx P α → LHSSeq P α → LHSSeq P α
  | .hole Δ₀, Δ => Δ₀ + Δ | .step Δ₀ x C, Δ => Δ₀ + .nest x (C.fillLHS Δ)
/-- View an `LHSCtx` as an `OutputCtx`. -/
def LHSCtx.toOutputCtx {P α : Type*} : LHSCtx P α → OutputCtx P α
  | .hole Δ₀ => .hole Δ₀ | .step Δ₀ x C => .step Δ₀ x C.toOutputCtx
@[simp] theorem LHSCtx.toOutputCtx_hole {P α : Type*} (Δ₀ : LHSSeq P α) :
    (LHSCtx.hole Δ₀).toOutputCtx = .hole Δ₀ := rfl
@[simp] theorem LHSCtx.toOutputCtx_step {P α : Type*} (Δ₀ : LHSSeq P α) (x : ModalChar α)
    (C : LHSCtx P α) :
    (LHSCtx.step Δ₀ x C).toOutputCtx = .step Δ₀ x C.toOutputCtx := rfl
@[simp] theorem LHSCtx.fillLHS_toOutputCtx {P α : Type*} (C : LHSCtx P α) (Δ : LHSSeq P α) :
    C.toOutputCtx.fillLHS Δ = C.fill Δ := by
  induction C <;> simp [LHSCtx.toOutputCtx, OutputCtx.fillLHS, LHSCtx.fill, *]
@[simp] theorem OutputCtx.prune_fillFull {P α : Type*} (C : OutputCtx P α) (S : FullSeq P α) :
    (C.fillFull S).prune = C.fillLHS S.prune := by
  induction C with
  | hole Δ₀ => cases S <;> simp [OutputCtx.fillFull, OutputCtx.fillLHS, add_assoc]
  | step Δ₀ x C ih => simp [OutputCtx.fillFull, OutputCtx.fillLHS, ih]
/-- Single-hole input context $\Sigma\{\ \}$ expecting an LHS-sequent at its hole. -/
inductive InputCtx (P α : Type*) : Type _
  | onSpineOut (lhs : LHSSeq P α) (out : Formula P α)
  | onSpineStep (lhs : LHSSeq P α) (x : ModalChar α) (sub : FullSeq P α)
  | offSpineOut (lhs : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α) (out : Formula P α)
  | offSpineStep (lhs : LHSSeq P α) (y : ModalChar α) (lctx : LHSCtx P α)
      (x : ModalChar α) (sub : FullSeq P α)
  | deeper (lhs : LHSSeq P α) (x : ModalChar α) (sub : InputCtx P α)
/-- Fill an input context $\Sigma\{\ \}$ with an LHS-sequent $\Delta$. -/
def InputCtx.fill {P α : Type*} : InputCtx P α → LHSSeq P α → FullSeq P α
  | .onSpineOut Δ₀ C_out, Δ => .here (Δ₀ + Δ) C_out
  | .onSpineStep Δ₀ x S, Δ => .step (Δ₀ + Δ) x S
  | .offSpineOut Δ₀ y lctx C_out, Δ => .here (Δ₀ + .nest y (lctx.fill Δ)) C_out
  | .offSpineStep Δ₀ y lctx x S, Δ => .step (Δ₀ + .nest y (lctx.fill Δ)) x S
  | .deeper Δ₀ x sub, Δ => .step Δ₀ x (sub.fill Δ)
/-- Output pruning $\Sigma^\downarrow\{\ \}$ of an input context. -/
def InputCtx.prune {P α : Type*} : InputCtx P α → OutputCtx P α
  | .onSpineOut Δ₀ _ => .hole Δ₀ | .onSpineStep Δ₀ x S => .hole (Δ₀ + .nest x S.prune)
  | .offSpineOut Δ₀ y lctx _ => .step Δ₀ y lctx.toOutputCtx
  | .offSpineStep Δ₀ y lctx x S => .step (Δ₀ + .nest x S.prune) y lctx.toOutputCtx
  | .deeper Δ₀ x sub => .step Δ₀ x sub.prune
/-- Output pruning commutes with context filling. -/
@[simp] theorem InputCtx.prune_fill {P α : Type*} (C : InputCtx P α) (Δ : LHSSeq P α) :
    (C.fill Δ).prune = C.prune.fillLHS Δ := by
  induction C <;> simp [InputCtx.fill, InputCtx.prune, OutputCtx.fillLHS, add_right_comm, *]
/-- Polarized formula $A^\bullet$ (input) or $A^\circ$ (output). -/
inductive PolarizedFormula (P α : Type*) : Type _
  | inp (A : Formula P α) | outp (A : Formula P α)
  deriving DecidableEq, Repr
/-- Unrestricted polarized nested tree witnessing output-formula counts on ill-typed fillings. -/
inductive PolarizedSeq (P α : Type*) : Type _
  | emp | form (F : PolarizedFormula P α) | nest (x : ModalChar α) (sub : PolarizedSeq P α)
  | comma (S₁ S₂ : PolarizedSeq P α)
/-- Number of output-polarity formulas $A^\circ$ occurring in a `PolarizedSeq`. -/
def PolarizedSeq.outCount {P α : Type*} : PolarizedSeq P α → ℕ
  | .emp | .form (.inp _) => 0 | .form (.outp _) => 1
  | .nest _ S => S.outCount | .comma S₁ S₂ => S₁.outCount + S₂.outCount
/-- Ill-typed fillings yield $0$ or $2$ output formulas. -/
theorem example3_illTyped_outCounts {P α : Type*} (p q r : P) (a b c : α) :
    (PolarizedSeq.comma (.form (.inp (.atom p))) (.nest (.fwd a)
      (.comma (.form (.inp ((Formula.atom q).dia (.fwd a)))) (.comma (.form (.inp .bot))
        (.nest (.fwd a) (.form (.inp ((Formula.atom q).imp (.atom r))))))))).outCount = 0 ∧
    (PolarizedSeq.comma (.form (.inp (.atom p))) (.nest (.bwd c)
      (.comma (.form (.outp ((Formula.atom q).dia (.fwd a)))) (.comma (.form (.inp .bot))
        (.nest (.fwd b) (.form (.outp ((Formula.atom q).imp (.atom r))))))))).outCount = 2 :=
  ⟨rfl, rfl⟩
/-- Well-typed context fillings produce well-formed full nested sequents. -/
theorem example3_wellTyped_fills {P α : Type*} (p q r : P) (a b c : α) :
    (OutputCtx.step (.inp (.atom p)) (.fwd a) (.hole (.inp ((Formula.atom q).dia (.fwd a))))
      ).fillFull (.step (.inp .bot) (.fwd b) (.here 0 ((Formula.atom q).imp (.atom r)))) =
    FullSeq.step (.inp (.atom p)) (.fwd a) (.step (.inp ((Formula.atom q).dia (.fwd a)) + .inp .bot)
      (.fwd b) (.here 0 ((Formula.atom q).imp (.atom r)))) ∧
    (InputCtx.deeper (.inp (.atom p)) (.bwd c) (.onSpineOut 0 ((Formula.atom q).dia (.fwd a)))
      ).fill (.inp .bot + .nest (.fwd a) (.inp ((Formula.atom q).imp (.atom r)))) =
    FullSeq.step (.inp (.atom p)) (.bwd c)
      (.here (.inp .bot + .nest (.fwd a) (.inp ((Formula.atom q).imp (.atom r))))
        ((Formula.atom q).dia (.fwd a))) := ⟨rfl, by simp [InputCtx.fill]⟩

/-- A multiset $\mathcal{R}$ of relational atoms forms a finite directed tree rooted at $r$. -/
inductive IsRelTree {L α : Type*} (r : L) : Multiset (RelAtom L α) → Prop
  | empty : IsRelTree r 0
  | addLeaf {R : Multiset (RelAtom L α)} {w u : L} {x : ModalChar α} :
      IsRelTree r R → w ∈ insert r (labelsRel R) → u ∉ insert r (labelsRel R) →
      IsRelTree r (⟨w, x, u⟩ ::ₘ R)
/-- The root of a directed relational tree has no incoming edges. -/
theorem IsRelTree.root_not_tgt {L α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) : ∀ a ∈ R, a.tgt ≠ r := by
  induction h with
  | empty => intro _ ha; simp at ha
  | addLeaf _ _ hu ih =>
    intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact fun heq => hu (heq ▸ Set.mem_insert _ _)
    · exact ih a ha
/-- If a directed relational tree at $r$ is nonempty, then $r \in \mathrm{Lab}(\mathcal{R})$. -/
theorem IsRelTree.root_mem_of_ne_zero {L α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) (hne : R ≠ 0) : r ∈ labelsRel R := by
  induction h with
  | empty => exact absurd rfl hne
  | @addLeaf R' w _ _ _ hw _ ih =>
    by_cases hR' : R' = 0
    · subst hR'; rcases (by simpa using hw : w = r) with rfl; rw [labelsRel_cons]; simp
    · simp [ih hR']
/-- Union of two directed trees at root $v$ with disjoint non-root labels is a tree at $v$. -/
theorem IsRelTree.add_disjoint {L α : Type*} {v : L} {R₁ R₂ : Multiset (RelAtom L α)}
    (h₁ : IsRelTree v R₁) (h₂ : IsRelTree v R₂)
    (hd : Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v})) : IsRelTree v (R₁ + R₂) := by
  induction h₂ with
  | empty => simpa using h₁
  | @addLeaf R₂' w u x _ hw hu ih =>
    have hw' : w ∈ insert v (labelsRel (R₁ + R₂')) := (Set.mem_insert_iff.mp hw).elim
      (· ▸ Set.mem_insert _ _) fun hwR₂ => Set.mem_insert_of_mem _ (by simp [hwR₂])
    have hu' : u ∉ insert v (labelsRel (R₁ + R₂')) := fun hm => (Set.mem_insert_iff.mp hm).elim
      (hu ∘ (· ▸ Set.mem_insert _ _)) fun huR => (labelsRel_add _ _ ▸ huR).elim
        (fun h => Set.disjoint_left.mp hd ⟨h, fun e => hu (e ▸ Set.mem_insert _ _)⟩
          ⟨by simp, fun e => hu (e ▸ Set.mem_insert _ _)⟩) (hu ∘ Set.mem_insert_of_mem _)
    simpa [Multiset.add_cons] using IsRelTree.addLeaf (ih <| Set.disjoint_left.mpr fun z hz₁ hz₂ =>
      Set.disjoint_left.mp hd hz₁ ⟨by simp [hz₂.1], hz₂.2⟩) hw' hu'
/-- Attaching a fresh parent root $v$ above a directed tree at $z$ produces a tree at $v$. -/
theorem IsRelTree.cons_root {L α : Type*} {v z : L} {x : ModalChar α}
    {R : Multiset (RelAtom L α)} (h : IsRelTree z R) (hzv : z ≠ v) (hv : v ∉ labelsRel R) :
    IsRelTree v (⟨v, x, z⟩ ::ₘ R) := by
  induction h with
  | empty => exact .addLeaf .empty (Set.mem_insert _ _) (by simp [hzv])
  | @addLeaf R' w u y _ hw hu ih =>
    rw [Multiset.cons_swap]; refine .addLeaf (ih fun hm => hv (by simp [hm]))
      (by rcases Set.mem_insert_iff.mp hw with rfl | hwR' <;> simp [*]) fun hm => ?_
    rcases (by simpa [or_assoc] using hm : u = v ∨ u = z ∨ u ∈ labelsRel R') with rfl | rfl | hm
    exacts [hv (by simp), hu (Set.mem_insert _ _), hu (Set.mem_insert_of_mem _ hm)]
/-- Every directed relational tree rooted at $r$ is a relational forest. -/
theorem IsRelTree.isRelForest {L α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) : IsRelForest R := by
  induction h with
  | empty => exact .empty
  | addLeaf _ hw hu ih =>
    exact .add_leaf_tgt ih (fun m => hu (Set.mem_insert_of_mem _ m)) fun e => hu (e ▸ hw)
private theorem IsRelTree.nodup {L α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) : R.Nodup := by
  induction h with
  | empty => exact Multiset.nodup_zero
  | addLeaf _ _ hu' ih =>
    exact Multiset.nodup_cons.mpr ⟨fun hm => hu' (Set.mem_insert_of_mem _ ⟨_, hm, Or.inr rfl⟩), ih⟩
private theorem IsRelTree.exists_tgt {L α : Type*} {r u : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) (hu : u ∈ labelsRel R) (hne : u ≠ r) : ∃ b ∈ R, b.tgt = u := by
  induction h with
  | empty => simp at hu
  | @addLeaf R' w u' x _ hw' _ ih =>
    rcases (by simpa [or_assoc] using hu : u = w ∨ u = u' ∨ u ∈ labelsRel R') with rfl | rfl | hm
    · exact (Set.mem_insert_iff.mp hw').elim (absurd · hne) fun hwR' =>
        let ⟨b, hb, ht⟩ := ih hwR'; ⟨b, Multiset.mem_cons_of_mem hb, ht⟩
    · exact ⟨⟨w, x, u⟩, Multiset.mem_cons_self _ _, rfl⟩
    · exact let ⟨b, hb, ht⟩ := ih hm; ⟨b, Multiset.mem_cons_of_mem hb, ht⟩
private theorem IsRelTree.eq_of_tgt_eq {L α : Type*} {r : L} {R : Multiset (RelAtom L α)}
    (h : IsRelTree r R) {a₁ a₂ : RelAtom L α} (h₁ : a₁ ∈ R) (h₂ : a₂ ∈ R) (ht : a₁.tgt = a₂.tgt) :
    a₁ = a₂ := by
  induction h with
  | empty => simp at h₁
  | @addLeaf R' _ u _ _ _ hu' ih =>
    rcases Multiset.mem_cons.mp h₁ with rfl | h₁' <;> rcases Multiset.mem_cons.mp h₂ with rfl | h₂'
    exacts [rfl, absurd (Set.mem_insert_of_mem _ (⟨a₂, h₂', Or.inr ht⟩ : u ∈ labelsRel R')) hu',
      absurd (Set.mem_insert_of_mem _ (⟨a₁, h₁', Or.inr ht.symm⟩ : u ∈ labelsRel R')) hu',
      ih h₁' h₂']
private theorem IsRelTree.sub_of_edges_sub {L α : Type*} {r : L} {R₁ R₂ : Multiset (RelAtom L α)}
    (h₁ : IsRelTree r R₁) (h₂ : IsRelTree r R₂)
    (he : (propGraph R₁).edges ⊆ (propGraph R₂).edges) : ∀ a ∈ R₁, a ∈ R₂ := by
  induction h₁ with
  | empty => intro _ ha; simp at ha
  | @addLeaf R₁' w u x h₁' hw₁ hu₁ ih =>
    have ih' := ih fun e hm => he (by rw [propGraph_cons]; exact Or.inr hm)
    intro a ha; rcases Multiset.mem_cons.mp ha with rfl | ha'
    · rcases he (show (w, x, u) ∈ _ by rw [propGraph_cons]; simp) with ⟨c, hc, hcf | hcb⟩
      · rcases Prod.mk.inj hcf with ⟨rfl, e2⟩; rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩; exact hc
      · exfalso; rcases Prod.mk.inj hcb with ⟨hct, e2⟩; rcases Prod.mk.inj e2 with ⟨_, hcs⟩
        by_cases hwr : w = r
        · exact h₂.root_not_tgt c hc (hct.symm.trans hwr)
        · rcases h₁'.exists_tgt ((Set.mem_insert_iff.mp hw₁).resolve_left hwr) hwr with ⟨b, hb, hbt⟩
          have hub : u = b.src := hcs.trans (congrArg RelAtom.src
            (h₂.eq_of_tgt_eq (ih' b hb) hc (hbt.trans hct)).symm)
          exact hu₁ (Set.mem_insert_of_mem _ (⟨b, hb, Or.inl hub⟩ : u ∈ labelsRel R₁'))
    · exact ih' a ha'
/-- Two directed relational trees at root $r$ with identical propagation-graph edges are equal. -/
theorem IsRelTree.eq_of_propGraph_edges {L α : Type*} {r : L}
    {R₁ R₂ : Multiset (RelAtom L α)} (h₁ : IsRelTree r R₁) (h₂ : IsRelTree r R₂)
    (he : (propGraph R₁).edges = (propGraph R₂).edges) : R₁ = R₂ :=
  (Multiset.Nodup.ext h₁.nodup h₂.nodup).mpr fun a =>
    ⟨h₁.sub_of_edges_sub h₂ he.subset a, h₂.sub_of_edges_sub h₁ he.symm.subset a⟩
/-- A labeled sequent $\Lambda$ is a labeled tree sequent rooted at $r$. -/
def IsLabeledTreeSeq {L P α : Type*} (r : L) (Λ : LabeledSequent L P α) : Prop :=
  IsRelTree r Λ.rels ∧ Λ.labels ⊆ insert r (labelsRel Λ.rels)
/-- Extract the relational tree witness from `IsLabeledTreeSeq`. -/
theorem IsLabeledTreeSeq.relTree {L P α : Type*} {r : L} {Λ : LabeledSequent L P α}
    (h : IsLabeledTreeSeq r Λ) : IsRelTree r Λ.rels := h.1
/-- Extract the label inclusion bound from `IsLabeledTreeSeq`. -/
theorem IsLabeledTreeSeq.labels_sub {L P α : Type*} {r : L} {Λ : LabeledSequent L P α}
    (h : IsLabeledTreeSeq r Λ) : Λ.labels ⊆ insert r (labelsRel Λ.rels) := h.2
/-- For any labeled tree sequent rooted at $r$, `Λ.labels = insert r (labelsRel Λ.rels)`. -/
theorem IsLabeledTreeSeq.labels_eq {L P α : Type*} {r : L} {Λ : LabeledSequent L P α}
    (h : IsLabeledTreeSeq r Λ) : Λ.labels = insert r (labelsRel Λ.rels) := by
  refine Set.Subset.antisymm h.labels_sub fun z hz => ?_
  rcases Set.mem_insert_iff.mp hz with rfl | hzR
  · by_cases hR : Λ.rels = 0
    · exact (by simpa [hR] using h.labels_sub (Or.inr rfl) : Λ.conclLabel = z) ▸ Or.inr rfl
    · exact Or.inl (Or.inl (h.relTree.root_mem_of_ne_zero hR))
  · exact Or.inl (Or.inl hzR)
/-- Relational translation matching $\Delta$ at root $v$ with $(\mathcal{R}, \Gamma)$. -/
inductive RelatesLHSTree {L P α : Type*} :
    L → LHSSeq P α → Multiset (RelAtom L α) → Multiset (LabeledFormula L P α) → Prop
  | zero (v : L) : RelatesLHSTree v 0 0 0
  | inp (v : L) (A : Formula P α) : RelatesLHSTree v (.inp A) 0 {⟨v, A⟩}
  | add {v Δ₁ Δ₂ R₁ R₂ Γ₁ Γ₂} : RelatesLHSTree v Δ₁ R₁ Γ₁ → RelatesLHSTree v Δ₂ R₂ Γ₂ →
      Disjoint (labelsRel R₁ \ {v}) (labelsRel R₂ \ {v}) →
      RelatesLHSTree v (Δ₁ + Δ₂) (R₁ + R₂) (Γ₁ + Γ₂)
  | nest {v z x Δ R Γ} : z ≠ v → v ∉ labelsRel R → RelatesLHSTree z Δ R Γ →
      RelatesLHSTree v (.nest x Δ) (⟨v, x, z⟩ ::ₘ R) Γ
/-- Relational translation matching a full nested sequent $\Sigma$ at root $v$ with $\Lambda$. -/
inductive RelatesNestedTree {L P α : Type*} : L → FullSeq P α → LabeledSequent L P α → Prop
  | here {v Δ A R Γ} : RelatesLHSTree v Δ R Γ → RelatesNestedTree v (.here Δ A) ⟨R, Γ, v, A⟩
  | step {v z u Δ x S R₁ R₂ Γ₁ Γ₂ A} :
      RelatesLHSTree v Δ R₁ Γ₁ → RelatesNestedTree z S ⟨R₂, Γ₂, u, A⟩ →
      z ≠ v → v ∉ labelsRel R₂ → Disjoint (labelsRel R₁ \ {v}) (insert z (labelsRel R₂)) →
      RelatesNestedTree v (.step Δ x S) ⟨⟨v, x, z⟩ ::ₘ (R₁ + R₂), Γ₁ + Γ₂, u, A⟩
/-- Every `RelatesLHSTree` witness is a directed tree with labels in `insert v (labelsRel R)`. -/
theorem RelatesLHSTree.relTree_and_labels {L P α : Type*} {v : L} {Δ : LHSSeq P α}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) : IsRelTree v R ∧ labelsCtx Γ ⊆ insert v (labelsRel R) := by
  induction h with
  | zero => simp [IsRelTree.empty]
  | inp v A => refine ⟨.empty, fun w ⟨lf, hlf, hw⟩ => ?_⟩
               rcases (by simpa using hlf : lf = ⟨v, A⟩) with rfl; simp [hw]
  | add _ _ hd ih₁ ih₂ =>
    refine ⟨ih₁.1.add_disjoint ih₂.1 hd, fun w hw => ?_⟩
    rcases (labelsCtx_add _ _ ▸ hw) with h₁ | h₂
    · rcases Set.mem_insert_iff.mp (ih₁.2 h₁) with rfl | hm <;> simp [*]
    · rcases Set.mem_insert_iff.mp (ih₂.2 h₂) with rfl | hm <;> simp [*]
  | nest hzv hvR _ ih =>
    refine ⟨ih.1.cons_root hzv hvR, fun w hw => ?_⟩
    rcases Set.mem_insert_iff.mp (ih.2 hw) with rfl | hm <;> simp [*]
/-- Every labeled sequent related to $\Sigma$ at root $v$ is a labeled tree sequent at $v$. -/
theorem RelatesNestedTree.isLabeledTreeSeq {L P α : Type*} {v : L} {S : FullSeq P α}
    {Λ : LabeledSequent L P α} (h : RelatesNestedTree v S Λ) : IsLabeledTreeSeq v Λ := by
  induction h with
  | here hL => rcases hL.relTree_and_labels with ⟨hT, hΓ⟩
               exact ⟨hT, fun w hw => hw.elim (fun h => h.elim (Set.mem_insert_of_mem _) (hΓ ·))
                 fun h => h ▸ Set.mem_insert _ _⟩
  | @step u z q Δ x S R₁ R₂ Γ₁ Γ₂ A hL _ hzv hvR₂ hd ih =>
    rcases hL.relTree_and_labels with ⟨hT₁, hΓ₁⟩
    have hd' : Disjoint (labelsRel R₁ \ {u}) (labelsRel (⟨u, x, z⟩ ::ₘ R₂) \ {u}) :=
      Set.disjoint_left.mpr fun w hw₁ ⟨hwc, hwne⟩ => Set.disjoint_left.mp hd hw₁ <| by
        rcases (by simpa [or_assoc] using hwc : w = u ∨ w = z ∨ w ∈ labelsRel R₂) with
          rfl | rfl | hw₂
        · exact False.elim (hwne rfl)
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ hw₂
    refine ⟨by simpa [Multiset.add_cons] using hT₁.add_disjoint (ih.relTree.cons_root hzv hvR₂) hd',
      fun w hw => ?_⟩
    rcases hw with (hwR | hwΓ) | rfl
    · exact Set.mem_insert_of_mem _ hwR
    · rcases (labelsCtx_add _ _ ▸ hwΓ) with h₁ | h₂
      · rcases Set.mem_insert_iff.mp (hΓ₁ h₁) with rfl | hm <;> simp [*]
      · rcases Set.mem_insert_iff.mp (ih.labels_sub (Or.inl (Or.inr h₂))) with rfl | hm <;> simp [*]
    · rcases Set.mem_insert_iff.mp (ih.labels_sub (Or.inr rfl)) with rfl | hm <;> simp [*]
/-- Propagation graph $(V, E, L)$ of a nested sequent. -/
@[ext] structure NestedPropGraph (L P α : Type*) where
  /-- Set of vertex labels $V$. -/ verts : Set L
  /-- Set of directed character-labeled edges $E$. -/ edges : Set (L × ModalChar α × L)
  /-- Set of polarized formula assignments $L$. -/ formAssign : Set (L × PolarizedFormula P α)
/-- Propagation graph relation $PG_u(\Delta) = (V, E, L)$ for LHS-sequents. -/
inductive IsLHSPropGraph {L P α : Type*} : L → LHSSeq P α → NestedPropGraph L P α → Prop
  | emp (u : L) : IsLHSPropGraph u 0 ⟨∅, ∅, ∅⟩
  | inp (u : L) (A : Formula P α) : IsLHSPropGraph u (.inp A) ⟨{u}, ∅, {(u, .inp A)}⟩
  | comma {u Δ₁ Δ₂ G₁ G₂} : IsLHSPropGraph u Δ₁ G₁ → IsLHSPropGraph u Δ₂ G₂ →
      Disjoint (G₁.verts \ {u}) (G₂.verts \ {u}) →
      IsLHSPropGraph u (Δ₁ + Δ₂)
        ⟨G₁.verts ∪ G₂.verts, G₁.edges ∪ G₂.edges, G₁.formAssign ∪ G₂.formAssign⟩
  | nest {u v x Δ G} : v ≠ u → u ∉ G.verts → IsLHSPropGraph v Δ G →
      IsLHSPropGraph u (.nest x Δ)
        ⟨G.verts ∪ {u, v}, G.edges ∪ {(u, x, v), (v, x.conv, u)}, G.formAssign⟩
/-- Propagation graph relation $PG_w(\Sigma) = (V, E, L)$ for full nested sequents. -/
inductive IsNestedPropGraph {L P α : Type*} : L → FullSeq P α → NestedPropGraph L P α → Prop
  | here {u Δ A G} : IsLHSPropGraph u Δ G →
      IsNestedPropGraph u (.here Δ A) ⟨G.verts ∪ {u}, G.edges, G.formAssign ∪ {(u, .outp A)}⟩
  | step {u v Δ x S G₁ G₂} : IsLHSPropGraph u Δ G₁ → IsNestedPropGraph v S G₂ →
      v ≠ u → u ∉ G₂.verts → Disjoint (G₁.verts \ {u}) G₂.verts →
      IsNestedPropGraph u (.step Δ x S) ⟨G₁.verts ∪ G₂.verts ∪ {u, v},
        G₁.edges ∪ G₂.edges ∪ {(u, x, v), (v, x.conv, u)}, G₁.formAssign ∪ G₂.formAssign⟩
/-- Coupled propagation-graph witness placing output formula $B^\circ$ at vertex $w$ of $\Delta$. -/
inductive PlaceOutAt {L P α : Type*} (B : Formula P α) :
    L → L → LHSSeq P α → FullSeq P α → NestedPropGraph L P α → Prop
  | here {r Δ G} : IsLHSPropGraph r Δ G →
      PlaceOutAt B r r Δ (.here Δ B) ⟨G.verts ∪ {r}, G.edges, G.formAssign⟩
  | step {r v w Δ₁ Δ₂ y S₂ G₁ G₂} : IsLHSPropGraph r Δ₁ G₁ → PlaceOutAt B v w Δ₂ S₂ G₂ →
      v ≠ r → r ∉ G₂.verts → Disjoint (G₁.verts \ {r}) G₂.verts →
      PlaceOutAt B r w (Δ₁ + .nest y Δ₂) (.step Δ₁ y S₂) ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
        G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩
/-- Coupled propagation-graph witness adding input formula $A^\bullet$ at vertex $u$ of $\Delta$. -/
inductive AddInpLHS {L P α : Type*} (A : Formula P α) :
    L → L → LHSSeq P α → LHSSeq P α → NestedPropGraph L P α → Prop
  | here {r Δ G} : IsLHSPropGraph r Δ G → AddInpLHS A r r Δ (Δ + .inp A) G
  | step {r v u Δ₂ Δ₁ Δ₁' y G₂ G₁} : IsLHSPropGraph r Δ₂ G₂ → AddInpLHS A v u Δ₁ Δ₁' G₁ →
      v ≠ r → r ∉ G₁.verts → Disjoint (G₂.verts \ {r}) (G₁.verts ∪ {v}) →
      AddInpLHS A r u (Δ₂ + .nest y Δ₁) (Δ₂ + .nest y Δ₁') ⟨G₂.verts ∪ (G₁.verts ∪ {r, v}),
        G₂.edges ∪ (G₁.edges ∪ {(r, y, v), (v, y.conv, r)}), G₂.formAssign ∪ G₁.formAssign⟩
/-- Coupled propagation-graph witness adding input formula $A^\bullet$ at vertex $u$ of $\Sigma$. -/
inductive AddInpAt {L P α : Type*} (A : Formula P α) :
    L → L → FullSeq P α → FullSeq P α → NestedPropGraph L P α → Prop
  | inHere {r u Δ Δ' C G} : AddInpLHS A r u Δ Δ' G → AddInpAt A r u (.here Δ C) (.here Δ' C)
      ⟨G.verts ∪ {r}, G.edges, G.formAssign ∪ {(r, .outp C)}⟩
  | inStepLHS {r v u Δ Δ' y S G₁ G₂} : AddInpLHS A r u Δ Δ' G₁ → IsNestedPropGraph v S G₂ →
      v ≠ r → r ∉ G₂.verts → Disjoint (G₁.verts \ {r}) G₂.verts →
      AddInpAt A r u (.step Δ y S) (.step Δ' y S) ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
        G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩
  | inStepSub {r v u Δ y S S' G₁ G₂} : IsLHSPropGraph r Δ G₁ → AddInpAt A v u S S' G₂ →
      v ≠ r → r ∉ G₂.verts → Disjoint (G₁.verts \ {r}) G₂.verts →
      AddInpAt A r u (.step Δ y S) (.step Δ y S') ⟨G₁.verts ∪ G₂.verts ∪ {r, v},
        G₁.edges ∪ G₂.edges ∪ {(r, y, v), (v, y.conv, r)}, G₁.formAssign ∪ G₂.formAssign⟩
/-- Height-indexed derivability in $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
inductive NCalcDerivAt {P α : Type*} (𝒜 : Set (AxiomSchema α)) : ℕ → FullSeq P α → Prop
  | id (C : OutputCtx P α) (p : P) : NCalcDerivAt 𝒜 0 (C.fillOut (.inp (.atom p)) (.atom p))
  | botIn (C : InputCtx P α) : NCalcDerivAt 𝒜 0 (C.fill (.inp .bot))
  | andIn {h} (C : InputCtx P α) {A B} :
      NCalcDerivAt 𝒜 h (C.fill (.inp A + .inp B)) → NCalcDerivAt 𝒜 (h + 1) (C.fill (.inp (A.and B)))
  | orOut₁ {h} (C : OutputCtx P α) {A₁} (A₂ : Formula P α) :
      NCalcDerivAt 𝒜 h (C.fillOut 0 A₁) → NCalcDerivAt 𝒜 (h + 1) (C.fillOut 0 (A₁.or A₂))
  | orOut₂ {h} (C : OutputCtx P α) (A₁ : Formula P α) {A₂} :
      NCalcDerivAt 𝒜 h (C.fillOut 0 A₂) → NCalcDerivAt 𝒜 (h + 1) (C.fillOut 0 (A₁.or A₂))
  | orIn {h₁ h₂} (C : InputCtx P α) {A B} : NCalcDerivAt 𝒜 h₁ (C.fill (.inp A)) →
      NCalcDerivAt 𝒜 h₂ (C.fill (.inp B)) → NCalcDerivAt 𝒜 (max h₁ h₂ + 1) (C.fill (.inp (A.or B)))
  | diaIn {h} (C : InputCtx P α) {x A} : NCalcDerivAt 𝒜 h (C.fill (.nest x (.inp A))) →
      NCalcDerivAt 𝒜 (h + 1) (C.fill (.inp (A.dia x)))
  | impOut {h} (C : OutputCtx P α) {A B} :
      NCalcDerivAt 𝒜 h (C.fillOut (.inp A) B) → NCalcDerivAt 𝒜 (h + 1) (C.fillOut 0 (A.imp B))
  | serD {h} (C : InputCtx P α) {x} (hser : AxiomSchema.ser x ∈ 𝒜) :
      NCalcDerivAt 𝒜 h (C.fill (.nest x 0)) → NCalcDerivAt 𝒜 (h + 1) (C.fill 0)
  | impIn {h₁ h₂} (C : InputCtx P α) {A B} :
      NCalcDerivAt 𝒜 h₁ (C.prune.fillOut (.inp (A.imp B)) A) → NCalcDerivAt 𝒜 h₂ (C.fill (.inp B)) →
      NCalcDerivAt 𝒜 (max h₁ h₂ + 1) (C.fill (.inp (A.imp B)))
  | boxOut {h} (C : OutputCtx P α) {x A} :
      NCalcDerivAt 𝒜 h (C.fillFull (.step 0 x (.here 0 A))) →
      NCalcDerivAt 𝒜 (h + 1) (C.fillOut 0 (A.box x))
  | andOut {h₁ h₂} (C : OutputCtx P α) {A B} : NCalcDerivAt 𝒜 h₁ (C.fillOut 0 A) →
      NCalcDerivAt 𝒜 h₂ (C.fillOut 0 B) → NCalcDerivAt 𝒜 (max h₁ h₂ + 1) (C.fillOut 0 (A.and B))
  | propDia {h r w u : ℕ} {Δ S S'} {G : NestedPropGraph ℕ P α} {x A} :
      PlaceOutAt (A.dia x) r w Δ S G → PlaceOutAt A r u Δ S' G →
      HasPropPathInGraph 𝒜 ⟨G.verts, G.edges⟩ x w u → NCalcDerivAt 𝒜 h S' → NCalcDerivAt 𝒜 (h + 1) S
  | propBox {h r w u : ℕ} {S S'} {G : NestedPropGraph ℕ P α} {x A} :
      AddInpAt A r u S S' G → (w, .inp (A.box x)) ∈ G.formAssign →
      HasPropPathInGraph 𝒜 ⟨G.verts, G.edges⟩ x w u → NCalcDerivAt 𝒜 h S' → NCalcDerivAt 𝒜 (h + 1) S
/-- Derivability in $\mathbf{N}^*_\Sigma(\mathcal{A})$ with height at most $h$. -/
def NCalcDerivLe {P α : Type*} (𝒜 : Set (AxiomSchema α)) (h : ℕ) (S : FullSeq P α) : Prop :=
  ∃ h' ≤ h, NCalcDerivAt 𝒜 h' S
/-- Derivability in the nested sequent calculus $\mathbf{N}^*_\Sigma(\mathcal{A})$. -/
def NCalcDeriv {P α : Type*} (𝒜 : Set (AxiomSchema α)) (S : FullSeq P α) : Prop :=
  ∃ h, NCalcDerivAt 𝒜 h S
/-- Formula derivability in $\mathbf{N}^*_\Sigma(\mathcal{A})$ via $A^\circ$. -/
def NCalcFormulaDeriv {P α : Type*} (𝒜 : Set (AxiomSchema α)) (A : Formula P α) : Prop :=
  NCalcDeriv 𝒜 (.ofFormula A)
/-- Directed reachability in a multiset $\mathcal{R}$ of relational atoms. -/
def ReachesIn {L α : Type*} (R : Multiset (RelAtom L α)) : L → L → Prop :=
  Relation.ReflTransGen fun y z => ∃ a ∈ R, a.src = y ∧ a.tgt = z
end Papers.arxiv_2210_17139
end
public section
namespace Papers.arxiv_2210_17139
/-- Any LHS-sequent relates at root $v$ to a directed tree avoiding a finite label set $s$. -/
theorem exists_relatesLHSTree_disjoint {L P α : Type*} [Infinite L] (v : L)
    (Δ : LHSSeq P α) {s : Set L} (hs : s.Finite) :
    ∃ R Γ, RelatesLHSTree v Δ R Γ ∧ Disjoint (labelsRel R \ {v}) s := by
  refine LHSSeq.induction_on (motive := fun Δ => ∀ u : L, ∀ {s : Set L}, s.Finite →
      ∃ R Γ, RelatesLHSTree u Δ R Γ ∧ Disjoint (labelsRel R \ {u}) s) Δ
    (fun u _ _ => ⟨0, 0, .zero u, by simp⟩) (fun A u _ _ => ⟨0, {⟨u, A⟩}, .inp u A, by simp⟩)
    (?_) (?_) v hs
  · intro x Δ ih u s hs; obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (hs.insert u).toFinset
    have hzs : z ∉ insert u s := by simpa using hz
    rcases ih z (hs.insert u) with ⟨R, Γ, hL, hd⟩
    have hzu : z ≠ u := fun h => hzs (h ▸ Set.mem_insert _ _)
    refine ⟨⟨u, x, z⟩ ::ₘ R, Γ,
      .nest hzu (fun m => Set.disjoint_left.mp hd ⟨m, hzu.symm⟩ (by simp)) hL,
      Set.disjoint_left.mpr fun w ⟨hwc, hwu⟩ hws => ?_⟩
    rcases (by simpa [or_assoc] using hwc : w = u ∨ w = z ∨ w ∈ labelsRel R) with rfl | rfl | hwR
    · exact hwu rfl
    · exact hzs (Set.mem_insert_of_mem _ hws)
    · exact (Classical.em (w = z)).elim (fun e => hzs (e ▸ Set.mem_insert_of_mem _ hws))
        fun hwz => Set.disjoint_left.mp hd ⟨hwR, hwz⟩ (Set.mem_insert_of_mem _ hws)
  · intro Δ₁ Δ₂ ih₁ ih₂ u s hs; rcases ih₁ u hs with ⟨R₁, Γ₁, h₁, hd₁⟩
    rcases ih₂ u (hs.union ((labelsRel_finite R₁).sdiff)) with ⟨R₂, Γ₂, h₂, hd₂⟩
    refine ⟨R₁ + R₂, Γ₁ + Γ₂,
      .add h₁ h₂ (Set.disjoint_left.mpr fun w a b => Set.disjoint_left.mp hd₂ b (Or.inr a)),
      Set.disjoint_left.mpr fun w hw hws => ?_⟩
    rw [labelsRel_add, Set.union_sdiff_distrib] at hw
    exact hw.elim (Set.disjoint_left.mp hd₁ · hws) (Set.disjoint_left.mp hd₂ · (Or.inl hws))
private theorem exists_relatesNestedTree_disjoint {L P α : Type*} [Infinite L] (v : L)
    (S : FullSeq P α) {s : Set L} (hs : s.Finite) :
    ∃ Λ : LabeledSequent L P α, RelatesNestedTree v S Λ ∧ Disjoint (labelsRel Λ.rels \ {v}) s := by
  induction S generalizing v s with
  | here Δ A => rcases exists_relatesLHSTree_disjoint v Δ hs with ⟨R, Γ, hL, hd⟩
                exact ⟨⟨R, Γ, v, A⟩, .here hL, hd⟩
  | step Δ x S₂ ih =>
    rcases exists_relatesLHSTree_disjoint v Δ hs with ⟨R₁, Γ₁, hL₁, hd₁⟩
    have hfin : (insert v (s ∪ (labelsRel R₁ \ {v}))).Finite :=
      (hs.union ((labelsRel_finite R₁).sdiff)).insert v
    obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset hfin.toFinset
    have hzs : z ∉ insert v (s ∪ (labelsRel R₁ \ {v})) := by simpa using hz
    rcases ih z hfin with ⟨⟨R₂, Γ₂, q, A⟩, hN₂, hd₂⟩
    have hzv : z ≠ v := fun h => hzs (h ▸ Set.mem_insert _ _)
    have hd₁₂ : Disjoint (labelsRel R₁ \ {v}) (insert z (labelsRel R₂)) :=
      Set.disjoint_left.mpr fun w hw₁ hw₂ => (Set.mem_insert_iff.mp hw₂).elim
        (fun h => hzs (h ▸ Set.mem_insert_of_mem _ (Or.inr hw₁))) fun hwR₂ =>
          (Classical.em (w = z)).elim (fun e => hzs (e ▸ Set.mem_insert_of_mem _ (Or.inr hw₁)))
            fun hwz => Set.disjoint_left.mp hd₂ ⟨hwR₂, hwz⟩ (Set.mem_insert_of_mem _ (Or.inr hw₁))
    refine ⟨⟨⟨v, x, z⟩ ::ₘ (R₁ + R₂), Γ₁ + Γ₂, q, A⟩,
      .step hL₁ hN₂ hzv (fun m => Set.disjoint_left.mp hd₂ ⟨m, hzv.symm⟩ (by simp)) hd₁₂,
      Set.disjoint_left.mpr fun w ⟨hwc, hwv⟩ hws => ?_⟩
    rcases (by simpa [or_assoc] using hwc : w = v ∨ w = z ∨ w ∈ labelsRel R₁ ∨ w ∈ labelsRel R₂)
        with rfl | rfl | hwR₁ | hwR₂
    · exact hwv rfl
    · exact hzs (Set.mem_insert_of_mem _ (Or.inl hws))
    · exact Set.disjoint_left.mp hd₁ ⟨hwR₁, hwv⟩ hws
    · exact (Classical.em (w = z)).elim (fun e => hzs (e ▸ Set.mem_insert_of_mem _ (Or.inl hws)))
        fun hwz => Set.disjoint_left.mp hd₂ ⟨hwR₂, hwz⟩ (Set.mem_insert_of_mem _ (Or.inl hws))
/-- Translation $\mathfrak{L}_w(\Sigma)$ mapping $\Sigma$ at root $w$ to a labeled tree sequent. -/
noncomputable def toLabeledTree {L P α : Type*} [Infinite L] (w : L) (S : FullSeq P α) :
    LabeledSequent L P α := (exists_relatesNestedTree_disjoint w S Set.finite_empty).choose
/-- `toLabeledTree w S` satisfies `RelatesNestedTree`. -/
theorem relatesNestedTree_toLabeledTree {L P α : Type*} [Infinite L] (w : L) (S : FullSeq P α) :
    RelatesNestedTree w S (toLabeledTree w S) :=
  (exists_relatesNestedTree_disjoint w S Set.finite_empty).choose_spec.1
/-- `toLabeledTree w S` is a labeled tree sequent rooted at $w$. -/
theorem toLabeledTree_isLabeledTreeSeq {L P α : Type*} [Infinite L] (w : L) (S : FullSeq P α) :
    IsLabeledTreeSeq w (toLabeledTree w S) := (relatesNestedTree_toLabeledTree w S).isLabeledTreeSeq
private def inpSumAt {L P α : Type*} [DecidableEq L]
    (Γ : Multiset (LabeledFormula L P α)) (v : L) : LHSSeq P α :=
  ((Γ.filter fun lf => lf.label = v).map fun lf => LHSSeq.inp lf.form).sum
private def lhsOfRel {L P α : Type*} [DecidableEq L] (R : Multiset (RelAtom L α))
    (Γ : Multiset (LabeledFormula L P α)) : ℕ → L → LHSSeq P α
  | 0, v => inpSumAt Γ v
  | k + 1, v => inpSumAt Γ v +
      ((R.filter fun a => a.src = v).map fun a => LHSSeq.nest a.char (lhsOfRel R Γ k a.tgt)).sum
private noncomputable def fullOfRel {L P α : Type*} [DecidableEq L] [DecidableEq α]
    (Λ : LabeledSequent L P α) : ℕ → L → FullSeq P α
  | 0, v => .here (lhsOfRel Λ.rels Λ.ctx 0 v) Λ.conclForm
  | k + 1, v =>
    if v = Λ.conclLabel then .here (lhsOfRel Λ.rels Λ.ctx (k + 1) v) Λ.conclForm
    else @dite _ (∃ a ∈ Λ.rels, a.src = v ∧ ReachesIn Λ.rels a.tgt Λ.conclLabel)
      (Classical.propDecidable _)
      (fun h => let a₀ := Classical.choose h
        .step (inpSumAt Λ.ctx v + (((Λ.rels.filter fun a => a.src = v).erase a₀).map fun a =>
          LHSSeq.nest a.char (lhsOfRel Λ.rels Λ.ctx k a.tgt)).sum) a₀.char (fullOfRel Λ k a₀.tgt))
      fun _ => .here (lhsOfRel Λ.rels Λ.ctx (k + 1) v) Λ.conclForm
/-- Translation $\mathfrak{N}_w(\Lambda)$ mapping $\Lambda$ at root $w$ to a full nested sequent. -/
noncomputable def toNestedSeq {L P α : Type*} (w : L) (Λ : LabeledSequent L P α) : FullSeq P α := by
  classical exact fullOfRel Λ (Λ.rels.card + 1) w
private def AgreeOn {L P α : Type*} [DecidableEq L] (R' R : Multiset (RelAtom L α))
    (Γ' Γ : Multiset (LabeledFormula L P α)) (U : Set L) : Prop :=
  (∀ u ∈ U, (Γ'.filter fun lf => lf.label = u) = Γ.filter fun lf => lf.label = u) ∧
    ∀ u ∈ U, (R'.filter fun a => a.src = u) = R.filter fun a => a.src = u
private theorem mem_of_agree_src {L P α : Type*} [DecidableEq L] {R' R : Multiset (RelAtom L α)}
    {Γ' Γ : Multiset (LabeledFormula L P α)} {U : Set L} (hA : AgreeOn R' R Γ' Γ U)
    {u : L} (hu : u ∈ U) {a : RelAtom L α} : (a ∈ R' ∧ a.src = u) ↔ (a ∈ R ∧ a.src = u) :=
  Iff.of_eq (by simpa only [Multiset.mem_filter] using congrArg (a ∈ ·) (hA.2 u hu))
private theorem filter_src_eq_zero {L α : Type*} [DecidableEq L] {R : Multiset (RelAtom L α)}
    {v : L} (hv : v ∉ labelsRel R) : (R.filter fun a => a.src = v) = 0 :=
  Multiset.eq_zero_iff_forall_notMem.mpr fun a ha =>
    hv ⟨a, (Multiset.mem_filter.mp ha).1, Or.inl (Multiset.mem_filter.mp ha).2.symm⟩
private theorem filter_lbl_eq_zero {L P α : Type*} [DecidableEq L]
    {Γ : Multiset (LabeledFormula L P α)} {v : L} (hv : v ∉ labelsCtx Γ) :
    (Γ.filter fun lf => lf.label = v) = 0 :=
  Multiset.eq_zero_iff_forall_notMem.mpr fun lf h =>
    hv ⟨lf, (Multiset.mem_filter.mp h).1, (Multiset.mem_filter.mp h).2.symm⟩
private theorem agreeOn_drop {L P α : Type*} [DecidableEq L] {R' R_d R₀ : Multiset (RelAtom L α)}
    {Γ' Γ_d Γ₀ : Multiset (LabeledFormula L P α)} {U V : Set L}
    (hA : AgreeOn R' (R_d + R₀) Γ' (Γ_d + Γ₀) U) (hVU : V ⊆ U)
    (hΓ : ∀ w ∈ V, w ∉ labelsCtx Γ_d) (hR : ∀ w ∈ V, ∀ a ∈ R_d, a.src ≠ w) :
    AgreeOn R' R₀ Γ' Γ₀ V :=
  ⟨fun w hw => by rw [hA.1 w (hVU hw), Multiset.filter_add, filter_lbl_eq_zero (hΓ w hw), zero_add],
   fun w hw => by rw [hA.2 w (hVU hw), Multiset.filter_add, Multiset.eq_zero_iff_forall_notMem.mpr
     fun a ha => hR w hw a (Multiset.mem_filter.mp ha).1 (Multiset.mem_filter.mp ha).2, zero_add]⟩
private theorem reachesIn_closed {L α : Type*} {R : Multiset (RelAtom L α)} {U : Set L}
    (hcl : ∀ u ∈ U, ∀ a ∈ R, a.src = u → a.tgt ∈ U) {w q : L} (hw : w ∈ U)
    (hr : ReachesIn R w q) : q ∈ U := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hs _ ih => rcases hs with ⟨a, ha, rfl, rfl⟩; exact ih (hcl _ hw a ha rfl)
private theorem reachesIn_mono {L α : Type*} {R₁ R₂ : Multiset (RelAtom L α)}
    (hsub : ∀ a ∈ R₁, a ∈ R₂) {w q : L} (hr : ReachesIn R₁ w q) : ReachesIn R₂ w q := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hs _ ih => rcases hs with ⟨a, ha, rfl, rfl⟩; exact .head ⟨a, hsub a ha, rfl, rfl⟩ ih
private theorem reachesIn_of_agree {L P α : Type*} [DecidableEq L] {R' R : Multiset (RelAtom L α)}
    {Γ' Γ : Multiset (LabeledFormula L P α)} {U : Set L} (hA : AgreeOn R' R Γ' Γ U)
    (hcl : ∀ u ∈ U, ∀ a ∈ R, a.src = u → a.tgt ∈ U) {w q : L} (hw : w ∈ U)
    (hr : ReachesIn R w q) : ReachesIn R' w q := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | head hs _ ih =>
    rcases hs with ⟨a, ha, rfl, rfl⟩
    exact .head ⟨a, ((mem_of_agree_src hA hw).mpr ⟨ha, rfl⟩).1, rfl, rfl⟩ (ih (hcl _ hw a ha rfl))
private theorem RelatesNestedTree.reaches_concl {L P α : Type*} {v : L} {S : FullSeq P α}
    {Λ : LabeledSequent L P α} (h : RelatesNestedTree v S Λ) : ReachesIn Λ.rels v Λ.conclLabel := by
  induction h with
  | here => exact .refl
  | @step u z _ _ x _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact .head ⟨⟨u, x, z⟩, by simp, rfl, rfl⟩ (reachesIn_mono (fun a ha => by simp [ha]) ih)
private theorem lhsOfRel_congr_on {L P α : Type*} [DecidableEq L] {R' R : Multiset (RelAtom L α)}
    {Γ' Γ : Multiset (LabeledFormula L P α)} {U : Set L} (hA : AgreeOn R' R Γ' Γ U)
    (hcl : ∀ u ∈ U, ∀ a ∈ R, a.src = u → a.tgt ∈ U) :
    ∀ k, ∀ u ∈ U, lhsOfRel R' Γ' k u = lhsOfRel R Γ k u
  | 0, u, hu => by simp [lhsOfRel, inpSumAt, hA.1 u hu]
  | k + 1, u, hu => by
    simp only [lhsOfRel, inpSumAt, hA.1 u hu]
    refine congrArg (_ + ·) (congrArg Multiset.sum (Multiset.map_congr (hA.2 u hu) fun a ha => ?_))
    rw [lhsOfRel_congr_on hA hcl k a.tgt
      (hcl u hu a (Multiset.mem_filter.mp ha).1 (Multiset.mem_filter.mp ha).2)]
private theorem map_nest_congr_tree {L P α : Type*} [DecidableEq L]
    {M R' R : Multiset (RelAtom L α)} {Γ' Γ : Multiset (LabeledFormula L P α)} {u : L}
    (hT : IsRelTree u R) (hA : AgreeOn R' R Γ' Γ (labelsRel R \ {u}))
    (hM : M = R.filter fun a => a.src = u) (k : ℕ) :
    (M.map fun a => LHSSeq.nest a.char (lhsOfRel R' Γ' k a.tgt)) =
      (R.filter fun a => a.src = u).map fun a => LHSSeq.nest a.char (lhsOfRel R Γ k a.tgt) :=
  Multiset.map_congr hM fun a ha => by
    have haR := (Multiset.mem_filter.mp ha).1
    exact congrArg _ (lhsOfRel_congr_on hA (fun _ _ b hb _ => ⟨⟨b, hb, Or.inr rfl⟩,
      hT.root_not_tgt b hb⟩) k a.tgt ⟨⟨a, haR, Or.inr rfl⟩, hT.root_not_tgt a haR⟩)
private theorem lhsOfRel_eq_of_relatesLHSTree {L P α : Type*} [DecidableEq L] {v : L}
    {Δ : LHSSeq P α} {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    (h : RelatesLHSTree v Δ R Γ) : ∀ {k : ℕ}, R.card ≤ k → lhsOfRel R Γ (k + 1) v = Δ := by
  induction h with
  | zero u => intro k _; simp [lhsOfRel, inpSumAt]
  | inp u A => intro k _; simp [lhsOfRel, inpSumAt, Multiset.filter_singleton]
  | @nest u z x Δ₁ R₁ Γ₁ hzu huR₁ h₁ ih =>
    intro k hk; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel
      (Nat.succ_le_of_lt (lt_of_lt_of_le (by simp) hk))).symm⟩
    have huV : u ∉ insert z (labelsRel R₁) := fun hm =>
      (Set.mem_insert_iff.mp hm).elim (fun h => hzu h.symm) huR₁
    have hf : ((⟨u, x, z⟩ ::ₘ R₁).filter fun a => a.src = u) = {⟨u, x, z⟩} := by
      simp [filter_src_eq_zero huR₁]
    have hA : AgreeOn (⟨u, x, z⟩ ::ₘ R₁) R₁ Γ₁ Γ₁ (insert z (labelsRel R₁)) :=
      ⟨fun _ _ => rfl, fun w hw => Multiset.filter_cons_of_neg _ fun hs =>
        huV ((show w = u from hs.symm) ▸ hw)⟩
    rw [lhsOfRel]; simp only [inpSumAt, filter_lbl_eq_zero (fun hm => huV (h₁.relTree_and_labels.2
      hm)), Multiset.map_zero, Multiset.sum_zero, zero_add, hf, Multiset.map_singleton,
      Multiset.sum_singleton]
    rw [lhsOfRel_congr_on hA (fun _ _ a ha _ => Set.mem_insert_of_mem _ ⟨a, ha, Or.inr rfl⟩)
      (k' + 1) z (Set.mem_insert _ _), ih (by simpa using hk)]
  | @add u Δ₁ Δ₂ R₁ R₂ Γ₁ Γ₂ h₁ h₂ hd ih₁ ih₂ =>
    intro k hk; have hT₁ := h₁.relTree_and_labels; have hT₂ := h₂.relTree_and_labels
    have hk' : R₁.card + R₂.card ≤ k := by simpa using hk
    have hA_id : AgreeOn (R₁ + R₂) (R₁ + R₂) (Γ₁ + Γ₂) (Γ₁ + Γ₂) (labelsRel (R₁ + R₂)) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hA₂ := agreeOn_drop hA_id (V := labelsRel R₂ \ {u}) (fun _ hw => by simp [hw.1])
      (fun _ hw hm => (Set.mem_insert_iff.mp (hT₁.2 hm)).elim hw.2 fun hR =>
        Set.disjoint_left.mp hd ⟨hR, hw.2⟩ hw)
      (fun _ hw a ha hs => Set.disjoint_left.mp hd ⟨⟨a, ha, Or.inl hs.symm⟩, hw.2⟩ hw)
    have hA₁ := agreeOn_drop (R_d := R₂) (R₀ := R₁) (Γ_d := Γ₂) (Γ₀ := Γ₁)
      (by rwa [add_comm R₂, add_comm Γ₂]) (V := labelsRel R₁ \ {u}) (fun _ hw => by simp [hw.1])
      (fun _ hw hm => (Set.mem_insert_iff.mp (hT₂.2 hm)).elim hw.2 fun hR =>
        Set.disjoint_left.mp hd hw ⟨hR, hw.2⟩)
      (fun _ hw a ha hs => Set.disjoint_left.mp hd hw ⟨⟨a, ha, Or.inl hs.symm⟩, hw.2⟩)
    have hcalc : lhsOfRel (R₁ + R₂) (Γ₁ + Γ₂) (k + 1) u =
        lhsOfRel R₁ Γ₁ (k + 1) u + lhsOfRel R₂ Γ₂ (k + 1) u := by
      simp only [lhsOfRel, inpSumAt, Multiset.filter_add, Multiset.map_add, Multiset.sum_add,
        map_nest_congr_tree hT₁.1 hA₁ rfl k, map_nest_congr_tree hT₂.1 hA₂ rfl k]
      exact add_add_add_comm (G := LHSSeq P α) _ _ _ _
    rw [hcalc, ih₁ (Nat.le_of_add_right_le hk'), ih₂ (Nat.le_of_add_left_le hk')]
private theorem fullOfRel_eq_of_relatesNestedTree_agree {L P α : Type*} [DecidableEq L]
    [DecidableEq α] {v : L} {S : FullSeq P α} {Λ : LabeledSequent L P α}
    (h : RelatesNestedTree v S Λ) :
    ∀ {Λ' : LabeledSequent L P α} {k : ℕ}, Λ.rels.card ≤ k →
      Λ'.conclLabel = Λ.conclLabel → Λ'.conclForm = Λ.conclForm →
      AgreeOn Λ'.rels Λ.rels Λ'.ctx Λ.ctx (insert v (labelsRel Λ.rels)) →
      fullOfRel Λ' (k + 1) v = S := by
  induction h with
  | @here u Δ A R Γ hL =>
    intro Λ' k hk hq hF hA; simp only [fullOfRel, hq, ↓reduceIte, hF]
    rw [lhsOfRel_congr_on hA (fun _ _ a ha _ => Set.mem_insert_of_mem _ ⟨a, ha, Or.inr rfl⟩)
      (k + 1) u (Set.mem_insert _ _), lhsOfRel_eq_of_relatesLHSTree hL hk]
  | @step u z q Δ x S₂ R₁ R₂ Γ₁ Γ₂ A hL₁ hN₂ hzu huR₂ hd ih =>
    intro Λ' k hk hq hF hA; dsimp only at hk hq hF hA
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, (Nat.sub_add_cancel
      (Nat.succ_le_of_lt (lt_of_lt_of_le (by simp) hk))).symm⟩
    have hk' : R₁.card + R₂.card ≤ k' := by simpa [← add_assoc] using hk
    have hT₁ := hL₁.relTree_and_labels; have hT₂ := hN₂.isLabeledTreeSeq
    have huV₂ : u ∉ insert z (labelsRel R₂) := fun hm =>
      (Set.mem_insert_iff.mp hm).elim (fun h => hzu h.symm) huR₂
    have hq₂ : q ∈ insert z (labelsRel R₂) := hT₂.labels_sub (Or.inr rfl)
    have huq : u ≠ Λ'.conclLabel := by rw [hq]; rintro rfl; exact huV₂ hq₂
    have hA₂ : AgreeOn Λ'.rels R₂ Λ'.ctx Γ₂ (insert z (labelsRel R₂)) := by
      have hA' := hA; rw [← Multiset.cons_add] at hA'
      exact agreeOn_drop hA'
        (fun w hw => by rcases Set.mem_insert_iff.mp hw with rfl | hR <;> simp [*])
        (fun w hw hm => (Set.mem_insert_iff.mp (hT₁.2 hm)).elim (fun h => huV₂ (h ▸ hw))
          fun hR => Set.disjoint_left.mp hd ⟨hR, fun h => huV₂ (h ▸ hw)⟩ hw)
        (fun w hw a ha hs => (Multiset.mem_cons.mp ha).elim
          (fun he => by subst he; dsimp only at hs; exact huV₂ (hs.symm ▸ hw))
          fun ha₁ => Set.disjoint_left.mp hd ⟨⟨a, ha₁, Or.inl hs.symm⟩, fun h => huV₂ (h ▸ hw)⟩ hw)
    have hex : ∃ a ∈ Λ'.rels, a.src = u ∧ ReachesIn Λ'.rels a.tgt Λ'.conclLabel :=
      ⟨⟨u, x, z⟩, ((mem_of_agree_src hA (Set.mem_insert _ _)).mpr ⟨by simp, rfl⟩).1, rfl,
        hq ▸ reachesIn_of_agree hA₂
          (fun _ _ a ha _ => Set.mem_insert_of_mem _ ⟨a, ha, Or.inr rfl⟩)
          (Set.mem_insert _ _) hN₂.reaches_concl⟩
    have hcl₁' : ∀ w ∈ labelsRel R₁ \ {u}, ∀ a ∈ Λ'.rels, a.src = w → a.tgt ∈ labelsRel R₁ \ {u} :=
      fun w hw a ha hs => by
        have hwU : w ∈ insert u (labelsRel (⟨u, x, z⟩ ::ₘ (R₁ + R₂))) :=
          Set.mem_insert_of_mem _ (by simp [hw.1])
        rcases Multiset.mem_cons.mp ((mem_of_agree_src hA hwU).mp ⟨ha, hs⟩).1 with rfl | ha₁₂
        · exact False.elim (hw.2 hs.symm)
        · exact (Multiset.mem_add.mp ha₁₂).elim
            (fun ha₁ => ⟨⟨a, ha₁, Or.inr rfl⟩, hT₁.1.root_not_tgt a ha₁⟩)
            fun ha₂ => False.elim (Set.disjoint_left.mp hd hw
              (Set.mem_insert_of_mem _ ⟨a, ha₂, Or.inl hs.symm⟩))
    have ha₀ : Classical.choose hex = ⟨u, x, z⟩ := by
      rcases Classical.choose_spec hex with ⟨ha', hs', hr'⟩
      rcases Multiset.mem_cons.mp
          ((mem_of_agree_src hA (Set.mem_insert _ _)).mp ⟨ha', hs'⟩).1 with heq | ha₁₂
      · exact heq
      · exact (Multiset.mem_add.mp ha₁₂).elim
          (fun ha₁ => False.elim (Set.disjoint_left.mp hd (reachesIn_closed hcl₁'
            ⟨⟨_, ha₁, Or.inr rfl⟩, hT₁.1.root_not_tgt _ ha₁⟩ (hq ▸ hr')) hq₂))
          fun ha₂ => False.elim (huR₂ ⟨_, ha₂, Or.inl hs'.symm⟩)
    have hA₁ : AgreeOn Λ'.rels R₁ Λ'.ctx Γ₁ (labelsRel R₁ \ {u}) := by
      have hA' := hA; rw [add_comm R₁ R₂, add_comm Γ₁ Γ₂, ← Multiset.cons_add] at hA'
      exact agreeOn_drop hA' (fun _ hw => Set.mem_insert_of_mem _ (by simp [hw.1]))
        (fun _ hw hm => Set.disjoint_left.mp hd hw (hT₂.labels_sub (Or.inl (Or.inr hm))))
        (fun _ hw a ha hs => (Multiset.mem_cons.mp ha).elim
          (fun he => by subst he; exact hw.2 hs.symm)
          fun ha₂ => Set.disjoint_left.mp hd hw (Set.mem_insert_of_mem _ ⟨a, ha₂, Or.inl hs.symm⟩))
    have hΓu : inpSumAt Λ'.ctx u = inpSumAt Γ₁ u := by
      simp only [inpSumAt, hA.1 u (Set.mem_insert _ _), Multiset.filter_add,
        filter_lbl_eq_zero (fun hm => huV₂ (hT₂.labels_sub (Or.inl (Or.inr hm)))), add_zero]
    have herase : ((Λ'.rels.filter fun a => a.src = u).erase (Classical.choose hex)) =
        R₁.filter fun a => a.src = u := by
      rw [ha₀, hA.2 u (Set.mem_insert _ _)]; simp [Multiset.filter_add, filter_src_eq_zero huR₂]
    simp only [fullOfRel, huq, ↓reduceIte, hex, ↓reduceDIte]
    rw [hΓu, map_nest_congr_tree hT₁.1 hA₁ herase (k' + 1), ha₀]
    exact congrArg₂ (fun d s => FullSeq.step d x s)
      (lhsOfRel_eq_of_relatesLHSTree hL₁ (le_trans (Nat.le_of_add_right_le hk') (Nat.le_succ _)))
      (ih (Nat.le_of_add_left_le hk') hq hF hA₂)
/-- Every labeled sequent related to $\Sigma$ at root $w$ translates back to $\Sigma$. -/
theorem toNestedSeq_eq_of_relatesNestedTree {L P α : Type*} {w : L} {S : FullSeq P α}
    {Λ : LabeledSequent L P α} (h : RelatesNestedTree w S Λ) : toNestedSeq w Λ = S := by
  classical unfold toNestedSeq; convert (fullOfRel_eq_of_relatesNestedTree_agree h le_rfl rfl rfl
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
end Papers.arxiv_2210_17139
end
