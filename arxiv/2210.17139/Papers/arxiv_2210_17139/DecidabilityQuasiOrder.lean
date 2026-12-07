module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.DecidabilityLemma1

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Sequent Morphisms, Pre-Order, and Appendix Lemma 2 (Finite Quotient)

This module formalizes sequent morphisms, the pre-order $\preceq$, the equivalence relation
$\cong$, and Appendix Lemma 2 (`app-decid-proof.tex:63-74`) from Tim S. Lyon, *"Nested Sequents
for Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), proving that
$\cong$ partitions the set of labeled sequents bounded relative to $\Lambda_0$ into finitely many
equivalence classes (with an explicit computable upper bound on the number of classes), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.IsSeqMorphism`, `Papers.arxiv_2210_17139.BoundedLe`,
  `Papers.arxiv_2210_17139.BoundedEquiv`: Morphisms, pre-order $\preceq$, and equivalence
  relation $\cong$ on bounded labeled sequents.
* `Papers.arxiv_2210_17139.SubtreeCode`, `Papers.arxiv_2210_17139.BoundedCode`: Hereditarily
  finite tree-encoding of bounded sequents up to $\cong$.
* `Papers.arxiv_2210_17139.boundedCodeOf`,
  `Papers.arxiv_2210_17139.boundedLe_of_boundedCodeOf_eq`,
  `Papers.arxiv_2210_17139.boundedEquiv_finite_quotient`: Appendix Lemma 2
  (`app-decid-proof.tex:68-74`).
* `Papers.arxiv_2210_17139.boundedCodeCardBound`,
  `Papers.arxiv_2210_17139.exists_boundedEquiv_of_length_gt`: Explicit computable arithmetic upper
  bound on the number of equivalence classes, used to bound irredundant proof search computably.

## Source correspondence

* Morphisms, $\preceq$, and $\cong$ (`app-decid-proof.tex:63-65`) -> `IsSeqMorphism`,
  `BoundedLe`, `BoundedEquiv`
* Appendix Lemma 2 (`app-decid-proof.tex:68-74`) -> `SubtreeCode`, `BoundedCode`,
  `boundedCodeOf`, `boundedEquiv_of_boundedCodeOf_eq`, `boundedEquiv_finite_quotient`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Morphisms, Pre-Order $\preceq$, and Equivalence Relation $\cong$ -/

/-- A *morphism* from $\Lambda_1$ to $\Lambda_2$ relative to a fixed base sequent $\Lambda_0$: a
label map $f : L \to L$ fixing every label of $\Lambda_0$, preserving labeled formulas in $\Gamma$,
sending the conclusion label of $\Lambda_1$ to that of $\Lambda_2$, and preserving relational
atoms. -/
def IsSeqMorphism {L P α : Type*} (Λ₀ Λ₁ Λ₂ : LabeledSequent L P α) (f : L → L) : Prop :=
  (∀ u ∈ Λ₀.labels, f u = u) ∧
  (∀ u B, (⟨u, B⟩ : LabeledFormula L P α) ∈ Λ₁.ctx →
    (⟨f u, B⟩ : LabeledFormula L P α) ∈ Λ₂.ctx) ∧
  f Λ₁.conclLabel = Λ₂.conclLabel ∧
  (∀ r ∈ Λ₁.rels, r.mapLabel f ∈ Λ₂.rels)

theorem isSeqMorphism_iff {L P α : Type*} {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α} {f : L → L} :
    IsSeqMorphism Λ₀ Λ₁ Λ₂ f ↔
      (∀ u ∈ Λ₀.labels, f u = u) ∧
      (∀ u B, (⟨u, B⟩ : LabeledFormula L P α) ∈ Λ₁.ctx →
        (⟨f u, B⟩ : LabeledFormula L P α) ∈ Λ₂.ctx) ∧
      f Λ₁.conclLabel = Λ₂.conclLabel ∧
      (∀ r ∈ Λ₁.rels, r.mapLabel f ∈ Λ₂.rels) := Iff.rfl

theorem isSeqMorphism_id {L P α : Type*} (Λ₀ Λ₁ : LabeledSequent L P α) :
    IsSeqMorphism Λ₀ Λ₁ Λ₁ id := by
  refine ⟨fun _ _ => rfl, fun _ _ h => h, rfl, fun r hr => ?_⟩
  cases r; exact hr

theorem isSeqMorphism_comp {L P α : Type*} {Λ₀ Λ₁ Λ₂ Λ₃ : LabeledSequent L P α}
    {f g : L → L} (hf : IsSeqMorphism Λ₀ Λ₁ Λ₂ f) (hg : IsSeqMorphism Λ₀ Λ₂ Λ₃ g) :
    IsSeqMorphism Λ₀ Λ₁ Λ₃ (g ∘ f) := by
  refine ⟨fun u hu => by simp [hf.1 u hu, hg.1 u hu],
    fun u B h => hg.2.1 (f u) B (hf.2.1 u B h),
    by simp [hf.2.2.1, hg.2.2.1],
    fun r hr => ?_⟩
  have h1 := hg.2.2.2 (r.mapLabel f) (hf.2.2.2 r hr)
  cases r; exact h1

/-- The pre-order $\Lambda_1 \preceq \Lambda_2$ relative to $\Lambda_0$. -/
def BoundedLe {L P α : Type*} (Λ₀ Λ₁ Λ₂ : LabeledSequent L P α) : Prop :=
  Λ₁.conclForm = Λ₂.conclForm ∧ ∃ f : L → L, IsSeqMorphism Λ₀ Λ₁ Λ₂ f

theorem boundedLe_iff {L P α : Type*} {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α} :
    BoundedLe Λ₀ Λ₁ Λ₂ ↔ Λ₁.conclForm = Λ₂.conclForm ∧ ∃ f : L → L, IsSeqMorphism Λ₀ Λ₁ Λ₂ f :=
  Iff.rfl

/-- The equivalence relation $\Lambda_1 \cong \Lambda_2$ relative to $\Lambda_0$. -/
def BoundedEquiv {L P α : Type*} (Λ₀ Λ₁ Λ₂ : LabeledSequent L P α) : Prop :=
  BoundedLe Λ₀ Λ₁ Λ₂ ∧ BoundedLe Λ₀ Λ₂ Λ₁

theorem boundedLe_refl {L P α : Type*} (Λ₀ Λ₁ : LabeledSequent L P α) :
    BoundedLe Λ₀ Λ₁ Λ₁ :=
  ⟨rfl, id, isSeqMorphism_id Λ₀ Λ₁⟩

theorem boundedLe_trans {L P α : Type*} {Λ₀ Λ₁ Λ₂ Λ₃ : LabeledSequent L P α}
    (h₁₂ : BoundedLe Λ₀ Λ₁ Λ₂) (h₂₃ : BoundedLe Λ₀ Λ₂ Λ₃) :
    BoundedLe Λ₀ Λ₁ Λ₃ := by
  rcases h₁₂ with ⟨hA₁, f, hf⟩
  rcases h₂₃ with ⟨hA₂, g, hg⟩
  exact ⟨hA₁.trans hA₂, g ∘ f, isSeqMorphism_comp hf hg⟩

theorem boundedEquiv_refl {L P α : Type*} (Λ₀ Λ₁ : LabeledSequent L P α) :
    BoundedEquiv Λ₀ Λ₁ Λ₁ :=
  ⟨boundedLe_refl Λ₀ Λ₁, boundedLe_refl Λ₀ Λ₁⟩

theorem boundedEquiv_symm {L P α : Type*} {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α}
    (h : BoundedEquiv Λ₀ Λ₁ Λ₂) : BoundedEquiv Λ₀ Λ₂ Λ₁ :=
  ⟨h.2, h.1⟩

theorem boundedEquiv_trans {L P α : Type*} {Λ₀ Λ₁ Λ₂ Λ₃ : LabeledSequent L P α}
    (h₁₂ : BoundedEquiv Λ₀ Λ₁ Λ₂) (h₂₃ : BoundedEquiv Λ₀ Λ₂ Λ₃) :
    BoundedEquiv Λ₀ Λ₁ Λ₃ :=
  ⟨boundedLe_trans h₁₂.1 h₂₃.1, boundedLe_trans h₂₃.2 h₁₂.2⟩

/-- Setoid of labeled sequents bounded relative to $\Lambda_0$ under $\cong$. -/
def boundedSeqSetoid {L P α : Type*} [DecidableEq L] (Λ₀ : LabeledSequent L P α) :
    Setoid {Λ : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ} where
  r x y := BoundedEquiv Λ₀ x.1 y.1
  iseqv := ⟨fun x => boundedEquiv_refl Λ₀ x.1, fun h => boundedEquiv_symm h,
    fun h₁ h₂ => boundedEquiv_trans h₁ h₂⟩

/-! ### Finite-Depth Tree Encoding for Appendix Lemma 2 -/

/-- `Fintype` instance on `ModalChar α` induced from `Fintype α`. -/
instance instFintypeModalChar {α : Type*} [Fintype α] : Fintype (ModalChar α) :=
  Fintype.ofEquiv (α ⊕ α)
    { toFun := fun s => match s with | .inl a => .fwd a | .inr a => .bwd a
      invFun := fun x => match x with | .fwd a => .inl a | .bwd a => .inr a
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun x => by cases x <;> rfl }

theorem card_modalChar {α : Type*} [Fintype α] :
    Fintype.card (ModalChar α) = Fintype.card α + Fintype.card α := by
  rw [Fintype.card_congr
    { toFun := fun x : ModalChar α => match x with | .fwd a => Sum.inl a | .bwd a => Sum.inr a
      invFun := fun s => match s with | .inl a => .fwd a | .inr a => .bwd a
      left_inv := fun x => by cases x <;> rfl
      right_inv := fun s => by cases s <;> rfl }]
  exact Fintype.card_sum

/-- Hereditarily finite subtree code of remaining depth budget `k` for a node in a bounded
$\mathcal{R}$-extension: stores the set of subformulae from `subformulaeSeq Λ₀` attached at the
node, whether the sequent's conclusion label lies at this node, and (when `k > 0`) the finite set
of `(character, child-subtree-code)` pairs of outgoing extension edges. -/
def SubtreeCode {L P α : Type*} [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) : ℕ → Type _
  | 0 => Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} × Bool
  | k + 1 =>
    Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} × Bool ×
      Finset (ModalChar α × SubtreeCode Λ₀ k)

instance instDecidableEqSubtreeCode {L P α : Type*} [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) : ∀ k, DecidableEq (SubtreeCode Λ₀ k)
  | 0 => by unfold SubtreeCode; infer_instance
  | k + 1 => by
    let _ := instDecidableEqSubtreeCode Λ₀ k
    unfold SubtreeCode; infer_instance

instance instFintypeSubtreeCode {L P α : Type*} [DecidableEq P] [DecidableEq α] [Fintype α]
    (Λ₀ : LabeledSequent L P α) : ∀ k, Fintype (SubtreeCode Λ₀ k)
  | 0 => by unfold SubtreeCode; infer_instance
  | k + 1 => by
    let _ := instFintypeSubtreeCode Λ₀ k
    unfold SubtreeCode; infer_instance

/-- Explicit computable upper bound on `Fintype.card (SubtreeCode Λ₀ k)` in terms of the number
`s` of subformulae of `Λ₀` and the size `c` of the modal alphabet `ModalChar α`. -/
def subtreeCodeCardBound (s c : ℕ) : ℕ → ℕ
  | 0 => Nat.pow 2 s * 2
  | k + 1 => Nat.pow 2 s * (2 * Nat.pow 2 (c * subtreeCodeCardBound s c k))

@[simp] theorem subtreeCodeCardBound_zero (s c : ℕ) :
    subtreeCodeCardBound s c 0 = Nat.pow 2 s * 2 := rfl

@[simp] theorem subtreeCodeCardBound_succ (s c k : ℕ) :
    subtreeCodeCardBound s c (k + 1) =
      Nat.pow 2 s * (2 * Nat.pow 2 (c * subtreeCodeCardBound s c k)) := rfl

theorem card_subtreeCode_eq {L P α : Type*} [DecidableEq P] [DecidableEq α] [Fintype α]
    (Λ₀ : LabeledSequent L P α) :
    ∀ k, Fintype.card (SubtreeCode Λ₀ k) =
      subtreeCodeCardBound (subformulaeSeq Λ₀).card (Fintype.card (ModalChar α)) k
  | 0 => by
    have e : SubtreeCode Λ₀ 0 ≃ Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} × Bool :=
      Equiv.refl _
    rw [Fintype.card_congr e]
    simp [subtreeCodeCardBound, Fintype.card_prod, Fintype.card_finset, Fintype.card_coe]
  | k + 1 => by
    have ih := card_subtreeCode_eq Λ₀ k
    have e : SubtreeCode Λ₀ (k + 1) ≃
        Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} × Bool ×
          Finset (ModalChar α × SubtreeCode Λ₀ k) := Equiv.refl _
    rw [Fintype.card_congr e]
    simp [subtreeCodeCardBound, Fintype.card_prod, Fintype.card_finset, Fintype.card_coe, ih]

/-- Exact computable `Finset` of labels occurring in `Λ`. -/
def labelsFinset {L P α : Type*} [DecidableEq L] (Λ : LabeledSequent L P α) : Finset L :=
  insert Λ.conclLabel
    ((Λ.rels.map RelAtom.src).toFinset ∪ (Λ.rels.map RelAtom.tgt).toFinset ∪
      (Λ.ctx.map LabeledFormula.label).toFinset)

@[simp] theorem mem_labelsFinset_iff {L P α : Type*} [DecidableEq L]
    {Λ : LabeledSequent L P α} {z : L} : z ∈ labelsFinset Λ ↔ z ∈ Λ.labels := by
  simp only [labelsFinset, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset,
    Multiset.mem_map]
  constructor
  · rintro (rfl | ((⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨lf, hlf, rfl⟩))
    · exact Or.inr rfl
    · exact Or.inl (Or.inl ⟨r, hr, Or.inl rfl⟩)
    · exact Or.inl (Or.inl ⟨r, hr, Or.inr rfl⟩)
    · exact Or.inl (Or.inr ⟨lf, hlf, rfl⟩)
  · rintro ((⟨r, hr, rfl | rfl⟩ | ⟨lf, hlf, rfl⟩) | rfl)
    · exact Or.inr (Or.inl (Or.inl ⟨r, hr, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨r, hr, rfl⟩))
    · exact Or.inr (Or.inr ⟨lf, hlf, rfl⟩)
    · exact Or.inl rfl

/-- Code of a bounded labeled sequent relative to $\Lambda_0$: the conclusion formula in
`subformulaeSeq Λ₀` together with the `SubtreeCode` of depth `modalDepthSeq Λ₀` rooted at each
base label $u \in \mathrm{lab}(\Lambda_0)$. -/
abbrev BoundedCode {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) : Type _ :=
  {B : Formula P α // B ∈ subformulaeSeq Λ₀} ×
    ({u : L // u ∈ labelsFinset Λ₀} → SubtreeCode Λ₀ (modalDepthSeq Λ₀))

/-- Explicit computable formula for the exact cardinality of `BoundedCode Λ₀`, depending only on
`Λ₀` and `c = 2 * Fintype.card α`. -/
def boundedCodeCardBound {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) (c : ℕ) : ℕ :=
  (subformulaeSeq Λ₀).card *
    (subtreeCodeCardBound (subformulaeSeq Λ₀).card c (modalDepthSeq Λ₀)) ^
      (labelsFinset Λ₀).card

theorem boundedCodeCardBound_def {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) (c : ℕ) :
    boundedCodeCardBound Λ₀ c =
      (subformulaeSeq Λ₀).card *
        (subtreeCodeCardBound (subformulaeSeq Λ₀).card c (modalDepthSeq Λ₀)) ^
          (labelsFinset Λ₀).card := rfl

theorem card_boundedCode_eq {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] [Fintype α] (Λ₀ : LabeledSequent L P α) :
    Fintype.card (BoundedCode Λ₀) =
      boundedCodeCardBound Λ₀ (Fintype.card (ModalChar α)) := by
  simp only [BoundedCode, boundedCodeCardBound, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_coe, card_subtreeCode_eq]

/-! ### Encoding Bounded Extensions and Morphism Reconstruction (Appendix Lemma 2) -/

/-- Recursive tree code of node `u` in a bounded sequent `Λ` with witness extension `E` and
remaining depth budget `k`. -/
noncomputable def nodeSubtreeCode {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    (Λ₀ Λ : LabeledSequent L P α) (E : RelExt Λ₀) :
    (k : ℕ) → L → SubtreeCode Λ₀ k
  | 0, u =>
    let forms : Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} :=
      (subformulaeSeq Λ₀).attach.filter (fun B => (⟨u, B.1⟩ : LabeledFormula L P α) ∈ Λ.ctx)
    (forms, decide (Λ.conclLabel = u))
  | k + 1, u =>
    let forms : Finset {B : Formula P α // B ∈ subformulaeSeq Λ₀} :=
      (subformulaeSeq Λ₀).attach.filter (fun B => (⟨u, B.1⟩ : LabeledFormula L P α) ∈ Λ.ctx)
    let children : Finset (ModalChar α × SubtreeCode Λ₀ k) :=
      (E.steps.filter (fun r => r.src = u)).toFinset.image
        (fun r => (r.char, nodeSubtreeCode Λ₀ Λ E k r.tgt))
    (forms, decide (Λ.conclLabel = u), children)

private theorem nodeSubtreeCode_forms_eq {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α} {E₁ E₂ : RelExt Λ₀}
    {k : ℕ} {u₁ u₂ : L}
    (hcode : nodeSubtreeCode Λ₀ Λ₁ E₁ k u₁ = nodeSubtreeCode Λ₀ Λ₂ E₂ k u₂) :
    (∀ B ∈ subformulaeSeq Λ₀, (⟨u₁, B⟩ : LabeledFormula L P α) ∈ Λ₁.ctx →
      (⟨u₂, B⟩ : LabeledFormula L P α) ∈ Λ₂.ctx) ∧
    (Λ₁.conclLabel = u₁ → Λ₂.conclLabel = u₂) := by
  cases k with
  | zero =>
    dsimp only [nodeSubtreeCode] at hcode
    rcases Prod.mk.inj hcode with ⟨hforms, hbool⟩
    refine ⟨fun B hB hmem => ?_, fun hc => (decide_eq_decide.mp hbool).mp hc⟩
    have h1 : (⟨B, hB⟩ : {B // B ∈ subformulaeSeq Λ₀}) ∈
        (subformulaeSeq Λ₀).attach.filter (fun B => (⟨u₁, B.1⟩ : LabeledFormula L P α) ∈ Λ₁.ctx) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩
    rw [hforms] at h1
    exact (Finset.mem_filter.mp h1).2
  | succ k' =>
    dsimp only [nodeSubtreeCode] at hcode
    rcases Prod.mk.inj hcode with ⟨hforms, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hbool, _⟩
    refine ⟨fun B hB hmem => ?_, fun hc => (decide_eq_decide.mp hbool).mp hc⟩
    have h1 : (⟨B, hB⟩ : {B // B ∈ subformulaeSeq Λ₀}) ∈
        (subformulaeSeq Λ₀).attach.filter (fun B => (⟨u₁, B.1⟩ : LabeledFormula L P α) ∈ Λ₁.ctx) :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩
    rw [hforms] at h1
    exact (Finset.mem_filter.mp h1).2

private theorem nodeSubtreeCode_children_mem {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α} {E₁ E₂ : RelExt Λ₀}
    {k : ℕ} {u₁ u₂ : L}
    (hcode : nodeSubtreeCode Λ₀ Λ₁ E₁ (k + 1) u₁ = nodeSubtreeCode Λ₀ Λ₂ E₂ (k + 1) u₂)
    {r₁ : RelAtom L α} (hr₁ : r₁ ∈ E₁.steps) (hsrc : r₁.src = u₁) :
    ∃ r₂ ∈ E₂.steps, r₂.src = u₂ ∧ r₂.char = r₁.char ∧
      nodeSubtreeCode Λ₀ Λ₁ E₁ k r₁.tgt = nodeSubtreeCode Λ₀ Λ₂ E₂ k r₂.tgt := by
  dsimp only [nodeSubtreeCode] at hcode
  rcases Prod.mk.inj hcode with ⟨_, hrest⟩
  rcases Prod.mk.inj hrest with ⟨_, hch⟩
  have hmem : (r₁.char, nodeSubtreeCode Λ₀ Λ₁ E₁ k r₁.tgt) ∈
      (E₁.steps.filter (fun r => r.src = u₁)).toFinset.image
        (fun r => (r.char, nodeSubtreeCode Λ₀ Λ₁ E₁ k r.tgt)) := by
    refine Finset.mem_image.mpr ⟨r₁, ?_, rfl⟩
    simp [hr₁, hsrc]
  rw [hch] at hmem
  rcases Finset.mem_image.mp hmem with ⟨r₂, hr₂f, hpair⟩
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hr₂f
  rcases Prod.mk.inj hpair with ⟨hc, hsub⟩
  exact ⟨r₂, hr₂f.1, hr₂f.2, hc, hsub.symm⟩

private theorem step_mem_extRels {L P α : Type*} {Λ₀ : LabeledSequent L P α} :
    ∀ {steps : List (RelAtom L α)} {r : RelAtom L α}, r ∈ steps → r ∈ extRels Λ₀ steps
  | [], _, h => nomatch h
  | _ :: _, _, h =>
    (List.mem_cons.mp h).elim (fun heq => heq ▸ Multiset.mem_cons_self _ _)
      (fun h' => Multiset.mem_cons_of_mem (step_mem_extRels h'))

private theorem base_mem_extRels {L P α : Type*} {Λ₀ : LabeledSequent L P α} :
    ∀ {steps : List (RelAtom L α)} {r : RelAtom L α}, r ∈ Λ₀.rels → r ∈ extRels Λ₀ steps
  | [], _, h => h
  | _ :: _, _, h => Multiset.mem_cons_of_mem (base_mem_extRels h)

/-- Given two bounded sequents `Λ₁, Λ₂` with extensions `E₁, E₂` whose subtree codes agree at every
base label `u ∈ Λ₀.labels`, there exists a morphism `f : L → L` from `Λ₁` to `Λ₂`. -/
private theorem exists_morphism_of_subtreeCode_eq {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] {Λ₀ Λ₁ Λ₂ : LabeledSequent L P α}
    {E₁ E₂ : RelExt Λ₀}
    (hrels₁ : E₁.rels = Λ₁.rels) (hrels₂ : E₂.rels = Λ₂.rels)
    (hdep₁ : ∀ z, E₁.depth z ≤ modalDepthSeq Λ₀)
    (hlbl₁ : Λ₁.labels ⊆ E₁.labels)
    (hforms₁ : ∀ lf ∈ (⟨Λ₁.conclLabel, Λ₁.conclForm⟩ ::ₘ Λ₁.ctx),
      lf.form ∈ subformulaSetSeq Λ₀)
    (hbase : ∀ u ∈ Λ₀.labels,
      nodeSubtreeCode Λ₀ Λ₁ E₁ (modalDepthSeq Λ₀) u =
        nodeSubtreeCode Λ₀ Λ₂ E₂ (modalDepthSeq Λ₀) u) :
    ∃ f : L → L, IsSeqMorphism Λ₀ Λ₁ Λ₂ f := by
  classical
  let d := modalDepthSeq Λ₀
  have hbuild : ∀ (steps : List (RelAtom L α)) (hv : IsValidExtSteps Λ₀ steps),
      (∀ r ∈ steps, r ∈ E₁.steps) →
      (∀ z ∈ extLabels Λ₀ steps, extDepth Λ₀ steps z = E₁.depth z) →
      ∃ f : L → L,
        (∀ u ∈ Λ₀.labels, f u = u) ∧
        (∀ r ∈ steps, r.mapLabel f ∈ E₂.rels) ∧
        (∀ z ∈ extLabels Λ₀ steps,
          nodeSubtreeCode Λ₀ Λ₁ E₁ (d - E₁.depth z) z =
            nodeSubtreeCode Λ₀ Λ₂ E₂ (d - E₁.depth z) (f z)) := by
    intro steps hv
    induction hv with
    | nil =>
      intro _ _
      refine ⟨id, fun _ _ => rfl, (fun _ h => by cases h), fun z hz => ?_⟩
      have hd0 : E₁.depth z = 0 := E₁.depth_eq_zero_of_mem_base hz
      rw [hd0, Nat.sub_zero]; exact hbase z hz
    | @cons r steps hv' hsrc htgt ih =>
      intro hsub hdep_eq
      have hsub' : ∀ r' ∈ steps, r' ∈ E₁.steps := fun r' hr' => hsub r' (List.mem_cons_of_mem _ hr')
      have hdep_eq' : ∀ z ∈ extLabels Λ₀ steps, extDepth Λ₀ steps z = E₁.depth z := by
        intro z hz
        have hne : z ≠ r.tgt := fun h => htgt (h ▸ hz)
        have := hdep_eq z (Set.mem_insert_of_mem _ hz)
        simpa [hne] using this
      rcases ih hsub' hdep_eq' with ⟨f, hfix, hmap, hcode⟩
      have hrE₁ : r ∈ E₁.steps := hsub r List.mem_cons_self
      have hdept : E₁.depth r.tgt = E₁.depth r.src + 1 := by
        have h1 := hdep_eq r.tgt (Set.mem_insert _ _)
        have h2 := hdep_eq' r.src hsrc
        simp only [extDepth_cons, ↓reduceIte] at h1
        omega
      have hds_lt : E₁.depth r.src < d := by have := hdep₁ r.tgt; omega
      have hbudget : d - E₁.depth r.src = (d - E₁.depth r.tgt) + 1 := by omega
      have hcode_src := hcode r.src hsrc
      rw [hbudget] at hcode_src
      rcases nodeSubtreeCode_children_mem hcode_src hrE₁ rfl with
        ⟨r₂, hr₂, hr₂src, hr₂char, hr₂code⟩
      let f' : L → L := Function.update f r.tgt r₂.tgt
      refine ⟨f', ?_, ?_, ?_⟩
      · intro u hu
        have hne : u ≠ r.tgt := fun h => htgt (h ▸ RelExt.base_labels_subset ⟨steps, hv'⟩ hu)
        simp [f', hne, hfix u hu]
      · intro r' hr'
        rcases List.mem_cons.mp hr' with heq_r | hr''
        · subst heq_r
          have hne_s : r'.src ≠ r'.tgt := fun h => htgt (h ▸ hsrc)
          have hmap_r : r'.mapLabel f' = r₂ := by
            rcases r₂ with ⟨s₂, c₂, t₂⟩
            have hsrc_eq : f' r'.src = s₂ := by
              simp only [f', Function.update_of_ne hne_s]; exact hr₂src.symm
            have htgt_eq : f' r'.tgt = t₂ := by simp only [f', Function.update_self]
            cases r'
            dsimp only at hsrc_eq htgt_eq hr₂char
            simp only [relAtom_mapLabel_def, hsrc_eq, htgt_eq, hr₂char]
          rw [hmap_r]
          exact step_mem_extRels hr₂
        · let Esub : RelExt Λ₀ := ⟨steps, hv'⟩
          have hmem : r' ∈ Esub.rels := step_mem_extRels hr''
          have hne_s : r'.src ≠ r.tgt := fun h => by
            have hs : r'.src ∈ Esub.labels := by
              rw [Esub.labels_eq]; exact Or.inr ⟨r', hmem, Or.inl rfl⟩
            exact htgt (h ▸ hs)
          have hne_t : r'.tgt ≠ r.tgt := fun h => by
            have ht : r'.tgt ∈ Esub.labels := by
              rw [Esub.labels_eq]; exact Or.inr ⟨r', hmem, Or.inr rfl⟩
            exact htgt (h ▸ ht)
          have heq : r'.mapLabel f' = r'.mapLabel f := by
            cases r'; simp [relAtom_mapLabel_def, f', hne_s, hne_t]
          rw [heq]; exact hmap r' hr''
      · intro z hz
        rcases Set.mem_insert_iff.mp hz with rfl | hz'
        · simpa [f'] using hr₂code
        · have hne : z ≠ r.tgt := fun h => htgt (h ▸ hz')
          simpa [f', hne] using hcode z hz'
  rcases hbuild E₁.steps E₁.valid (fun _ h => h) (fun _ _ => rfl) with ⟨f, hfix, hmap, hcode⟩
  refine ⟨f, hfix, ?_, ?_, ?_⟩
  · intro u B hmem
    have huE : u ∈ E₁.labels := hlbl₁ (Or.inl (Or.inr ⟨⟨u, B⟩, hmem, rfl⟩))
    have hBsub : B ∈ subformulaeSeq Λ₀ :=
      mem_subformulaeSeq_iff.mpr (hforms₁ ⟨u, B⟩ (Multiset.mem_cons_of_mem hmem))
    exact (nodeSubtreeCode_forms_eq (hcode u huE)).1 B hBsub hmem
  · have hcE : Λ₁.conclLabel ∈ E₁.labels := hlbl₁ (Or.inr rfl)
    exact ((nodeSubtreeCode_forms_eq (hcode Λ₁.conclLabel hcE)).2 rfl).symm
  · intro r hr
    rw [← hrels₁] at hr
    rw [← hrels₂]
    rcases E₁.edge_depth_dichotomy hr with ⟨hr₀, hs₀, ht₀, _, _⟩ | ⟨hrst, _, _, _, _⟩
    · have hmap_id : r.mapLabel f = r := by
        cases r; simp [relAtom_mapLabel_def, hfix _ hs₀, hfix _ ht₀]
      rw [hmap_id]
      exact base_mem_extRels hr₀
    · exact hmap r hrst

/-- Canonical code of a bounded labeled sequent `Λ` relative to `Λ₀`. -/
noncomputable def boundedCodeOf {L P α : Type*} [DecidableEq L] [DecidableEq P] [DecidableEq α]
    (Λ₀ : LabeledSequent L P α) (Λ : {Λ' : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ'}) :
    BoundedCode Λ₀ :=
  let E := Λ.2.choose
  let hA : Λ.1.conclForm ∈ subformulaeSeq Λ₀ :=
    mem_subformulaeSeq_iff.mpr (Λ.2.choose_spec.2.2.2 ⟨Λ.1.conclLabel, Λ.1.conclForm⟩
      (Multiset.mem_cons_self _ _)).1
  (⟨Λ.1.conclForm, hA⟩, fun u => nodeSubtreeCode Λ₀ Λ.1 E (modalDepthSeq Λ₀) u.1)

/-- Two bounded sequents with the same `boundedCodeOf` code are $\preceq$-related. -/
theorem boundedLe_of_boundedCodeOf_eq {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] {Λ₀ : LabeledSequent L P α}
    {x y : {Λ' : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ'}}
    (h : boundedCodeOf Λ₀ x = boundedCodeOf Λ₀ y) : BoundedLe Λ₀ x.1 y.1 := by
  dsimp only [boundedCodeOf] at h
  rcases Prod.mk.inj h with ⟨hAsub, hfun⟩
  have hA : x.1.conclForm = y.1.conclForm := congrArg Subtype.val hAsub
  refine ⟨hA, exists_morphism_of_subtreeCode_eq x.2.choose_spec.1 y.2.choose_spec.1
    x.2.choose_spec.2.1 x.2.choose_spec.2.2.1
    (fun lf hlf => (x.2.choose_spec.2.2.2 lf hlf).1) (fun u hu => ?_)⟩
  exact congrFun hfun ⟨u, mem_labelsFinset_iff.mpr hu⟩

/-- Two bounded sequents with the same `boundedCodeOf` code are $\cong$-equivalent. -/
theorem boundedEquiv_of_boundedCodeOf_eq {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] {Λ₀ : LabeledSequent L P α}
    {x y : {Λ' : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ'}}
    (h : boundedCodeOf Λ₀ x = boundedCodeOf Λ₀ y) : BoundedEquiv Λ₀ x.1 y.1 :=
  ⟨boundedLe_of_boundedCodeOf_eq h, boundedLe_of_boundedCodeOf_eq h.symm⟩

/-- When the modal alphabet $\Sigma$ is finite, the equivalence relation $\cong$ partitions the set
of labeled sequents bounded relative to $\Lambda_0$ into finitely many equivalence classes (at most
`boundedCodeCardBound Λ₀ (2 * card α)`). -/
theorem boundedEquiv_finite_quotient {L P α : Type*} [DecidableEq L] [Finite α]
    (Λ₀ : LabeledSequent L P α) :
    Finite (Quotient (boundedSeqSetoid Λ₀)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hsurj : Function.Surjective
      (fun c : Set.range (boundedCodeOf Λ₀) => Quotient.mk (boundedSeqSetoid Λ₀) c.2.choose) := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      refine ⟨⟨boundedCodeOf Λ₀ x, ⟨x, rfl⟩⟩, Quotient.sound ?_⟩
      exact boundedEquiv_of_boundedCodeOf_eq (Set.mem_range.mp ⟨x, rfl⟩).choose_spec
  exact Finite.of_surjective _ hsurj

/-- Pigeonhole bound on bounded equivalence classes: any sequence of
`boundedCodeCardBound Λ₀ (2 * card α) + 1` bounded sequents relative to `Λ₀` contains two distinct
indices `i < j` with `x i ≅ x j`. -/
theorem exists_boundedEquiv_of_length_gt {L P α : Type*} [DecidableEq L] [DecidableEq P]
    [DecidableEq α] [Fintype α] (Λ₀ : LabeledSequent L P α) {n : ℕ}
    (hn : boundedCodeCardBound Λ₀ (Fintype.card α + Fintype.card α) < n)
    (f : Fin n → {Λ' : LabeledSequent L P α // IsBoundedSeq Λ₀ Λ'}) :
    ∃ i j : Fin n, i < j ∧ BoundedEquiv Λ₀ (f i).1 (f j).1 := by
  have hcard : Fintype.card (BoundedCode Λ₀) < Fintype.card (Fin n) := by
    rw [card_boundedCode_eq Λ₀, card_modalChar, Fintype.card_fin]; exact hn
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i => boundedCodeOf Λ₀ (f i)) hcard with
    ⟨i, j, hij, heq⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨i, j, hlt, boundedEquiv_of_boundedCodeOf_eq heq⟩
  · exact ⟨j, i, hgt, boundedEquiv_of_boundedCodeOf_eq heq.symm⟩

end Papers.arxiv_2210_17139
