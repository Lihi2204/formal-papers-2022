module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Rel
public import Papers.arxiv_2210_09630.Subformulas

/-!
# Two-Dimensional Hybrid Product Logic: Kripke Semantics, Validity, and Countable Reduction

This module formalizes the two-dimensional Kripke semantics of hybrid product logic (HPL) and
hybrid dependent product logic (HdPL) over arbitrary vocabularies `P`, `N₁`, and `N₂`, including
product accessibility relations, hybrid valuations, Tarskian satisfaction, nominal coincidence
and update lemmas, countable-frame validity and entailment, equivalence transport, and `Type 0`
universe shrinking.

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.iff`: derived biconditional $\varphi \leftrightarrow \psi$.
- `Papers.«arxiv-2210.09630».HplFormula.horizRel`, `Papers.«arxiv-2210.09630».HplFormula.vertRel`,
  `Papers.«arxiv-2210.09630».HplFormula.depVertRel`: product accessibility relations.
- `Papers.«arxiv-2210.09630».HplFormula.IsHybridValuation`,
  `Papers.«arxiv-2210.09630».HplFormula.isHybridValuation_iff_exists_nomVal`: bundled vs. separated
  valuations `(valP, valN₁, valN₂)`.
- `Papers.«arxiv-2210.09630».HplFormula.dSatisfies`,
  `Papers.«arxiv-2210.09630».HplFormula.Satisfies`: HdPL and HPL satisfaction relations.
- `Papers.«arxiv-2210.09630».HplFormula.dSatisfies_congr`,
  `Papers.«arxiv-2210.09630».HplFormula.dSatisfies_update_valN1`,
  `Papers.«arxiv-2210.09630».HplFormula.dSatisfies_update_valN2`: nominal coincidence and
  single-nominal update lemmas.
- `Papers.«arxiv-2210.09630».HplFormula.DModelValid`,
  `Papers.«arxiv-2210.09630».HplFormula.DFrameValid`,
  `Papers.«arxiv-2210.09630».HplFormula.DValid`,
  `Papers.«arxiv-2210.09630».HplFormula.DSemanticEntails`,
  `Papers.«arxiv-2210.09630».HplFormula.ModelValid`,
  `Papers.«arxiv-2210.09630».HplFormula.FrameValid`,
  `Papers.«arxiv-2210.09630».HplFormula.Valid`,
  `Papers.«arxiv-2210.09630».HplFormula.SemanticEntails`: model/frame validity and semantic
  entailment.
- `Papers.«arxiv-2210.09630».HplFormula.dSatisfies_equiv`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_countable_type0_equiv`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_dFrame_type0_of_satisfies`,
  `Papers.«arxiv-2210.09630».HplFormula.exists_frame_type0_of_satisfies`: equivalence transport
  and `Type 0` shrinking.

## Source correspondence

- `main.tex` (`\label{secintro}`):
  `HplFormula.isIrrefl_iff_dFrameValid_at1_neg_dia1_nom1`,
  `HplFormula.isIrrefl_iff_frameValid_at2_neg_dia2_nom2`, `HplFormula.valid_meetingExample`,
  `HplFormula.dValid_facebookExample`.
- `main.tex` (`\label{secsemantics}`, Definition 2.3 and
  `\label{defmodel}`): `HplFormula.horizRel`, `HplFormula.vertRel`,
  `HplFormula.IsHybridValuation`, `HplFormula.isHybridValuation_iff_exists_nomVal`,
  `HplFormula.IsHybridValuation.nom1_unique`, `HplFormula.IsHybridValuation.nom2_unique`.
- `main.tex` (`\label{secsemantics}`, `\label{defsatis}`):
  `HplFormula.Satisfies`, `HplFormula.ModelValid`, `HplFormula.FrameValid`, `HplFormula.Valid`,
  `HplFormula.SemanticEntails`, `HplFormula.frameValid_iff_forall_isHybridValuation`.
- `main.tex` (`\label{figrules}`, `Red_1`, `Red_2`):
  `HplFormula.dFrameValid_red1`, `HplFormula.dFrameValid_red2`, `HplFormula.dValid_red1`,
  `HplFormula.dValid_red2`.
- `main.tex` (`\label{secHdPL}`, Definition 6.1 and Remark 6.3):
  `HplFormula.depVertRel`, `HplFormula.depVertRel_const`, `HplFormula.dSatisfies`,
  `HplFormula.DModelValid`, `HplFormula.DFrameValid`, `HplFormula.DValid`,
  `HplFormula.DSemanticEntails`, `HplFormula.dFrameValid_const_iff_frameValid`,
  `HplFormula.dValid_imp_valid`.

## Formalization notes

None in this module. (See `Papers/arxiv-2210.09630/FrameConditions.lean` and
`Papers/arxiv-2210.09630/README.md` `## Formalization Notes` concerning `AxDec` and
$T \times W$ frames.)
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section DerivedIff

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Derived classical biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : HplFormula P N₁ N₂) : HplFormula P N₁ N₂ := and (imp φ ψ) (imp ψ φ)
/-- Definitional expansion of `HplFormula.iff`. -/
lemma iff_def (φ ψ : HplFormula P N₁ N₂) : iff φ ψ = and (imp φ ψ) (imp ψ φ) := rfl
/-- Injectivity of `HplFormula.iff` in both arguments. -/
@[simp, grind =] theorem iff_inj {φ₁ ψ₁ φ₂ ψ₂ : HplFormula P N₁ N₂} :
    iff φ₁ ψ₁ = iff φ₂ ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by
  simp only [iff_def, and.injEq, imp_inj]; tauto
/-- Complexity of derived biconditional `iff φ ψ`. -/
@[simp, grind =] theorem complexity_iff (φ ψ : HplFormula P N₁ N₂) :
    (iff φ ψ).complexity = 2 * φ.complexity + 2 * ψ.complexity + 7 := by
  simp only [iff_def, complexity_and, complexity_imp]; omega
/-- First-dimension nominals of `iff φ ψ`. -/
@[simp, grind =] theorem noms1_iff (φ ψ : HplFormula P N₁ N₂) :
    (iff φ ψ).noms1 = φ.noms1 ∪ ψ.noms1 := by
  simp [iff_def, Set.union_comm]
/-- Second-dimension nominals of `iff φ ψ`. -/
@[simp, grind =] theorem noms2_iff (φ ψ : HplFormula P N₁ N₂) :
    (iff φ ψ).noms2 = φ.noms2 ∪ ψ.noms2 := by
  simp [iff_def, Set.union_comm]

end DerivedIff

section ProductRelations

/-- Horizontal accessibility relation $R_h$ induced on $W_1 \times W_2$ by $R_1 \subseteq
W_1 \times W_1$: $(x, y) R_h (x', y')$ iff $x R_1 x'$ and $y = y'$. -/
def horizRel {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) : SetRel (W₁ × W₂) (W₁ × W₂) :=
  {p | (p.1.1, p.2.1) ∈ R₁ ∧ p.1.2 = p.2.2}
/-- Definitional expansion of `HplFormula.horizRel`. -/
lemma horizRel_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) :
    horizRel (W₂ := W₂) R₁ = {p | (p.1.1, p.2.1) ∈ R₁ ∧ p.1.2 = p.2.2} := rfl
/-- Membership characterization for `HplFormula.horizRel`. -/
@[simp, grind =] theorem mem_horizRel {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {w w' : W₁ × W₂} :
    (w, w') ∈ horizRel R₁ ↔ (w.1, w'.1) ∈ R₁ ∧ w.2 = w'.2 := Iff.rfl

/-- Vertical accessibility relation $R_v$ induced on $W_1 \times W_2$ by $R_2 \subseteq
W_2 \times W_2$: $(x, y) R_v (x', y')$ iff $x = x'$ and $y R_2 y'$. -/
def vertRel {W₁ W₂ : Type*} (R₂ : SetRel W₂ W₂) : SetRel (W₁ × W₂) (W₁ × W₂) :=
  {p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂}
/-- Definitional expansion of `HplFormula.vertRel`. -/
lemma vertRel_def {W₁ W₂ : Type*} (R₂ : SetRel W₂ W₂) :
    vertRel (W₁ := W₁) R₂ = {p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂} := rfl
/-- Membership characterization for `HplFormula.vertRel`. -/
@[simp, grind =] theorem mem_vertRel {W₁ W₂ : Type*} {R₂ : SetRel W₂ W₂} {w w' : W₁ × W₂} :
    (w, w') ∈ vertRel R₂ ↔ w.1 = w'.1 ∧ (w.2, w'.2) ∈ R₂ := Iff.rfl

/-- Dependent vertical accessibility relation $R_v$ induced on $W_1 \times W_2$ by
$(R_2(x))_{x \in W_1}$: $(x, y) R_v (x', y')$ iff $x = x'$ and $y R_2(x) y'$. -/
def depVertRel {W₁ W₂ : Type*} (R₂ : W₁ → SetRel W₂ W₂) : SetRel (W₁ × W₂) (W₁ × W₂) :=
  {p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ p.1.1}
/-- Definitional expansion of `HplFormula.depVertRel`. -/
lemma depVertRel_def {W₁ W₂ : Type*} (R₂ : W₁ → SetRel W₂ W₂) :
    depVertRel R₂ = {p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ R₂ p.1.1} := rfl
/-- Membership characterization for `HplFormula.depVertRel`. -/
@[simp, grind =] theorem mem_depVertRel {W₁ W₂ : Type*} {R₂ : W₁ → SetRel W₂ W₂}
    {w w' : W₁ × W₂} :
    (w, w') ∈ depVertRel R₂ ↔ w.1 = w'.1 ∧ (w.2, w'.2) ∈ R₂ w.1 := Iff.rfl
/-- A constant family of vertical relations reduces `depVertRel` to `vertRel`. -/
@[simp] theorem depVertRel_const {W₁ W₂ : Type*} (R₂ : SetRel W₂ W₂) :
    depVertRel (fun _ : W₁ ↦ R₂) = vertRel R₂ := rfl

/-- Product-model hybrid valuation predicate on $V : \mathbf{Prop} \sqcup \mathbf{Nom}_1
\sqcup \mathbf{Nom}_2 \to \mathcal{P}(W_1 \times W_2)$: each $i \in \mathbf{Nom}_1$ denotes a
vertical strip $\{x\} \times W_2$ and each $a \in \mathbf{Nom}_2$ denotes a horizontal strip
$W_1 \times \{y\}$. -/
def IsHybridValuation {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}
    (V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)) : Prop :=
  (∀ i : N₁, ∃ x : W₁, V (.inr (.inl i)) = ({x} : Set W₁) ×ˢ (Set.univ : Set W₂)) ∧
  (∀ a : N₂, ∃ y : W₂, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({y} : Set W₂))
/-- Definitional expansion of `HplFormula.IsHybridValuation`. -/
lemma isHybridValuation_def {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}
    (V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)) :
    IsHybridValuation V =
      ((∀ i : N₁, ∃ x : W₁, V (.inr (.inl i)) = ({x} : Set W₁) ×ˢ (Set.univ : Set W₂)) ∧
       (∀ a : N₂, ∃ y : W₂, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({y} : Set W₂))) := rfl
/-- Unfolding equivalence for `HplFormula.IsHybridValuation`. -/
lemma isHybridValuation_iff {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}
    {V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)} :
    IsHybridValuation V ↔
      (∀ i : N₁, ∃ x : W₁, V (.inr (.inl i)) = ({x} : Set W₁) ×ˢ (Set.univ : Set W₂)) ∧
      (∀ a : N₂, ∃ y : W₂, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({y} : Set W₂)) := Iff.rfl

/-- Equivalence between the monolithic hybrid valuation condition `IsHybridValuation V` and
separated valuations `(valP, valN₁, valN₂)`. -/
theorem isHybridValuation_iff_exists_nomVal {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {W₁ W₂ : Type*} (V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)) :
    IsHybridValuation V ↔
      ∃ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
        (∀ p, V (.inl p) = valP p) ∧
        (∀ i, V (.inr (.inl i)) = ({valN₁ i} : Set W₁) ×ˢ (Set.univ : Set W₂)) ∧
        (∀ a, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({valN₂ a} : Set W₂)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun p ↦ V (.inl p), fun i ↦ Classical.choose (h₁ i), fun a ↦ Classical.choose (h₂ a),
      fun _ ↦ rfl, fun i ↦ Classical.choose_spec (h₁ i), fun a ↦ Classical.choose_spec (h₂ a)⟩
  · rintro ⟨_, valN₁, valN₂, _, hi, ha⟩
    exact ⟨fun i ↦ ⟨valN₁ i, hi i⟩, fun a ↦ ⟨valN₂ a, ha a⟩⟩

/-- When `W₂` is nonempty, each first-dimension nominal $i$ has a unique denotation $i^V \in W_1$
satisfying $V(i) = \{i^V\} \times W_2$. -/
theorem IsHybridValuation.nom1_unique {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}
    [Nonempty W₂] {V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)} (hV : IsHybridValuation V) (i : N₁) :
    ∃! x : W₁, V (.inr (.inl i)) = ({x} : Set W₁) ×ˢ (Set.univ : Set W₂) := by
  obtain ⟨x, hx⟩ := hV.1 i
  refine ⟨x, hx, fun x' hx' ↦ ?_⟩
  obtain ⟨y₀⟩ := ‹Nonempty W₂›
  have hmem : (x', y₀) ∈ ({x} : Set W₁) ×ˢ (Set.univ : Set W₂) := by
    rw [← hx, hx']
    exact ⟨Set.mem_singleton x', Set.mem_univ y₀⟩
  exact Set.mem_singleton_iff.mp hmem.1

/-- When `W₁` is nonempty, each second-dimension nominal $a$ has a unique denotation $a^V \in W_2$
satisfying $V(a) = W_1 \times \{a^V\}$. -/
theorem IsHybridValuation.nom2_unique {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}
    [Nonempty W₁] {V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)} (hV : IsHybridValuation V) (a : N₂) :
    ∃! y : W₂, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({y} : Set W₂) := by
  obtain ⟨y, hy⟩ := hV.2 a
  refine ⟨y, hy, fun y' hy' ↦ ?_⟩
  obtain ⟨x₀⟩ := ‹Nonempty W₁›
  have hmem : (x₀, y') ∈ (Set.univ : Set W₁) ×ˢ ({y} : Set W₂) := by
    rw [← hy, hy']
    exact ⟨Set.mem_univ x₀, Set.mem_singleton y'⟩
  exact Set.mem_singleton_iff.mp hmem.2

end ProductRelations

section Satisfaction

section DSatisfies

variable {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}

/-- Satisfaction relation $\mathfrak{M}, w \models \varphi$ on a dependent product Kripke model
with horizontal relation `R₁`, dependent vertical relation `R₂`, propositional valuation `valP`,
and nominal valuations `valN₁`, `valN₂`. -/
def dSatisfies (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (w : W₁ × W₂) : HplFormula P N₁ N₂ → Prop
  | .prop p => w ∈ valP p
  | .nom1 i => w.1 = valN₁ i
  | .nom2 a => w.2 = valN₂ a
  | .neg φ => ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ w φ
  | .and φ ψ =>
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ
  | .dia1 φ =>
      ∃ w', (w, w') ∈ horizRel R₁ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ
  | .dia2 φ =>
      ∃ w', (w, w') ∈ depVertRel R₂ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ
  | .at1 i φ => dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, w.2) φ
  | .at2 a φ => dSatisfies R₁ R₂ valP valN₁ valN₂ (w.1, valN₂ a) φ

variable (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
  (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)

/-- Definitional expansion of `HplFormula.dSatisfies`. -/
lemma dSatisfies_def (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ = match φ with
      | .prop p => w ∈ valP p
      | .nom1 i => w.1 = valN₁ i
      | .nom2 a => w.2 = valN₂ a
      | .neg ψ => ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ
      | .and ψ χ =>
          dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w χ
      | .dia1 ψ =>
          ∃ w', (w, w') ∈ horizRel R₁ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' ψ
      | .dia2 ψ =>
          ∃ w', (w, w') ∈ depVertRel R₂ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' ψ
      | .at1 i ψ => dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, w.2) ψ
      | .at2 a ψ => dSatisfies R₁ R₂ valP valN₁ valN₂ (w.1, valN₂ a) ψ := by
  cases φ <;> rfl

/-- Satisfaction of a propositional atom under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_prop (w : W₁ × W₂) (p : P) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.prop p) ↔ w ∈ valP p := Iff.rfl

/-- Satisfaction of a first-dimension nominal under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_nom1 (w : W₁ × W₂) (i : N₁) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.nom1 i) ↔ w.1 = valN₁ i := Iff.rfl

/-- Satisfaction of a second-dimension nominal under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_nom2 (w : W₁ × W₂) (a : N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.nom2 a) ↔ w.2 = valN₂ a := Iff.rfl

/-- Satisfaction of negation under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_neg (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.neg φ) ↔
      ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl

/-- Satisfaction of conjunction under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_and (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.and φ ψ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ := Iff.rfl

/-- Satisfaction of $\diamondsuit_1 \varphi$ in terms of `horizRel`. -/
theorem dSatisfies_dia1_horizRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.dia1 φ) ↔
      ∃ w', (w, w') ∈ horizRel R₁ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := Iff.rfl

/-- Coordinate characterization of $\diamondsuit_1 \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_dia1 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.dia1 φ) ↔
      ∃ x', (w.1, x') ∈ R₁ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ (x', w.2) φ := by
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx, hy⟩, hφ⟩
    exact ⟨x', hx, by rw [show y' = w.2 from hy.symm] at hφ; exact hφ⟩
  · rintro ⟨x', hx, hφ⟩
    exact ⟨(x', w.2), ⟨hx, rfl⟩, hφ⟩

/-- Satisfaction of $\diamondsuit_2 \varphi$ in terms of `depVertRel`. -/
theorem dSatisfies_dia2_depVertRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.dia2 φ) ↔
      ∃ w', (w, w') ∈ depVertRel R₂ ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := Iff.rfl

/-- Coordinate characterization of $\diamondsuit_2 \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_dia2 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.dia2 φ) ↔
      ∃ y', (w.2, y') ∈ R₂ w.1 ∧ dSatisfies R₁ R₂ valP valN₁ valN₂ (w.1, y') φ := by
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hx, hy⟩, hφ⟩
    exact ⟨y', hy, by rw [show x' = w.1 from hx.symm] at hφ; exact hφ⟩
  · rintro ⟨y', hy, hφ⟩
    exact ⟨(w.1, y'), ⟨rfl, hy⟩, hφ⟩

/-- Satisfaction of first-dimension satisfaction operator $@_i \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_at1 (w : W₁ × W₂) (i : N₁) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.at1 i φ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, w.2) φ := Iff.rfl

/-- Satisfaction of second-dimension satisfaction operator $@_a \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_at2 (w : W₁ × W₂) (a : N₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.at2 a φ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ (w.1, valN₂ a) φ := Iff.rfl

/-- Satisfaction of derived disjunction `or φ ψ` under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_or (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (or φ ψ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ∨ dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ := by
  classical simp only [or_def, dSatisfies_neg, dSatisfies_and]; tauto

/-- Satisfaction of derived implication `imp φ ψ` under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_imp (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (imp φ ψ) ↔
      (dSatisfies R₁ R₂ valP valN₁ valN₂ w φ → dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ) := by
  classical simp only [imp_def, dSatisfies_neg, dSatisfies_and]; tauto

/-- Satisfaction of derived biconditional `iff φ ψ` under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_iff (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (iff φ ψ) ↔
      (dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔ dSatisfies R₁ R₂ valP valN₁ valN₂ w ψ) := by
  classical simp only [iff_def, dSatisfies_and, dSatisfies_imp]; tauto

/-- Satisfaction of $\square_1 \varphi$ in terms of `horizRel`. -/
theorem dSatisfies_box1_horizRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (box1 φ) ↔
      ∀ w', (w, w') ∈ horizRel R₁ → dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  classical simp only [box1_def, dSatisfies_neg, dSatisfies_dia1_horizRel]; push Not; rfl

/-- Coordinate characterization of $\square_1 \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_box1 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (box1 φ) ↔
      ∀ x', (w.1, x') ∈ R₁ → dSatisfies R₁ R₂ valP valN₁ valN₂ (x', w.2) φ := by
  classical simp only [box1_def, dSatisfies_neg, dSatisfies_dia1]; push Not; rfl

/-- Satisfaction of $\square_2 \varphi$ in terms of `depVertRel`. -/
theorem dSatisfies_box2_depVertRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (box2 φ) ↔
      ∀ w', (w, w') ∈ depVertRel R₂ → dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  classical simp only [box2_def, dSatisfies_neg, dSatisfies_dia2_depVertRel]; push Not; rfl

/-- Coordinate characterization of $\square_2 \varphi$ under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_box2 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (box2 φ) ↔
      ∀ y', (w.2, y') ∈ R₂ w.1 → dSatisfies R₁ R₂ valP valN₁ valN₂ (w.1, y') φ := by
  classical simp only [box2_def, dSatisfies_neg, dSatisfies_dia2]; push Not; rfl

/-- Derived tautology `verum p` is always satisfied under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_verum (w : W₁ × W₂) (p : P) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (verum p) ↔ True := by
  classical simp only [verum_def, dSatisfies_or, dSatisfies_prop, dSatisfies_neg]
  exact iff_true_intro (em _)

/-- Derived contradiction `falsum p` is never satisfied under `dSatisfies`. -/
@[simp, grind =] theorem dSatisfies_falsum (w : W₁ × W₂) (p : P) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (falsum p) ↔ False := by
  simp only [falsum_def, dSatisfies_and, dSatisfies_prop, dSatisfies_neg]
  exact iff_false_intro fun ⟨h, hnot⟩ ↦ hnot h

/-- Satisfaction of finite list conjunction `conjList l` under `dSatisfies`. -/
@[simp, grind =]
theorem dSatisfies_conjList [Nonempty P] (w : W₁ × W₂) (l : List (HplFormula P N₁ N₂)) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (conjList l) ↔
      ∀ γ ∈ l, dSatisfies R₁ R₂ valP valN₁ valN₂ w γ := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ tl' =>
      rw [conjList_cons_cons, dSatisfies_and, ih]
      simp only [List.mem_cons, forall_eq_or_imp]

/-- Satisfaction of finite list disjunction `disjList l` under `dSatisfies`. -/
@[simp, grind =]
theorem dSatisfies_disjList [Nonempty P] (w : W₁ × W₂) (l : List (HplFormula P N₁ N₂)) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (disjList l) ↔
      ∃ γ ∈ l, dSatisfies R₁ R₂ valP valN₁ valN₂ w γ := by
  induction l with
  | nil => simp
  | cons φ tl ih =>
    cases tl with
    | nil => simp
    | cons ψ tl' =>
      rw [disjList_cons_cons, dSatisfies_or, ih]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- Satisfaction of finite set conjunction `conjFinset Γ` under `dSatisfies`. -/
@[simp, grind =]
theorem dSatisfies_conjFinset [Nonempty P] (w : W₁ × W₂) (Γ : Finset (HplFormula P N₁ N₂)) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (conjFinset Γ) ↔
      ∀ γ ∈ Γ, dSatisfies R₁ R₂ valP valN₁ valN₂ w γ := by
  simp [conjFinset_def]

/-- Satisfaction of finite set disjunction `disjFinset Δ` under `dSatisfies`. -/
@[simp, grind =]
theorem dSatisfies_disjFinset [Nonempty P] (w : W₁ × W₂) (Δ : Finset (HplFormula P N₁ N₂)) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (disjFinset Δ) ↔
      ∃ δ ∈ Δ, dSatisfies R₁ R₂ valP valN₁ valN₂ w δ := by
  simp [disjFinset_def]

end DSatisfies

section HplSatisfies

variable {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}

/-- Satisfaction relation $\mathfrak{M}, w \models \varphi$ on a product Kripke model (HPL)
with horizontal relation `R₁`, independent vertical relation `R₂`, propositional valuation `valP`,
and nominal valuations `valN₁`, `valN₂`. -/
def Satisfies (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) : Prop :=
  dSatisfies R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ

variable (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
  (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)

/-- Definitional expansion of `HplFormula.Satisfies`. -/
lemma satisfies_def (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w φ =
      dSatisfies R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ := rfl

/-- Bridge between HPL `Satisfies` and constant-family HdPL `dSatisfies`. -/
lemma satisfies_iff_dSatisfies (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      dSatisfies R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ := Iff.rfl

/-- Satisfaction of a propositional atom under `Satisfies`. -/
@[simp, grind =] theorem satisfies_prop (w : W₁ × W₂) (p : P) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.prop p) ↔ w ∈ valP p := Iff.rfl

/-- Satisfaction of a first-dimension nominal under `Satisfies`. -/
@[simp, grind =] theorem satisfies_nom1 (w : W₁ × W₂) (i : N₁) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.nom1 i) ↔ w.1 = valN₁ i := Iff.rfl

/-- Satisfaction of a second-dimension nominal under `Satisfies`. -/
@[simp, grind =] theorem satisfies_nom2 (w : W₁ × W₂) (a : N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.nom2 a) ↔ w.2 = valN₂ a := Iff.rfl

/-- Satisfaction of negation under `Satisfies`. -/
@[simp, grind =] theorem satisfies_neg (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.neg φ) ↔
      ¬ Satisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl
/-- Satisfaction of conjunction under `Satisfies`. -/
@[simp, grind =] theorem satisfies_and (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.and φ ψ) ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ w φ ∧ Satisfies R₁ R₂ valP valN₁ valN₂ w ψ := Iff.rfl
/-- Satisfaction of $\diamondsuit_1 \varphi$ in terms of `horizRel` under `Satisfies`. -/
theorem satisfies_dia1_horizRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.dia1 φ) ↔
      ∃ w', (w, w') ∈ horizRel R₁ ∧ Satisfies R₁ R₂ valP valN₁ valN₂ w' φ := Iff.rfl
/-- Coordinate characterization of $\diamondsuit_1 \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_dia1 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.dia1 φ) ↔
      ∃ x', (w.1, x') ∈ R₁ ∧ Satisfies R₁ R₂ valP valN₁ valN₂ (x', w.2) φ :=
  dSatisfies_dia1 R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ
/-- Satisfaction of $\diamondsuit_2 \varphi$ in terms of `vertRel` under `Satisfies`. -/
theorem satisfies_dia2_vertRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.dia2 φ) ↔
      ∃ w', (w, w') ∈ vertRel R₂ ∧ Satisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  rw [satisfies_def, dSatisfies_dia2_depVertRel, depVertRel_const]; rfl
/-- Coordinate characterization of $\diamondsuit_2 \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_dia2 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.dia2 φ) ↔
      ∃ y', (w.2, y') ∈ R₂ ∧ Satisfies R₁ R₂ valP valN₁ valN₂ (w.1, y') φ :=
  dSatisfies_dia2 R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ
/-- Satisfaction of $@_i \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_at1 (w : W₁ × W₂) (i : N₁) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.at1 i φ) ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ (valN₁ i, w.2) φ := Iff.rfl
/-- Satisfaction of $@_a \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_at2 (w : W₁ × W₂) (a : N₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (.at2 a φ) ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ (w.1, valN₂ a) φ := Iff.rfl
/-- Satisfaction of derived disjunction `or φ ψ` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_or (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (or φ ψ) ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ w φ ∨ Satisfies R₁ R₂ valP valN₁ valN₂ w ψ :=
  dSatisfies_or R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ ψ
/-- Satisfaction of derived implication `imp φ ψ` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_imp (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (imp φ ψ) ↔
      (Satisfies R₁ R₂ valP valN₁ valN₂ w φ → Satisfies R₁ R₂ valP valN₁ valN₂ w ψ) :=
  dSatisfies_imp R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ ψ
/-- Satisfaction of derived biconditional `iff φ ψ` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_iff (w : W₁ × W₂) (φ ψ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (iff φ ψ) ↔
      (Satisfies R₁ R₂ valP valN₁ valN₂ w φ ↔ Satisfies R₁ R₂ valP valN₁ valN₂ w ψ) :=
  dSatisfies_iff R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ ψ
/-- Satisfaction of $\square_1 \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_box1 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (box1 φ) ↔
      ∀ x', (w.1, x') ∈ R₁ → Satisfies R₁ R₂ valP valN₁ valN₂ (x', w.2) φ :=
  dSatisfies_box1 R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ
/-- Satisfaction of $\square_2 \varphi$ in terms of `vertRel` under `Satisfies`. -/
theorem satisfies_box2_vertRel (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (box2 φ) ↔
      ∀ w', (w, w') ∈ vertRel R₂ → Satisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  rw [satisfies_def, dSatisfies_box2_depVertRel, depVertRel_const]; rfl
/-- Satisfaction of $\square_2 \varphi$ under `Satisfies`. -/
@[simp, grind =] theorem satisfies_box2 (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (box2 φ) ↔
      ∀ y', (w.2, y') ∈ R₂ → Satisfies R₁ R₂ valP valN₁ valN₂ (w.1, y') φ :=
  dSatisfies_box2 R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ
/-- Derived tautology `verum p` is always satisfied under `Satisfies`. -/
@[simp, grind =] theorem satisfies_verum (w : W₁ × W₂) (p : P) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (verum p) ↔ True :=
  dSatisfies_verum R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w p
/-- Derived contradiction `falsum p` is never satisfied under `Satisfies`. -/
@[simp, grind =] theorem satisfies_falsum (w : W₁ × W₂) (p : P) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (falsum p) ↔ False :=
  dSatisfies_falsum R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w p
/-- Satisfaction of finite list conjunction `conjList l` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_conjList [Nonempty P] (w : W₁ × W₂)
    (l : List (HplFormula P N₁ N₂)) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (conjList l) ↔
      ∀ γ ∈ l, Satisfies R₁ R₂ valP valN₁ valN₂ w γ :=
  dSatisfies_conjList R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w l
/-- Satisfaction of finite list disjunction `disjList l` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_disjList [Nonempty P] (w : W₁ × W₂)
    (l : List (HplFormula P N₁ N₂)) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (disjList l) ↔
      ∃ γ ∈ l, Satisfies R₁ R₂ valP valN₁ valN₂ w γ :=
  dSatisfies_disjList R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w l
/-- Satisfaction of finite set conjunction `conjFinset Γ` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_conjFinset [Nonempty P] (w : W₁ × W₂)
    (Γ : Finset (HplFormula P N₁ N₂)) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (conjFinset Γ) ↔
      ∀ γ ∈ Γ, Satisfies R₁ R₂ valP valN₁ valN₂ w γ :=
  dSatisfies_conjFinset R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w Γ
/-- Satisfaction of finite set disjunction `disjFinset Δ` under `Satisfies`. -/
@[simp, grind =] theorem satisfies_disjFinset [Nonempty P] (w : W₁ × W₂)
    (Δ : Finset (HplFormula P N₁ N₂)) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w (disjFinset Δ) ↔
      ∃ δ ∈ Δ, Satisfies R₁ R₂ valP valN₁ valN₂ w δ :=
  dSatisfies_disjFinset R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w Δ

end HplSatisfies

section NominalLiteralReduction

variable {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}

/-- Satisfaction of a first-dimension nominal literal depends only on the first coordinate. -/
theorem IsNom1Lit.dSatisfies_congr_snd {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {φ : HplFormula P N₁ N₂} (hφ : IsNom1Lit φ) {w w' : W₁ × W₂} (hw : w.1 = w'.1) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  rcases hφ with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> simp [hw]

/-- Satisfaction of a second-dimension nominal literal depends only on the second coordinate. -/
theorem IsNom2Lit.dSatisfies_congr_fst {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {φ : HplFormula P N₁ N₂} (hφ : IsNom2Lit φ) {w w' : W₁ × W₂} (hw : w.2 = w'.2) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔ dSatisfies R₁ R₂ valP valN₁ valN₂ w' φ := by
  rcases hφ with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> simp [hw]

/-- Soundness of the `[Red₁]` reduction principle for second-dimension nominal literals. -/
theorem dSatisfies_at1_of_isNom2Lit {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {i : N₁} {φ : HplFormula P N₁ N₂} (hφ : IsNom2Lit φ) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.at1 i φ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  hφ.dSatisfies_congr_fst rfl

/-- Soundness of the `[Red₂]` reduction principle for first-dimension nominal literals. -/
theorem dSatisfies_at2_of_isNom1Lit {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {a : N₂} {φ : HplFormula P N₁ N₂} (hφ : IsNom1Lit φ) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w (.at2 a φ) ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  hφ.dSatisfies_congr_snd rfl

end NominalLiteralReduction

end Satisfaction

section CoincidenceAndUpdates

variable {P : Type u} {N₁ : Type v} {N₂ : Type w} {W₁ W₂ : Type*}

/-- Nominal coincidence lemma for `dSatisfies`: changing `valN₁` and `valN₂` outside
`φ.noms1` and `φ.noms2` preserves truth of `φ`. -/
theorem dSatisfies_congr {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ valN₁' : N₁ → W₁} {valN₂ valN₂' : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h₁ : ∀ i ∈ φ.noms1, valN₁ i = valN₁' i)
    (h₂ : ∀ a ∈ φ.noms2, valN₂ a = valN₂' a) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      dSatisfies R₁ R₂ valP valN₁' valN₂' w φ := by
  induction φ generalizing w with
  | prop p => rfl
  | nom1 i =>
    have hi : valN₁ i = valN₁' i := h₁ i (by simp)
    simp [hi]
  | nom2 a =>
    have ha : valN₂ a = valN₂' a := h₂ a (by simp)
    simp [ha]
  | neg ψ ih => exact not_congr (ih h₁ h₂)
  | and ψ χ ih₁ ih₂ =>
    refine and_congr ?_ ?_
    · exact ih₁ (fun i hi ↦ h₁ i (by simp [hi])) (fun a ha ↦ h₂ a (by simp [ha]))
    · exact ih₂ (fun i hi ↦ h₁ i (by simp [hi])) (fun a ha ↦ h₂ a (by simp [ha]))
  | dia1 ψ ih =>
    simp only [dSatisfies_dia1]
    exact exists_congr fun x' ↦ and_congr_right fun _ ↦ ih h₁ h₂
  | dia2 ψ ih =>
    simp only [dSatisfies_dia2]
    exact exists_congr fun y' ↦ and_congr_right fun _ ↦ ih h₁ h₂
  | at1 i ψ ih =>
    have hi : valN₁ i = valN₁' i := h₁ i (by simp)
    simp only [dSatisfies_at1, hi]
    exact ih (fun j hj ↦ h₁ j (by simp [hj])) (fun a ha ↦ h₂ a (by simp [ha]))
  | at2 a ψ ih =>
    have ha : valN₂ a = valN₂' a := h₂ a (by simp)
    simp only [dSatisfies_at2, ha]
    exact ih (fun i hi ↦ h₁ i (by simp [hi])) (fun b hb ↦ h₂ b (by simp [hb]))

/-- Nominal coincidence lemma for HPL `Satisfies`. -/
theorem satisfies_congr {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ valN₁' : N₁ → W₁} {valN₂ valN₂' : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h₁ : ∀ i ∈ φ.noms1, valN₁ i = valN₁' i)
    (h₂ : ∀ a ∈ φ.noms2, valN₂ a = valN₂' a) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      Satisfies R₁ R₂ valP valN₁' valN₂' w φ :=
  dSatisfies_congr h₁ h₂

/-- Single first-dimension nominal coincidence for `dSatisfies` without `DecidableEq`. -/
theorem dSatisfies_congr_single_nom1 {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ valN₁' : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {i : N₁}
    (hi : i ∉ φ.noms1) (hagree : ∀ j, j ≠ i → valN₁ j = valN₁' j) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      dSatisfies R₁ R₂ valP valN₁' valN₂ w φ :=
  dSatisfies_congr (fun j hj ↦ hagree j (fun hEq ↦ hi (hEq ▸ hj))) (fun _ _ ↦ rfl)

/-- Single second-dimension nominal coincidence for `dSatisfies` without `DecidableEq`. -/
theorem dSatisfies_congr_single_nom2 {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ valN₂' : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {a : N₂}
    (ha : a ∉ φ.noms2) (hagree : ∀ b, b ≠ a → valN₂ b = valN₂' b) :
    dSatisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂' w φ :=
  dSatisfies_congr (fun _ _ ↦ rfl) (fun b hb ↦ hagree b (fun hEq ↦ ha (hEq ▸ hb)))

/-- Single first-dimension nominal coincidence for HPL `Satisfies` without `DecidableEq`. -/
theorem satisfies_congr_single_nom1 {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ valN₁' : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {i : N₁}
    (hi : i ∉ φ.noms1) (hagree : ∀ j, j ≠ i → valN₁ j = valN₁' j) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      Satisfies R₁ R₂ valP valN₁' valN₂ w φ :=
  dSatisfies_congr_single_nom1 hi hagree

/-- Single second-dimension nominal coincidence for HPL `Satisfies` without `DecidableEq`. -/
theorem satisfies_congr_single_nom2 {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ valN₂' : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {a : N₂}
    (ha : a ∉ φ.noms2) (hagree : ∀ b, b ≠ a → valN₂ b = valN₂' b) :
    Satisfies R₁ R₂ valP valN₁ valN₂ w φ ↔
      Satisfies R₁ R₂ valP valN₁ valN₂' w φ :=
  dSatisfies_congr_single_nom2 ha hagree

/-- Updating `valN₁` at a fresh nominal `i ∉ φ.noms1` preserves `dSatisfies`. -/
theorem dSatisfies_update_valN1 [DecidableEq N₁] {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {i : N₁} (hi : i ∉ φ.noms1) (x : W₁) :
    dSatisfies R₁ R₂ valP (Function.update valN₁ i x) valN₂ w φ ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  (dSatisfies_congr_single_nom1 hi (fun _ hj ↦ (Function.update_of_ne hj x valN₁).symm)).symm

/-- Updating `valN₂` at a fresh nominal `a ∉ φ.noms2` preserves `dSatisfies`. -/
theorem dSatisfies_update_valN2 [DecidableEq N₂] {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {a : N₂} (ha : a ∉ φ.noms2) (y : W₂) :
    dSatisfies R₁ R₂ valP valN₁ (Function.update valN₂ a y) w φ ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  (dSatisfies_congr_single_nom2 ha (fun _ hb ↦ (Function.update_of_ne hb y valN₂).symm)).symm

/-- Updating `valN₁` at a fresh nominal `i ∉ φ.noms1` preserves HPL `Satisfies`. -/
theorem satisfies_update_valN1 [DecidableEq N₁] {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {i : N₁} (hi : i ∉ φ.noms1) (x : W₁) :
    Satisfies R₁ R₂ valP (Function.update valN₁ i x) valN₂ w φ ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  dSatisfies_update_valN1 hi x

/-- Updating `valN₂` at a fresh nominal `a ∉ φ.noms2` preserves HPL `Satisfies`. -/
theorem satisfies_update_valN2 [DecidableEq N₂] {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂} {a : N₂} (ha : a ∉ φ.noms2) (y : W₂) :
    Satisfies R₁ R₂ valP valN₁ (Function.update valN₂ a y) w φ ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  dSatisfies_update_valN2 ha y

end CoincidenceAndUpdates

section ValidityAndEntailment

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Model validity $\mathfrak{M} \models \varphi$ in a dependent product Kripke model. -/
def DModelValid {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ w : W₁ × W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ w φ
/-- Definitional expansion of `HplFormula.DModelValid`. -/
lemma dModelValid_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (φ : HplFormula P N₁ N₂) :
    DModelValid R₁ R₂ valP valN₁ valN₂ φ =
      ∀ w : W₁ × W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := rfl
/-- Characterization of `HplFormula.DModelValid`. -/
@[simp, grind =] theorem dModelValid_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {φ : HplFormula P N₁ N₂} :
    DModelValid R₁ R₂ valP valN₁ valN₂ φ ↔
      ∀ w : W₁ × W₂, dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl

/-- Frame validity $\mathfrak{F} \models \varphi$ on a dependent product Kripke frame. -/
def DFrameValid {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
    DModelValid R₁ R₂ valP valN₁ valN₂ φ
/-- Definitional expansion of `HplFormula.DFrameValid`. -/
lemma dFrameValid_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (φ : HplFormula P N₁ N₂) :
    DFrameValid R₁ R₂ φ =
      ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
        DModelValid R₁ R₂ valP valN₁ valN₂ φ := rfl
/-- Characterization of `HplFormula.DFrameValid`. -/
@[simp, grind =] theorem dFrameValid_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁}
    {R₂ : W₁ → SetRel W₂ W₂} {φ : HplFormula P N₁ N₂} :
    DFrameValid R₁ R₂ φ ↔
      ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (w : W₁ × W₂),
        dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl

/-- Universal HdPL validity $\models \varphi$ across all nonempty countable dependent product
frames. -/
def DValid (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂), DFrameValid R₁ R₂ φ
/-- Definitional expansion of `HplFormula.DValid`. -/
lemma dValid_def (φ : HplFormula P N₁ N₂) :
    DValid φ =
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂), DFrameValid R₁ R₂ φ := rfl
/-- Characterization of `HplFormula.DValid`. -/
lemma dValid_iff {φ : HplFormula P N₁ N₂} :
    DValid φ ↔
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂), DFrameValid R₁ R₂ φ := Iff.rfl

/-- Semantic entailment $\Gamma \models \Delta$ in HdPL. -/
def DSemanticEntails [Nonempty P] (Γ Δ : Finset (HplFormula P N₁ N₂)) : Prop :=
  DValid (imp (conjFinset Γ) (disjFinset Δ))
/-- Definitional expansion of `HplFormula.DSemanticEntails`. -/
lemma dSemanticEntails_def [Nonempty P] (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    DSemanticEntails Γ Δ = DValid (imp (conjFinset Γ) (disjFinset Δ)) := rfl
/-- Semantic characterization of `HplFormula.DSemanticEntails`. -/
theorem dSemanticEntails_iff [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)} :
    DSemanticEntails Γ Δ ↔
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
        (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (w : W₁ × W₂),
        (∀ γ ∈ Γ, dSatisfies R₁ R₂ valP valN₁ valN₂ w γ) →
          ∃ δ ∈ Δ, dSatisfies R₁ R₂ valP valN₁ valN₂ w δ := by
  simp [DSemanticEntails, DValid]

/-- Model validity $\mathfrak{M} \models \varphi$ in a product Kripke model (HPL). -/
def ModelValid {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ w : W₁ × W₂, Satisfies R₁ R₂ valP valN₁ valN₂ w φ
/-- Definitional expansion of `HplFormula.ModelValid`. -/
lemma modelValid_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (φ : HplFormula P N₁ N₂) :
    ModelValid R₁ R₂ valP valN₁ valN₂ φ =
      ∀ w : W₁ × W₂, Satisfies R₁ R₂ valP valN₁ valN₂ w φ := rfl
/-- Characterization of `HplFormula.ModelValid`. -/
@[simp, grind =] theorem modelValid_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂} {φ : HplFormula P N₁ N₂} :
    ModelValid R₁ R₂ valP valN₁ valN₂ φ ↔
      ∀ w : W₁ × W₂, Satisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl

/-- Frame validity $\mathfrak{F} \models \varphi$ on a product Kripke frame (HPL). -/
def FrameValid {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
    ModelValid R₁ R₂ valP valN₁ valN₂ φ
/-- Definitional expansion of `HplFormula.FrameValid`. -/
lemma frameValid_def {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (φ : HplFormula P N₁ N₂) :
    FrameValid R₁ R₂ φ =
      ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
        ModelValid R₁ R₂ valP valN₁ valN₂ φ := rfl
/-- Characterization of `HplFormula.FrameValid`. -/
@[simp, grind =] theorem frameValid_iff {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {φ : HplFormula P N₁ N₂} :
    FrameValid R₁ R₂ φ ↔
      ∀ (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (w : W₁ × W₂),
        Satisfies R₁ R₂ valP valN₁ valN₂ w φ := Iff.rfl

/-- Universal HPL validity $\models \varphi$ across all nonempty countable product frames. -/
def Valid (φ : HplFormula P N₁ N₂) : Prop :=
  ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂), FrameValid R₁ R₂ φ
/-- Definitional expansion of `HplFormula.Valid`. -/
lemma valid_def (φ : HplFormula P N₁ N₂) :
    Valid φ =
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂), FrameValid R₁ R₂ φ := rfl
/-- Characterization of `HplFormula.Valid`. -/
lemma valid_iff {φ : HplFormula P N₁ N₂} :
    Valid φ ↔
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂), FrameValid R₁ R₂ φ := Iff.rfl

/-- Semantic entailment $\Gamma \models \Delta$ in HPL. -/
def SemanticEntails [Nonempty P] (Γ Δ : Finset (HplFormula P N₁ N₂)) : Prop :=
  Valid (imp (conjFinset Γ) (disjFinset Δ))
/-- Definitional expansion of `HplFormula.SemanticEntails`. -/
lemma semanticEntails_def [Nonempty P] (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SemanticEntails Γ Δ = Valid (imp (conjFinset Γ) (disjFinset Δ)) := rfl
/-- Semantic characterization of `HplFormula.SemanticEntails`. -/
theorem semanticEntails_iff [Nonempty P] {Γ Δ : Finset (HplFormula P N₁ N₂)} :
    SemanticEntails Γ Δ ↔
      ∀ {W₁ W₂ : Type} [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
        (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
        (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂) (w : W₁ × W₂),
        (∀ γ ∈ Γ, Satisfies R₁ R₂ valP valN₁ valN₂ w γ) →
          ∃ δ ∈ Δ, Satisfies R₁ R₂ valP valN₁ valN₂ w δ := by
  simp [SemanticEntails, Valid]

/-- Constant-family HdPL model validity agrees with HPL `ModelValid`. -/
theorem dModelValid_const_iff_modelValid {W₁ W₂ : Type*}
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {valP : P → Set (W₁ × W₂)}
    {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂} {φ : HplFormula P N₁ N₂} :
    DModelValid R₁ (fun _ ↦ R₂) valP valN₁ valN₂ φ ↔
      ModelValid R₁ R₂ valP valN₁ valN₂ φ := Iff.rfl

/-- Constant-family dependent product frame validity agrees with HPL `FrameValid`. -/
theorem dFrameValid_const_iff_frameValid {W₁ W₂ : Type*}
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} {φ : HplFormula P N₁ N₂} :
    DFrameValid R₁ (fun _ ↦ R₂) φ ↔ FrameValid R₁ R₂ φ := Iff.rfl

/-- Every universally HdPL-valid formula is universally HPL-valid. -/
theorem dValid_imp_valid {φ : HplFormula P N₁ N₂} (hφ : DValid φ) : Valid φ :=
  fun R₁ R₂ ↦ (dFrameValid_const_iff_frameValid).mp (hφ R₁ (fun _ ↦ R₂))

/-- Every HdPL semantic entailment is an HPL semantic entailment. -/
theorem dSemanticEntails_imp_semanticEntails [Nonempty P]
    {Γ Δ : Finset (HplFormula P N₁ N₂)} (h : DSemanticEntails Γ Δ) :
    SemanticEntails Γ Δ :=
  dValid_imp_valid h

/-- Frame validity `FrameValid R₁ R₂ φ` agrees with universal quantification over monolithic
hybrid valuations `V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)` satisfying `IsHybridValuation V`. -/
theorem frameValid_iff_forall_isHybridValuation {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (φ : HplFormula P N₁ N₂) :
    FrameValid R₁ R₂ φ ↔
      ∀ (V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)) (_ : IsHybridValuation V)
        (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂),
        (∀ p, V (.inl p) = valP p) →
        (∀ i, V (.inr (.inl i)) = ({valN₁ i} : Set W₁) ×ˢ (Set.univ : Set W₂)) →
        (∀ a, V (.inr (.inr a)) = (Set.univ : Set W₁) ×ˢ ({valN₂ a} : Set W₂)) →
        ModelValid R₁ R₂ valP valN₁ valN₂ φ := by
  constructor
  · intro hval V _ valP valN₁ valN₂ _ _ _
    exact hval valP valN₁ valN₂
  · intro hV valP valN₁ valN₂
    let V : P ⊕ N₁ ⊕ N₂ → Set (W₁ × W₂)
      | .inl p => valP p
      | .inr (.inl i) => ({valN₁ i} : Set W₁) ×ˢ (Set.univ : Set W₂)
      | .inr (.inr a) => (Set.univ : Set W₁) ×ˢ ({valN₂ a} : Set W₂)
    have hhyb : IsHybridValuation V := ⟨fun i ↦ ⟨valN₁ i, rfl⟩, fun a ↦ ⟨valN₂ a, rfl⟩⟩
    exact hV V hhyb valP valN₁ valN₂ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Modus ponens for `DModelValid`. -/
theorem DModelValid.mp {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {φ ψ : HplFormula P N₁ N₂}
    (himp : DModelValid R₁ R₂ valP valN₁ valN₂ (imp φ ψ))
    (hφ : DModelValid R₁ R₂ valP valN₁ valN₂ φ) :
    DModelValid R₁ R₂ valP valN₁ valN₂ ψ :=
  fun w ↦ (dSatisfies_imp R₁ R₂ valP valN₁ valN₂ w φ ψ).mp (himp w) (hφ w)

/-- Modus ponens for `DFrameValid`. -/
theorem DFrameValid.mp {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {φ ψ : HplFormula P N₁ N₂}
    (himp : DFrameValid R₁ R₂ (imp φ ψ)) (hφ : DFrameValid R₁ R₂ φ) :
    DFrameValid R₁ R₂ ψ :=
  fun valP valN₁ valN₂ ↦ (himp valP valN₁ valN₂).mp (hφ valP valN₁ valN₂)

/-- Modus ponens for `DValid`. -/
theorem DValid.mp {φ ψ : HplFormula P N₁ N₂} (himp : DValid (imp φ ψ)) (hφ : DValid φ) :
    DValid ψ :=
  fun R₁ R₂ ↦ (himp R₁ R₂).mp (hφ R₁ R₂)

/-- Modus ponens for `ModelValid`. -/
theorem ModelValid.mp {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {φ ψ : HplFormula P N₁ N₂}
    (himp : ModelValid R₁ R₂ valP valN₁ valN₂ (imp φ ψ))
    (hφ : ModelValid R₁ R₂ valP valN₁ valN₂ φ) :
    ModelValid R₁ R₂ valP valN₁ valN₂ ψ :=
  fun w ↦ (satisfies_imp R₁ R₂ valP valN₁ valN₂ w φ ψ).mp (himp w) (hφ w)

/-- Modus ponens for `FrameValid`. -/
theorem FrameValid.mp {W₁ W₂ : Type*} {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {φ ψ : HplFormula P N₁ N₂}
    (himp : FrameValid R₁ R₂ (imp φ ψ)) (hφ : FrameValid R₁ R₂ φ) :
    FrameValid R₁ R₂ ψ :=
  fun valP valN₁ valN₂ ↦ (himp valP valN₁ valN₂).mp (hφ valP valN₁ valN₂)

/-- Modus ponens for `Valid`. -/
theorem Valid.mp {φ ψ : HplFormula P N₁ N₂} (himp : Valid (imp φ ψ)) (hφ : Valid φ) :
    Valid ψ :=
  fun R₁ R₂ ↦ (himp R₁ R₂).mp (hφ R₁ R₂)

/-- Reduction axiom $\mathrm{Red}@_1$: $@_i a \leftrightarrow a$ is valid on every d-product
frame. -/
theorem dFrameValid_red1 {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (i : N₁) (a : N₂) :
    DFrameValid R₁ R₂ (iff (at1 i (nom2 a)) (nom2 a) : HplFormula P N₁ N₂) := by
  intro _ _ _ _
  simp

/-- Reduction axiom $\mathrm{Red}@_2$: $@_a i \leftrightarrow i$ is valid on every d-product
frame. -/
theorem dFrameValid_red2 {W₁ W₂ : Type*} (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (a : N₂) (i : N₁) :
    DFrameValid R₁ R₂ (iff (at2 a (nom1 i)) (nom1 i) : HplFormula P N₁ N₂) := by
  intro _ _ _ _
  simp

/-- Reduction axiom $\mathrm{Red}@_1$ is universally HdPL-valid. -/
theorem dValid_red1 (i : N₁) (a : N₂) :
    DValid (iff (at1 i (nom2 a)) (nom2 a) : HplFormula P N₁ N₂) :=
  fun R₁ R₂ ↦ dFrameValid_red1 R₁ R₂ i a

/-- Reduction axiom $\mathrm{Red}@_2$ is universally HdPL-valid. -/
theorem dValid_red2 (a : N₂) (i : N₁) :
    DValid (iff (at2 a (nom1 i)) (nom1 i) : HplFormula P N₁ N₂) :=
  fun R₁ R₂ ↦ dFrameValid_red2 R₁ R₂ a i

/-- Introduction time/place meeting formula
$@_i @_a p \land \diamondsuit_1 i \land \diamondsuit_2 a \to \diamondsuit_1\diamondsuit_2 p$
is universally HPL-valid. -/
theorem valid_meetingExample (p : P) (i : N₁) (a : N₂) :
    Valid (imp (and (and (at1 i (at2 a (prop p))) (dia1 (nom1 i))) (dia2 (nom2 a)))
      (dia1 (dia2 (prop p)))) := by
  intro _ _ _ _ _ _ R₁ R₂ valP valN₁ valN₂ w
  simp only [satisfies_imp, satisfies_and, satisfies_at1, satisfies_at2, satisfies_prop,
    satisfies_dia1, satisfies_nom1, satisfies_dia2, satisfies_nom2]
  rintro ⟨⟨hp, ⟨x', hx', rfl⟩⟩, ⟨y', hy', rfl⟩⟩
  exact ⟨valN₁ i, hx', valN₂ a, hy', hp⟩

/-- Introduction Facebook-logic formula
$\diamondsuit_1 i \land @_i \square_2 p \to \diamondsuit_1 \square_2 p$ is universally
HdPL-valid. -/
theorem dValid_facebookExample (p : P) (i : N₁) :
    DValid (imp (and (dia1 (nom1 i)) (at1 i (box2 (prop p)))) (dia1 (box2 (prop p))) :
      HplFormula P N₁ N₂) := by
  intro _ _ _ _ _ _ R₁ R₂ valP valN₁ valN₂ w
  simp only [dSatisfies_imp, dSatisfies_and, dSatisfies_dia1, dSatisfies_nom1, dSatisfies_at1,
    dSatisfies_box2, dSatisfies_prop]
  rintro ⟨⟨x', hx', rfl⟩, hbox⟩
  exact ⟨valN₁ i, hx', hbox⟩

/-- Hybrid definability of horizontal irreflexivity: for nonempty `W₂`, `R₁` is irreflexive iff
$@_i \neg \diamondsuit_1 i$ is valid on the dependent product frame `(R₁, R₂)`. -/
theorem isIrrefl_iff_dFrameValid_at1_neg_dia1_nom1 {W₁ W₂ : Type*}
    [Nonempty W₂] (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂) (i : N₁) :
    R₁.IsIrrefl ↔
      DFrameValid R₁ R₂ (at1 i (neg (dia1 (nom1 i))) : HplFormula P N₁ N₂) := by
  constructor
  · intro hIrr _ valN₁ _ w
    simp only [dSatisfies_at1, dSatisfies_neg, dSatisfies_dia1, dSatisfies_nom1]
    rintro ⟨x', hx', hEq⟩
    exact hIrr.irrefl _ (hEq ▸ hx')
  · intro hval
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨y₀⟩ := ‹Nonempty W₂›
    have hw := hval (fun _ ↦ ∅) (fun _ ↦ x) (fun _ ↦ y₀) (x, y₀)
    simp only [dSatisfies_at1, dSatisfies_neg, dSatisfies_dia1, dSatisfies_nom1, not_exists,
      not_and] at hw
    exact hw x hx rfl

/-- Hybrid definability of vertical irreflexivity: $R_2$ is irreflexive iff
$@_a \neg \diamondsuit_2 a$ is valid on the product frame `(R₁, R₂)`. -/
theorem isIrrefl_iff_frameValid_at2_neg_dia2_nom2 {W₁ W₂ : Type*}
    [Nonempty W₁] (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂) (a : N₂) :
    R₂.IsIrrefl ↔
      FrameValid R₁ R₂ (at2 a (neg (dia2 (nom2 a))) : HplFormula P N₁ N₂) := by
  constructor
  · intro hIrr _ _ valN₂ w
    simp only [satisfies_at2, satisfies_neg, satisfies_dia2, satisfies_nom2]
    rintro ⟨y', hy', hEq⟩
    exact hIrr.irrefl _ (hEq ▸ hy')
  · intro hval
    refine ⟨fun y hy ↦ ?_⟩
    obtain ⟨x₀⟩ := ‹Nonempty W₁›
    have hw := hval (fun _ ↦ ∅) (fun _ ↦ x₀) (fun _ ↦ y) (x₀, y)
    simp only [satisfies_at2, satisfies_neg, satisfies_dia2, satisfies_nom2, not_exists,
      not_and] at hw
    exact hw y hy rfl

end ValidityAndEntailment

section EquivalenceAndCountableReduction

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Transport of `dSatisfies` along bijections `e₁ : W₁ ≃ W₁'` and `e₂ : W₂ ≃ W₂'`. -/
theorem dSatisfies_equiv {W₁ W₂ W₁' W₂' : Type*}
    (e₁ : W₁ ≃ W₁') (e₂ : W₂ ≃ W₂')
    (R₁ : SetRel W₁ W₁) (R₂ : W₁ → SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    dSatisfies
        (Prod.map e₁.symm e₁.symm ⁻¹' R₁)
        (fun x' ↦ Prod.map e₂.symm e₂.symm ⁻¹' R₂ (e₁.symm x'))
        (fun p ↦ Prod.map e₁.symm e₂.symm ⁻¹' valP p)
        (e₁ ∘ valN₁) (e₂ ∘ valN₂) (e₁ w.1, e₂ w.2) φ ↔
      dSatisfies R₁ R₂ valP valN₁ valN₂ w φ := by
  induction φ generalizing w with
  | prop p => simp
  | nom1 i => simp
  | nom2 a => simp
  | neg ψ ih => exact not_congr (ih w)
  | and ψ χ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | dia1 ψ ih =>
    simp only [dSatisfies_dia1]
    rw [e₁.exists_congr_left]
    exact exists_congr fun x' ↦ by simpa using and_congr_right fun _ ↦ ih (e₁.symm x', w.2)
  | dia2 ψ ih =>
    simp only [dSatisfies_dia2]
    rw [e₂.exists_congr_left]
    exact exists_congr fun y' ↦ by simpa using and_congr_right fun _ ↦ ih (w.1, e₂.symm y')
  | at1 i ψ ih => simpa using ih (valN₁ i, w.2)
  | at2 a ψ ih => simpa using ih (w.1, valN₂ a)

/-- Transport of HPL `Satisfies` along bijections `e₁ : W₁ ≃ W₁'` and `e₂ : W₂ ≃ W₂'`. -/
theorem satisfies_equiv {W₁ W₂ W₁' W₂' : Type*}
    (e₁ : W₁ ≃ W₁') (e₂ : W₂ ≃ W₂')
    (R₁ : SetRel W₁ W₁) (R₂ : SetRel W₂ W₂)
    (valP : P → Set (W₁ × W₂)) (valN₁ : N₁ → W₁) (valN₂ : N₂ → W₂)
    (w : W₁ × W₂) (φ : HplFormula P N₁ N₂) :
    Satisfies
        (Prod.map e₁.symm e₁.symm ⁻¹' R₁)
        (Prod.map e₂.symm e₂.symm ⁻¹' R₂)
        (fun p ↦ Prod.map e₁.symm e₂.symm ⁻¹' valP p)
        (e₁ ∘ valN₁) (e₂ ∘ valN₂) (e₁ w.1, e₂ w.2) φ ↔
      Satisfies R₁ R₂ valP valN₁ valN₂ w φ :=
  dSatisfies_equiv e₁ e₂ R₁ (fun _ ↦ R₂) valP valN₁ valN₂ w φ

/-- Every nonempty countable type `W : Type*` is equivalent to a nonempty countable type
`W' : Type` in universe `0`, obtained as the range of an injection `W → ℕ`. -/
theorem exists_countable_type0_equiv (W : Type*) [Nonempty W] [Countable W] :
    ∃ (W' : Type) (_ : Nonempty W') (_ : Countable W'), Nonempty (W ≃ W') := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat W
  let W' : Type := Set.range f
  have hne : Nonempty W' := ⟨⟨f (Classical.arbitrary W), Classical.arbitrary W, rfl⟩⟩
  have hcnt : Countable W' := Subtype.countable
  refine ⟨W', hne, hcnt, ⟨?_⟩⟩
  exact
    { toFun := fun w ↦ ⟨f w, w, rfl⟩
      invFun := fun y ↦ Classical.choose y.2
      left_inv := fun w ↦ hf (Classical.choose_spec (⟨w, rfl⟩ : ∃ x, f x = f w))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec y.2) }

/-- Universe-shrinking lemma for HdPL: any formula satisfied in a nonempty countable dependent
product model in arbitrary universes is satisfied in a `Type 0` nonempty countable dependent
product model. -/
theorem exists_dFrame_type0_of_satisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : dSatisfies R₁ R₂ valP valN₁ valN₂ w φ) :
    ∃ (W₁' W₂' : Type) (_ : Nonempty W₁') (_ : Countable W₁')
      (_ : Nonempty W₂') (_ : Countable W₂')
      (R₁' : SetRel W₁' W₁') (R₂' : W₁' → SetRel W₂' W₂')
      (valP' : P → Set (W₁' × W₂')) (valN₁' : N₁ → W₁') (valN₂' : N₂ → W₂')
      (w' : W₁' × W₂'),
      dSatisfies R₁' R₂' valP' valN₁' valN₂' w' φ := by
  obtain ⟨W₁', _, _, ⟨e₁⟩⟩ := exists_countable_type0_equiv W₁
  obtain ⟨W₂', _, _, ⟨e₂⟩⟩ := exists_countable_type0_equiv W₂
  refine ⟨W₁', W₂', inferInstance, inferInstance, inferInstance, inferInstance,
    Prod.map e₁.symm e₁.symm ⁻¹' R₁,
    fun x' ↦ Prod.map e₂.symm e₂.symm ⁻¹' R₂ (e₁.symm x'),
    fun p ↦ Prod.map e₁.symm e₂.symm ⁻¹' valP p,
    e₁ ∘ valN₁, e₂ ∘ valN₂, (e₁ w.1, e₂ w.2), ?_⟩
  exact (dSatisfies_equiv e₁ e₂ R₁ R₂ valP valN₁ valN₂ w φ).mpr h

/-- Universe-shrinking lemma for HPL: any formula satisfied in a nonempty countable product model
in arbitrary universes is satisfied in a `Type 0` nonempty countable product model. -/
theorem exists_frame_type0_of_satisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : Satisfies R₁ R₂ valP valN₁ valN₂ w φ) :
    ∃ (W₁' W₂' : Type) (_ : Nonempty W₁') (_ : Countable W₁')
      (_ : Nonempty W₂') (_ : Countable W₂')
      (R₁' : SetRel W₁' W₁') (R₂' : SetRel W₂' W₂')
      (valP' : P → Set (W₁' × W₂')) (valN₁' : N₁ → W₁') (valN₂' : N₂ → W₂')
      (w' : W₁' × W₂'),
      Satisfies R₁' R₂' valP' valN₁' valN₂' w' φ := by
  obtain ⟨W₁', _, _, ⟨e₁⟩⟩ := exists_countable_type0_equiv W₁
  obtain ⟨W₂', _, _, ⟨e₂⟩⟩ := exists_countable_type0_equiv W₂
  refine ⟨W₁', W₂', inferInstance, inferInstance, inferInstance, inferInstance,
    Prod.map e₁.symm e₁.symm ⁻¹' R₁,
    Prod.map e₂.symm e₂.symm ⁻¹' R₂,
    fun p ↦ Prod.map e₁.symm e₂.symm ⁻¹' valP p,
    e₁ ∘ valN₁, e₂ ∘ valN₂, (e₁ w.1, e₂ w.2), ?_⟩
  exact (satisfies_equiv e₁ e₂ R₁ R₂ valP valN₁ valN₂ w φ).mpr h

/-- Refuting `DValid φ` from a countermodel in any universe. -/
theorem not_dValid_of_not_dSatisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : W₁ → SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : ¬ dSatisfies R₁ R₂ valP valN₁ valN₂ w φ) : ¬ DValid φ := by
  intro hval
  obtain ⟨W₁', W₂', _, _, _, _, R₁', R₂', valP', valN₁', valN₂', w', hw'⟩ :=
    exists_dFrame_type0_of_satisfies (φ := .neg φ) h
  exact hw' (hval R₁' R₂' valP' valN₁' valN₂' w')

/-- Refuting `Valid φ` from a countermodel in any universe. -/
theorem not_valid_of_not_satisfies {W₁ W₂ : Type*}
    [Nonempty W₁] [Countable W₁] [Nonempty W₂] [Countable W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂}
    {valP : P → Set (W₁ × W₂)} {valN₁ : N₁ → W₁} {valN₂ : N₂ → W₂}
    {w : W₁ × W₂} {φ : HplFormula P N₁ N₂}
    (h : ¬ Satisfies R₁ R₂ valP valN₁ valN₂ w φ) : ¬ Valid φ := by
  intro hval
  obtain ⟨W₁', W₂', _, _, _, _, R₁', R₂', valP', valN₁', valN₂', w', hw'⟩ :=
    exists_frame_type0_of_satisfies (φ := .neg φ) h
  exact hw' (hval R₁' R₂' valP' valN₁' valN₂' w')

end EquivalenceAndCountableReduction

end HplFormula

end Papers.arxiv_2210_09630
