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

public import Papers.arxiv_2210_09630.FrameConditions
public import Papers.arxiv_2210_09630.Semantics
public import Papers.arxiv_2210_09630.Urfathers

import Papers.arxiv_2210_09630.FairTableau
import Papers.arxiv_2210_09630.Soundness

/-!
# Two-Dimensional Hybrid Product Logic: Canonical Models and Completeness

This module formalizes the canonical model construction, Model Existence lemmas, canonical
decreasingness for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$, and completeness theorems for
two-dimensional hybrid product logic (HPL), hybrid dependent product logic (HdPL), and the
repaired decreasing-frame calculus $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$:
- Canonical world carriers (`HplFormula.canonW1`, `HplFormula.canonW2`) over the urfathers of
  branch nominals, with `Nonempty` and `Countable` instances requiring no `[Countable]`
  assumptions on vocabularies, together with canonical valuations (`HplFormula.canonValP`,
  `HplFormula.canonValN1`, `HplFormula.canonValN2`) taking values inside the canonical carriers.
- Canonical accessibility relations (`HplFormula.canonR1`, `HplFormula.canonR2Hpl`,
  `HplFormula.canonDepR2`) defined from urfather representatives `x.1`, `y₁.1` with existential
  witness nominals `j`, `b`.
- Model Existence for HPL (`HplFormula.model_existence_hpl`, Lemma 5.13) and for non-HPL calculi
  (`HplFormula.model_existence_hdpl`, `HplFormula.model_existence_hdpl_of_isQuasiSubformula`,
  Lemma 6.9), including `HplFormula.isAcc_false_of_isQuasiSubformula_mem_branchSet`.
- Canonical decreasingness (`HplFormula.isDecreasing_canonDepR2_tabDecBridge`, repaired Lemma 6.17)
  for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ using `IsSaturated.bridge1`, `IsSaturated.dec`, and
  `IsSaturated.dia2d`.
- Formula and sequent completeness and soundness-completeness equivalences for `.hpl`
  (`Theorem 5.14`, `Corollary 5.15`), `.hdpl` (`Theorem 6.10`), and `.tabDecBridge` (repaired
  `Theorem 6.18`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.canonW1`, `Papers.«arxiv-2210.09630».HplFormula.canonW2`,
  `Papers.«arxiv-2210.09630».HplFormula.canonW1Mk`,
  `Papers.«arxiv-2210.09630».HplFormula.canonW2Mk`,
  `Papers.«arxiv-2210.09630».HplFormula.canonValP`,
  `Papers.«arxiv-2210.09630».HplFormula.canonValN1`,
  `Papers.«arxiv-2210.09630».HplFormula.canonValN2`.
- `Papers.«arxiv-2210.09630».HplFormula.canonR1`,
  `Papers.«arxiv-2210.09630».HplFormula.canonR2Hpl`,
  `Papers.«arxiv-2210.09630».HplFormula.canonDepR2`.
- `Papers.«arxiv-2210.09630».HplFormula.model_existence_hpl`,
  `Papers.«arxiv-2210.09630».HplFormula.model_existence_hpl_of_entrySetHasFormula`,
  `Papers.«arxiv-2210.09630».HplFormula.isAcc_false_of_isQuasiSubformula_mem_branchSet`,
  `Papers.«arxiv-2210.09630».HplFormula.model_existence_hdpl`,
  `Papers.«arxiv-2210.09630».HplFormula.model_existence_hdpl_of_isQuasiSubformula`.
- `Papers.«arxiv-2210.09630».HplFormula.isDecreasing_canonDepR2_tabDecBridge`.
- `Papers.«arxiv-2210.09630».HplFormula.provable_hpl_complete`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hpl_complete`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_hdpl_complete`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hdpl_complete`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_tabDecBridge_complete`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDecBridge_complete`.
- `Papers.«arxiv-2210.09630».HplFormula.provable_hpl_iff_valid`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hpl_iff_semanticEntails`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_hdpl_iff_dValid`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_hdpl_iff_dSemanticEntails`,
  `Papers.«arxiv-2210.09630».HplFormula.provable_tabDecBridge_iff_decValid`,
  `Papers.«arxiv-2210.09630».HplFormula.sequentProvable_tabDecBridge_iff_decValid`.

## Source correspondence

- `main.tex` (Section 5, Definition 5.12, `\label{defmodel}`,
  `\label{lemmodelexist}`, `\label{thmcomplete}`): `HplFormula.canonW1`, `HplFormula.canonW2`,
  `HplFormula.canonR1`, `HplFormula.canonR2Hpl`, `HplFormula.canonValP`,
  `HplFormula.model_existence_hpl`, `HplFormula.provable_hpl_complete`,
  `HplFormula.sequentProvable_hpl_complete`.
- `main.tex` (Subsection 6.3, Definition 6.8,
  `\label{lemmodelexistd}`, Theorem 6.10): `HplFormula.canonDepR2`,
  `HplFormula.model_existence_hdpl`, `HplFormula.model_existence_hdpl_of_isQuasiSubformula`,
  `HplFormula.provable_hdpl_complete`, `HplFormula.sequentProvable_hdpl_complete`.
- `main.tex` (Subsection 6.4, `\label{leminc}`, Theorem 6.18):
  `HplFormula.isDecreasing_canonDepR2_tabDecBridge`, `HplFormula.provable_tabDecBridge_complete`,
  `HplFormula.sequentProvable_tabDecBridge_complete` (repaired in `.tabDecBridge`).

## Formalization notes

1. In `main.tex` (Definition 5.12 and Definition 6.8), the canonical
   model sets $V^\Theta(i) = \{ u_\Theta(i) \} \times W_2^\Theta$ for all $i \in \mathbf{Nom}_1$
   without restricting non-branch nominals into $W_1^\Theta$, and defines
   $u_\Theta(i) R_1^\Theta u_\Theta(j)$ iff $@_{u_\Theta(i)} \diamondsuit_1 u_\Theta(j) \in \Theta$
   (and similarly for $R_2^\Theta$), which fails to match witness entries `@_{u_\Theta(i)} ◇₁ j`
   when `j` is not an urfather. Here `canonValN1`/`canonValN2` map non-branch nominals into
   `canonW1`/`canonW2` via the root nominals, and `canonR1`/`canonR2Hpl`/`canonDepR2` quantify
   over an existential witness `j` (or `b`) with `y.1 = urfather1 S j` (or `y₂.1 = urfather2 S b`).
2. In `main.tex` (`\label{leminc}`, Lemma 6.17, and Theorem 6.18),
   $\mathbf{TAB}+Dec$ lacks a nominal-equality bridge on `@_i ◇₁ j` and `@_j k`, so
   `IsDecreasing (canonR1 S) (canonDepR2 S)` fails in `.tabDec` alone; adding `[Bridge₁]` in
   `.tabDecBridge` restores `isDecreasing_canonDepR2_tabDecBridge` and completeness.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section CanonicalCarriersAndValuations

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Canonical first-dimension world carrier `W₁^S` consisting of urfathers of first-dimension
nominals occurring in entry set `S`. -/
def canonW1 (S : Set (TabEntry P N₁ N₂)) : Type v :=
  { x : N₁ // ∃ i ∈ branchSetNoms1 S, x = urfather1 S i }

/-- Definitional expansion of `HplFormula.canonW1`. -/
lemma canonW1_def (S : Set (TabEntry P N₁ N₂)) :
    canonW1 S = { x : N₁ // ∃ i ∈ branchSetNoms1 S, x = urfather1 S i } := rfl

/-- Extensionality for `HplFormula.canonW1`. -/
@[ext]
theorem canonW1_ext {S : Set (TabEntry P N₁ N₂)} {x y : canonW1 S} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Constructor mapping any first-dimension branch nominal `i ∈ branchSetNoms1 S` to its
canonical world `⟨urfather1 S i, ...⟩ : canonW1 S`. -/
noncomputable def canonW1Mk {S : Set (TabEntry P N₁ N₂)} {i : N₁}
    (hi : i ∈ branchSetNoms1 S) : canonW1 S :=
  ⟨urfather1 S i, i, hi, rfl⟩

/-- Definitional expansion of `HplFormula.canonW1Mk`. -/
lemma canonW1Mk_def {S : Set (TabEntry P N₁ N₂)} {i : N₁} (hi : i ∈ branchSetNoms1 S) :
    canonW1Mk hi = ⟨urfather1 S i, i, hi, rfl⟩ := rfl

/-- Underlying nominal representative of `canonW1Mk hi`. -/
@[simp, grind =]
theorem canonW1Mk_val {S : Set (TabEntry P N₁ N₂)} {i : N₁} (hi : i ∈ branchSetNoms1 S) :
    (canonW1Mk hi).1 = urfather1 S i := rfl

/-- Proof-irrelevance equality for `canonW1Mk`. -/
theorem canonW1Mk_eq_iff {S : Set (TabEntry P N₁ N₂)} {i j : N₁}
    (hi : i ∈ branchSetNoms1 S) (hj : j ∈ branchSetNoms1 S) :
    canonW1Mk hi = canonW1Mk hj ↔ urfather1 S i = urfather1 S j :=
  ⟨congrArg Subtype.val, fun h ↦ canonW1_ext h⟩

/-- Idempotence of `canonW1Mk` at `urfather1 S i` on saturated entry sets. -/
theorem canonW1Mk_urfather1 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {i : N₁} (hi : i ∈ branchSetNoms1 S) :
    canonW1Mk (urfather1_mem_branchSetNoms1 hi) = canonW1Mk hi :=
  canonW1_ext (urfather1_idem hsat i)

/-- Canonical second-dimension world carrier `W₂^S` consisting of urfathers of second-dimension
nominals occurring in entry set `S`. -/
def canonW2 (S : Set (TabEntry P N₁ N₂)) : Type w :=
  { y : N₂ // ∃ a ∈ branchSetNoms2 S, y = urfather2 S a }

/-- Definitional expansion of `HplFormula.canonW2`. -/
lemma canonW2_def (S : Set (TabEntry P N₁ N₂)) :
    canonW2 S = { y : N₂ // ∃ a ∈ branchSetNoms2 S, y = urfather2 S a } := rfl

/-- Extensionality for `HplFormula.canonW2`. -/
@[ext]
theorem canonW2_ext {S : Set (TabEntry P N₁ N₂)} {x y : canonW2 S} (h : x.1 = y.1) : x = y :=
  Subtype.ext h

/-- Constructor mapping any second-dimension branch nominal `a ∈ branchSetNoms2 S` to its
canonical world `⟨urfather2 S a, ...⟩ : canonW2 S`. -/
noncomputable def canonW2Mk {S : Set (TabEntry P N₁ N₂)} {a : N₂}
    (ha : a ∈ branchSetNoms2 S) : canonW2 S :=
  ⟨urfather2 S a, a, ha, rfl⟩

/-- Definitional expansion of `HplFormula.canonW2Mk`. -/
lemma canonW2Mk_def {S : Set (TabEntry P N₁ N₂)} {a : N₂} (ha : a ∈ branchSetNoms2 S) :
    canonW2Mk ha = ⟨urfather2 S a, a, ha, rfl⟩ := rfl

/-- Underlying nominal representative of `canonW2Mk ha`. -/
@[simp, grind =]
theorem canonW2Mk_val {S : Set (TabEntry P N₁ N₂)} {a : N₂} (ha : a ∈ branchSetNoms2 S) :
    (canonW2Mk ha).1 = urfather2 S a := rfl

/-- Proof-irrelevance equality for `canonW2Mk`. -/
theorem canonW2Mk_eq_iff {S : Set (TabEntry P N₁ N₂)} {a b : N₂}
    (ha : a ∈ branchSetNoms2 S) (hb : b ∈ branchSetNoms2 S) :
    canonW2Mk ha = canonW2Mk hb ↔ urfather2 S a = urfather2 S b :=
  ⟨congrArg Subtype.val, fun h ↦ canonW2_ext h⟩

/-- Idempotence of `canonW2Mk` at `urfather2 S a` on saturated entry sets. -/
theorem canonW2Mk_urfather2 {c : HybridCalculus} {S : Set (TabEntry P N₁ N₂)}
    (hsat : IsSaturated c S) {a : N₂} (ha : a ∈ branchSetNoms2 S) :
    canonW2Mk (urfather2_mem_branchSetNoms2 ha) = canonW2Mk ha :=
  canonW2_ext (urfather2_idem hsat a)

/-- Nonemptiness of `canonW1 S` whenever `branchSetNoms1 S` is nonempty. -/
theorem nonempty_canonW1_of_nonempty {S : Set (TabEntry P N₁ N₂)}
    (h : (branchSetNoms1 S).Nonempty) : Nonempty (canonW1 S) :=
  let ⟨_, hi⟩ := h; ⟨canonW1Mk hi⟩

/-- Nonemptiness of `canonW2 S` whenever `branchSetNoms2 S` is nonempty. -/
theorem nonempty_canonW2_of_nonempty {S : Set (TabEntry P N₁ N₂)}
    (h : (branchSetNoms2 S).Nonempty) : Nonempty (canonW2 S) :=
  let ⟨_, ha⟩ := h; ⟨canonW2Mk ha⟩

/-- Any doubly prefixed entry `⟨.at1 i (.at2 a φ), acc⟩ ∈ S` puts `i` in `branchSetNoms1 S`. -/
theorem mem_branchSetNoms1_of_at1_at2 {S : Set (TabEntry P N₁ N₂)}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ S) : i ∈ branchSetNoms1 S :=
  mem_branchSetNoms1.mpr ⟨_, he, by simp⟩

/-- Any doubly prefixed entry `⟨.at1 i (.at2 a φ), acc⟩ ∈ S` puts `a` in `branchSetNoms2 S`. -/
theorem mem_branchSetNoms2_of_at1_at2 {S : Set (TabEntry P N₁ N₂)}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ S) : a ∈ branchSetNoms2 S :=
  mem_branchSetNoms2.mpr ⟨_, he, by simp⟩

/-- Formula presence of `@_i @_a φ` in `S` puts `i` in `branchSetNoms1 S`. -/
theorem mem_branchSetNoms1_of_entrySetHasFormula_at1_at2 {S : Set (TabEntry P N₁ N₂)}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (he : EntrySetHasFormula S (.at1 i (.at2 a φ))) : i ∈ branchSetNoms1 S :=
  let ⟨_, hmem⟩ := entrySetHasFormula_iff.mp he; mem_branchSetNoms1_of_at1_at2 hmem

/-- Formula presence of `@_i @_a φ` in `S` puts `a` in `branchSetNoms2 S`. -/
theorem mem_branchSetNoms2_of_entrySetHasFormula_at1_at2 {S : Set (TabEntry P N₁ N₂)}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂}
    (he : EntrySetHasFormula S (.at1 i (.at2 a φ))) : a ∈ branchSetNoms2 S :=
  let ⟨_, hmem⟩ := entrySetHasFormula_iff.mp he; mem_branchSetNoms2_of_at1_at2 hmem

/-- Root nominal `i₀` belongs to `branchSetNoms1 (BranchSet T b)` for any derivation tableau
rooted at `@_i₀ @_a₀ r`. -/
theorem mem_branchSetNoms1_root {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (b : BranchPath) :
    i₀ ∈ branchSetNoms1 (BranchSet T b) :=
  mem_branchSetNoms1_of_at1_at2 (root_mem_branchSet hT b)

/-- Root nominal `a₀` belongs to `branchSetNoms2 (BranchSet T b)` for any derivation tableau
rooted at `@_i₀ @_a₀ r`. -/
theorem mem_branchSetNoms2_root {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (b : BranchPath) :
    a₀ ∈ branchSetNoms2 (BranchSet T b) :=
  mem_branchSetNoms2_of_at1_at2 (root_mem_branchSet hT b)

/-- Nonemptiness of `canonW1 (BranchSet T b)` on any derivation tableau rooted at
`@_i₀ @_a₀ r`. -/
theorem nonempty_canonW1_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (b : BranchPath) :
    Nonempty (canonW1 (BranchSet T b)) :=
  nonempty_canonW1_of_nonempty ⟨i₀, mem_branchSetNoms1_root hT b⟩

/-- Nonemptiness of `canonW2 (BranchSet T b)` on any derivation tableau rooted at
`@_i₀ @_a₀ r`. -/
theorem nonempty_canonW2_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (b : BranchPath) :
    Nonempty (canonW2 (BranchSet T b)) :=
  nonempty_canonW2_of_nonempty ⟨a₀, mem_branchSetNoms2_root hT b⟩

/-- Countability of `canonW1 S` whenever `branchSetNoms1 S` is countable. -/
theorem countable_canonW1_of_countable {S : Set (TabEntry P N₁ N₂)}
    (h : (branchSetNoms1 S).Countable) : Countable (canonW1 S) := by
  have himg : (urfather1 S '' branchSetNoms1 S).Countable := h.image (urfather1 S)
  let e : canonW1 S ≃ ↥(urfather1 S '' branchSetNoms1 S) :=
    { toFun := fun x ↦ ⟨x.1, let ⟨i, hi, hEq⟩ := x.2; ⟨i, hi, hEq.symm⟩⟩
      invFun := fun y ↦ ⟨y.1, let ⟨i, hi, hEq⟩ := y.2; ⟨i, hi, hEq.symm⟩⟩
      left_inv := fun x ↦ canonW1_ext rfl
      right_inv := fun y ↦ Subtype.ext rfl }
  exact e.countable_iff.mpr himg

/-- Countability of `canonW2 S` whenever `branchSetNoms2 S` is countable. -/
theorem countable_canonW2_of_countable {S : Set (TabEntry P N₁ N₂)}
    (h : (branchSetNoms2 S).Countable) : Countable (canonW2 S) := by
  have himg : (urfather2 S '' branchSetNoms2 S).Countable := h.image (urfather2 S)
  let e : canonW2 S ≃ ↥(urfather2 S '' branchSetNoms2 S) :=
    { toFun := fun y ↦ ⟨y.1, let ⟨a, ha, hEq⟩ := y.2; ⟨a, ha, hEq.symm⟩⟩
      invFun := fun z ↦ ⟨z.1, let ⟨a, ha, hEq⟩ := z.2; ⟨a, ha, hEq.symm⟩⟩
      left_inv := fun y ↦ canonW2_ext rfl
      right_inv := fun z ↦ Subtype.ext rfl }
  exact e.countable_iff.mpr himg

/-- Every branch canonical carrier `canonW1 (BranchSet T b)` is countable without `[Countable]`
hypotheses on vocabularies. -/
instance instCountableCanonW1BranchSet (T : List Bool → Option (TableauNode P N₁ N₂))
    (b : BranchPath) : Countable (canonW1 (BranchSet T b)) :=
  countable_canonW1_of_countable (branchSetNoms1_branchSet_countable T b)

/-- Every branch canonical carrier `canonW2 (BranchSet T b)` is countable without `[Countable]`
hypotheses on vocabularies. -/
instance instCountableCanonW2BranchSet (T : List Bool → Option (TableauNode P N₁ N₂))
    (b : BranchPath) : Countable (canonW2 (BranchSet T b)) :=
  countable_canonW2_of_countable (branchSetNoms2_branchSet_countable T b)

/-- Canonical propositional valuation `V^S(p)` placing `(x, y)` in `V^S(p)` iff `@_{x.1} @_{y.1} p`
occurs in `S`. -/
def canonValP (S : Set (TabEntry P N₁ N₂)) (p : P) : Set (canonW1 S × canonW2 S) :=
  { w | EntrySetHasFormula S (.at1 w.1.1 (.at2 w.2.1 (.prop p))) }

/-- Definitional expansion of `HplFormula.canonValP`. -/
lemma canonValP_def (S : Set (TabEntry P N₁ N₂)) (p : P) :
    canonValP S p = { w | EntrySetHasFormula S (.at1 w.1.1 (.at2 w.2.1 (.prop p))) } := rfl

/-- Membership characterization for `HplFormula.canonValP`. -/
@[simp, grind =]
theorem mem_canonValP {S : Set (TabEntry P N₁ N₂)} {p : P} {w : canonW1 S × canonW2 S} :
    w ∈ canonValP S p ↔ EntrySetHasFormula S (.at1 w.1.1 (.at2 w.2.1 (.prop p))) := Iff.rfl

/-- Canonical first-dimension nominal valuation mapping branch nominals `i ∈ branchSetNoms1 S` to
`canonW1Mk hi` and all other nominals inside `canonW1 S` via the root nominal `i₀`. -/
noncomputable def canonValN1 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (i : N₁) :
    canonW1 (BranchSet T b) := by
  classical
  exact if hi : i ∈ branchSetNoms1 (BranchSet T b) then canonW1Mk hi
    else canonW1Mk (mem_branchSetNoms1_root hT b)

/-- Definitional expansion of `HplFormula.canonValN1`. -/
lemma canonValN1_def {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (i : N₁) :
    canonValN1 T b hT i = by
      classical
      exact if hi : i ∈ branchSetNoms1 (BranchSet T b) then canonW1Mk hi
        else canonW1Mk (mem_branchSetNoms1_root hT b) := rfl

/-- Evaluation of `canonValN1` on a first-dimension branch nominal. -/
@[simp]
theorem canonValN1_of_mem {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {i : N₁}
    (hi : i ∈ branchSetNoms1 (BranchSet T b)) :
    canonValN1 T b hT i = canonW1Mk hi := by
  classical
  rw [canonValN1_def]; split_ifs; rfl

/-- Evaluation of `canonValN1` on a nominal not occurring in the branch. -/
theorem canonValN1_of_notMem {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {i : N₁}
    (hi : i ∉ branchSetNoms1 (BranchSet T b)) :
    canonValN1 T b hT i = canonW1Mk (mem_branchSetNoms1_root hT b) := by
  classical
  rw [canonValN1_def]; split_ifs; rfl

/-- Canonical second-dimension nominal valuation mapping branch nominals `a ∈ branchSetNoms2 S`
to `canonW2Mk ha` and all other nominals inside `canonW2 S` via the root nominal `a₀`. -/
noncomputable def canonValN2 {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (a : N₂) :
    canonW2 (BranchSet T b) := by
  classical
  exact if ha : a ∈ branchSetNoms2 (BranchSet T b) then canonW2Mk ha
    else canonW2Mk (mem_branchSetNoms2_root hT b)

/-- Definitional expansion of `HplFormula.canonValN2`. -/
lemma canonValN2_def {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    (T : List Bool → Option (TableauNode P N₁ N₂)) (b : BranchPath)
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) (a : N₂) :
    canonValN2 T b hT a = by
      classical
      exact if ha : a ∈ branchSetNoms2 (BranchSet T b) then canonW2Mk ha
        else canonW2Mk (mem_branchSetNoms2_root hT b) := rfl

/-- Evaluation of `canonValN2` on a second-dimension branch nominal. -/
@[simp]
theorem canonValN2_of_mem {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {a : N₂}
    (ha : a ∈ branchSetNoms2 (BranchSet T b)) :
    canonValN2 T b hT a = canonW2Mk ha := by
  classical
  rw [canonValN2_def]; split_ifs; rfl

/-- Evaluation of `canonValN2` on a nominal not occurring in the branch. -/
theorem canonValN2_of_notMem {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} {b : BranchPath}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {a : N₂}
    (ha : a ∉ branchSetNoms2 (BranchSet T b)) :
    canonValN2 T b hT a = canonW2Mk (mem_branchSetNoms2_root hT b) := by
  classical
  rw [canonValN2_def]; split_ifs; rfl

end CanonicalCarriersAndValuations

section CanonicalRelations

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Canonical first-dimension accessibility relation `R₁^S`: `(x, y) ∈ canonR1 S` iff there is a
witness `j` with `y.1 = urfather1 S j` and `@_{x.1} ◇₁ j` occurring in `S`. -/
noncomputable def canonR1 (S : Set (TabEntry P N₁ N₂)) : SetRel (canonW1 S) (canonW1 S) :=
  { p | ∃ j : N₁, p.2.1 = urfather1 S j ∧ EntrySetHasFormula S (.at1 p.1.1 (.dia1 (.nom1 j))) }

/-- Definitional expansion of `HplFormula.canonR1`. -/
lemma canonR1_def (S : Set (TabEntry P N₁ N₂)) :
    canonR1 S = { p | ∃ j : N₁,
      p.2.1 = urfather1 S j ∧ EntrySetHasFormula S (.at1 p.1.1 (.dia1 (.nom1 j))) } := rfl

/-- Membership characterization for `HplFormula.canonR1`. -/
@[simp, grind =]
theorem mem_canonR1 {S : Set (TabEntry P N₁ N₂)} {x y : canonW1 S} :
    (x, y) ∈ canonR1 S ↔
      ∃ j : N₁, y.1 = urfather1 S j ∧ EntrySetHasFormula S (.at1 x.1 (.dia1 (.nom1 j))) :=
  Iff.rfl

/-- Canonical independent second-dimension accessibility relation `R₂^S` for HPL:
`(y₁, y₂) ∈ canonR2Hpl S` iff there is a witness `b` with `y₂.1 = urfather2 S b` and
`@_{y₁.1} ◇₂ b` occurring in `S`. -/
noncomputable def canonR2Hpl (S : Set (TabEntry P N₁ N₂)) : SetRel (canonW2 S) (canonW2 S) :=
  { p | ∃ b : N₂, p.2.1 = urfather2 S b ∧ EntrySetHasFormula S (.at2 p.1.1 (.dia2 (.nom2 b))) }

/-- Definitional expansion of `HplFormula.canonR2Hpl`. -/
lemma canonR2Hpl_def (S : Set (TabEntry P N₁ N₂)) :
    canonR2Hpl S = { p | ∃ b : N₂,
      p.2.1 = urfather2 S b ∧ EntrySetHasFormula S (.at2 p.1.1 (.dia2 (.nom2 b))) } := rfl

/-- Membership characterization for `HplFormula.canonR2Hpl`. -/
@[simp, grind =]
theorem mem_canonR2Hpl {S : Set (TabEntry P N₁ N₂)} {y₁ y₂ : canonW2 S} :
    (y₁, y₂) ∈ canonR2Hpl S ↔
      ∃ b : N₂, y₂.1 = urfather2 S b ∧ EntrySetHasFormula S (.at2 y₁.1 (.dia2 (.nom2 b))) :=
  Iff.rfl

/-- Canonical dependent second-dimension accessibility relation `R₂^S(x)` for non-HPL calculi:
`(y₁, y₂) ∈ canonDepR2 S x` iff there is a witness `b` with `y₂.1 = urfather2 S b` and
`@_{x.1} @_{y₁.1} ◇₂ b` occurring in `S`. -/
noncomputable def canonDepR2 (S : Set (TabEntry P N₁ N₂)) :
    canonW1 S → SetRel (canonW2 S) (canonW2 S) :=
  fun x ↦ { p | ∃ b : N₂,
    p.2.1 = urfather2 S b ∧ EntrySetHasFormula S (.at1 x.1 (.at2 p.1.1 (.dia2 (.nom2 b)))) }

/-- Definitional expansion of `HplFormula.canonDepR2`. -/
lemma canonDepR2_def (S : Set (TabEntry P N₁ N₂)) (x : canonW1 S) :
    canonDepR2 S x = { p | ∃ b : N₂,
      p.2.1 = urfather2 S b ∧ EntrySetHasFormula S (.at1 x.1 (.at2 p.1.1 (.dia2 (.nom2 b)))) } :=
  rfl

/-- Membership characterization for `HplFormula.canonDepR2`. -/
@[simp, grind =]
theorem mem_canonDepR2 {S : Set (TabEntry P N₁ N₂)} {x : canonW1 S} {y₁ y₂ : canonW2 S} :
    (y₁, y₂) ∈ canonDepR2 S x ↔
      ∃ b : N₂, y₂.1 = urfather2 S b ∧
        EntrySetHasFormula S (.at1 x.1 (.at2 y₁.1 (.dia2 (.nom2 b)))) :=
  Iff.rfl

end CanonicalRelations

section ModelExistence

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma acc_dia2_notMem_noms2_node {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) :
    ∀ p nd, T p = some nd →
      ⟨.at1 i₀ (.at2 a₀ r), false⟩ ∈ nd.entries ∧
      ∀ i a b', ⟨.at1 i (.at2 a (.dia2 (.nom2 b'))), true⟩ ∈ nd.entries → b' ∉ r.noms2 := by
  refine node_inv_of_derivation hT
    (fun nd ↦ ⟨.at1 i₀ (.at2 a₀ r), false⟩ ∈ nd.entries ∧
      ∀ i a b', ⟨.at1 i (.at2 a (.dia2 (.nom2 b'))), true⟩ ∈ nd.entries → b' ∉ r.noms2)
    ⟨List.mem_cons_self, fun _ _ _ h ↦ by simp at h⟩ ?_
  intro nd ch nd' hstep hmem ⟨hroot, hnd⟩
  have hsub := hstep.entries_subset hmem
  refine ⟨hsub _ hroot, ?_⟩
  cases hstep with
  | dia2d i a b' φ hc _ _ hfresh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro i' a' b'' hmem' hb''
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with h | h | h
    · exact hnd i' a' b'' h hb''
    · cases h
      exact hfresh (mem_branchNoms2.mpr ⟨_, hroot, by simp [hb'']⟩)
    · cases h
  | dec i j a b' _ _ hmem₂ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro i' a' b'' hmem'
    simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hmem'
    rcases hmem' with h | h
    · exact hnd i' a' b'' h
    · cases h
      exact hnd j a _ hmem₂
  | negAnd _ _ _ _ _ _ _ _ =>
    intro i' a' b'' hmem'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl <;>
    · simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        at hmem'
      rcases hmem' with h | h
      · exact hnd i' a' b'' h
      · cases h
  | dia1 _ _ _ _ _ _ _ | dia2 _ _ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro i' a' b'' hmem'
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem'
    rcases hmem' with h | h | h
    · exact hnd i' a' b'' h
    · cases h
    · cases h
  | and _ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro i' a' b'' hmem'
    simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hmem'
    rcases hmem' with h | h | h
    · exact hnd i' a' b'' h
    · cases h
    · cases h
  | negNeg _ _ _ _ _ _
  | negDia1 _ _ _ _ _ _ _ _ _ | negDia2 _ _ _ _ _ _ _ _ _ _ | negDia2d _ _ _ _ _ _ _ _ _ _
  | at1 _ _ _ _ _ _ _ | at2 _ _ _ _ _ _ _ | negAt1 _ _ _ _ _ _ _ | negAt2 _ _ _ _ _ _ _
  | red1 _ _ _ _ _ _ _ | red2 _ _ _ _ _ _ _ | neg1 _ _ _ _ _ | neg2 _ _ _ _ _
  | id1 _ _ _ _ _ _ _ _ _ _ | id2 _ _ _ _ _ _ _ _ _ _ | id1' _ _ _ _ _ _ _ _ _
  | id2' _ _ _ _ _ _ _ _ _ | bridge1 _ _ _ _ _ _ _ _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro i' a' b'' hmem'
    simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      at hmem'
    rcases hmem' with h | h
    · exact hnd i' a' b'' h
    · cases h

/-- Every doubly prefixed entry `⟨@_i @_a φ, acc⟩` whose inner formula `φ` is a quasi-subformula
of the root body `r` carries `isAcc = false`. -/
theorem isAcc_false_of_isQuasiSubformula_mem_branchSet {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath}
    {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} {acc : Bool}
    (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ BranchSet T b) (hq : IsQuasiSubformula φ r) :
    acc = false := by
  cases acc with
  | false => rfl
  | true =>
    exfalso
    rcases isAcc_false_or_dia_of_mem_branchSet hT he rfl with
      ⟨_, _, h⟩ | ⟨_, ⟨i', a', b', h⟩⟩
    · cases h
    · cases h
      have hnot : b' ∉ r.noms2 := by
        cases b with
        | finite p =>
          rcases (mem_branchSet_finite T p _).mp he with ⟨_, _, nd, hq', he'⟩
          exact (acc_dia2_notMem_noms2_node hT _ nd hq').2 i a b' he'
        | infinite f =>
          rcases (mem_branchSet_infinite T f _).mp he with ⟨_, nd, hn, he'⟩
          exact (acc_dia2_notMem_noms2_node hT _ nd hn).2 i a b' he'
      exact hnot (hq.noms2_subset (by simp))

private lemma model_existence_core {c : HybridCalculus} {i₀ : N₁} {a₀ : N₂}
    {r : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T) {b : BranchPath}
    (hopen : ¬ IsClosedBranch T b) (hsat : IsSaturated c (BranchSet T b))
    (R₂ : canonW1 (BranchSet T b) →
      SetRel (canonW2 (BranchSet T b)) (canonW2 (BranchSet T b)))
    (hdia2 : ∀ (x : canonW1 (BranchSet T b)) (y : canonW2 (BranchSet T b))
      (ψ : HplFormula P N₁ N₂),
      ⟨.at1 x.1 (.at2 y.1 (.dia2 ψ)), false⟩ ∈ BranchSet T b →
      ∃ b' : N₂, ∃ hb' : b' ∈ branchSetNoms2 (BranchSet T b),
        (y, canonW2Mk hb') ∈ R₂ x ∧ ⟨.at1 x.1 (.at2 b' ψ), false⟩ ∈ BranchSet T b)
    (hnegDia2 : ∀ (x : canonW1 (BranchSet T b)) (y₁ y₂ : canonW2 (BranchSet T b))
      (ψ : HplFormula P N₁ N₂),
      ⟨.at1 x.1 (.at2 y₁.1 (.neg (.dia2 ψ))), false⟩ ∈ BranchSet T b →
      (y₁, y₂) ∈ R₂ x →
      ∃ b' : N₂, y₂.1 = urfather2 (BranchSet T b) b' ∧
        ⟨.at1 x.1 (.at2 b' (.neg ψ)), false⟩ ∈ BranchSet T b) :
    ∀ (n : ℕ) (φ : HplFormula P N₁ N₂), φ.complexity ≤ n → ∀ {i : N₁} {a : N₂}
      (he : ⟨.at1 i (.at2 a φ), false⟩ ∈ BranchSet T b),
      dSatisfies (canonR1 (BranchSet T b)) R₂ (canonValP (BranchSet T b))
        (canonValN1 T b hT) (canonValN2 T b hT)
        (canonW1Mk (mem_branchSetNoms1_of_at1_at2 he),
         canonW2Mk (mem_branchSetNoms2_of_at1_at2 he)) φ := by
  let S := BranchSet T b
  have hno : NoAccNom S := noAccNom_branchSet hT b
  have hOpenS : IsOpenEntrySet S := (isOpenEntrySet_branchSet_iff T b).mpr hopen
  have hOpen := isOpenEntrySet_iff.mp hOpenS
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ hcomp i a he
    have hi : i ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 he
    have ha : a ∈ branchSetNoms2 S := mem_branchSetNoms2_of_at1_at2 he
    have hur : ⟨.at1 (urfather1 S i) (.at2 (urfather2 S a) φ), false⟩ ∈ S :=
      mem_urfather_at1_at2_isAcc_false hsat hno he
    cases φ with
    | prop p =>
      rw [dSatisfies_prop, mem_canonValP]
      exact ⟨false, hur⟩
    | nom1 j =>
      have hred : ⟨.at1 i (.nom1 j), false⟩ ∈ S :=
        hsat.red1 (isNom1Lit_iff.mpr (Or.inl ⟨j, rfl⟩)) ⟨false, he⟩
      have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1.mpr ⟨_, hred, by simp⟩
      rw [dSatisfies_nom1, canonValN1_of_mem hT hj]
      dsimp only
      apply canonW1_ext
      rw [canonW1Mk_val, canonW1Mk_val]
      exact urfather1_eq_of_mem hsat ⟨false, hred⟩
    | nom2 c' =>
      have hred : ⟨.at2 a (.nom2 c'), false⟩ ∈ S :=
        hsat.red2 (isNom2Lit_iff.mpr (Or.inl ⟨c', rfl⟩)) ⟨false, he⟩
      have hc' : c' ∈ branchSetNoms2 S := mem_branchSetNoms2.mpr ⟨_, hred, by simp⟩
      rw [dSatisfies_nom2, canonValN2_of_mem hT hc']
      dsimp only
      apply canonW2_ext
      rw [canonW2Mk_val, canonW2Mk_val]
      exact urfather2_eq_of_mem hsat ⟨false, hred⟩
    | and ψ₁ ψ₂ =>
      obtain ⟨h₁, h₂⟩ := hsat.and ⟨false, he⟩
      exact ⟨ih ψ₁.complexity (lt_of_lt_of_le (complexity_lt_and_left ψ₁ ψ₂) hcomp) ψ₁ le_rfl h₁,
        ih ψ₂.complexity (lt_of_lt_of_le (complexity_lt_and_right ψ₁ ψ₂) hcomp) ψ₂ le_rfl h₂⟩
    | dia1 ψ =>
      obtain ⟨j, hjacc, hjψ⟩ := hsat.dia1 hur
      have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 hjψ
      have ha_ur : urfather2 S a ∈ branchSetNoms2 S := urfather2_mem_branchSetNoms2 ha
      have hsat_sub := ih ψ.complexity (lt_of_lt_of_le (complexity_lt_dia1 ψ) hcomp) ψ le_rfl hjψ
      have hsub_eq :
          (canonW1Mk hj, canonW2Mk ha_ur) = (canonW1Mk hj, canonW2Mk ha) :=
        Prod.ext rfl (canonW2Mk_urfather2 hsat ha)
      rw [hsub_eq] at hsat_sub
      rw [dSatisfies_dia1]
      exact ⟨canonW1Mk hj, mem_canonR1.mpr ⟨j, rfl, ⟨true, hjacc⟩⟩, hsat_sub⟩
    | dia2 ψ =>
      obtain ⟨b', hb', hrel, hb'ψ⟩ := hdia2 (canonW1Mk hi) (canonW2Mk ha) ψ hur
      have hsat_sub := ih ψ.complexity (lt_of_lt_of_le (complexity_lt_dia2 ψ) hcomp) ψ le_rfl hb'ψ
      have hsub_eq :
          (canonW1Mk (mem_branchSetNoms1_of_at1_at2 hb'ψ),
            canonW2Mk (mem_branchSetNoms2_of_at1_at2 hb'ψ)) = (canonW1Mk hi, canonW2Mk hb') :=
        Prod.ext (canonW1Mk_urfather1 hsat hi) rfl
      rw [hsub_eq] at hsat_sub
      rw [dSatisfies_dia2]
      exact ⟨canonW2Mk hb', hrel, hsat_sub⟩
    | at1 j ψ =>
      have hsub := hsat.at1 ⟨false, he⟩
      have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 hsub
      have hsat_sub := ih ψ.complexity (lt_of_lt_of_le (complexity_lt_at1 j ψ) hcomp) ψ le_rfl hsub
      rw [dSatisfies_at1, canonValN1_of_mem hT hj]
      exact hsat_sub
    | at2 b' ψ =>
      have hsub := hsat.at2 ⟨false, he⟩
      have hb' : b' ∈ branchSetNoms2 S := mem_branchSetNoms2_of_at1_at2 hsub
      have hsat_sub := ih ψ.complexity (lt_of_lt_of_le (complexity_lt_at2 b' ψ) hcomp) ψ le_rfl hsub
      rw [dSatisfies_at2, canonValN2_of_mem hT hb']
      exact hsat_sub
    | neg χ =>
      cases χ with
      | prop p =>
        rw [dSatisfies_neg, dSatisfies_prop, mem_canonValP]
        intro hmemp
        dsimp only at hmemp
        rw [canonW1Mk_val, canonW2Mk_val] at hmemp
        exact hOpen.1 (urfather1 S i) (urfather2 S a) (.prop p) hmemp ⟨false, hur⟩
      | nom1 j =>
        have hred : ⟨.at1 (urfather1 S i) (.neg (.nom1 j)), false⟩ ∈ S :=
          hsat.red1 (isNom1Lit_iff.mpr (Or.inr ⟨j, rfl⟩)) ⟨false, hur⟩
        have hjj : ⟨.at1 j (.nom1 j), false⟩ ∈ S := hsat.neg1 ⟨false, hred⟩
        have hj_ur : EntrySetHasFormula S (.at1 (urfather1 S j) (.nom1 j)) :=
          entrySetHasFormula_at1_urfather1_self hsat ⟨j, ⟨false, hjj⟩⟩
        have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1.mpr ⟨_, hjj, by simp⟩
        rw [dSatisfies_neg, dSatisfies_nom1, canonValN1_of_mem hT hj]
        intro hEq
        have hEq' := congrArg Subtype.val hEq
        dsimp only at hEq'
        rw [canonW1Mk_val, canonW1Mk_val] at hEq'
        rw [← hEq'] at hj_ur
        exact hOpen.2.1 (urfather1 S i) (.nom1 j) hj_ur ⟨false, hred⟩
      | nom2 c' =>
        have hred : ⟨.at2 (urfather2 S a) (.neg (.nom2 c')), false⟩ ∈ S :=
          hsat.red2 (isNom2Lit_iff.mpr (Or.inr ⟨c', rfl⟩)) ⟨false, hur⟩
        have hcc : ⟨.at2 c' (.nom2 c'), false⟩ ∈ S := hsat.neg2 ⟨false, hred⟩
        have hc_ur : EntrySetHasFormula S (.at2 (urfather2 S c') (.nom2 c')) :=
          entrySetHasFormula_at2_urfather2_self hsat ⟨c', ⟨false, hcc⟩⟩
        have hc' : c' ∈ branchSetNoms2 S := mem_branchSetNoms2.mpr ⟨_, hcc, by simp⟩
        rw [dSatisfies_neg, dSatisfies_nom2, canonValN2_of_mem hT hc']
        intro hEq
        have hEq' := congrArg Subtype.val hEq
        dsimp only at hEq'
        rw [canonW2Mk_val, canonW2Mk_val] at hEq'
        rw [← hEq'] at hc_ur
        exact hOpen.2.2 (urfather2 S a) (.nom2 c') hc_ur ⟨false, hred⟩
      | neg ψ =>
        have hsub := hsat.negNeg ⟨false, he⟩
        rw [dSatisfies_neg, dSatisfies_neg, not_not]
        exact ih ψ.complexity (lt_of_lt_of_le (complexity_lt_neg_neg ψ) hcomp) ψ le_rfl hsub
      | and ψ₁ ψ₂ =>
        rw [dSatisfies_neg, dSatisfies_and, not_and_or]
        rcases hsat.negAnd ⟨false, he⟩ with h₁ | h₂
        · exact Or.inl (ih (neg ψ₁).complexity
            (lt_of_lt_of_le (complexity_neg_lt_neg_and_left ψ₁ ψ₂) hcomp) (.neg ψ₁) le_rfl h₁)
        · exact Or.inr (ih (neg ψ₂).complexity
            (lt_of_lt_of_le (complexity_neg_lt_neg_and_right ψ₁ ψ₂) hcomp) (.neg ψ₂) le_rfl h₂)
      | dia1 ψ =>
        rw [dSatisfies_neg, dSatisfies_dia1]
        rintro ⟨x', hrel, hx'⟩
        rcases mem_canonR1.mp hrel with ⟨j, hy, hjacc⟩
        have hsub : ⟨.at1 j (.at2 (urfather2 S a) (.neg ψ)), false⟩ ∈ S :=
          hsat.negDia1 ⟨false, hur⟩ hjacc
        have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 hsub
        have hnsat := ih (neg ψ).complexity
          (lt_of_lt_of_le (complexity_neg_lt_neg_dia1 ψ) hcomp) (.neg ψ) le_rfl hsub
        have hxy : (canonW1Mk hj, canonW2Mk (urfather2_mem_branchSetNoms2 ha)) =
            (x', canonW2Mk ha) :=
          Prod.ext (canonW1_ext hy.symm) (canonW2Mk_urfather2 hsat ha)
        rw [hxy, dSatisfies_neg] at hnsat
        exact hnsat hx'
      | dia2 ψ =>
        rw [dSatisfies_neg, dSatisfies_dia2]
        rintro ⟨y', hrel, hy'⟩
        obtain ⟨b', hy'b, hsub⟩ := hnegDia2 (canonW1Mk hi) (canonW2Mk ha) y' ψ hur hrel
        have hnsat := ih (neg ψ).complexity
          (lt_of_lt_of_le (complexity_neg_lt_neg_dia2 ψ) hcomp) (.neg ψ) le_rfl hsub
        have hxy : (canonW1Mk (mem_branchSetNoms1_of_at1_at2 hsub),
            canonW2Mk (mem_branchSetNoms2_of_at1_at2 hsub)) = (canonW1Mk hi, y') :=
          Prod.ext (canonW1Mk_urfather1 hsat hi) (canonW2_ext hy'b.symm)
        rw [hxy, dSatisfies_neg] at hnsat
        exact hnsat hy'
      | at1 j ψ =>
        have hsub := hsat.negAt1 ⟨false, he⟩
        have hj : j ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 hsub
        have hnsat := ih (neg ψ).complexity
          (lt_of_lt_of_le (complexity_neg_lt_neg_at1 j ψ) hcomp) (.neg ψ) le_rfl hsub
        rw [dSatisfies_neg, dSatisfies_at1, canonValN1_of_mem hT hj]
        exact hnsat
      | at2 b' ψ =>
        have hsub := hsat.negAt2 ⟨false, he⟩
        have hb' : b' ∈ branchSetNoms2 S := mem_branchSetNoms2_of_at1_at2 hsub
        have hnsat := ih (neg ψ).complexity
          (lt_of_lt_of_le (complexity_neg_lt_neg_at2 b' ψ) hcomp) (.neg ψ) le_rfl hsub
        rw [dSatisfies_neg, dSatisfies_at2, canonValN2_of_mem hT hb']
        exact hnsat

/-- Model Existence for HPL: along any open, saturated branch `b` of an HPL derivation tableau
rooted at `@_i₀ @_a₀ r`, every entry `⟨@_i @_a φ, acc⟩ ∈ BranchSet T b` makes `φ` true at
`(canonW1Mk ..., canonW2Mk ...)` in the canonical HPL model. -/
theorem model_existence_hpl {i₀ i : N₁} {a₀ a : N₂} {r φ : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hpl (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} (hopen : ¬ IsClosedBranch T b)
    (hsat : IsSaturated .hpl (BranchSet T b))
    {acc : Bool} (he : ⟨.at1 i (.at2 a φ), acc⟩ ∈ BranchSet T b) :
    Satisfies (canonR1 (BranchSet T b)) (canonR2Hpl (BranchSet T b))
      (canonValP (BranchSet T b)) (canonValN1 T b hT) (canonValN2 T b hT)
      (canonW1Mk (mem_branchSetNoms1_of_at1_at2 he),
       canonW2Mk (mem_branchSetNoms2_of_at1_at2 he)) φ := by
  have hacc : acc = false := (isQuasiSubformula_and_isAcc_false_of_mem_branchSet_hpl hT he).1
  subst hacc
  rw [satisfies_iff_dSatisfies]
  refine model_existence_core hT hopen hsat (fun _ ↦ canonR2Hpl (BranchSet T b))
    ?_ ?_ φ.complexity φ le_rfl he
  · intro x y ψ hmem
    obtain ⟨b', hb'acc, hb'ψ⟩ := hsat.dia2 hmem
    have hb' : b' ∈ branchSetNoms2 (BranchSet T b) := mem_branchSetNoms2_of_at1_at2 hb'ψ
    exact ⟨b', hb', mem_canonR2Hpl.mpr ⟨b', rfl, ⟨false, hb'acc⟩⟩, hb'ψ⟩
  · intro x y₁ y₂ ψ hmem hrel
    rcases mem_canonR2Hpl.mp hrel with ⟨b', hy₂, hb'acc⟩
    exact ⟨b', hy₂, hsat.negDia2 ⟨false, hmem⟩ hb'acc⟩

/-- Formula-membership form of HPL Model Existence: any `@_i @_a φ` present on an open,
saturated branch `b` of an HPL derivation tableau rooted at `@_i₀ @_a₀ r` holds at
`(canonW1Mk ..., canonW2Mk ...)` in the canonical HPL model. -/
theorem model_existence_hpl_of_entrySetHasFormula {i₀ i : N₁} {a₀ a : N₂}
    {r φ : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hpl (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} (hopen : ¬ IsClosedBranch T b)
    (hsat : IsSaturated .hpl (BranchSet T b))
    (he : EntrySetHasFormula (BranchSet T b) (.at1 i (.at2 a φ))) :
    Satisfies (canonR1 (BranchSet T b)) (canonR2Hpl (BranchSet T b))
      (canonValP (BranchSet T b)) (canonValN1 T b hT) (canonValN2 T b hT)
      (canonW1Mk (mem_branchSetNoms1_of_entrySetHasFormula_at1_at2 he),
       canonW2Mk (mem_branchSetNoms2_of_entrySetHasFormula_at1_at2 he)) φ := by
  obtain ⟨acc, hmem⟩ := entrySetHasFormula_iff.mp he
  exact model_existence_hpl hT hopen hsat hmem

/-- Model Existence Lemma for non-HPL calculi (`c ≠ .hpl`, including `.hdpl`, `.tabDec`, and
`.tabDecBridge`): along any open, saturated branch `b` rooted at `@_i₀ @_a₀ r`, every
non-accessibility entry `⟨@_i @_a φ, false⟩ ∈ BranchSet T b` makes `φ` true in the canonical
dependent product model. -/
theorem model_existence_hdpl {c : HybridCalculus} (hc : c ≠ .hpl) {i₀ i : N₁} {a₀ a : N₂}
    {r φ : HplFormula P N₁ N₂} {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} (hopen : ¬ IsClosedBranch T b)
    (hsat : IsSaturated c (BranchSet T b))
    (he : ⟨.at1 i (.at2 a φ), false⟩ ∈ BranchSet T b) :
    dSatisfies (canonR1 (BranchSet T b)) (canonDepR2 (BranchSet T b))
      (canonValP (BranchSet T b)) (canonValN1 T b hT) (canonValN2 T b hT)
      (canonW1Mk (mem_branchSetNoms1_of_at1_at2 he),
       canonW2Mk (mem_branchSetNoms2_of_at1_at2 he)) φ := by
  refine model_existence_core hT hopen hsat (canonDepR2 (BranchSet T b))
    ?_ ?_ φ.complexity φ le_rfl he
  · intro x y ψ hmem
    obtain ⟨b', hb'acc, hb'ψ⟩ := hsat.dia2d hc hmem
    have hb' : b' ∈ branchSetNoms2 (BranchSet T b) := mem_branchSetNoms2_of_at1_at2 hb'ψ
    exact ⟨b', hb', mem_canonDepR2.mpr ⟨b', rfl, ⟨true, hb'acc⟩⟩, hb'ψ⟩
  · intro x y₁ y₂ ψ hmem hrel
    rcases mem_canonDepR2.mp hrel with ⟨b', hy₂, hb'acc⟩
    exact ⟨b', hy₂, hsat.negDia2d hc ⟨false, hmem⟩ hb'acc⟩

/-- Quasi-subformula formulation of Model Existence for non-HPL calculi (`c ≠ .hpl`): whenever
`@_i @_a φ` occurs on an open saturated branch `b` rooted at `@_i₀ @_a₀ r` and
`IsQuasiSubformula φ r`, `φ` holds at `(canonW1Mk ..., canonW2Mk ...)` in the canonical dependent
product model. -/
theorem model_existence_hdpl_of_isQuasiSubformula {c : HybridCalculus} (hc : c ≠ .hpl)
    {i₀ i : N₁} {a₀ a : N₂} {r φ : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c (.at1 i₀ (.at2 a₀ r)) T)
    {b : BranchPath} (hopen : ¬ IsClosedBranch T b)
    (hsat : IsSaturated c (BranchSet T b))
    (he : EntrySetHasFormula (BranchSet T b) (.at1 i (.at2 a φ)))
    (hq : IsQuasiSubformula φ r) :
    dSatisfies (canonR1 (BranchSet T b)) (canonDepR2 (BranchSet T b))
      (canonValP (BranchSet T b)) (canonValN1 T b hT) (canonValN2 T b hT)
      (canonW1Mk (mem_branchSetNoms1_of_entrySetHasFormula_at1_at2 he),
       canonW2Mk (mem_branchSetNoms2_of_entrySetHasFormula_at1_at2 he)) φ := by
  obtain ⟨acc, hmem⟩ := entrySetHasFormula_iff.mp he
  have hacc : acc = false := isAcc_false_of_isQuasiSubformula_mem_branchSet hT hmem hq
  subst hacc
  exact model_existence_hdpl hc hT hopen hsat hmem

end ModelExistence

section CanonicalDecreasingness

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Canonical decreasingness for `.tabDecBridge`: along any saturated branch (without requiring
openness) of a `.tabDecBridge` derivation tableau rooted at `@_i₀ @_a₀ r`, `canonDepR2` is
decreasing with respect to `canonR1`. -/
theorem isDecreasing_canonDepR2_tabDecBridge {i₀ : N₁} {a₀ : N₂} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .tabDecBridge (.at1 i₀ (.at2 a₀ r)) T)
    {bpath : BranchPath} (hsat : IsSaturated .tabDecBridge (BranchSet T bpath)) :
    IsDecreasing (canonR1 (BranchSet T bpath)) (canonDepR2 (BranchSet T bpath)) := by
  let S := BranchSet T bpath
  rw [isDecreasing_iff]
  intro x x' hxx' ⟨y₁, y₂⟩ hy
  rcases mem_canonR1.mp hxx' with ⟨j, hx'j, hxj⟩
  have hxj_acc : ⟨.at1 x.1 (.dia1 (.nom1 j)), true⟩ ∈ S :=
    isAcc_true_of_mem_branchSet_at1_dia1 hT hxj
  have hxx'_acc : ⟨.at1 x.1 (.dia1 (.nom1 x'.1)), true⟩ ∈ S := by
    rw [hx'j]
    by_cases hne : (urSet1 S j).Nonempty
    · obtain ⟨k, hjk, hku⟩ := mem_urSet1.mp (urfather1_mem_urSet1 hne)
      exact hsat.bridge1 (hsat.bridge1 hxj_acc hjk) hku
    · rwa [urfather1_eq_self hne]
  rcases mem_canonDepR2.mp hy with ⟨b', hy₂b, ⟨acc, hb'_mem⟩⟩
  rw [mem_canonDepR2]
  cases acc with
  | true =>
    exact ⟨b', hy₂b, ⟨true, hsat.dec (Or.inr rfl) hxx'_acc hb'_mem⟩⟩
  | false =>
    obtain ⟨c', hc'acc, hc'b⟩ := hsat.dia2d (by decide) hb'_mem
    have hxc' : ⟨.at1 x.1 (.at2 y₁.1 (.dia2 (.nom2 c'))), true⟩ ∈ S :=
      hsat.dec (Or.inr rfl) hxx'_acc hc'acc
    have hred : ⟨.at2 c' (.nom2 b'), false⟩ ∈ S :=
      hsat.red2 (isNom2Lit_iff.mpr (Or.inl ⟨b', rfl⟩)) ⟨false, hc'b⟩
    exact ⟨c', hy₂b.trans (urfather2_eq_of_mem hsat ⟨false, hred⟩).symm, ⟨true, hxc'⟩⟩

end CanonicalDecreasingness

section CompletenessAndEquivalences

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

/-- Completeness of the HPL tableau calculus: every universally HPL-valid formula is provable in
`.hpl` over infinite nominal vocabularies. -/
theorem provable_hpl_complete [Infinite N₁] [Infinite N₂] {φ : HplFormula P N₁ N₂}
    (hval : Valid φ) : Provable .hpl φ := by
  by_contra hnot
  obtain ⟨i, a, T, b, _, _, hT, _, hopen, hsat⟩ :=
    exists_open_saturated_branch_of_not_provable hnot
  have hroot : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ BranchSet T b := root_mem_branchSet hT b
  have hsat_neg := model_existence_hpl hT hopen hsat hroot
  rw [satisfies_neg] at hsat_neg
  have hne₁ : Nonempty (canonW1 (BranchSet T b)) := nonempty_canonW1_branchSet hT b
  have hne₂ : Nonempty (canonW2 (BranchSet T b)) := nonempty_canonW2_branchSet hT b
  exact not_valid_of_not_satisfies hsat_neg hval

/-- Sequent completeness for HPL: over nonempty `P` and infinite nominal vocabularies, `Γ ⊨ Δ`
implies `Γ ⊢ Δ` in `.hpl`. -/
theorem sequentProvable_hpl_complete [Nonempty P] [Infinite N₁] [Infinite N₂]
    {Γ Δ : Finset (HplFormula P N₁ N₂)} (h : SemanticEntails Γ Δ) :
    SequentProvable .hpl Γ Δ :=
  provable_hpl_complete h

/-- Completeness of the HdPL tableau calculus: every universally HdPL-valid formula is provable
in `.hdpl` over infinite nominal vocabularies. -/
theorem provable_hdpl_complete [Infinite N₁] [Infinite N₂] {φ : HplFormula P N₁ N₂}
    (hval : DValid φ) : Provable .hdpl φ := by
  by_contra hnot
  obtain ⟨i, a, T, b, _, _, hT, _, hopen, hsat⟩ :=
    exists_open_saturated_branch_of_not_provable hnot
  have hroot : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ BranchSet T b := root_mem_branchSet hT b
  have hsat_neg := model_existence_hdpl (by decide) hT hopen hsat hroot
  rw [dSatisfies_neg] at hsat_neg
  have hne₁ : Nonempty (canonW1 (BranchSet T b)) := nonempty_canonW1_branchSet hT b
  have hne₂ : Nonempty (canonW2 (BranchSet T b)) := nonempty_canonW2_branchSet hT b
  exact not_dValid_of_not_dSatisfies hsat_neg hval

/-- Sequent completeness for HdPL: if `Γ ⊨ Δ` over dependent product frames, then `Γ ⊢ Δ`
in `.hdpl`. -/
theorem sequentProvable_hdpl_complete [Nonempty P] [Infinite N₁] [Infinite N₂]
    {Γ Δ : Finset (HplFormula P N₁ N₂)} (h : DSemanticEntails Γ Δ) :
    SequentProvable .hdpl Γ Δ :=
  provable_hdpl_complete h

/-- Completeness of $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$: every formula valid across all
nonempty countable decreasing dependent product frames is provable in `.tabDecBridge` over
infinite nominal vocabularies. -/
theorem provable_tabDecBridge_complete [Infinite N₁] [Infinite N₂] {φ : HplFormula P N₁ N₂}
    (hval : DecValid φ) : Provable .tabDecBridge φ := by
  by_contra hnot
  obtain ⟨i, a, T, b, _, _, hT, _, hopen, hsat⟩ :=
    exists_open_saturated_branch_of_not_provable hnot
  have hroot : ⟨.at1 i (.at2 a (.neg φ)), false⟩ ∈ BranchSet T b := root_mem_branchSet hT b
  have hsat_neg := model_existence_hdpl (by decide) hT hopen hsat hroot
  rw [dSatisfies_neg] at hsat_neg
  have hdec : IsDecreasing (canonR1 (BranchSet T b)) (canonDepR2 (BranchSet T b)) :=
    isDecreasing_canonDepR2_tabDecBridge hT hsat
  have hne₁ : Nonempty (canonW1 (BranchSet T b)) := nonempty_canonW1_branchSet hT b
  have hne₂ : Nonempty (canonW2 (BranchSet T b)) := nonempty_canonW2_branchSet hT b
  exact not_decValid_of_not_dSatisfies hdec hsat_neg hval

/-- Sequent completeness for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$: if `⋀ Γ → ⋁ Δ` is valid
across all decreasing dependent product frames, then `Γ ⊢ Δ` in `.tabDecBridge`. -/
theorem sequentProvable_tabDecBridge_complete [Nonempty P] [Infinite N₁] [Infinite N₂]
    {Γ Δ : Finset (HplFormula P N₁ N₂)}
    (h : DecValid (.imp (.conjFinset Γ) (.disjFinset Δ))) :
    SequentProvable .tabDecBridge Γ Δ :=
  provable_tabDecBridge_complete h

/-- Soundness and completeness equivalence for HPL formula provability. -/
theorem provable_hpl_iff_valid [Infinite N₁] [Infinite N₂] (φ : HplFormula P N₁ N₂) :
    Provable .hpl φ ↔ Valid φ :=
  ⟨provable_hpl_sound, provable_hpl_complete⟩

/-- Soundness and completeness equivalence for HPL sequent provability. -/
theorem sequentProvable_hpl_iff_semanticEntails [Nonempty P] [Infinite N₁] [Infinite N₂]
    (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SequentProvable .hpl Γ Δ ↔ SemanticEntails Γ Δ :=
  ⟨sequentProvable_hpl_sound, sequentProvable_hpl_complete⟩

/-- Soundness and completeness equivalence for HdPL formula provability. -/
theorem provable_hdpl_iff_dValid [Infinite N₁] [Infinite N₂] (φ : HplFormula P N₁ N₂) :
    Provable .hdpl φ ↔ DValid φ :=
  ⟨provable_hdpl_sound, provable_hdpl_complete⟩

/-- Soundness and completeness equivalence for HdPL sequent provability. -/
theorem sequentProvable_hdpl_iff_dSemanticEntails [Nonempty P] [Infinite N₁] [Infinite N₂]
    (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SequentProvable .hdpl Γ Δ ↔ DSemanticEntails Γ Δ :=
  ⟨sequentProvable_hdpl_sound, sequentProvable_hdpl_complete⟩

/-- Soundness and completeness equivalence for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ formula
provability. -/
theorem provable_tabDecBridge_iff_decValid [Infinite N₁] [Infinite N₂]
    (φ : HplFormula P N₁ N₂) :
    Provable .tabDecBridge φ ↔ DecValid φ :=
  ⟨provable_tabDecBridge_sound, provable_tabDecBridge_complete⟩

/-- Soundness and completeness equivalence for $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ sequent
provability. -/
theorem sequentProvable_tabDecBridge_iff_decValid [Nonempty P] [Infinite N₁] [Infinite N₂]
    (Γ Δ : Finset (HplFormula P N₁ N₂)) :
    SequentProvable .tabDecBridge Γ Δ ↔ DecValid (.imp (.conjFinset Γ) (.disjFinset Δ)) :=
  ⟨sequentProvable_tabDecBridge_sound, sequentProvable_tabDecBridge_complete⟩

end CompletenessAndEquivalences

section BenchmarkWitnesses

/-- Separation benchmark on `ℕ`: `swapFormula 0` is provable in `.hpl` (by HPL completeness and
`valid_swapFormula`) while unprovable in `.hdpl` (by HdPL soundness and
`not_dValid_swapFormula`). -/
theorem provable_hpl_and_not_hdpl_swapFormula :
    Provable .hpl (swapFormula (0 : ℕ) : HplFormula ℕ ℕ ℕ) ∧
      ¬ Provable .hdpl (swapFormula (0 : ℕ) : HplFormula ℕ ℕ ℕ) :=
  ⟨provable_hpl_complete (valid_swapFormula 0),
    fun h ↦ not_dValid_swapFormula 0 (provable_hdpl_sound h)⟩

/-- Separation benchmark on `ℕ`: `axDec 0 1` is provable in `.tabDecBridge` (by decreasing
completeness and `decValid_axDec`) while unprovable in `.hdpl` (by HdPL soundness and
`not_dValid_axDec`). -/
theorem provable_tabDecBridge_and_not_hdpl_axDec :
    Provable .tabDecBridge (axDec (0 : ℕ) 1 : HplFormula ℕ ℕ ℕ) ∧
      ¬ Provable .hdpl (axDec (0 : ℕ) 1 : HplFormula ℕ ℕ ℕ) :=
  ⟨provable_tabDecBridge_complete (decValid_axDec 0 1),
    fun h ↦ not_dValid_axDec (by decide) (provable_hdpl_sound h)⟩

end BenchmarkWitnesses

end HplFormula

end Papers.arxiv_2210_09630
