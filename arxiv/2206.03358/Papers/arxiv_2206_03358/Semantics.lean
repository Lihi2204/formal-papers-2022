module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana de Almeida Borges, "Towards a Coq
   formalization of a quantified modal logic", arXiv:2206.03358 (v2),
   https://arxiv.org/abs/2206.03358v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2206_03358.Syntax

/-!
# Varying-Domain Kripke Semantics and Substitution for $\mathsf{QRC}_1$

This module formalizes the finite varying-domain Kripke semantics of the Quantified Reflection
Calculus with one modality ($\mathsf{QRC}_1$) and its variable-agreement and term-substitution
metatheory under standard Lean axioms.

Each Kripke frame consists of a finite type of worlds, a binary accessibility relation, a finite
domain of individuals at each world, and compatibility functions $\eta_{w, u} : M_w \to M_u$
defined for all pairs of worlds $(w, u)$. A frame is *adequate* when accessibility is transitive,
compatibility maps compose transitively along accessible transitions, and every self-compatibility
map $\eta_{w, w}$ is the identity. Models enrich frames with world-indexed constant and predicate
interpretations; adequate models additionally satisfy *concordance*, requiring constant
interpretations to commute with $\eta_{w, u}$ whenever $w R u$.

Following the type hierarchy of the source formalization, `RawFrame` and `RawModel` represent
possibly inadequate structures on which term evaluation and formula satisfaction are defined, while
`Frame` and `Model` bundle adequacy proofs and coerce coherently along a commuting diamond to
`RawFrame`. On top of satisfaction, we establish the $\Gamma$-equivalence and $\Gamma$-alternative
agreement lemmas (`sat_xeq_fv` and `sat_xaltern_fv`), the capture-free term substitution lemma
(`substitution_formula`), fresh bound-variable renaming under universal quantifiers, simultaneous
substitution semantics, and a concrete two-world adequate varying-domain model witnessing failure
of the constant-domain condition and of the Barcan shift $\forall x\, \Diamond \varphi \to
\Diamond \forall x\, \varphi$.

## Main declarations

* `Papers.arxiv_2206_03358.RawFrame`, `RawFrame.IsAdequate`, `RawFrame.IsConstantDomain`,
  `RawFrame.IsIrrefl`, `RawFrame.ofConstantDomain`, `Frame`: raw and adequate finite varying-domain
  Kripke frames, together with constant-domain and irreflexivity predicates.
* `Papers.arxiv_2206_03358.RawModel`, `RawModel.IsConcordant`, `RawModel.IsAdequate`, `Model`,
  `Model.toFrame`, `Model.ofConstantDomain`: raw and adequate finite Kripke models over a relational
  signature, plus constant-domain model construction.
* `Papers.arxiv_2206_03358.Model.toRawFrame_toFrame_eq`, `RawFrame.IsRoot`,
  `Model.interpConst_eq_of_isRoot`: commuting coercion diamond from `Model` to `RawFrame` and
  determination of constant interpretations from the root of an adequate rooted model.
* `Papers.arxiv_2206_03358.RawFrame.Assignment`, `Xaltern`, `Xeq`, `RawModel.evalTerm`,
  `RawModel.Satisfies`: world-indexed variable assignments, $\Gamma$-alternative and
  $\Gamma$-equivalent relations, term evaluation, and Kripke formula satisfaction.
* `Papers.arxiv_2206_03358.Model.sat_xeq_fv`, `Model.sat_xaltern_fv`,
  `Model.substitution_formula`, `Model.satisfies_all_sub_fresh_iff`,
  `Model.satisfies_substVars_iff`: free-variable agreement, capture-free substitution, fresh
  bound-variable renaming, and simultaneous variable substitution.
* `Papers.arxiv_2206_03358.varyingBenchmarkModel`, `varyingBenchmarkModel_not_isConstantDomain`:
  inhabited adequate irreflexive two-world model with strictly growing finite domains (`Unit` to
  `Bool`).

## Source correspondence

* Section 4 (`\label{sec:semantics}`, lines 368–446):
  * Definition 4.1: `RawFrame`, `RawModel`,
    `RawFrame.IsConstantDomain`, `Model.IsConstantDomain`.
  * Definition 4.2: `RawFrame.IsAdequate`, `RawModel.IsConcordant`,
    `RawModel.IsAdequate`, `Frame`, `Model`, and the rooted-model constant determination remark
    (line 412, `RawFrame.IsRoot`, `Model.interpConst_eq_of_isRoot`).
  * Assignments, $\Gamma$-alternative assignments, and Definition 4.3:
    `RawFrame.Assignment`, `Xaltern`, `RawModel.evalTerm`, `RawModel.Satisfies`.
* Section 4.1 (`\label{sec:coercions}`, Figure 1 `\label{fig:diamond}`, Equation (1)
  `\label{eq:unification}`, lines 475–510): `CoeSort` and `Coe` instances across `Model`, `Frame`,
  `RawModel`, and `RawFrame`, and `Model.toRawFrame_toFrame_eq`.
* Section 5 & Section 5.1 (`\label{sec:soundness}`, lines 523–570):
  * Lemma 5.1: `RawModel.sat_xaltern_fv`, `Model.sat_xaltern_fv`.
  * Lemma 5.2: `Model.substitution_formula`.
  * Definition 5.3: `Xeq`.
  * Lemma 5.4: `RawModel.sat_xeq_fv`, `Model.sat_xeq_fv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Raw frames, adequacy, constant-domain frames, and adequate frames -/

/-- A finite varying-domain Kripke raw frame consisting of a finite type of worlds `World`, a
binary accessibility relation `rel`, a family of finite world domains `Dom`, and compatibility
functions `eta w u : Dom w → Dom u` defined for every pair of worlds `w` and `u`. -/
structure RawFrame : Type 1 where
  /-- Finite type of worlds of the Kripke frame. -/
  World : Type
  /-- Finiteness of the type of worlds. -/
  [fintypeWorld : Fintype World]
  /-- Binary accessibility relation on worlds. -/
  rel : SetRel World World
  /-- Domain of individuals associated with each world. -/
  Dom : World → Type
  /-- Finiteness of the individual domain at each world. -/
  [fintypeDom : ∀ w, Fintype (Dom w)]
  /-- Compatibility function mapping elements of `Dom w` to `Dom u` for any worlds `w` and `u`. -/
  eta : ∀ w u, Dom w → Dom u

attribute [instance] RawFrame.fintypeWorld RawFrame.fintypeDom

namespace RawFrame

/-- A raw frame `F` is adequate if its accessibility relation is transitive, its compatibility
functions compose transitively along accessible steps, and each self-compatibility map `eta w w` is
the identity on `Dom w`. -/
def IsAdequate (F : RawFrame) : Prop :=
  F.rel.IsTrans ∧
    (∀ ⦃w u v⦄, (w, u) ∈ F.rel → (u, v) ∈ F.rel → ∀ d, F.eta w v d = F.eta u v (F.eta w u d)) ∧
    (∀ w d, F.eta w w d = d)

theorem isAdequate_def (F : RawFrame) :
    F.IsAdequate =
      (F.rel.IsTrans ∧
        (∀ ⦃w u v⦄, (w, u) ∈ F.rel → (u, v) ∈ F.rel →
          ∀ d, F.eta w v d = F.eta u v (F.eta w u d)) ∧
        (∀ w d, F.eta w w d = d)) := rfl

@[grind =]
theorem isAdequate_iff (F : RawFrame) :
    F.IsAdequate ↔
      F.rel.IsTrans ∧
        (∀ ⦃w u v⦄, (w, u) ∈ F.rel → (u, v) ∈ F.rel →
          ∀ d, F.eta w v d = F.eta u v (F.eta w u d)) ∧
        (∀ w d, F.eta w w d = d) := Iff.rfl

/-- Extracts the `SetRel.IsTrans` instance from adequacy of a raw frame. -/
theorem IsAdequate.isTrans {F : RawFrame} (h : F.IsAdequate) : F.rel.IsTrans := h.1

/-- Accessibility in an adequate raw frame is transitive. -/
theorem IsAdequate.rel_trans {F : RawFrame} (h : F.IsAdequate) {w u v : F.World}
    (hwu : (w, u) ∈ F.rel) (huv : (u, v) ∈ F.rel) : (w, v) ∈ F.rel := by
  let _ := h.1
  exact F.rel.trans hwu huv

/-- Compatibility functions in an adequate raw frame compose pointwise along accessible steps. -/
theorem IsAdequate.eta_trans {F : RawFrame} (h : F.IsAdequate) {w u v : F.World}
    (hwu : (w, u) ∈ F.rel) (huv : (u, v) ∈ F.rel) (d : F.Dom w) :
    F.eta w v d = F.eta u v (F.eta w u d) :=
  h.2.1 hwu huv d

/-- Compatibility functions in an adequate raw frame compose extensionally along accessible
steps. -/
theorem IsAdequate.eta_comp {F : RawFrame} (h : F.IsAdequate) {w u v : F.World}
    (hwu : (w, u) ∈ F.rel) (huv : (u, v) ∈ F.rel) :
    F.eta w v = F.eta u v ∘ F.eta w u :=
  funext (h.eta_trans hwu huv)

/-- Self-compatibility maps in an adequate raw frame act as the identity on every element. -/
theorem IsAdequate.eta_id {F : RawFrame} (h : F.IsAdequate) (w : F.World) (d : F.Dom w) :
    F.eta w w d = d :=
  h.2.2 w d

/-- Each self-compatibility function `F.eta w w` in an adequate raw frame equals `id`. -/
theorem IsAdequate.eta_self_eq_id {F : RawFrame} (h : F.IsAdequate) (w : F.World) :
    F.eta w w = id :=
  funext (h.eta_id w)

private lemma cast_inj {α β : Type} (e : α = β) {x y : α} (h : cast e x = cast e y) : x = y := by
  cases e
  exact h

/-- A raw frame `F` has constant domain if there is a single type `D` equal to every world domain
`F.Dom w` under which every compatibility map `F.eta w u` acts as the identity. -/
def IsConstantDomain (F : RawFrame) : Prop :=
  ∃ D : Type, ∃ hD : ∀ w, F.Dom w = D,
    ∀ w u (d : F.Dom w), cast (hD u) (F.eta w u d) = cast (hD w) d

theorem isConstantDomain_def (F : RawFrame) :
    F.IsConstantDomain =
      ∃ D : Type, ∃ hD : ∀ w, F.Dom w = D,
        ∀ w u (d : F.Dom w), cast (hD u) (F.eta w u d) = cast (hD w) d := rfl

/-- In a constant-domain raw frame, every self-compatibility map `eta w w` is the identity. -/
theorem IsConstantDomain.eta_id {F : RawFrame} (h : F.IsConstantDomain)
    (w : F.World) (d : F.Dom w) : F.eta w w d = d := by
  rcases h with ⟨_, hD, heta⟩
  exact cast_inj (hD w) (heta w w d)

/-- In a constant-domain raw frame, compatibility maps compose transitively across all triples of
worlds (even without accessibility hypotheses). -/
theorem IsConstantDomain.eta_trans {F : RawFrame} (h : F.IsConstantDomain)
    (w u v : F.World) (d : F.Dom w) : F.eta w v d = F.eta u v (F.eta w u d) := by
  rcases h with ⟨_, hD, heta⟩
  apply cast_inj (hD v)
  rw [heta w v d, heta u v (F.eta w u d), heta w u d]

/-- A constant-domain raw frame is adequate if and only if its accessibility relation is
transitive. -/
theorem IsConstantDomain.isAdequate_iff_isTrans {F : RawFrame} (h : F.IsConstantDomain) :
    F.IsAdequate ↔ F.rel.IsTrans :=
  ⟨fun ha ↦ ha.1, fun htr ↦ ⟨htr, fun w u v _ _ d ↦ h.eta_trans w u v d, h.eta_id⟩⟩

/-- In a constant-domain raw frame, all world domains have the same finite cardinality. -/
theorem IsConstantDomain.card_dom_eq {F : RawFrame} (h : F.IsConstantDomain) (w u : F.World) :
    Fintype.card (F.Dom w) = Fintype.card (F.Dom u) := by
  rcases h with ⟨_, hD, _⟩
  exact Fintype.card_congr (Equiv.cast ((hD w).trans (hD u).symm))

/-- Canonical constant-domain raw frame with finite world type `W`, accessibility relation `R`,
constant finite domain `D` at every world, and identity compatibility functions. -/
def ofConstantDomain (W : Type) [Fintype W] (R : SetRel W W) (D : Type) [Fintype D] : RawFrame where
  World := W
  rel := R
  Dom _ := D
  eta _ _ := id

@[simp, grind =]
theorem ofConstantDomain_world (W : Type) [Fintype W] (R : SetRel W W) (D : Type) [Fintype D] :
    (ofConstantDomain W R D).World = W := rfl

@[simp, grind =]
theorem ofConstantDomain_rel (W : Type) [Fintype W] (R : SetRel W W) (D : Type) [Fintype D] :
    (ofConstantDomain W R D).rel = R := rfl

@[simp, grind =]
theorem ofConstantDomain_dom (W : Type) [Fintype W] (R : SetRel W W) (D : Type) [Fintype D]
    (w : W) : (ofConstantDomain W R D).Dom w = D := rfl

@[simp, grind =]
theorem ofConstantDomain_eta (W : Type) [Fintype W] (R : SetRel W W) (D : Type) [Fintype D]
    (w u : W) (d : D) : (ofConstantDomain W R D).eta w u d = d := rfl

/-- `RawFrame.ofConstantDomain W R D` satisfies `IsConstantDomain`. -/
@[simp, grind .]
theorem ofConstantDomain_isConstantDomain (W : Type) [Fintype W] (R : SetRel W W)
    (D : Type) [Fintype D] : (ofConstantDomain W R D).IsConstantDomain :=
  ⟨D, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- `RawFrame.ofConstantDomain W R D` is adequate if and only if `R` is transitive. -/
@[simp, grind =]
theorem ofConstantDomain_isAdequate_iff (W : Type) [Fintype W] (R : SetRel W W)
    (D : Type) [Fintype D] : (ofConstantDomain W R D).IsAdequate ↔ R.IsTrans :=
  (ofConstantDomain_isConstantDomain W R D).isAdequate_iff_isTrans

/-- A raw frame `F` is irreflexive if no world is accessible from itself. -/
def IsIrrefl (F : RawFrame) : Prop := F.rel.IsIrrefl

theorem isIrrefl_def (F : RawFrame) : F.IsIrrefl = F.rel.IsIrrefl := rfl

@[simp, grind =]
theorem isIrrefl_iff (F : RawFrame) : F.IsIrrefl ↔ ∀ w, (w, w) ∉ F.rel :=
  ⟨fun h ↦ h.irrefl, fun h ↦ ⟨h⟩⟩

/-- A world `r` is a root of a raw frame `F` if every world `u` is either equal to `r` or directly
accessible from `r`. -/
def IsRoot (F : RawFrame) (r : F.World) : Prop :=
  ∀ u, u = r ∨ (r, u) ∈ F.rel

theorem isRoot_def (F : RawFrame) (r : F.World) :
    F.IsRoot r = ∀ u, u = r ∨ (r, u) ∈ F.rel := rfl

@[simp, grind =]
theorem isRoot_iff (F : RawFrame) (r : F.World) :
    F.IsRoot r ↔ ∀ u, u = r ∨ (r, u) ∈ F.rel := Iff.rfl

/-- A variable assignment at world `w` in a raw frame `F`, mapping each variable name to an element
of `F.Dom w`. -/
abbrev Assignment (F : RawFrame) (w : F.World) : Type := VarName → F.Dom w

end RawFrame

/-- An adequate finite Kripke frame, pairing a `RawFrame` with a proof of `RawFrame.IsAdequate`. -/
structure Frame : Type 1 extends RawFrame where
  /-- Proof that the underlying raw frame is adequate. -/
  isAdequate : toRawFrame.IsAdequate

namespace Frame

/-- Accessibility in an adequate frame is transitive. -/
theorem rel_trans (F : Frame) {w u v : F.World}
    (hwu : (w, u) ∈ F.rel) (huv : (u, v) ∈ F.rel) : (w, v) ∈ F.rel :=
  F.isAdequate.rel_trans hwu huv

/-- Compatibility functions in an adequate frame compose pointwise along accessible steps. -/
theorem eta_trans (F : Frame) {w u v : F.World}
    (hwu : (w, u) ∈ F.rel) (huv : (u, v) ∈ F.rel) (d : F.Dom w) :
    F.eta w v d = F.eta u v (F.eta w u d) :=
  F.isAdequate.eta_trans hwu huv d

/-- Self-compatibility maps in an adequate frame act as the identity. -/
@[simp, grind =]
theorem eta_id (F : Frame) (w : F.World) (d : F.Dom w) : F.eta w w d = d :=
  F.isAdequate.eta_id w d

/-- Constant-domain predicate forwarded from `Frame` to its underlying `RawFrame`. -/
def IsConstantDomain (F : Frame) : Prop := F.toRawFrame.IsConstantDomain

@[simp, grind =]
theorem isConstantDomain_iff (F : Frame) : F.IsConstantDomain ↔ F.toRawFrame.IsConstantDomain :=
  Iff.rfl

/-- Irreflexivity predicate forwarded from `Frame` to its underlying `RawFrame`. -/
def IsIrrefl (F : Frame) : Prop := F.toRawFrame.IsIrrefl

@[simp, grind =]
theorem isIrrefl_iff (F : Frame) : F.IsIrrefl ↔ ∀ w, (w, w) ∉ F.rel :=
  F.toRawFrame.isIrrefl_iff

/-- Canonical constant-domain adequate frame associated with a transitive accessibility relation `R`
on a finite world type `W` and constant finite domain `D`. -/
def ofConstantDomain (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] : Frame where
  toRawFrame := RawFrame.ofConstantDomain W R D
  isAdequate := by
    rw [RawFrame.ofConstantDomain_isAdequate_iff]
    exact hR

@[simp, grind =]
theorem ofConstantDomain_toRawFrame (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] :
    (ofConstantDomain W R hR D).toRawFrame = RawFrame.ofConstantDomain W R D := rfl

end Frame

/-! ### Raw models, concordance, and adequate models -/

/-- A finite Kripke raw model over a relational signature `sig`, extending a `RawFrame` with
world-indexed constant interpretations `interpConst` and predicate interpretations `interpPred`. -/
structure RawModel (sig : Signature) : Type 1 extends RawFrame where
  /-- World-indexed interpretation assigning an element of `Dom w` to each constant symbol. -/
  interpConst : ∀ w, sig.Consts → Dom w
  /-- World-indexed interpretation assigning a set of `arity P`-tuples over `Dom w` to each
  predicate symbol `P`. -/
  interpPred : ∀ w (P : sig.Preds), Set (Fin (sig.arity P) → Dom w)

namespace RawModel

variable {sig : Signature}

/-- A variable assignment at world `w` in a raw model `M`. -/
abbrev Assignment (M : RawModel sig) (w : M.World) : Type := M.toRawFrame.Assignment w

/-- A raw model `M` is concordant if constant interpretations commute with the compatibility maps
along accessible steps: whenever `(w, u) ∈ M.rel`, `interpConst u c = eta w u (interpConst w c)`. -/
def IsConcordant (M : RawModel sig) : Prop :=
  ∀ ⦃w u⦄, (w, u) ∈ M.rel → ∀ c, M.interpConst u c = M.eta w u (M.interpConst w c)

theorem isConcordant_def (M : RawModel sig) :
    M.IsConcordant =
      ∀ ⦃w u⦄, (w, u) ∈ M.rel → ∀ c, M.interpConst u c = M.eta w u (M.interpConst w c) := rfl

@[simp, grind =]
theorem isConcordant_iff (M : RawModel sig) :
    M.IsConcordant ↔
      ∀ ⦃w u⦄, (w, u) ∈ M.rel → ∀ c, M.interpConst u c = M.eta w u (M.interpConst w c) := Iff.rfl

/-- A raw model `M` is adequate if its underlying raw frame is adequate and its constant
interpretations are concordant. -/
def IsAdequate (M : RawModel sig) : Prop :=
  M.toRawFrame.IsAdequate ∧ M.IsConcordant

theorem isAdequate_def (M : RawModel sig) :
    M.IsAdequate = (M.toRawFrame.IsAdequate ∧ M.IsConcordant) := rfl

@[grind =]
theorem isAdequate_iff (M : RawModel sig) :
    M.IsAdequate ↔ M.toRawFrame.IsAdequate ∧ M.IsConcordant := Iff.rfl

/-- Underlying raw-frame adequacy extracted from adequacy of a raw model. -/
theorem IsAdequate.toFrame {M : RawModel sig} (h : M.IsAdequate) : M.toRawFrame.IsAdequate := h.1

/-- Concordance of constant interpretations extracted from adequacy of a raw model. -/
theorem IsAdequate.concordant {M : RawModel sig} (h : M.IsAdequate) : M.IsConcordant := h.2

/-- Accessibility in an adequate raw model is transitive. -/
theorem IsAdequate.rel_trans {M : RawModel sig} (h : M.IsAdequate) {w u v : M.World}
    (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) : (w, v) ∈ M.rel :=
  h.1.rel_trans hwu huv

/-- Compatibility functions in an adequate raw model compose pointwise along accessible steps. -/
theorem IsAdequate.eta_trans {M : RawModel sig} (h : M.IsAdequate) {w u v : M.World}
    (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) (d : M.Dom w) :
    M.eta w v d = M.eta u v (M.eta w u d) :=
  h.1.eta_trans hwu huv d

/-- Self-compatibility maps in an adequate raw model act as the identity. -/
theorem IsAdequate.eta_id {M : RawModel sig} (h : M.IsAdequate) (w : M.World) (d : M.Dom w) :
    M.eta w w d = d :=
  h.1.eta_id w d

end RawModel

/-- An adequate finite Kripke model over `sig`, pairing a `RawModel sig` with a proof of
`RawModel.IsAdequate`. -/
structure Model (sig : Signature) : Type 1 extends RawModel sig where
  /-- Proof that the underlying raw model is adequate. -/
  isAdequate : toRawModel.IsAdequate

namespace Model

variable {sig : Signature}

/-- Projects an adequate model `M` to its underlying adequate `Frame`. -/
def toFrame (M : Model sig) : Frame where
  toRawFrame := M.toRawFrame
  isAdequate := by exact M.isAdequate.1

/-- A variable assignment at world `w` in an adequate model `M`. -/
abbrev Assignment (M : Model sig) (w : M.World) : Type := M.toRawFrame.Assignment w

/-- Accessibility in an adequate model is transitive. -/
theorem rel_trans (M : Model sig) {w u v : M.World}
    (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) : (w, v) ∈ M.rel :=
  M.isAdequate.rel_trans hwu huv

/-- Compatibility functions in an adequate model compose pointwise along accessible steps. -/
theorem eta_trans (M : Model sig) {w u v : M.World}
    (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) (d : M.Dom w) :
    M.eta w v d = M.eta u v (M.eta w u d) :=
  M.isAdequate.eta_trans hwu huv d

/-- Compatibility functions in an adequate model compose extensionally along accessible steps. -/
theorem eta_comp (M : Model sig) {w u v : M.World}
    (hwu : (w, u) ∈ M.rel) (huv : (u, v) ∈ M.rel) :
    M.eta w v = M.eta u v ∘ M.eta w u :=
  M.isAdequate.1.eta_comp hwu huv

/-- Self-compatibility maps in an adequate model act as the identity. -/
@[simp, grind =]
theorem eta_id (M : Model sig) (w : M.World) (d : M.Dom w) : M.eta w w d = d :=
  M.isAdequate.eta_id w d

/-- Constant interpretations in an adequate model are concordant along accessible steps. -/
theorem concordant (M : Model sig) {w u : M.World} (hwu : (w, u) ∈ M.rel) (c : sig.Consts) :
    M.interpConst u c = M.eta w u (M.interpConst w c) :=
  M.isAdequate.2 hwu c

/-- Constant-domain predicate on an adequate model, forwarded to its underlying `RawFrame`. -/
def IsConstantDomain (M : Model sig) : Prop := M.toRawFrame.IsConstantDomain

theorem isConstantDomain_def (M : Model sig) :
    M.IsConstantDomain = M.toRawFrame.IsConstantDomain := rfl

@[simp, grind =]
theorem isConstantDomain_iff (M : Model sig) :
    M.IsConstantDomain ↔ M.toRawFrame.IsConstantDomain := Iff.rfl

/-- Irreflexivity predicate on an adequate model, forwarded to its underlying `RawFrame`. -/
def IsIrrefl (M : Model sig) : Prop := M.toRawFrame.IsIrrefl

theorem isIrrefl_def (M : Model sig) : M.IsIrrefl = M.toRawFrame.IsIrrefl := rfl

@[simp, grind =]
theorem isIrrefl_iff (M : Model sig) : M.IsIrrefl ↔ ∀ w, (w, w) ∉ M.rel :=
  M.toRawFrame.isIrrefl_iff

theorem isIrrefl_iff_toRawFrame (M : Model sig) : M.IsIrrefl ↔ M.toRawFrame.IsIrrefl := Iff.rfl

/-- Constructs an adequate constant-domain model from a finite world type `W`, a transitive
accessibility relation `R`, a constant finite domain `D`, a world-independent constant
interpretation `interpConst : sig.Consts → D`, and world-indexed predicate interpretations. -/
def ofConstantDomain (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] (interpConst : sig.Consts → D)
    (interpPred : W → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D)) : Model sig where
  toRawFrame := RawFrame.ofConstantDomain W R D
  interpConst _ := interpConst
  interpPred := interpPred
  isAdequate := by
    refine ⟨?_, fun _ _ _ _ ↦ rfl⟩
    rw [RawFrame.ofConstantDomain_isAdequate_iff]
    exact hR

@[simp, grind =]
theorem ofConstantDomain_toRawFrame (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] (interpConst : sig.Consts → D)
    (interpPred : W → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D)) :
    (ofConstantDomain W R hR D interpConst interpPred).toRawFrame =
      RawFrame.ofConstantDomain W R D := rfl

@[simp, grind =]
theorem ofConstantDomain_interpConst (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] (interpConst : sig.Consts → D)
    (interpPred : W → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D))
    (w : W) (c : sig.Consts) :
    (ofConstantDomain W R hR D interpConst interpPred).interpConst w c = interpConst c := rfl

@[simp, grind =]
theorem ofConstantDomain_interpPred (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] (interpConst : sig.Consts → D)
    (interpPred : W → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D))
    (w : W) (P : sig.Preds) :
    (ofConstantDomain W R hR D interpConst interpPred).interpPred w P = interpPred w P := rfl

/-- Any model built via `Model.ofConstantDomain` has constant domain. -/
@[grind .]
theorem ofConstantDomain_isConstantDomain (W : Type) [Fintype W] (R : SetRel W W) (hR : R.IsTrans)
    (D : Type) [Fintype D] (interpConst : sig.Consts → D)
    (interpPred : W → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D)) :
    (ofConstantDomain W R hR D interpConst interpPred).IsConstantDomain :=
  RawFrame.ofConstantDomain_isConstantDomain W R D

end Model

/-! ### Coercion hierarchy, commuting diamond, and rooted models -/

/-- Coerces a `RawFrame` to its underlying finite type of worlds `RawFrame.World`. -/
instance instCoeSortRawFrame : CoeSort RawFrame Type := ⟨RawFrame.World⟩

/-- Coerces an adequate `Frame` to its underlying `RawFrame`. -/
instance instCoeFrameRawFrame : Coe Frame RawFrame := ⟨Frame.toRawFrame⟩

/-- Coerces a `RawModel sig` to its underlying `RawFrame`. -/
instance instCoeRawModelRawFrame (sig : Signature) : CoeOut (RawModel sig) RawFrame :=
  ⟨RawModel.toRawFrame⟩

/-- Coerces an adequate `Model sig` to its underlying `RawModel sig`. -/
instance instCoeModelRawModel (sig : Signature) : Coe (Model sig) (RawModel sig) :=
  ⟨Model.toRawModel⟩

/-- Coerces an adequate `Model sig` to its underlying adequate `Frame`. -/
instance instCoeModelFrame (sig : Signature) : CoeOut (Model sig) Frame := ⟨Model.toFrame⟩

/-- Commuting-diamond unification identity across `Model`, `Frame`, `RawModel`, and `RawFrame`:
the `RawFrame` of `M.toFrame` is definitionally identical to the `RawFrame` of `M.toRawModel`. -/
@[simp, grind =]
theorem Model.toRawFrame_toFrame_eq {sig : Signature} (M : Model sig) :
    M.toFrame.toRawFrame = M.toRawModel.toRawFrame := rfl

/-- Coercion-level commuting diamond from `Model sig` to `RawFrame` via `Frame` and via
`RawModel sig`. -/
theorem Model.coe_frame_coe_rawFrame_eq {sig : Signature} (M : Model sig) :
    ((M : Frame) : RawFrame) = ((M : RawModel sig) : RawFrame) := rfl

/-- In an adequate model whose underlying frame is rooted at `r`, the interpretation of every
constant symbol at any world `u` is uniquely determined by its interpretation at `r` transported
along `M.eta r u`. -/
theorem Model.interpConst_eq_of_isRoot {sig : Signature} (M : Model sig) {r : M.World}
    (hr : M.toRawFrame.IsRoot r) (u : M.World) (c : sig.Consts) :
    M.interpConst u c = M.eta r u (M.interpConst r c) := by
  rcases hr u with hu | hru
  · rw [hu]
    exact (M.eta_id r (M.interpConst r c)).symm
  · exact M.concordant hru c

/-- Two adequate models over the same raw frame rooted at `r` that interpret all constants
identically at `r` have identical constant interpretations at every world. -/
theorem Model.interpConst_heq_of_isRoot {sig : Signature} {M₁ M₂ : Model sig}
    (hframe : M₁.toRawFrame = M₂.toRawFrame) {r : M₁.World} (hr : M₁.toRawFrame.IsRoot r)
    (hroot : M₁.interpConst r ≍ M₂.interpConst (cast (congrArg RawFrame.World hframe) r)) :
    M₁.interpConst ≍ M₂.interpConst := by
  rcases M₁ with ⟨⟨F₁, ic₁, ip₁⟩, ha₁⟩
  rcases M₂ with ⟨⟨F₂, ic₂, ip₂⟩, ha₂⟩
  dsimp at hframe hr hroot ⊢
  subst hframe
  rw [heq_iff_eq] at hroot ⊢
  funext u c
  have h₁ := Model.interpConst_eq_of_isRoot ⟨⟨F₁, ic₁, ip₁⟩, ha₁⟩ hr u c
  have h₂ := Model.interpConst_eq_of_isRoot ⟨⟨F₁, ic₂, ip₂⟩, ha₂⟩ hr u c
  dsimp at h₁ h₂
  rw [h₁, h₂, hroot]
  rfl

/-! ### $\Gamma$-alternative and $\Gamma$-equivalent variable assignments -/

/-- Two `w`-assignments `g` and `h` are `Γ`-alternative (`g ∼_Γ h`) if they assign the same domain
element to every variable outside `Γ`. -/
def Xaltern {F : RawFrame} {w : F.World} (g h : F.Assignment w) (Γ : Finset VarName) : Prop :=
  ∀ y, y ∉ Γ → g y = h y

theorem xaltern_def {F : RawFrame} {w : F.World} (g h : F.Assignment w) (Γ : Finset VarName) :
    Xaltern g h Γ = ∀ y, y ∉ Γ → g y = h y := rfl

@[simp, grind =]
theorem xaltern_iff {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName} :
    Xaltern g h Γ ↔ ∀ y, y ∉ Γ → g y = h y := Iff.rfl

/-- Every assignment is `Γ`-alternative to itself. -/
@[grind .]
theorem Xaltern.refl {F : RawFrame} {w : F.World} (g : F.Assignment w) (Γ : Finset VarName) :
    Xaltern g g Γ :=
  fun _ _ ↦ rfl

/-- Symmetry of the `Γ`-alternative relation on assignments. -/
@[symm]
theorem Xaltern.symm {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName}
    (hgh : Xaltern g h Γ) : Xaltern h g Γ :=
  fun y hy ↦ (hgh y hy).symm

/-- Transitivity of the `Γ`-alternative relation on assignments. -/
@[trans]
theorem Xaltern.trans {F : RawFrame} {w : F.World} {g₁ g₂ g₃ : F.Assignment w}
    {Γ : Finset VarName} (h₁₂ : Xaltern g₁ g₂ Γ) (h₂₃ : Xaltern g₂ g₃ Γ) :
    Xaltern g₁ g₃ Γ :=
  fun y hy ↦ (h₁₂ y hy).trans (h₂₃ y hy)

/-- Enlarging the exception set `Γ ⊆ Δ` preserves `Xaltern`. -/
theorem Xaltern.mono {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ Δ : Finset VarName}
    (hsub : Γ ⊆ Δ) (hgh : Xaltern g h Γ) : Xaltern g h Δ :=
  fun y hy ↦ hgh y fun hyΓ ↦ hy (hsub hyΓ)

/-- Two assignments are `∅`-alternative if and only if they are equal. -/
theorem xaltern_empty_iff {F : RawFrame} {w : F.World} {g h : F.Assignment w} :
    Xaltern g h ∅ ↔ g = h :=
  ⟨fun hgh ↦ funext fun y ↦ hgh y (Finset.notMem_empty y), fun hgh ↦ hgh ▸ Xaltern.refl g ∅⟩

/-- Two assignments are `{x}`-alternative if and only if they agree on all `y ≠ x`. -/
theorem xaltern_singleton_iff {F : RawFrame} {w : F.World} {g h : F.Assignment w} {x : VarName} :
    Xaltern g h {x} ↔ ∀ y, y ≠ x → g y = h y := by
  simp

/-- Updating `g` at `x` yields an `{x}`-alternative assignment to `g`. -/
@[grind .]
theorem xaltern_update_self {F : RawFrame} {w : F.World} (g : F.Assignment w) (x : VarName)
    (d : F.Dom w) : Xaltern (Function.update g x d) g {x} := by
  intro y hy
  exact Function.update_of_ne (Finset.notMem_singleton.mp hy) d g

/-- Any assignment `h` that is `{x}`-alternative to `g` equals `Function.update g x (h x)`. -/
theorem eq_update_of_xaltern_singleton {F : RawFrame} {w : F.World} {g h : F.Assignment w}
    {x : VarName} (hgh : Xaltern h g {x}) : h = Function.update g x (h x) := by
  funext y
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [Function.update_of_ne hyx, hgh y (Finset.notMem_singleton.mpr hyx)]

/-- Post-composing `Γ`-alternative assignments with a compatibility map preserves `Xaltern`. -/
theorem Xaltern.comp_eta {F : RawFrame} {w u : F.World} {g h : F.Assignment w}
    {Γ : Finset VarName} (hgh : Xaltern g h Γ) :
    Xaltern (F.eta w u ∘ g) (F.eta w u ∘ h) Γ :=
  fun y hy ↦ congrArg (F.eta w u) (hgh y hy)

/-- Updating two `Γ`-alternative assignments with the same value at `x` preserves `Xaltern`. -/
theorem Xaltern.update {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName}
    (hgh : Xaltern g h Γ) (x : VarName) (d : F.Dom w) :
    Xaltern (Function.update g x d) (Function.update h x d) Γ := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [Function.update_of_ne hyx, hgh y hy]

/-- Two `w`-assignments `g` and `h` are `Γ`-equivalent if they agree on every variable in `Γ`. -/
def Xeq {F : RawFrame} {w : F.World} (g h : F.Assignment w) (Γ : Finset VarName) : Prop :=
  ∀ y ∈ Γ, g y = h y

theorem xeq_def {F : RawFrame} {w : F.World} (g h : F.Assignment w) (Γ : Finset VarName) :
    Xeq g h Γ = ∀ y ∈ Γ, g y = h y := rfl

@[simp, grind =]
theorem xeq_iff {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName} :
    Xeq g h Γ ↔ ∀ y ∈ Γ, g y = h y := Iff.rfl

/-- Every assignment is `Γ`-equivalent to itself. -/
@[grind .]
theorem Xeq.refl {F : RawFrame} {w : F.World} (g : F.Assignment w) (Γ : Finset VarName) :
    Xeq g g Γ :=
  fun _ _ ↦ rfl

/-- Symmetry of `Γ`-equivalence of assignments. -/
@[symm]
theorem Xeq.symm {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName}
    (hgh : Xeq g h Γ) : Xeq h g Γ :=
  fun y hy ↦ (hgh y hy).symm

/-- Transitivity of `Γ`-equivalence of assignments. -/
@[trans]
theorem Xeq.trans {F : RawFrame} {w : F.World} {g₁ g₂ g₃ : F.Assignment w} {Γ : Finset VarName}
    (h₁₂ : Xeq g₁ g₂ Γ) (h₂₃ : Xeq g₂ g₃ Γ) : Xeq g₁ g₃ Γ :=
  fun y hy ↦ (h₁₂ y hy).trans (h₂₃ y hy)

/-- Restricting to a subset `Δ ⊆ Γ` preserves `Xeq`. -/
theorem Xeq.mono {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ Δ : Finset VarName}
    (hsub : Δ ⊆ Γ) (hgh : Xeq g h Γ) : Xeq g h Δ :=
  fun y hy ↦ hgh y (hsub hy)

/-- Equivalence on `Γ ∪ Δ` splits into equivalence on `Γ` and equivalence on `Δ`. -/
theorem xeq_union_iff {F : RawFrame} {w : F.World} {g h : F.Assignment w}
    {Γ Δ : Finset VarName} : Xeq g h (Γ ∪ Δ) ↔ Xeq g h Γ ∧ Xeq g h Δ :=
  ⟨fun hgh ↦ ⟨hgh.mono Finset.subset_union_left, hgh.mono Finset.subset_union_right⟩,
    fun ⟨hΓ, hΔ⟩ y hy ↦ (Finset.mem_union.mp hy).elim (hΓ y) (hΔ y)⟩

/-- Post-composing `Γ`-equivalent assignments with a compatibility map preserves `Xeq`. -/
theorem Xeq.comp_eta {F : RawFrame} {w u : F.World} {g h : F.Assignment w} {Γ : Finset VarName}
    (hgh : Xeq g h Γ) : Xeq (F.eta w u ∘ g) (F.eta w u ∘ h) Γ :=
  fun y hy ↦ congrArg (F.eta w u) (hgh y hy)

/-- Updating `g` and `h` with the same value at `x` lifts equivalence on `Γ.erase x` to `Γ`. -/
theorem Xeq.update {F : RawFrame} {w : F.World} {g h : F.Assignment w} {Γ : Finset VarName}
    (x : VarName) (d : F.Dom w) (hgh : Xeq g h (Γ.erase x)) :
    Xeq (Function.update g x d) (Function.update h x d) Γ := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [Function.update_of_ne hyx, hgh y (Finset.mem_erase.mpr ⟨hyx, hy⟩)]

/-- If `Δ` is disjoint from `Γ`, any two `Γ`-alternative assignments are `Δ`-equivalent. -/
theorem xeq_of_xaltern_disjoint {F : RawFrame} {w : F.World} {g h : F.Assignment w}
    {Δ Γ : Finset VarName} (hdisj : Disjoint Δ Γ) (hgh : Xaltern g h Γ) : Xeq g h Δ :=
  fun y hy ↦ hgh y (Finset.disjoint_left.mp hdisj hy)

/-! ### Term evaluation and Kripke satisfaction -/

/-- Evaluates a term at world `w` in raw model `M` under assignment `g`: variables evaluate via `g`
and constant symbols evaluate via `M.interpConst w`. -/
def RawModel.evalTerm {sig : Signature} (M : RawModel sig) {w : M.World}
    (g : M.Assignment w) : Term sig → M.Dom w
  | .var x => g x
  | .const c => M.interpConst w c

theorem RawModel.evalTerm_def {sig : Signature} (M : RawModel sig) {w : M.World}
    (g : M.Assignment w) (t : Term sig) :
    M.evalTerm g t = match t with | .var x => g x | .const c => M.interpConst w c := by
  cases t <;> rfl

@[simp, grind =]
theorem RawModel.evalTerm_var {sig : Signature} (M : RawModel sig) {w : M.World}
    (g : M.Assignment w) (x : VarName) : M.evalTerm g (.var x) = g x := rfl

@[simp, grind =]
theorem RawModel.evalTerm_const {sig : Signature} (M : RawModel sig) {w : M.World}
    (g : M.Assignment w) (c : sig.Consts) : M.evalTerm g (.const c) = M.interpConst w c := rfl

/-- Term evaluation depends only on the values of the assignment on `t.fv`. -/
theorem RawModel.evalTerm_eq_of_xeq_fv {sig : Signature} (M : RawModel sig) {w : M.World}
    {g h : M.Assignment w} {t : Term sig} (hgh : Xeq g h t.fv) :
    M.evalTerm g t = M.evalTerm h t := by
  cases t with
  | var x => exact hgh x (by simp)
  | const _ => rfl

/-- Term substitution evaluation: when `g` and `g'` are `{x}`-alternative and
`g' x = M.evalTerm g t`, evaluating any term `s` under `g'` agrees with evaluating `s[x ← t]`
under `g`. -/
theorem RawModel.evalTerm_sub_var {sig : Signature} (M : RawModel sig) {w : M.World}
    {x : VarName} {t : Term sig} {g g' : M.Assignment w}
    (hgg' : Xaltern g g' {x}) (hg' : g' x = M.evalTerm g t) (s : Term sig) :
    M.evalTerm g' s = M.evalTerm g (s.sub (.var x) t) := by
  cases s with
  | var y =>
    by_cases hyx : y = x
    · subst hyx
      simp [hg']
    · rw [Term.sub_of_ne (fun h ↦ hyx (Term.var.inj h))]
      exact (hgg' y (Finset.notMem_singleton.mpr hyx)).symm
  | const _ => simp

/-- In an adequate model, evaluating any term under a transported assignment `M.eta w u ∘ g` along
an accessible transition `(w, u) ∈ M.rel` commutes with `M.eta w u`. -/
@[simp, grind =]
theorem Model.evalTerm_eta_comp {sig : Signature} (M : Model sig) {w u : M.World}
    (hwu : (w, u) ∈ M.rel) (g : M.Assignment w) (t : Term sig) :
    M.evalTerm (M.eta w u ∘ g) t = M.eta w u (M.evalTerm g t) := by
  cases t with
  | var _ => rfl
  | const c => exact M.concordant hwu c

/-- Kripke satisfaction `M, w ⊩^g φ` of a formula `φ` at world `w` under `w`-assignment `g` in a
raw model `M`. -/
def RawModel.Satisfies {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) : Formula sig → Prop
  | .top => True
  | .atom P ts => (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred w P
  | .conj φ ψ => M.Satisfies w g φ ∧ M.Satisfies w g ψ
  | .diam φ => ∃ u : M.World, (w, u) ∈ M.rel ∧ M.Satisfies u (M.eta w u ∘ g) φ
  | .all x φ => ∀ h : M.Assignment w, Xaltern h g {x} → M.Satisfies w h φ

theorem RawModel.satisfies_def {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) (φ : Formula sig) :
    M.Satisfies w g φ =
      match φ with
      | .top => True
      | .atom P ts => (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred w P
      | .conj φ₁ φ₂ => M.Satisfies w g φ₁ ∧ M.Satisfies w g φ₂
      | .diam φ₁ => ∃ u : M.World, (w, u) ∈ M.rel ∧ M.Satisfies u (M.eta w u ∘ g) φ₁
      | .all x φ₁ => ∀ h : M.Assignment w, Xaltern h g {x} → M.Satisfies w h φ₁ := by
  cases φ <;> rfl

@[simp, grind =]
theorem RawModel.satisfies_top {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) : M.Satisfies w g .top ↔ True := Iff.rfl

@[simp, grind =]
theorem RawModel.satisfies_atom {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    M.Satisfies w g (.atom P ts) ↔ (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred w P := Iff.rfl

@[simp, grind =]
theorem RawModel.satisfies_conj {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) (φ ψ : Formula sig) :
    M.Satisfies w g (.conj φ ψ) ↔ M.Satisfies w g φ ∧ M.Satisfies w g ψ := Iff.rfl

@[simp, grind =]
theorem RawModel.satisfies_diam {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) (φ : Formula sig) :
    M.Satisfies w g (.diam φ) ↔
      ∃ u : M.World, (w, u) ∈ M.rel ∧ M.Satisfies u (M.eta w u ∘ g) φ := Iff.rfl

@[simp, grind =]
theorem RawModel.satisfies_all {sig : Signature} (M : RawModel sig) (w : M.World)
    (g : M.Assignment w) (x : VarName) (φ : Formula sig) :
    M.Satisfies w g (.all x φ) ↔
      ∀ h : M.Assignment w, Xaltern h g {x} → M.Satisfies w h φ := Iff.rfl

/-- Satisfaction of a universal quantification `∀ x, φ` at world `w` under `g` is equivalent to
satisfaction of `φ` under `Function.update g x d` for every element `d : M.Dom w`. -/
theorem RawModel.satisfies_all_iff_forall_update {sig : Signature} (M : RawModel sig)
    (w : M.World) (g : M.Assignment w) (x : VarName) (φ : Formula sig) :
    M.Satisfies w g (.all x φ) ↔ ∀ d : M.Dom w, M.Satisfies w (Function.update g x d) φ := by
  rw [satisfies_all]
  constructor
  · intro hall d
    exact hall (Function.update g x d) (xaltern_update_self g x d)
  · intro hupd h hhg
    rw [eq_update_of_xaltern_singleton hhg]
    exact hupd (h x)

/-- Adequate-model alias of `RawModel.satisfies_all_iff_forall_update`. -/
theorem Model.satisfies_all_iff_forall_update {sig : Signature} (M : Model sig)
    (w : M.World) (g : M.Assignment w) (x : VarName) (φ : Formula sig) :
    M.Satisfies w g (.all x φ) ↔ ∀ d : M.Dom w, M.Satisfies w (Function.update g x d) φ :=
  M.toRawModel.satisfies_all_iff_forall_update w g x φ

/-! ### Free-variable agreement, substitution, and fresh bound-variable renaming -/

/-- Free-variable agreement on raw models: if two `w`-assignments `g` and `h` are
`φ.fv`-equivalent, they satisfy `φ` equivalently at `w`. -/
theorem RawModel.sat_xeq_fv {sig : Signature} (M : RawModel sig) (w : M.World)
    (φ : Formula sig) {g h : M.Assignment w} (hgh : Xeq g h φ.fv) :
    M.Satisfies w g φ ↔ M.Satisfies w h φ := by
  induction φ generalizing w with
  | top => simp
  | atom P ts =>
    simp only [satisfies_atom]
    have hts : (fun i ↦ M.evalTerm g (ts i)) = fun i ↦ M.evalTerm h (ts i) := by
      funext i
      exact M.evalTerm_eq_of_xeq_fv
        (hgh.mono fun y hy ↦ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)
    rw [hts]
  | conj φ₁ φ₂ ih₁ ih₂ =>
    simp only [satisfies_conj]
    exact and_congr (ih₁ w (hgh.mono Finset.subset_union_left))
      (ih₂ w (hgh.mono Finset.subset_union_right))
  | diam φ₁ ih =>
    simp only [satisfies_diam]
    exact exists_congr fun u ↦ and_congr_right fun _ ↦ ih u hgh.comp_eta
  | all x φ₁ ih =>
    rw [satisfies_all_iff_forall_update, satisfies_all_iff_forall_update]
    exact forall_congr' fun d ↦ ih w (Xeq.update x d hgh)

/-- Disjoint `Γ`-alternative agreement on raw models: if `g` and `h` are `Γ`-alternative and
`φ.fv` is disjoint from `Γ`, then `g` and `h` satisfy `φ` equivalently at `w`. -/
theorem RawModel.sat_xaltern_fv {sig : Signature} (M : RawModel sig) (w : M.World)
    {Γ : Finset VarName} {g h : M.Assignment w} (hgh : Xaltern g h Γ)
    {φ : Formula sig} (hφ : Disjoint φ.fv Γ) :
    M.Satisfies w g φ ↔ M.Satisfies w h φ :=
  M.sat_xeq_fv w φ (xeq_of_xaltern_disjoint hφ hgh)

/-- Free-variable agreement on adequate models: any two `φ.fv`-equivalent `w`-assignments `g` and
`h` satisfy `φ` equivalently at `w`. -/
theorem Model.sat_xeq_fv {sig : Signature} (M : Model sig) (w : M.World)
    (φ : Formula sig) {g h : M.Assignment w} (hgh : Xeq g h φ.fv) :
    M.Satisfies w g φ ↔ M.Satisfies w h φ :=
  M.toRawModel.sat_xeq_fv w φ hgh

/-- `Γ`-alternative agreement on adequate models: if `g` and `h` are `Γ`-alternative and `φ` has
no free variables in `Γ`, then `M, w ⊩^g φ` holds if and only if `M, w ⊩^h φ`. -/
theorem Model.sat_xaltern_fv {sig : Signature} (M : Model sig) (w : M.World)
    {Γ : Finset VarName} {g h : M.Assignment w} (hgh : Xaltern g h Γ)
    {φ : Formula sig} (hφ : ∀ x ∈ Γ, x ∉ φ.fv) :
    M.Satisfies w g φ ↔ M.Satisfies w h φ :=
  M.toRawModel.sat_xaltern_fv w hgh (Finset.disjoint_right.mpr hφ)

/-- Capture-free term substitution lemma on adequate models: if `g` and `g'` are `{x}`-alternative
`w`-assignments with `g' x = M.evalTerm g t` and `t` is free for `x` in `φ`, then `M, w ⊩^{g'} φ`
if and only if `M, w ⊩^g φ[x ← t]`. -/
theorem Model.substitution_formula {sig : Signature} (M : Model sig) (w : M.World)
    {x : VarName} {t : Term sig} {g g' : M.Assignment w}
    (hgg' : Xaltern g g' {x}) (hg' : g' x = M.evalTerm g t)
    {φ : Formula sig} (hfree : φ.FreeFor x t) :
    M.Satisfies w g' φ ↔ M.Satisfies w g (φ.sub (.var x) t) := by
  induction φ generalizing w with
  | top => simp
  | atom P ts =>
    simp only [Formula.sub_atom, RawModel.satisfies_atom]
    have hts : (fun i ↦ M.evalTerm g' (ts i)) =
        fun i ↦ M.evalTerm g ((ts i).sub (.var x) t) :=
      funext fun i ↦ M.toRawModel.evalTerm_sub_var hgg' hg' (ts i)
    rw [hts]
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.freeFor_conj] at hfree
    simp only [Formula.sub_conj, RawModel.satisfies_conj]
    exact and_congr (ih₁ w hgg' hg' hfree.1) (ih₂ w hgg' hg' hfree.2)
  | diam φ₁ ih =>
    rw [Formula.freeFor_diam] at hfree
    simp only [Formula.sub_diam, RawModel.satisfies_diam]
    refine exists_congr fun u ↦ and_congr_right fun hwu ↦ ?_
    have hg'_comp : (M.eta w u ∘ g') x = M.evalTerm (M.eta w u ∘ g) t := by
      rw [Function.comp_apply, hg', M.evalTerm_eta_comp hwu g t]
    exact ih u hgg'.comp_eta hg'_comp hfree
  | all y φ₁ ih =>
    rw [Formula.freeFor_all] at hfree
    rcases hfree with hxnot | ⟨hfree₁, hyt⟩
    · rw [Formula.sub_eq_self_of_not_mem_fv hxnot t]
      exact M.sat_xaltern_fv w hgg'.symm fun v hv ↦ by
        rw [Finset.mem_singleton] at hv
        exact hv ▸ hxnot
    · by_cases hxy : x = y
      · subst hxy
        rw [Formula.sub_all_same]
        exact M.sat_xaltern_fv w hgg'.symm fun v hv ↦ by
          rw [Finset.mem_singleton] at hv
          subst hv
          exact Finset.notMem_erase _ φ₁.fv
      · rw [Formula.sub_all_var_of_ne hxy, M.satisfies_all_iff_forall_update,
          M.satisfies_all_iff_forall_update]
        refine forall_congr' fun d ↦ ?_
        have hval : Function.update g' y d x = M.evalTerm (Function.update g y d) t := by
          rw [Function.update_of_ne hxy, hg']
          exact M.toRawModel.evalTerm_eq_of_xeq_fv fun v hv ↦ by
            have hvy : v ≠ y := fun h ↦ hyt (h ▸ hv)
            exact (Function.update_of_ne hvy d g).symm
        exact ih w (hgg'.update y d) hval hfree₁

/-- Direct update specialization of `Model.substitution_formula`: when `t` is free for `x` in `φ`,
`M, w ⊩^g φ[x ← t]` holds if and only if `M, w ⊩^{g[x ↦ g(t)]} φ`. -/
theorem Model.satisfies_sub_iff {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) (x : VarName) (t : Term sig) {φ : Formula sig}
    (hfree : φ.FreeFor x t) :
    M.Satisfies w g (φ.sub (.var x) t) ↔
      M.Satisfies w (Function.update g x (M.evalTerm g t)) φ :=
  (M.substitution_formula w (xaltern_update_self g x (M.evalTerm g t)).symm
    (Function.update_self x (M.evalTerm g t) g) hfree).symm

/-- Semantic alpha-renaming of a universal binder when `z ∉ φ.fv` and `z` is free for `x` in `φ`. -/
theorem Model.satisfies_all_sub_var_iff {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) (x : VarName) {z : VarName} {φ : Formula sig}
    (hzfv : z ∉ φ.fv) (hfree : φ.FreeFor x (.var z)) :
    M.Satisfies w g (.all z (φ.sub (.var x) (.var z))) ↔ M.Satisfies w g (.all x φ) := by
  rw [M.satisfies_all_iff_forall_update, M.satisfies_all_iff_forall_update]
  refine forall_congr' fun d ↦ ?_
  rw [M.satisfies_sub_iff w (Function.update g z d) x (.var z) hfree]
  simp only [RawModel.evalTerm_var, Function.update_self]
  refine M.sat_xeq_fv w φ fun v hv ↦ ?_
  by_cases hvx : v = x
  · subst hvx; simp
  · have hvz : v ≠ z := fun h ↦ hzfv (h ▸ hv)
    simp [Function.update_of_ne hvx, Function.update_of_ne hvz]

/-- Semantic fresh-bound-variable renaming: for any variable `z ∉ φ.allVars`, `∀ z, φ[x ← z]` is
satisfied at `(w, g)` if and only if `∀ x, φ` is satisfied at `(w, g)`. -/
theorem Model.satisfies_all_sub_fresh_iff {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) (x : VarName) {z : VarName} {φ : Formula sig}
    (hz : z ∉ φ.allVars) :
    M.Satisfies w g (.all z (φ.sub (.var x) (.var z))) ↔ M.Satisfies w g (.all x φ) :=
  M.satisfies_all_sub_var_iff w g x
    (fun h ↦ hz (Formula.fv_subset_allVars φ h))
    (Formula.freeFor_var_of_not_mem_boundVars
      (fun h ↦ hz (Formula.boundVars_subset_allVars φ h)) x)

/-- Simultaneous variable substitution semantics: if for every free variable `v ∈ φ.fv` and bound
variable `b ∈ φ.boundVars` with `b ≠ v` we have `b ∉ (σ v).fv`, then `φ.substVars σ` is satisfied
under `g` if and only if `φ` is satisfied under `fun v ↦ M.evalTerm g (σ v)`. -/
theorem Model.satisfies_substVars_iff {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) (φ : Formula sig) {σ : VarName → Term sig}
    (hσ : ∀ v ∈ φ.fv, ∀ b ∈ φ.boundVars, b ≠ v → b ∉ (σ v).fv) :
    M.Satisfies w g (φ.substVars σ) ↔
      M.Satisfies w (fun v ↦ M.evalTerm g (σ v)) φ := by
  induction φ generalizing w σ with
  | top => simp
  | atom P ts =>
    simp only [Formula.substVars_atom, RawModel.satisfies_atom]
    have hts : (fun i ↦ M.evalTerm g ((ts i).substVars σ)) =
        fun i ↦ M.evalTerm (fun v ↦ M.evalTerm g (σ v)) (ts i) := by
      funext i
      cases ts i <;> rfl
    rw [hts]
  | conj φ₁ φ₂ ih₁ ih₂ =>
    simp only [Formula.substVars_conj, RawModel.satisfies_conj]
    refine and_congr (ih₁ w g ?_) (ih₂ w g ?_)
    · intro v hv b hb hbv
      exact hσ v (Finset.mem_union_left _ hv) b (Finset.mem_union_left _ hb) hbv
    · intro v hv b hb hbv
      exact hσ v (Finset.mem_union_right _ hv) b (Finset.mem_union_right _ hb) hbv
  | diam φ₁ ih =>
    simp only [Formula.substVars_diam, RawModel.satisfies_diam]
    refine exists_congr fun u ↦ and_congr_right fun hwu ↦ ?_
    rw [ih u (M.eta w u ∘ g) hσ]
    have hcomp : (fun v ↦ M.evalTerm (M.eta w u ∘ g) (σ v)) =
        M.eta w u ∘ fun v ↦ M.evalTerm g (σ v) :=
      funext fun v ↦ M.evalTerm_eta_comp hwu g (σ v)
    rw [hcomp]
  | all y φ₁ ih =>
    simp only [Formula.substVars_all]
    rw [M.satisfies_all_iff_forall_update, M.satisfies_all_iff_forall_update]
    refine forall_congr' fun d ↦ ?_
    have hσ' : ∀ v ∈ φ₁.fv, ∀ b ∈ φ₁.boundVars, b ≠ v →
        b ∉ (Function.update σ y (.var y) v).fv := by
      intro v hv b hb hbv
      by_cases hvy : v = y
      · subst hvy
        simp [hbv]
      · rw [Function.update_of_ne hvy]
        exact hσ v (Finset.mem_erase.mpr ⟨hvy, hv⟩) b (Finset.mem_insert_of_mem hb) hbv
    rw [ih w (Function.update g y d) hσ']
    refine M.sat_xeq_fv w φ₁ fun v hv ↦ ?_
    by_cases hvy : v = y
    · subst hvy; simp
    · simp only [Function.update_of_ne hvy]
      have hy_not_mem : y ∉ (σ v).fv :=
        hσ v (Finset.mem_erase.mpr ⟨hvy, hv⟩) y (Finset.mem_insert_self y φ₁.boundVars)
          (Ne.symm hvy)
      refine M.toRawModel.evalTerm_eq_of_xeq_fv fun z hz ↦ ?_
      have hzy : z ≠ y := fun h ↦ hy_not_mem (h ▸ hz)
      exact Function.update_of_ne hzy d g

/-- Simultaneous substitution with terms disjoint from `φ.boundVars` (such as closed/constant
terms) commutes with term evaluation. -/
theorem Model.satisfies_substVars_of_disjoint_boundVars {sig : Signature} (M : Model sig)
    (w : M.World) (g : M.Assignment w) (φ : Formula sig) {σ : VarName → Term sig}
    (hσ : ∀ v ∈ φ.fv, Disjoint (σ v).fv φ.boundVars) :
    M.Satisfies w g (φ.substVars σ) ↔
      M.Satisfies w (fun v ↦ M.evalTerm g (σ v)) φ :=
  M.satisfies_substVars_iff w g φ fun v hv _ hb _ hmem ↦
    Finset.disjoint_left.mp (hσ v hv) hmem hb

/-! ### Default inhabited instances and concrete varying-domain vs. constant-domain benchmarks -/

/-- Canonical one-world, one-element raw frame with empty accessibility relation. -/
instance instInhabitedRawFrame : Inhabited RawFrame :=
  ⟨RawFrame.ofConstantDomain Unit ∅ Unit⟩

/-- Canonical one-world, one-element adequate frame with empty accessibility relation. -/
instance instInhabitedFrame : Inhabited Frame :=
  ⟨Frame.ofConstantDomain Unit ∅ SetRel.isTrans_empty Unit⟩

/-- Canonical one-world, one-element raw model over any signature `sig`. -/
instance instInhabitedRawModel (sig : Signature) : Inhabited (RawModel sig) :=
  ⟨(Model.ofConstantDomain Unit ∅ SetRel.isTrans_empty Unit
      (fun _ ↦ ()) (fun _ _ ↦ ∅)).toRawModel⟩

/-- Canonical one-world, one-element adequate model over any signature `sig`. -/
instance instInhabitedModel (sig : Signature) : Inhabited (Model sig) :=
  ⟨Model.ofConstantDomain Unit ∅ SetRel.isTrans_empty Unit (fun _ ↦ ()) (fun _ _ ↦ ∅)⟩

/-- World-indexed domain family of the two-world varying-domain benchmark frame: `Unit` (size `1`)
at world `false` and `Bool` (size `2`) at world `true`. -/
@[reducible]
def varyingDom : Bool → Type
  | false => Unit
  | true => Bool

/-- Finite domain instance at each world of `varyingDom`. -/
instance instFintypeVaryingDom : ∀ w : Bool, Fintype (varyingDom w)
  | false => inferInstanceAs (Fintype Unit)
  | true => inferInstanceAs (Fintype Bool)

/-- Compatibility maps for `varyingDom`: identity on equal worlds, mapping `() : varyingDom false`
to `false : varyingDom true`, and collapsing `varyingDom true` to `() : varyingDom false`. -/
def varyingEta : ∀ w u : Bool, varyingDom w → varyingDom u
  | false, false, d => d
  | false, true, _ => false
  | true, false, _ => ()
  | true, true, d => d

/-- Concrete two-world raw frame with strict transition `(false, true)` and strictly growing finite
domains `Unit` and `Bool`. -/
@[reducible]
def varyingBenchmarkRawFrame : RawFrame where
  World := Bool
  rel := {(false, true)}
  Dom := varyingDom
  eta := varyingEta

/-- `varyingBenchmarkRawFrame` is an adequate raw frame. -/
theorem varyingBenchmarkRawFrame_isAdequate : varyingBenchmarkRawFrame.IsAdequate := by
  refine ⟨SetRel.isTrans_singleton (false, true), ?_, ?_⟩
  · rintro w u v hwu huv _
    change (w, u) = (false, true) at hwu
    change (u, v) = (false, true) at huv
    injection hwu with _ hu
    injection huv with hu' _
    cases hu.symm.trans hu'
  · rintro (_ | _) (_ | _) <;> rfl

/-- `varyingBenchmarkRawFrame` is irreflexive. -/
theorem varyingBenchmarkRawFrame_isIrrefl : varyingBenchmarkRawFrame.IsIrrefl := by
  rw [RawFrame.isIrrefl_iff]
  rintro (_ | _) h <;> cases h

/-- `varyingBenchmarkRawFrame` does not have constant domain because its two worlds have finite
domains of distinct cardinalities `1` and `2`. -/
theorem varyingBenchmarkRawFrame_not_isConstantDomain :
    ¬ varyingBenchmarkRawFrame.IsConstantDomain := by
  intro hconst
  have hcard := hconst.card_dom_eq false true
  have hfalse : Fintype.card (varyingBenchmarkRawFrame.Dom false) = 1 := Fintype.card_unit
  have htrue : Fintype.card (varyingBenchmarkRawFrame.Dom true) = 2 := Fintype.card_bool
  omega

/-- Concrete adequate two-world varying-domain `Frame`. -/
@[reducible]
def varyingBenchmarkFrame : Frame where
  toRawFrame := varyingBenchmarkRawFrame
  isAdequate := by exact varyingBenchmarkRawFrame_isAdequate

/-- Concrete two-world varying-domain raw model over `binaryPredSig`, interpreting the binary
predicate `()` as empty at `false` and as `{ts | ts 0 = false}` at `true`. -/
@[reducible]
def varyingBenchmarkRawModel : RawModel binaryPredSig where
  toRawFrame := varyingBenchmarkRawFrame
  interpConst _ c := c.elim
  interpPred
    | false, () => ∅
    | true, () => {ts | ts 0 = false}

/-- `varyingBenchmarkRawModel` is an adequate raw model. -/
theorem varyingBenchmarkRawModel_isAdequate : varyingBenchmarkRawModel.IsAdequate :=
  ⟨varyingBenchmarkRawFrame_isAdequate, fun _ _ _ c ↦ c.elim⟩

/-- Concrete adequate two-world varying-domain model over `binaryPredSig`. -/
@[reducible]
def varyingBenchmarkModel : Model binaryPredSig where
  toRawModel := varyingBenchmarkRawModel
  isAdequate := by exact varyingBenchmarkRawModel_isAdequate

/-- `varyingBenchmarkModel` is irreflexive. -/
theorem varyingBenchmarkModel_isIrrefl : varyingBenchmarkModel.IsIrrefl :=
  varyingBenchmarkRawFrame_isIrrefl

/-- `varyingBenchmarkModel` is genuinely varying-domain (`¬ IsConstantDomain`). -/
theorem varyingBenchmarkModel_not_isConstantDomain : ¬ varyingBenchmarkModel.IsConstantDomain :=
  varyingBenchmarkRawFrame_not_isConstantDomain

/-- At the root world `false` of `varyingBenchmarkModel`, $\forall x\, \Diamond S(x, x)$ holds
because the sole element `()` of `Dom false` maps via `varyingEta false true` to `false`, which
satisfies $S(\mathsf{false}, \mathsf{false})$ at world `true`. -/
theorem varyingBenchmarkModel_sat_all_diam :
    varyingBenchmarkModel.Satisfies false (fun _ ↦ ())
      (.all 0 (.diam (.atom () ![.var 0, .var 0]))) := by
  rw [Model.satisfies_all_iff_forall_update]
  rintro ⟨⟩
  rw [RawModel.satisfies_diam]
  refine ⟨true, rfl, ?_⟩
  rw [RawModel.satisfies_atom]
  rfl

/-- At the root world `false` of `varyingBenchmarkModel`, $\Diamond \forall x\, S(x, x)$ fails
because the new individual `true : varyingDom true` at the accessible world `true` does not
satisfy $S(\mathsf{true}, \mathsf{true})$. -/
theorem varyingBenchmarkModel_not_sat_diam_all :
    ¬ varyingBenchmarkModel.Satisfies false (fun _ ↦ ())
      (.diam (.all 0 (.atom () ![.var 0, .var 0]))) := by
  rw [RawModel.satisfies_diam]
  rintro ⟨u, hu, hall⟩
  change (false, u) = (false, true) at hu
  injection hu with _ hu_eq
  subst hu_eq
  rw [RawModel.satisfies_all_iff_forall_update] at hall
  have htrue := hall true
  rw [RawModel.satisfies_atom] at htrue
  change true = false at htrue
  cases htrue

/-- Concrete two-world irreflexive adequate constant-domain benchmark model over `binaryPredSig`
with world type `Bool`, strict relation `{(false, true)}`, and constant domain `Bool`. -/
@[reducible]
def constantBenchmarkModel : Model binaryPredSig :=
  Model.ofConstantDomain Bool {(false, true)} (SetRel.isTrans_singleton (false, true)) Bool
    Empty.elim fun w () ↦ if w then {ts | ts 0 = ts 1} else ∅

/-- `constantBenchmarkModel` has constant domain. -/
theorem constantBenchmarkModel_isConstantDomain : constantBenchmarkModel.IsConstantDomain :=
  Model.ofConstantDomain_isConstantDomain _ _ _ _ _ _

/-- `constantBenchmarkModel` is irreflexive. -/
theorem constantBenchmarkModel_isIrrefl : constantBenchmarkModel.IsIrrefl := by
  rw [Model.isIrrefl_iff]
  rintro (_ | _) h <;> cases h

end Papers.arxiv_2206_03358
