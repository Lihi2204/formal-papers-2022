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

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2206_03358.Completeness
public import Papers.arxiv_2206_03358.Soundness
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sublists

/-!
# Kripke Adequacy Equivalences and Computable Decidability of $\mathsf{QRC}_1$

This module combines modal soundness (`QRC1Proof.soundness`) and bounded constant-domain Kripke
completeness (`QRC1Proof.exists_bounded_countermodel`) to establish the full four-way equivalence
between syntactic $\mathsf{QRC}_1$-derivability and semantic consequence across arbitrary finite
varying-domain adequate Kripke models, constant-domain irreflexive models, and cardinality-bounded
constant-domain irreflexive models, together with a genuinely computable Boolean decision procedure
for $\mathsf{QRC}_1$ under standard Lean axioms.

Because evaluation of a pair of formulas $(\varphi, \psi)$ depends only on the finite lists of
constant symbols (`constsOfPair`), predicate symbols (`predsOfPair`), and free variables
(`fvOfPair`) occurring in $\varphi$ and $\psi$, any countermodel from
`QRC1Proof.exists_bounded_countermodel` rectifies to a constant-domain model anchored at its
refuting world, transports along `Fintype.equivFin` to canonical finite carriers
$(\mathrm{Fin}\, n, \mathrm{Fin}\, d)$ with $1 \le n \le \mathrm{worldBound}(\varphi, \psi)$ and
$1 \le d \le \mathrm{domBound}(\varphi, \psi)$, and restricts without loss of satisfaction to
interpretations and assignments supported on those syntactic lists. Exhaustive computable `List`
enumeration of such bounded canonical models yields the `noncomputable`-free Boolean decision
procedure `decideQRC1` and the global `Decidable (QRC1Proof φ ψ)` instance
`instDecidableQRC1Proof`.

## Main declarations

* `Papers.arxiv_2206_03358.ValidInAllModels`, `ValidInConstantIrreflModels`,
  `ValidInBoundedModels`: semantic consequence predicates over all finite adequate varying-domain
  Kripke models, over constant-domain irreflexive models, and over bounded constant-domain
  irreflexive models.
* `Papers.arxiv_2206_03358.QRC1Proof.iff_validInAllModels`,
  `QRC1Proof.iff_validInConstantIrreflModels`, `QRC1Proof.iff_validInBoundedModels`,
  `QRC1Proof.tfae_kripke_completeness`: equivalence of syntactic derivability in $\mathsf{QRC}_1$
  with all three Kripke validity notions, entailing conservative collapse between varying-domain
  and constant-domain irreflexive adequate finite Kripke semantics.
* `Papers.arxiv_2206_03358.constsOfPair`, `predsOfPair`, `fvOfPair`: computable deduplicated
  syntactic support lists of constant symbols, predicate symbols, and free variables occurring in a
  pair of formulas.
* `Papers.arxiv_2206_03358.Model.rectifyConstantDomain`,
  `Model.satisfies_rectifyConstantDomain_iff`, `Model.ofConstantDomain_satisfies_congr_equiv`,
  `Model.ofConstantDomain_satisfies_equiv_iff`: rectification of arbitrary adequate models
  satisfying `IsConstantDomain` into `Model.ofConstantDomain` form and isomorphism/support
  invariance of constant-domain satisfaction along `(eW : W₁ ≃ W₂)` and `(eD : D₁ ≃ D₂)`.
* `Papers.arxiv_2206_03358.evalSatFinBool`, `evalSatFinBool_eq_true_iff`: computable Boolean
  evaluator on canonical `Fin n × Fin d` constant-domain Kripke structures and its exact bridge to
  `(Model.ofConstantDomain (Fin n) ...).Satisfies`.
* `Papers.arxiv_2206_03358.hasCountermodelBool`, `decideQRC1`, `hasCountermodelBool_eq_true_iff`,
  `decideQRC1_eq_true_iff`, `decideQRC1_eq_false_iff`, `instDecidableQRC1Proof`: computable Boolean
  countermodel search, computable decision procedure for $\mathsf{QRC}_1$, soundness/completeness
  characterizations, and computable `Decidable (QRC1Proof φ ψ)` instance.

## Source correspondence

* Section 4 (`\label{sec:semantics}`, Theorems 4.4 & 4.5, lines 449–469): `ValidInAllModels`,
  `ValidInConstantIrreflModels`, `ValidInBoundedModels`, `QRC1Proof.iff_validInAllModels`,
  `QRC1Proof.iff_validInConstantIrreflModels`, `QRC1Proof.iff_validInBoundedModels`,
  `QRC1Proof.tfae_kripke_completeness`.
* Section 4 (`\label{sec:semantics}`, finite-model-property decidability consequence, line 471):
  `hasCountermodelBool`, `decideQRC1`, `hasCountermodelBool_eq_true_iff`,
  `decideQRC1_eq_true_iff`, `decideQRC1_eq_false_iff`, `instDecidableQRC1Proof`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Full Kripke soundness, completeness, and semantic collapse characterizations -/

/-- Semantic consequence $\varphi \models \psi$ across all finite adequate varying-domain Kripke
models, worlds, and assignments. -/
def ValidInAllModels {sig : Signature} (φ ψ : Formula sig) : Prop :=
  ∀ (M : Model sig) (w : M.World) (g : M.Assignment w), M.Satisfies w g φ → M.Satisfies w g ψ

theorem validInAllModels_def {sig : Signature} (φ ψ : Formula sig) :
    ValidInAllModels φ ψ =
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.Satisfies w g φ → M.Satisfies w g ψ := rfl

/-- Unfolding characterization of `ValidInAllModels`. -/
@[simp, grind =]
theorem validInAllModels_iff {sig : Signature} (φ ψ : Formula sig) :
    ValidInAllModels φ ψ ↔
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.Satisfies w g φ → M.Satisfies w g ψ := Iff.rfl

/-- Semantic consequence across all finite adequate Kripke models having constant domain and
irreflexive accessibility relation. -/
def ValidInConstantIrreflModels {sig : Signature} (φ ψ : Formula sig) : Prop :=
  ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
    M.IsConstantDomain → M.IsIrrefl → M.Satisfies w g φ → M.Satisfies w g ψ

theorem validInConstantIrreflModels_def {sig : Signature} (φ ψ : Formula sig) :
    ValidInConstantIrreflModels φ ψ =
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.IsConstantDomain → M.IsIrrefl → M.Satisfies w g φ → M.Satisfies w g ψ := rfl

/-- Unfolding characterization of `ValidInConstantIrreflModels`. -/
@[simp, grind =]
theorem validInConstantIrreflModels_iff {sig : Signature} (φ ψ : Formula sig) :
    ValidInConstantIrreflModels φ ψ ↔
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.IsConstantDomain → M.IsIrrefl → M.Satisfies w g φ → M.Satisfies w g ψ := Iff.rfl

/-- Semantic consequence across all finite adequate constant-domain irreflexive Kripke models with
at most `worldBound φ ψ` worlds and domain size at most `domBound φ ψ`. -/
def ValidInBoundedModels {sig : Signature} (φ ψ : Formula sig) : Prop :=
  ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
    M.IsConstantDomain → M.IsIrrefl →
      Fintype.card M.World ≤ worldBound φ ψ →
      Fintype.card (M.Dom w) ≤ domBound φ ψ →
      M.Satisfies w g φ → M.Satisfies w g ψ

theorem validInBoundedModels_def {sig : Signature} (φ ψ : Formula sig) :
    ValidInBoundedModels φ ψ =
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.IsConstantDomain → M.IsIrrefl →
          Fintype.card M.World ≤ worldBound φ ψ →
          Fintype.card (M.Dom w) ≤ domBound φ ψ →
          M.Satisfies w g φ → M.Satisfies w g ψ := rfl

/-- Unfolding characterization of `ValidInBoundedModels`. -/
@[simp, grind =]
theorem validInBoundedModels_iff {sig : Signature} (φ ψ : Formula sig) :
    ValidInBoundedModels φ ψ ↔
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.IsConstantDomain → M.IsIrrefl →
          Fintype.card M.World ≤ worldBound φ ψ →
          Fintype.card (M.Dom w) ≤ domBound φ ψ →
          M.Satisfies w g φ → M.Satisfies w g ψ := Iff.rfl

/-- Soundness and completeness of $\mathsf{QRC}_1$ with respect to all finite adequate
varying-domain Kripke models: `QRC1Proof φ ψ` holds if and only if `ValidInAllModels φ ψ`. -/
theorem QRC1Proof.iff_validInAllModels {sig : Signature} (φ ψ : Formula sig) :
    QRC1Proof φ ψ ↔ ValidInAllModels φ ψ :=
  ⟨fun h M w g ↦ h.soundness M w g,
    fun h ↦ of_constant_domain_irrefl_valid fun M w g _ _ ↦ h M w g⟩

/-- Soundness and completeness of $\mathsf{QRC}_1$ with respect to finite adequate constant-domain
irreflexive Kripke models: `QRC1Proof φ ψ` holds if and only if
`ValidInConstantIrreflModels φ ψ`. -/
theorem QRC1Proof.iff_validInConstantIrreflModels {sig : Signature} (φ ψ : Formula sig) :
    QRC1Proof φ ψ ↔ ValidInConstantIrreflModels φ ψ :=
  ⟨fun h M w g _ _ ↦ h.soundness M w g, of_constant_domain_irrefl_valid⟩

/-- Soundness and bounded finite-model completeness of $\mathsf{QRC}_1$: `QRC1Proof φ ψ` holds if
and only if `ValidInBoundedModels φ ψ`. -/
theorem QRC1Proof.iff_validInBoundedModels {sig : Signature} (φ ψ : Formula sig) :
    QRC1Proof φ ψ ↔ ValidInBoundedModels φ ψ :=
  ⟨fun h M w g _ _ _ _ ↦ h.soundness M w g, of_bounded_constant_domain_irrefl_valid⟩

/-- Four-way Kripke adequacy equivalence for $\mathsf{QRC}_1$: syntactic derivability
`QRC1Proof φ ψ`, validity in all finite adequate varying-domain models, validity in all finite
adequate constant-domain irreflexive models, and validity in cardinality-bounded constant-domain
irreflexive models are all equivalent. -/
theorem QRC1Proof.tfae_kripke_completeness {sig : Signature} (φ ψ : Formula sig) :
    List.TFAE
      [QRC1Proof φ ψ,
       ValidInAllModels φ ψ,
       ValidInConstantIrreflModels φ ψ,
       ValidInBoundedModels φ ψ] := by
  refine List.tfae_of_forall (b := QRC1Proof φ ψ) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (iff_validInAllModels φ ψ).symm
  · exact (iff_validInConstantIrreflModels φ ψ).symm
  · exact (iff_validInBoundedModels φ ψ).symm

/-- Conservative semantic collapse between varying-domain and constant-domain irreflexive Kripke
models: a strictly positive modal consequence holds across all finite adequate varying-domain Kripke
models if and only if it holds across all finite adequate constant-domain irreflexive Kripke
models. -/
theorem validInAllModels_iff_validInConstantIrreflModels {sig : Signature} (φ ψ : Formula sig) :
    ValidInAllModels φ ψ ↔ ValidInConstantIrreflModels φ ψ :=
  (QRC1Proof.iff_validInAllModels φ ψ).symm.trans (QRC1Proof.iff_validInConstantIrreflModels φ ψ)

/-- Conservative semantic collapse to bounded finite constant-domain irreflexive Kripke models. -/
theorem validInAllModels_iff_validInBoundedModels {sig : Signature} (φ ψ : Formula sig) :
    ValidInAllModels φ ψ ↔ ValidInBoundedModels φ ψ :=
  (QRC1Proof.iff_validInAllModels φ ψ).symm.trans (QRC1Proof.iff_validInBoundedModels φ ψ)

/-- Mutual $\mathsf{QRC}_1$-derivability (`QRC1Equiv`) is equivalent to pointwise Kripke semantic
equivalence across all finite adequate varying-domain models. -/
theorem QRC1Equiv.iff_forall_satisfies_iff {sig : Signature} (φ ψ : Formula sig) :
    QRC1Equiv φ ψ ↔
      ∀ (M : Model sig) (w : M.World) (g : M.Assignment w),
        M.Satisfies w g φ ↔ M.Satisfies w g ψ := by
  rw [qrc1Equiv_iff, QRC1Proof.iff_validInAllModels, QRC1Proof.iff_validInAllModels,
    validInAllModels_iff, validInAllModels_iff]
  exact ⟨fun ⟨h₁, h₂⟩ M w g ↦ ⟨h₁ M w g, h₂ M w g⟩,
    fun h ↦ ⟨fun M w g ↦ (h M w g).mp, fun M w g ↦ (h M w g).mpr⟩⟩

/-! ### Computable syntactic support lists for constants, predicates, and free variables -/

/-- Computable list of constant symbols occurring in a term (`[]` for a variable, `[c]` for a
constant `c`). -/
def Term.constsList {sig : Signature} : Term sig → List sig.Consts
  | .var _ => []
  | .const c => [c]

@[simp, grind =]
theorem Term.constsList_var {sig : Signature} (x : VarName) :
    (Term.var x : Term sig).constsList = [] := rfl

@[simp, grind =]
theorem Term.constsList_const {sig : Signature} (c : sig.Consts) :
    (Term.const c : Term sig).constsList = [c] := rfl

/-- Membership in `Term.constsList` agrees with membership in `Term.consts`. -/
@[simp, grind =]
theorem Term.mem_constsList_iff {sig : Signature} (t : Term sig) (c : sig.Consts) :
    c ∈ t.constsList ↔ c ∈ t.consts := by
  cases t <;> simp

/-- Computable list of constant symbols occurring anywhere in a formula, collected recursively
without noncomputable `Finset` extraction. -/
def Formula.constsList {sig : Signature} : Formula sig → List sig.Consts
  | .top => []
  | .atom P ts => (List.finRange (sig.arity P)).flatMap fun i ↦ (ts i).constsList
  | .conj φ ψ => φ.constsList ++ ψ.constsList
  | .diam φ => φ.constsList
  | .all _ φ => φ.constsList

@[simp, grind =]
theorem Formula.constsList_top {sig : Signature} : (Formula.top : Formula sig).constsList = [] :=
  rfl

@[simp, grind =]
theorem Formula.constsList_atom {sig : Signature} (P : sig.Preds)
    (ts : Fin (sig.arity P) → Term sig) :
    (Formula.atom P ts).constsList =
      (List.finRange (sig.arity P)).flatMap fun i ↦ (ts i).constsList := rfl

@[simp, grind =]
theorem Formula.constsList_conj {sig : Signature} (φ ψ : Formula sig) :
    (Formula.conj φ ψ).constsList = φ.constsList ++ ψ.constsList := rfl

@[simp, grind =]
theorem Formula.constsList_diam {sig : Signature} (φ : Formula sig) :
    (Formula.diam φ).constsList = φ.constsList := rfl

@[simp, grind =]
theorem Formula.constsList_all {sig : Signature} (x : VarName) (φ : Formula sig) :
    (Formula.all x φ).constsList = φ.constsList := rfl

/-- Membership in `Formula.constsList` agrees with membership in `Formula.consts`. -/
@[simp, grind =]
theorem Formula.mem_constsList_iff {sig : Signature} (φ : Formula sig) (c : sig.Consts) :
    c ∈ φ.constsList ↔ c ∈ φ.consts := by
  induction φ with
  | top => simp
  | atom P ts => simp
  | conj φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | diam φ ih => exact ih
  | all x φ ih => exact ih

/-- Computable deduplicated list of constant symbols occurring in either `φ` or `ψ`. -/
def constsOfPair {sig : Signature} (φ ψ : Formula sig) : List sig.Consts :=
  (φ.constsList ++ ψ.constsList).dedup

theorem constsOfPair_def {sig : Signature} (φ ψ : Formula sig) :
    constsOfPair φ ψ = (φ.constsList ++ ψ.constsList).dedup := rfl

/-- A constant symbol belongs to `constsOfPair φ ψ` if and only if it belongs to `φ.consts` or
`ψ.consts`. -/
@[simp, grind =]
theorem mem_constsOfPair_iff {sig : Signature} (φ ψ : Formula sig) (c : sig.Consts) :
    c ∈ constsOfPair φ ψ ↔ c ∈ φ.consts ∨ c ∈ ψ.consts := by
  simp [constsOfPair_def]

/-- Computable list of predicate symbols occurring anywhere in a formula. -/
def Formula.predsList {sig : Signature} : Formula sig → List sig.Preds
  | .top => []
  | .atom P _ => [P]
  | .conj φ ψ => φ.predsList ++ ψ.predsList
  | .diam φ => φ.predsList
  | .all _ φ => φ.predsList

@[simp, grind =]
theorem Formula.predsList_top {sig : Signature} : (Formula.top : Formula sig).predsList = [] := rfl

@[simp, grind =]
theorem Formula.predsList_atom {sig : Signature} (P : sig.Preds)
    (ts : Fin (sig.arity P) → Term sig) :
    (Formula.atom P ts).predsList = [P] := rfl

@[simp, grind =]
theorem Formula.predsList_conj {sig : Signature} (φ ψ : Formula sig) :
    (Formula.conj φ ψ).predsList = φ.predsList ++ ψ.predsList := rfl

@[simp, grind =]
theorem Formula.predsList_diam {sig : Signature} (φ : Formula sig) :
    (Formula.diam φ).predsList = φ.predsList := rfl

@[simp, grind =]
theorem Formula.predsList_all {sig : Signature} (x : VarName) (φ : Formula sig) :
    (Formula.all x φ).predsList = φ.predsList := rfl

/-- Computable deduplicated list of predicate symbols occurring in either `φ` or `ψ`. -/
def predsOfPair {sig : Signature} (φ ψ : Formula sig) : List sig.Preds :=
  (φ.predsList ++ ψ.predsList).dedup

theorem predsOfPair_def {sig : Signature} (φ ψ : Formula sig) :
    predsOfPair φ ψ = (φ.predsList ++ ψ.predsList).dedup := rfl

/-- A predicate symbol belongs to `predsOfPair φ ψ` if and only if it occurs in `φ` or `ψ`. -/
@[simp, grind =]
theorem mem_predsOfPair_iff {sig : Signature} (φ ψ : Formula sig) (P : sig.Preds) :
    P ∈ predsOfPair φ ψ ↔ P ∈ φ.predsList ∨ P ∈ ψ.predsList := by
  simp [predsOfPair_def]

/-- Computable list of variables occurring in a term (`[x]` for `var x`, `[]` for `const c`). -/
def Term.fvList {sig : Signature} : Term sig → List VarName
  | .var x => [x]
  | .const _ => []

@[simp, grind =]
theorem Term.fvList_var {sig : Signature} (x : VarName) :
    (Term.var x : Term sig).fvList = [x] := rfl

@[simp, grind =]
theorem Term.fvList_const {sig : Signature} (c : sig.Consts) :
    (Term.const c : Term sig).fvList = [] := rfl

/-- Membership in `Term.fvList` agrees with membership in `Term.fv`. -/
@[simp, grind =]
theorem Term.mem_fvList_iff {sig : Signature} (t : Term sig) (x : VarName) :
    x ∈ t.fvList ↔ x ∈ t.fv := by
  cases t <;> simp

/-- Computable list of free variables occurring in a formula. -/
def Formula.fvList {sig : Signature} : Formula sig → List VarName
  | .top => []
  | .atom P ts => (List.finRange (sig.arity P)).flatMap fun i ↦ (ts i).fvList
  | .conj φ ψ => φ.fvList ++ ψ.fvList
  | .diam φ => φ.fvList
  | .all x φ => φ.fvList.filter (· != x)

@[simp, grind =]
theorem Formula.fvList_top {sig : Signature} : (Formula.top : Formula sig).fvList = [] := rfl

@[simp, grind =]
theorem Formula.fvList_atom {sig : Signature} (P : sig.Preds)
    (ts : Fin (sig.arity P) → Term sig) :
    (Formula.atom P ts).fvList =
      (List.finRange (sig.arity P)).flatMap fun i ↦ (ts i).fvList := rfl

@[simp, grind =]
theorem Formula.fvList_conj {sig : Signature} (φ ψ : Formula sig) :
    (Formula.conj φ ψ).fvList = φ.fvList ++ ψ.fvList := rfl

@[simp, grind =]
theorem Formula.fvList_diam {sig : Signature} (φ : Formula sig) :
    (Formula.diam φ).fvList = φ.fvList := rfl

@[simp, grind =]
theorem Formula.fvList_all {sig : Signature} (x : VarName) (φ : Formula sig) :
    (Formula.all x φ).fvList = φ.fvList.filter (· != x) := rfl

/-- Membership in `Formula.fvList` agrees with membership in `Formula.fv`. -/
@[simp, grind =]
theorem Formula.mem_fvList_iff {sig : Signature} (φ : Formula sig) (v : VarName) :
    v ∈ φ.fvList ↔ v ∈ φ.fv := by
  induction φ with
  | top => simp
  | atom P ts => simp
  | conj φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | diam φ ih => exact ih
  | all x φ ih => simp [ih, and_comm]

/-- Computable deduplicated list of free variables occurring in either `φ` or `ψ`. -/
def fvOfPair {sig : Signature} (φ ψ : Formula sig) : List VarName :=
  (φ.fvList ++ ψ.fvList).dedup

theorem fvOfPair_def {sig : Signature} (φ ψ : Formula sig) :
    fvOfPair φ ψ = (φ.fvList ++ ψ.fvList).dedup := rfl

/-- A variable belongs to `fvOfPair φ ψ` if and only if it belongs to `φ.fv` or `ψ.fv`. -/
@[simp, grind =]
theorem mem_fvOfPair_iff {sig : Signature} (φ ψ : Formula sig) (x : VarName) :
    x ∈ fvOfPair φ ψ ↔ x ∈ φ.fv ∨ x ∈ ψ.fv := by
  simp [fvOfPair_def]

/-! ### Constant-domain rectification and isomorphism/support invariance -/

/-- Rectifies an arbitrary adequate model `M` satisfying `M.IsConstantDomain` around an anchor world
`w₀ : M.World` into an explicit `Model.ofConstantDomain` over world type `M.World` and uniform
domain `M.Dom w₀`, pulling back predicate interpretations along `M.eta w₀ u`. -/
def Model.rectifyConstantDomain {sig : Signature} (M : Model sig) (w₀ : M.World) : Model sig :=
  Model.ofConstantDomain M.World M.rel M.isAdequate.1.isTrans (M.Dom w₀) (M.interpConst w₀)
    (fun u P ↦ { tup | (fun i ↦ M.eta w₀ u (tup i)) ∈ M.interpPred u P })

theorem Model.rectifyConstantDomain_def {sig : Signature} (M : Model sig) (w₀ : M.World) :
    M.rectifyConstantDomain w₀ =
      Model.ofConstantDomain M.World M.rel M.isAdequate.1.isTrans (M.Dom w₀) (M.interpConst w₀)
        (fun u P ↦ { tup | (fun i ↦ M.eta w₀ u (tup i)) ∈ M.interpPred u P }) := rfl

/-- Reachable-world satisfaction equivalence between `M.rectifyConstantDomain w₀` and `M` when
`M.IsConstantDomain`. -/
private lemma Model.satisfies_rectifyConstantDomain_of_reachable {sig : Signature}
    (M : Model sig) (hcd : M.IsConstantDomain) (w₀ : M.World) {u : M.World}
    (hu : u = w₀ ∨ (w₀, u) ∈ M.rel) (g : VarName → M.Dom w₀) (χ : Formula sig) :
    (M.rectifyConstantDomain w₀).Satisfies u g χ ↔ M.Satisfies u (M.eta w₀ u ∘ g) χ := by
  have hcd_raw : M.toRawFrame.IsConstantDomain := (Model.isConstantDomain_iff M).mp hcd
  let M' := M.rectifyConstantDomain w₀
  induction χ generalizing u g with
  | top =>
    exact (RawModel.satisfies_top M'.toRawModel u g).trans
      (RawModel.satisfies_top M.toRawModel u (M.eta w₀ u ∘ g)).symm
  | atom P ts =>
    refine (RawModel.satisfies_atom M'.toRawModel u g P ts).trans
      (Iff.trans ?_ (RawModel.satisfies_atom M.toRawModel u (M.eta w₀ u ∘ g) P ts).symm)
    have hts : (fun i ↦ M.eta w₀ u (M'.evalTerm (w := u) g (ts i))) =
        fun i ↦ M.evalTerm (M.eta w₀ u ∘ g) (ts i) := by
      funext i
      cases ts i with
      | var x => rfl
      | const c =>
        change M.eta w₀ u (M.interpConst w₀ c) = M.interpConst u c
        rcases hu with rfl | hwu
        · exact M.eta_id u (M.interpConst u c)
        · exact (M.concordant hwu c).symm
    change (fun i ↦ M.eta w₀ u (M'.evalTerm (w := u) g (ts i))) ∈ M.interpPred u P ↔
      (fun i ↦ M.evalTerm (M.eta w₀ u ∘ g) (ts i)) ∈ M.interpPred u P
    rw [hts]
  | conj χ₁ χ₂ ih₁ ih₂ =>
    exact (RawModel.satisfies_conj M'.toRawModel u g χ₁ χ₂).trans
      ((and_congr (ih₁ hu g) (ih₂ hu g)).trans
        (RawModel.satisfies_conj M.toRawModel u (M.eta w₀ u ∘ g) χ₁ χ₂).symm)
  | diam χ₁ ih =>
    refine (RawModel.satisfies_diam M'.toRawModel u g χ₁).trans
      (Iff.trans ?_ (RawModel.satisfies_diam M.toRawModel u (M.eta w₀ u ∘ g) χ₁).symm)
    refine exists_congr fun v ↦ and_congr_right fun huv ↦ ?_
    have hv : v = w₀ ∨ (w₀, v) ∈ M.rel := by
      rcases hu with rfl | hwu
      · exact Or.inr huv
      · exact Or.inr (M.rel_trans hwu huv)
    have heta_comp : M.eta u v ∘ (M.eta w₀ u ∘ g) = M.eta w₀ v ∘ g :=
      funext fun x ↦ (hcd_raw.eta_trans w₀ u v (g x)).symm
    change M'.Satisfies v g χ₁ ↔ M.Satisfies v (M.eta u v ∘ (M.eta w₀ u ∘ g)) χ₁
    rw [heta_comp]
    exact ih hv g
  | all x χ₁ ih =>
    refine (M'.satisfies_all_iff_forall_update u g x χ₁).trans
      (Iff.trans ?_ (M.satisfies_all_iff_forall_update u (M.eta w₀ u ∘ g) x χ₁).symm)
    change (∀ d : M.Dom w₀, M'.Satisfies u (Function.update g x d) χ₁) ↔
      ∀ e : M.Dom u, M.Satisfies u (Function.update (M.eta w₀ u ∘ g) x e) χ₁
    have hupd : ∀ d : M.Dom w₀,
        M.eta w₀ u ∘ Function.update g x d =
          Function.update (M.eta w₀ u ∘ g) x (M.eta w₀ u d) := by
      intro d
      funext y
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [Function.update_of_ne hyx]
    constructor
    · intro hall e
      have hspec := (ih hu (Function.update g x (M.eta u w₀ e))).mp (hall (M.eta u w₀ e))
      have he : M.eta w₀ u (M.eta u w₀ e) = e :=
        (hcd_raw.eta_trans u w₀ u e).symm.trans (hcd_raw.eta_id u e)
      rwa [hupd, he] at hspec
    · intro hall d
      refine (ih hu (Function.update g x d)).mpr ?_
      rw [hupd]
      exact hall (M.eta w₀ u d)

/-- At the anchor world `w₀`, `M.rectifyConstantDomain w₀` satisfies the exact same formulas under
any assignment `g₀` as `M` whenever `M.IsConstantDomain`. -/
theorem Model.satisfies_rectifyConstantDomain_iff {sig : Signature} (M : Model sig)
    (hcd : M.IsConstantDomain) (w₀ : M.World) (g₀ : M.Assignment w₀) (χ : Formula sig) :
    (M.rectifyConstantDomain w₀).Satisfies w₀ g₀ χ ↔ M.Satisfies w₀ g₀ χ := by
  have h := M.satisfies_rectifyConstantDomain_of_reachable hcd w₀ (Or.inl rfl) g₀ χ
  have hid : M.eta w₀ w₀ ∘ g₀ = g₀ := funext fun x ↦ M.eta_id w₀ (g₀ x)
  rwa [hid] at h

/-- Combined isomorphism and syntactic-support invariance of constant-domain satisfaction: given
world equivalence `eW : W₁ ≃ W₂` and domain equivalence `eD : D₁ ≃ D₂` intertwining accessibility
relations `R₁` and `R₂`, constant interpretations on `χ.consts`, predicate interpretations on
`χ.predsList`, and variable assignments on `χ.fv`, formula satisfaction is preserved and
reflected. -/
theorem Model.ofConstantDomain_satisfies_congr_equiv {sig : Signature}
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} (hR₁ : R₁.IsTrans) (hR₂ : R₂.IsTrans)
    {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    {I₁ : sig.Consts → D₁} {I₂ : sig.Consts → D₂}
    {J₁ : W₁ → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D₁)}
    {J₂ : W₂ → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D₂)}
    (eW : W₁ ≃ W₂) (eD : D₁ ≃ D₂)
    (hR : ∀ w u : W₁, (eW w, eW u) ∈ R₂ ↔ (w, u) ∈ R₁)
    {χ : Formula sig}
    (hI : ∀ c ∈ χ.consts, I₂ c = eD (I₁ c))
    (hJ : ∀ (w : W₁) (P : sig.Preds), P ∈ χ.predsList →
      ∀ tup : Fin (sig.arity P) → D₁, (eD ∘ tup) ∈ J₂ (eW w) P ↔ tup ∈ J₁ w P)
    (w : W₁) {g₁ : VarName → D₁} {g₂ : VarName → D₂}
    (hg : ∀ x ∈ χ.fv, g₂ x = eD (g₁ x)) :
    (Model.ofConstantDomain W₂ R₂ hR₂ D₂ I₂ J₂).Satisfies (eW w) g₂ χ ↔
      (Model.ofConstantDomain W₁ R₁ hR₁ D₁ I₁ J₁).Satisfies w g₁ χ := by
  let M₁ := Model.ofConstantDomain W₁ R₁ hR₁ D₁ I₁ J₁
  let M₂ := Model.ofConstantDomain W₂ R₂ hR₂ D₂ I₂ J₂
  induction χ generalizing w g₁ g₂ with
  | top =>
    exact (RawModel.satisfies_top M₂.toRawModel (eW w) g₂).trans
      (RawModel.satisfies_top M₁.toRawModel w g₁).symm
  | atom P ts =>
    refine (RawModel.satisfies_atom M₂.toRawModel (eW w) g₂ P ts).trans
      (Iff.trans ?_ (RawModel.satisfies_atom M₁.toRawModel w g₁ P ts).symm)
    have hts : (fun i ↦ M₂.evalTerm (w := eW w) g₂ (ts i)) =
        eD ∘ fun i ↦ M₁.evalTerm (w := w) g₁ (ts i) := by
      funext i
      change M₂.evalTerm (w := eW w) g₂ (ts i) = eD (M₁.evalTerm (w := w) g₁ (ts i))
      cases hti : ts i with
      | var x =>
        have hx : x ∈ (Formula.atom P ts).fv := by
          rw [Formula.fv_atom]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hti]⟩
        exact (RawModel.evalTerm_var M₂.toRawModel g₂ x).trans
          ((hg x hx).trans (congrArg eD (RawModel.evalTerm_var M₁.toRawModel g₁ x).symm))
      | const c =>
        have hc : c ∈ (Formula.atom P ts).consts := by
          rw [Formula.consts_atom]
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hti]⟩
        exact (RawModel.evalTerm_const M₂.toRawModel g₂ c).trans
          ((hI c hc).trans (congrArg eD (RawModel.evalTerm_const M₁.toRawModel g₁ c).symm))
    change (fun i ↦ M₂.evalTerm (w := eW w) g₂ (ts i)) ∈ J₂ (eW w) P ↔
      (fun i ↦ M₁.evalTerm (w := w) g₁ (ts i)) ∈ J₁ w P
    rw [hts]
    exact hJ w P (by simp) fun i ↦ M₁.evalTerm (w := w) g₁ (ts i)
  | conj χ₁ χ₂ ih₁ ih₂ =>
    have hI₁ : ∀ c ∈ χ₁.consts, I₂ c = eD (I₁ c) := fun c hc ↦
      hI c (by rw [Formula.consts_conj]; exact Finset.mem_union_left _ hc)
    have hI₂ : ∀ c ∈ χ₂.consts, I₂ c = eD (I₁ c) := fun c hc ↦
      hI c (by rw [Formula.consts_conj]; exact Finset.mem_union_right _ hc)
    have hJ₁ : ∀ (u : W₁) (P : sig.Preds), P ∈ χ₁.predsList →
        ∀ tup, (eD ∘ tup) ∈ J₂ (eW u) P ↔ tup ∈ J₁ u P := fun u P hP ↦
      hJ u P (by simp [hP])
    have hJ₂ : ∀ (u : W₁) (P : sig.Preds), P ∈ χ₂.predsList →
        ∀ tup, (eD ∘ tup) ∈ J₂ (eW u) P ↔ tup ∈ J₁ u P := fun u P hP ↦
      hJ u P (by simp [hP])
    have hg₁ : ∀ x ∈ χ₁.fv, g₂ x = eD (g₁ x) := fun x hx ↦
      hg x (by rw [Formula.fv_conj]; exact Finset.mem_union_left _ hx)
    have hg₂ : ∀ x ∈ χ₂.fv, g₂ x = eD (g₁ x) := fun x hx ↦
      hg x (by rw [Formula.fv_conj]; exact Finset.mem_union_right _ hx)
    exact (RawModel.satisfies_conj M₂.toRawModel (eW w) g₂ χ₁ χ₂).trans
      ((and_congr (ih₁ hI₁ hJ₁ w hg₁) (ih₂ hI₂ hJ₂ w hg₂)).trans
        (RawModel.satisfies_conj M₁.toRawModel w g₁ χ₁ χ₂).symm)
  | diam χ₁ ih =>
    refine (RawModel.satisfies_diam M₂.toRawModel (eW w) g₂ χ₁).trans
      (Iff.trans ?_ (RawModel.satisfies_diam M₁.toRawModel w g₁ χ₁).symm)
    change (∃ u₂ : W₂, (eW w, u₂) ∈ R₂ ∧ M₂.Satisfies u₂ g₂ χ₁) ↔
      ∃ u₁ : W₁, (w, u₁) ∈ R₁ ∧ M₁.Satisfies u₁ g₁ χ₁
    constructor
    · rintro ⟨u₂, hwu₂, hsat₂⟩
      refine ⟨eW.symm u₂, (hR w (eW.symm u₂)).mp (by simpa using hwu₂), ?_⟩
      have hsat₂' : M₂.Satisfies (eW (eW.symm u₂)) g₂ χ₁ := by
        rwa [eW.apply_symm_apply]
      exact (ih hI hJ (eW.symm u₂) hg).mp hsat₂'
    · rintro ⟨u₁, hwu₁, hsat₁⟩
      exact ⟨eW u₁, (hR w u₁).mpr hwu₁, (ih hI hJ u₁ hg).mpr hsat₁⟩
  | all x χ₁ ih =>
    refine (M₂.satisfies_all_iff_forall_update (eW w) g₂ x χ₁).trans
      (Iff.trans ?_ (M₁.satisfies_all_iff_forall_update w g₁ x χ₁).symm)
    change (∀ d₂ : D₂, M₂.Satisfies (eW w) (Function.update g₂ x d₂) χ₁) ↔
      ∀ d₁ : D₁, M₁.Satisfies w (Function.update g₁ x d₁) χ₁
    have hupd_agree : ∀ (d₁ : D₁) (d₂ : D₂), d₂ = eD d₁ →
        ∀ y ∈ χ₁.fv, Function.update g₂ x d₂ y = eD (Function.update g₁ x d₁ y) := by
      intro d₁ d₂ hd y hy
      by_cases hyx : y = x
      · subst hyx; simp [hd]
      · simp only [Function.update_of_ne hyx]
        exact hg y (by rw [Formula.fv_all]; exact Finset.mem_erase.mpr ⟨hyx, hy⟩)
    constructor
    · intro hall d₁
      exact (ih hI hJ w (hupd_agree d₁ (eD d₁) rfl)).mp (hall (eD d₁))
    · intro hall d₂
      exact (ih hI hJ w (hupd_agree (eD.symm d₂) d₂ (eD.apply_symm_apply d₂).symm)).mpr
        (hall (eD.symm d₂))

/-- Full isomorphism invariance of `Model.ofConstantDomain` satisfaction along world equivalence
`eW : W₁ ≃ W₂` and domain equivalence `eD : D₁ ≃ D₂`. -/
theorem Model.ofConstantDomain_satisfies_equiv_iff {sig : Signature}
    {W₁ W₂ : Type} [Fintype W₁] [Fintype W₂]
    {R₁ : SetRel W₁ W₁} {R₂ : SetRel W₂ W₂} (hR₁ : R₁.IsTrans) (hR₂ : R₂.IsTrans)
    {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    {I₁ : sig.Consts → D₁} {I₂ : sig.Consts → D₂}
    {J₁ : W₁ → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D₁)}
    {J₂ : W₂ → ∀ P : sig.Preds, Set (Fin (sig.arity P) → D₂)}
    (eW : W₁ ≃ W₂) (eD : D₁ ≃ D₂)
    (hR : ∀ w u : W₁, (eW w, eW u) ∈ R₂ ↔ (w, u) ∈ R₁)
    (hI : ∀ c, I₂ c = eD (I₁ c))
    (hJ : ∀ (w : W₁) (P : sig.Preds) (tup : Fin (sig.arity P) → D₁),
      (eD ∘ tup) ∈ J₂ (eW w) P ↔ tup ∈ J₁ w P)
    (w : W₁) (g : VarName → D₁) (χ : Formula sig) :
    (Model.ofConstantDomain W₂ R₂ hR₂ D₂ I₂ J₂).Satisfies (eW w) (eD ∘ g) χ ↔
      (Model.ofConstantDomain W₁ R₁ hR₁ D₁ I₁ J₁).Satisfies w g χ :=
  ofConstantDomain_satisfies_congr_equiv hR₁ hR₂ eW eD hR
    (fun c _ ↦ hI c) (fun u P _ tup ↦ hJ u P tup) w (fun _ _ ↦ rfl)

/-! ### Canonical `Fin n × Fin d` Boolean evaluation and relation predicates -/

/-- Binary relation `SetRel (Fin n) (Fin n)` induced by a Boolean adjacency matrix
`R : Fin n → Fin n → Bool`. -/
def relSetOfBool {n : ℕ} (R : Fin n → Fin n → Bool) : SetRel (Fin n) (Fin n) :=
  { p | R p.1 p.2 = true }

theorem relSetOfBool_def {n : ℕ} (R : Fin n → Fin n → Bool) :
    relSetOfBool R = { p | R p.1 p.2 = true } := rfl

@[simp, grind =]
theorem mem_relSetOfBool_iff {n : ℕ} (R : Fin n → Fin n → Bool) (w u : Fin n) :
    (w, u) ∈ relSetOfBool R ↔ R w u = true := Iff.rfl

/-- Computable Boolean check for transitivity of `R : Fin n → Fin n → Bool`. -/
def isTransBool {n : ℕ} (R : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun w ↦
    (List.finRange n).all fun u ↦
      (List.finRange n).all fun v ↦
        !(R w u && R u v) || R w v

/-- `isTransBool R = true` holds if and only if `relSetOfBool R` is transitive. -/
@[simp, grind =]
theorem isTransBool_eq_true_iff {n : ℕ} (R : Fin n → Fin n → Bool) :
    isTransBool R = true ↔ (relSetOfBool R).IsTrans := by
  simp only [isTransBool, List.all_eq_true, List.mem_finRange, forall_const]
  refine ⟨fun h ↦ ⟨fun w u v hwu huv ↦ ?_⟩, fun h w u v ↦ ?_⟩
  · simp only [mem_relSetOfBool_iff] at hwu huv ⊢
    simpa [hwu, huv] using h w u v
  · by_cases hwu : R w u = true
    · by_cases huv : R u v = true
      · let _ := h
        have hwv : R w v = true := (relSetOfBool R).trans hwu huv
        simp [hwu, huv, hwv]
      · simp [hwu, huv]
    · simp [hwu]

/-- Computable Boolean check for irreflexivity of `R : Fin n → Fin n → Bool`. -/
def isIrreflBool {n : ℕ} (R : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun w ↦ !R w w

/-- `isIrreflBool R = true` holds if and only if `relSetOfBool R` is irreflexive. -/
@[simp, grind =]
theorem isIrreflBool_eq_true_iff {n : ℕ} (R : Fin n → Fin n → Bool) :
    isIrreflBool R = true ↔ (relSetOfBool R).IsIrrefl := by
  simp only [isIrreflBool, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
    Bool.eq_false_iff, forall_const]
  exact ⟨fun h ↦ ⟨h⟩, fun h w ↦ h.irrefl w⟩

/-- Computable term evaluation over a canonical finite domain `Fin d`. -/
def evalTermFin {sig : Signature} {d : ℕ} (I : sig.Consts → Fin d) (g : VarName → Fin d) :
    Term sig → Fin d
  | .var x => g x
  | .const c => I c

@[simp, grind =]
theorem evalTermFin_var {sig : Signature} {d : ℕ} (I : sig.Consts → Fin d)
    (g : VarName → Fin d) (x : VarName) :
    evalTermFin I g (.var x) = g x := rfl

@[simp, grind =]
theorem evalTermFin_const {sig : Signature} {d : ℕ} (I : sig.Consts → Fin d)
    (g : VarName → Fin d) (c : sig.Consts) :
    evalTermFin I g (.const c) = I c := rfl

/-- Computable recursive Boolean evaluator for formula satisfaction on a canonical constant-domain
Kripke structure with world set `Fin n` and domain `Fin d`. -/
def evalSatFinBool {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool)
    (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) : Formula sig → Bool
  | .top => true
  | .atom P ts => J w P fun i ↦ evalTermFin I g (ts i)
  | .conj φ ψ => evalSatFinBool R I J w g φ && evalSatFinBool R I J w g ψ
  | .diam φ => (List.finRange n).any fun u ↦ R w u && evalSatFinBool R I J u g φ
  | .all x φ => (List.finRange d).all fun elem ↦ evalSatFinBool R I J w (Function.update g x elem) φ

@[simp, grind =]
theorem evalSatFinBool_top {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) :
    evalSatFinBool R I J w g .top = true := rfl

@[simp, grind =]
theorem evalSatFinBool_atom {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) (P : sig.Preds) (ts : Fin (sig.arity P) → Term sig) :
    evalSatFinBool R I J w g (.atom P ts) = J w P (fun i ↦ evalTermFin I g (ts i)) := rfl

@[simp, grind =]
theorem evalSatFinBool_conj {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) (φ ψ : Formula sig) :
    evalSatFinBool R I J w g (.conj φ ψ) =
      (evalSatFinBool R I J w g φ && evalSatFinBool R I J w g ψ) := rfl

@[simp, grind =]
theorem evalSatFinBool_diam {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) (φ : Formula sig) :
    evalSatFinBool R I J w g (.diam φ) =
      ((List.finRange n).any fun u ↦ R w u && evalSatFinBool R I J u g φ) := rfl

@[simp, grind =]
theorem evalSatFinBool_all {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) (x : VarName) (φ : Formula sig) :
    evalSatFinBool R I J w g (.all x φ) =
      ((List.finRange d).all fun elem ↦ evalSatFinBool R I J w (Function.update g x elem) φ) := rfl

/-- Exact bridge between the computable Boolean evaluator `evalSatFinBool` and semantic
satisfaction in `Model.ofConstantDomain (Fin n) (relSetOfBool R) hTrans (Fin d) ...`. -/
theorem evalSatFinBool_eq_true_iff {sig : Signature} {n d : ℕ}
    (R : Fin n → Fin n → Bool) (hTrans : (relSetOfBool R).IsTrans)
    (I : sig.Consts → Fin d)
    (J : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
    (w : Fin n) (g : VarName → Fin d) (φ : Formula sig) :
    evalSatFinBool R I J w g φ = true ↔
      (Model.ofConstantDomain (Fin n) (relSetOfBool R) hTrans (Fin d) I
        (fun u P ↦ { tup | J u P tup = true })).Satisfies w g φ := by
  let M := Model.ofConstantDomain (Fin n) (relSetOfBool R) hTrans (Fin d) I
    (fun u P ↦ { tup | J u P tup = true })
  induction φ generalizing w g with
  | top =>
    exact ⟨fun _ ↦ (RawModel.satisfies_top M.toRawModel w g).mpr trivial, fun _ ↦ rfl⟩
  | atom P ts =>
    have hts : (fun i ↦ evalTermFin I g (ts i)) = fun i ↦ M.evalTerm (w := w) g (ts i) := by
      funext i
      cases ts i <;> rfl
    refine (Iff.of_eq (congrArg (J w P · = true) hts)).trans ?_
    exact (RawModel.satisfies_atom M.toRawModel w g P ts).symm
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rw [evalSatFinBool_conj, Bool.and_eq_true]
    exact (and_congr (ih₁ w g) (ih₂ w g)).trans
      (RawModel.satisfies_conj M.toRawModel w g φ₁ φ₂).symm
  | diam φ₁ ih =>
    rw [evalSatFinBool_diam, List.any_eq_true]
    simp only [List.mem_finRange, Bool.and_eq_true, true_and]
    exact (exists_congr fun u ↦ and_congr Iff.rfl (ih u g)).trans
      (RawModel.satisfies_diam M.toRawModel w g φ₁).symm
  | all x φ₁ ih =>
    rw [evalSatFinBool_all, List.all_eq_true]
    simp only [List.mem_finRange, forall_const]
    exact (forall_congr' fun elem ↦ ih w (Function.update g x elem)).trans
      (M.satisfies_all_iff_forall_update w g x φ₁).symm

/-! ### Computable enumeration of relations, interpretations, and assignments -/

section Enumerators

/-- Computable enumeration of all `k`-tuples `Fin k → Fin d`. -/
def allTuples : (k d : ℕ) → List (Fin k → Fin d)
  | 0, _ => [Fin.elim0]
  | k + 1, d =>
    (List.finRange d).flatMap fun x ↦
      (allTuples k d).map fun tup ↦ Fin.cons x tup

private lemma mem_allTuples {k d : ℕ} (tup : Fin k → Fin d) : tup ∈ allTuples k d := by
  induction k with
  | zero =>
    have h : tup = Fin.elim0 := funext fun i ↦ i.elim0
    simp [allTuples, h]
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    exact ⟨tup 0, Fin.tail tup, ih (Fin.tail tup), Fin.cons_self_tail tup⟩

/-- Computable enumeration of functions `α → β` taking values from `vals` on `xs : List α` and
defaulting to `default` outside `xs`. -/
def supportedFuns {α β : Type} [DecidableEq α] (default : β) (vals : List β) :
    List α → List (α → β)
  | [] => [fun _ ↦ default]
  | x :: xs =>
    (supportedFuns default vals xs).flatMap fun f ↦
      vals.map fun b ↦ Function.update f x b

private lemma exists_mem_supportedFuns {α β : Type} [DecidableEq α] (default : β) (vals : List β)
    (xs : List α) {g : α → β} (hg : ∀ x ∈ xs, g x ∈ vals) :
    ∃ f ∈ supportedFuns default vals xs, ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil =>
    exact ⟨fun _ ↦ default, List.mem_singleton.mpr rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons x xs ih =>
    rcases ih (fun y hy ↦ hg y (List.mem_cons_of_mem x hy)) with ⟨f₀, hf₀_mem, hf₀_eq⟩
    refine ⟨Function.update f₀ x (g x), ?_, ?_⟩
    · simp only [supportedFuns, List.mem_flatMap, List.mem_map]
      exact ⟨f₀, hf₀_mem, g x, hg x List.mem_cons_self, rfl⟩
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [Function.update_of_ne hyx]
        exact hf₀_eq y (List.mem_of_ne_of_mem hyx hy)

/-- Computable list of all ordered pairs in `Fin n × Fin n`. -/
def finPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun w ↦ (List.finRange n).map fun u ↦ (w, u)

private lemma mem_finPairs {n : ℕ} (p : Fin n × Fin n) : p ∈ finPairs n := by
  rcases p with ⟨w, u⟩
  simp [finPairs]

/-- Boolean adjacency matrix associated with a list of pairs `s : List (Fin n × Fin n)`. -/
def relOfPairs {n : ℕ} (s : List (Fin n × Fin n)) (w u : Fin n) : Bool :=
  decide ((w, u) ∈ s)

/-- Computable enumeration of all transitive, irreflexive Boolean relations on `Fin n`. -/
def enumTransIrreflRels (n : ℕ) : List (Fin n → Fin n → Bool) :=
  (((finPairs n).sublists).map relOfPairs).filter fun R ↦ isTransBool R && isIrreflBool R

private lemma mem_enumTransIrreflRels_iff {n : ℕ} (R : Fin n → Fin n → Bool) :
    R ∈ enumTransIrreflRels n ↔ (relSetOfBool R).IsTrans ∧ (relSetOfBool R).IsIrrefl := by
  simp only [enumTransIrreflRels, List.mem_filter, List.mem_map, List.mem_sublists,
    Bool.and_eq_true, isTransBool_eq_true_iff, isIrreflBool_eq_true_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(finPairs n).filter fun p ↦ R p.1 p.2,
    List.filter_sublist, ?_⟩, h⟩⟩
  funext w u
  simp [relOfPairs, mem_finPairs]

/-- Computable enumeration of constant interpretations `sig.Consts → Fin d` supported on
`consts`. -/
def enumConstMaps {sig : Signature} (consts : List sig.Consts) (d : ℕ) (hd : 0 < d) :
    List (sig.Consts → Fin d) :=
  supportedFuns ⟨0, hd⟩ (List.finRange d) consts

private lemma exists_mem_enumConstMaps {sig : Signature} (consts : List sig.Consts) {d : ℕ}
    (hd : 0 < d) (I₀ : sig.Consts → Fin d) :
    ∃ I ∈ enumConstMaps consts d hd, ∀ c ∈ consts, I c = I₀ c :=
  exists_mem_supportedFuns (⟨0, hd⟩ : Fin d) (List.finRange d) consts (g := I₀)
    fun _ _ ↦ List.mem_finRange _

/-- Computable Boolean equality test on `k`-tuples `Fin k → Fin d`, avoiding `Fintype` / `Multiset`
decidability in kernel reduction. -/
def tupleEqBool {k d : ℕ} (t₁ t₂ : Fin k → Fin d) : Bool :=
  (List.finRange k).all fun i ↦ t₁ i == t₂ i

private lemma tupleEqBool_eq_true_iff {k d : ℕ} (t₁ t₂ : Fin k → Fin d) :
    tupleEqBool t₁ t₂ = true ↔ t₁ = t₂ := by
  simp only [tupleEqBool, List.all_eq_true, List.mem_finRange, beq_iff_eq, forall_const]
  exact ⟨funext, fun h i ↦ congrFun h i⟩

/-- Auxiliary computable enumeration of Boolean extensions `(Fin k → Fin d) → Bool` over a list of
tuples using `tupleEqBool`. -/
def enumPredExtsAux {k d : ℕ} :
    List (Fin k → Fin d) → List ((Fin k → Fin d) → Bool)
  | [] => [fun _ ↦ false]
  | tup₀ :: tups =>
    (enumPredExtsAux tups).flatMap fun f ↦
      [false, true].map fun b tup ↦ if tupleEqBool tup tup₀ then b else f tup

private lemma exists_mem_enumPredExtsAux {k d : ℕ} (tups : List (Fin k → Fin d))
    (ext : (Fin k → Fin d) → Bool) :
    ∃ f ∈ enumPredExtsAux tups, ∀ tup ∈ tups, f tup = ext tup := by
  induction tups with
  | nil =>
    exact ⟨fun _ ↦ false, List.mem_singleton.mpr rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons tup₀ tups ih =>
    rcases ih with ⟨f₀, hf₀_mem, hf₀_eq⟩
    refine ⟨fun tup ↦ if tupleEqBool tup tup₀ then ext tup₀ else f₀ tup, ?_, ?_⟩
    · simp only [enumPredExtsAux, List.mem_flatMap, List.mem_map]
      refine ⟨f₀, hf₀_mem, ext tup₀, ?_, rfl⟩
      cases ext tup₀ <;> simp
    · intro tup htup
      by_cases h : tup = tup₀
      · subst h
        have htrue : tupleEqBool tup tup = true := (tupleEqBool_eq_true_iff tup tup).mpr rfl
        simp [htrue]
      · have hfalse : tupleEqBool tup tup₀ = false := by
          rw [Bool.eq_false_iff, ne_eq, tupleEqBool_eq_true_iff]
          exact h
        simp [hfalse, hf₀_eq tup (List.mem_of_ne_of_mem h htup)]

/-- Computable enumeration of all Boolean `k`-ary predicate extensions `(Fin k → Fin d) → Bool`. -/
def enumPredExts (k d : ℕ) : List ((Fin k → Fin d) → Bool) :=
  enumPredExtsAux (allTuples k d)

private lemma mem_enumPredExts {k d : ℕ} (ext : (Fin k → Fin d) → Bool) :
    ext ∈ enumPredExts k d := by
  rcases exists_mem_enumPredExtsAux (allTuples k d) ext with ⟨f, hf_mem, hf_eq⟩
  have hfeq : f = ext := funext fun tup ↦ hf_eq tup (mem_allTuples tup)
  rwa [← hfeq]

/-- Computable enumeration of single-world predicate interpretations supported on `preds`. -/
def enumWorldPreds {sig : Signature} (d : ℕ) :
    List sig.Preds → List (∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool)
  | [] => [fun _ _ ↦ false]
  | P :: Ps =>
    (enumWorldPreds d Ps).flatMap fun Jw ↦
      (enumPredExts (sig.arity P) d).map fun ext ↦ Function.update Jw P ext

private lemma exists_mem_enumWorldPreds {sig : Signature} (d : ℕ) (preds : List sig.Preds)
    (Jw₀ : ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool) :
    ∃ Jw ∈ enumWorldPreds d preds, ∀ P ∈ preds, Jw P = Jw₀ P := by
  induction preds with
  | nil =>
    exact ⟨fun _ _ ↦ false, List.mem_singleton.mpr rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons P Ps ih =>
    rcases ih with ⟨Jw₁, hJw₁_mem, hJw₁_eq⟩
    refine ⟨Function.update Jw₁ P (Jw₀ P), ?_, ?_⟩
    · simp only [enumWorldPreds, List.mem_flatMap, List.mem_map]
      exact ⟨Jw₁, hJw₁_mem, Jw₀ P, mem_enumPredExts (Jw₀ P), rfl⟩
    · intro Q hQ
      by_cases hQP : Q = P
      · subst hQP; simp
      · rw [Function.update_of_ne hQP]
        exact hJw₁_eq Q (List.mem_of_ne_of_mem hQP hQ)

/-- Computable enumeration of world-indexed predicate tables over `Fin n` supported on `preds`. -/
def enumPredTables {sig : Signature} (n d : ℕ) (preds : List sig.Preds) :
    List (Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool) :=
  supportedFuns (fun _ _ ↦ false) (enumWorldPreds d preds) (List.finRange n)

private lemma exists_mem_enumPredTables {sig : Signature} (n d : ℕ) (preds : List sig.Preds)
    (J₀ : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool) :
    ∃ J ∈ enumPredTables n d preds, ∀ (u : Fin n), ∀ P ∈ preds, J u P = J₀ u P := by
  classical
  have hex : ∀ u : Fin n, ∃ Jw ∈ enumWorldPreds d preds, ∀ P ∈ preds, Jw P = J₀ u P :=
    fun u ↦ exists_mem_enumWorldPreds d preds (J₀ u)
  let J₁ : Fin n → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin d) → Bool :=
    fun u ↦ (hex u).choose
  rcases exists_mem_supportedFuns (fun _ _ ↦ false) (enumWorldPreds d preds) (List.finRange n)
      (g := J₁) (fun u _ ↦ (hex u).choose_spec.1) with ⟨J, hJ_mem, hJ_eq⟩
  refine ⟨J, hJ_mem, fun u P hP ↦ ?_⟩
  rw [hJ_eq u (List.mem_finRange u)]
  exact (hex u).choose_spec.2 P hP

/-- Computable enumeration of variable assignments `VarName → Fin d` supported on `vars`. -/
def enumAssignments (vars : List VarName) (d : ℕ) (hd : 0 < d) : List (VarName → Fin d) :=
  supportedFuns ⟨0, hd⟩ (List.finRange d) vars

private lemma exists_mem_enumAssignments (vars : List VarName) {d : ℕ} (hd : 0 < d)
    (g₀ : VarName → Fin d) :
    ∃ g ∈ enumAssignments vars d hd, ∀ x ∈ vars, g x = g₀ x :=
  exists_mem_supportedFuns (⟨0, hd⟩ : Fin d) (List.finRange d) vars (g := g₀)
    fun _ _ ↦ List.mem_finRange _

end Enumerators

/-! ### Computable countermodel search and Boolean decision procedure for $\mathsf{QRC}_1$ -/

/-- Computable Boolean check testing whether `φ` and `ψ` admit a constant-domain irreflexive
countermodel on world set `Fin n` and domain `Fin d`. -/
def hasCountermodelAtSizeBool {sig : Signature} (φ ψ : Formula sig)
    (n d : ℕ) (hd : 0 < d) : Bool :=
  let consts := constsOfPair φ ψ
  let preds := predsOfPair φ ψ
  let vars := fvOfPair φ ψ
  (enumTransIrreflRels n).any fun R ↦
    (enumConstMaps consts d hd).any fun I ↦
      (enumPredTables n d preds).any fun J ↦
        (List.finRange n).any fun w ↦
          (enumAssignments vars d hd).any fun g ↦
            evalSatFinBool R I J w g φ && !evalSatFinBool R I J w g ψ

theorem hasCountermodelAtSizeBool_def {sig : Signature} (φ ψ : Formula sig)
    (n d : ℕ) (hd : 0 < d) :
    hasCountermodelAtSizeBool φ ψ n d hd =
      ((enumTransIrreflRels n).any fun R ↦
        (enumConstMaps (constsOfPair φ ψ) d hd).any fun I ↦
          (enumPredTables n d (predsOfPair φ ψ)).any fun J ↦
            (List.finRange n).any fun w ↦
              (enumAssignments (fvOfPair φ ψ) d hd).any fun g ↦
                evalSatFinBool R I J w g φ && !evalSatFinBool R I J w g ψ) := rfl

/-- Computable (`noncomputable`-free) Boolean countermodel search enumerating all world counts
`1 ≤ n ≤ worldBound φ ψ` and domain counts `1 ≤ d ≤ domBound φ ψ`. -/
def hasCountermodelBool {sig : Signature} (φ ψ : Formula sig) : Bool :=
  (List.range (worldBound φ ψ)).any fun n' ↦
    (List.range (domBound φ ψ)).any fun d' ↦
      hasCountermodelAtSizeBool φ ψ (n' + 1) (d' + 1) (Nat.succ_pos d')

theorem hasCountermodelBool_def {sig : Signature} (φ ψ : Formula sig) :
    hasCountermodelBool φ ψ =
      ((List.range (worldBound φ ψ)).any fun n' ↦
        (List.range (domBound φ ψ)).any fun d' ↦
          hasCountermodelAtSizeBool φ ψ (n' + 1) (d' + 1) (Nat.succ_pos d')) := rfl

/-- Computable (`noncomputable`-free) Boolean decision procedure for $\mathsf{QRC}_1$ consequence
`QRC1Proof φ ψ`. -/
def decideQRC1 {sig : Signature} (φ ψ : Formula sig) : Bool :=
  !hasCountermodelBool φ ψ

theorem decideQRC1_def {sig : Signature} (φ ψ : Formula sig) :
    decideQRC1 φ ψ = !hasCountermodelBool φ ψ := rfl

/-- Soundness and completeness of the computable Boolean countermodel search:
`hasCountermodelBool φ ψ = true` if and only if `¬ QRC1Proof φ ψ`. -/
theorem hasCountermodelBool_eq_true_iff {sig : Signature} (φ ψ : Formula sig) :
    hasCountermodelBool φ ψ = true ↔ ¬ QRC1Proof φ ψ := by
  constructor
  · intro hcm hproof
    rw [hasCountermodelBool_def, List.any_eq_true] at hcm
    rcases hcm with ⟨n', _, hd'⟩
    rw [List.any_eq_true] at hd'
    rcases hd' with ⟨d', _, hsz⟩
    rw [hasCountermodelAtSizeBool_def] at hsz
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hsz
    rcases hsz with ⟨R, hR_mem, I, _, J, _, w, _, g, _, hφ_true, hψ_false⟩
    have hTrans : (relSetOfBool R).IsTrans := (mem_enumTransIrreflRels_iff R).mp hR_mem |>.1
    let M_fin := Model.ofConstantDomain (Fin (n' + 1)) (relSetOfBool R) hTrans (Fin (d' + 1)) I
      fun u P ↦ { tup | J u P tup = true }
    have hsat_φ : M_fin.Satisfies w g φ :=
      (evalSatFinBool_eq_true_iff R hTrans I J w g φ).mp hφ_true
    have hsat_ψ := hproof.soundness M_fin w g hsat_φ
    have hψ_true := (evalSatFinBool_eq_true_iff R hTrans I J w g ψ).mpr hsat_ψ
    rw [hψ_true] at hψ_false
    cases hψ_false
  · intro hnot
    classical
    rcases QRC1Proof.exists_bounded_countermodel hnot with
      ⟨M, w₀, g₀, hcd, hirr, hwB, hdB, hφ, hψ⟩
    have hn_pos : 0 < Fintype.card M.World := Fintype.card_pos_iff.mpr ⟨w₀⟩
    have hd_pos : 0 < Fintype.card (M.Dom w₀) := Fintype.card_pos_iff.mpr ⟨g₀ 0⟩
    obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    let eW : M.World ≃ Fin (n' + 1) := Fintype.equivFinOfCardEq hn'
    let eD : M.Dom w₀ ≃ Fin (d' + 1) := Fintype.equivFinOfCardEq hd'
    let R₀ : Fin (n' + 1) → Fin (n' + 1) → Bool :=
      fun u v ↦ decide ((eW.symm u, eW.symm v) ∈ M.rel)
    have hR_equiv : ∀ w u : M.World, (eW w, eW u) ∈ relSetOfBool R₀ ↔ (w, u) ∈ M.rel := by
      intro w u
      simp [R₀]
    have hR₀_trans : (relSetOfBool R₀).IsTrans := by
      refine ⟨fun u v z huv hvz ↦ ?_⟩
      have h₁ : (eW.symm u, eW.symm v) ∈ M.rel := by simpa [R₀] using huv
      have h₂ : (eW.symm v, eW.symm z) ∈ M.rel := by simpa [R₀] using hvz
      simpa [R₀] using M.rel_trans h₁ h₂
    have hR₀_irrefl : (relSetOfBool R₀).IsIrrefl := by
      refine ⟨fun u huu ↦ ?_⟩
      have h₁ : (eW.symm u, eW.symm u) ∈ M.rel := by simpa [R₀] using huu
      exact (Model.isIrrefl_iff M).mp hirr (eW.symm u) h₁
    have hR₀_mem : R₀ ∈ enumTransIrreflRels (n' + 1) :=
      (mem_enumTransIrreflRels_iff R₀).mpr ⟨hR₀_trans, hR₀_irrefl⟩
    let I₀ : sig.Consts → Fin (d' + 1) := fun c ↦ eD (M.interpConst w₀ c)
    rcases exists_mem_enumConstMaps (constsOfPair φ ψ) (Nat.succ_pos d') I₀ with
      ⟨I, hI_mem, hI_eq⟩
    let J₀ : Fin (n' + 1) → ∀ P : sig.Preds, (Fin (sig.arity P) → Fin (d' + 1)) → Bool :=
      fun u P tup ↦
        decide ((fun i ↦ M.eta w₀ (eW.symm u) (eD.symm (tup i))) ∈ M.interpPred (eW.symm u) P)
    rcases exists_mem_enumPredTables (n' + 1) (d' + 1) (predsOfPair φ ψ) J₀ with
      ⟨J, hJ_mem, hJ_eq⟩
    rcases exists_mem_enumAssignments (fvOfPair φ ψ) (Nat.succ_pos d') (eD ∘ g₀) with
      ⟨g, hg_mem, hg_eq⟩
    have hbridge : ∀ {χ : Formula sig},
        (∀ c ∈ χ.consts, c ∈ constsOfPair φ ψ) →
        (∀ P ∈ χ.predsList, P ∈ predsOfPair φ ψ) →
        (∀ x ∈ χ.fv, x ∈ fvOfPair φ ψ) →
        (evalSatFinBool R₀ I J (eW w₀) g χ = true ↔ M.Satisfies w₀ g₀ χ) := by
      intro χ hχc hχp hχv
      refine (evalSatFinBool_eq_true_iff R₀ hR₀_trans I J (eW w₀) g χ).trans ?_
      refine (Model.ofConstantDomain_satisfies_congr_equiv
        M.isAdequate.1.isTrans hR₀_trans eW eD hR_equiv
        (fun c hc ↦ hI_eq c (hχc c hc))
        (fun u P hP tup ↦ ?_) w₀
        (fun x hx ↦ hg_eq x (hχv x hx))).trans
        (M.satisfies_rectifyConstantDomain_iff hcd w₀ g₀ χ)
      change J (eW u) P (eD ∘ tup) = true ↔
        (fun i ↦ M.eta w₀ u (tup i)) ∈ M.interpPred u P
      rw [hJ_eq (eW u) P (hχp P hP)]
      dsimp only [J₀]
      rw [decide_eq_true_iff, eW.symm_apply_apply]
      simp
    have hφ_eval : evalSatFinBool R₀ I J (eW w₀) g φ = true :=
      (hbridge
        (fun c hc ↦ (mem_constsOfPair_iff φ ψ c).mpr (Or.inl hc))
        (fun P hP ↦ (mem_predsOfPair_iff φ ψ P).mpr (Or.inl hP))
        (fun x hx ↦ (mem_fvOfPair_iff φ ψ x).mpr (Or.inl hx))).mpr hφ
    have hψ_eval : evalSatFinBool R₀ I J (eW w₀) g ψ = false := by
      rw [Bool.eq_false_iff]
      intro hψ_true
      exact hψ ((hbridge
        (fun c hc ↦ (mem_constsOfPair_iff φ ψ c).mpr (Or.inr hc))
        (fun P hP ↦ (mem_predsOfPair_iff φ ψ P).mpr (Or.inr hP))
        (fun x hx ↦ (mem_fvOfPair_iff φ ψ x).mpr (Or.inr hx))).mp hψ_true)
    rw [hasCountermodelBool_def, List.any_eq_true]
    refine ⟨n', List.mem_range.mpr (by omega), ?_⟩
    rw [List.any_eq_true]
    refine ⟨d', List.mem_range.mpr (by omega), ?_⟩
    rw [hasCountermodelAtSizeBool_def]
    simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨R₀, hR₀_mem, I, hI_mem, J, hJ_mem, eW w₀, List.mem_finRange _, g, hg_mem,
      hφ_eval, hψ_eval⟩

/-- `hasCountermodelBool φ ψ = false` if and only if `QRC1Proof φ ψ` is derivable. -/
theorem hasCountermodelBool_eq_false_iff {sig : Signature} (φ ψ : Formula sig) :
    hasCountermodelBool φ ψ = false ↔ QRC1Proof φ ψ := by
  classical
  rw [Bool.eq_false_iff, ne_eq, hasCountermodelBool_eq_true_iff, not_not]

/-- Soundness and completeness of the computable decision procedure `decideQRC1`:
`decideQRC1 φ ψ = true` if and only if `QRC1Proof φ ψ`. -/
@[simp, grind =]
theorem decideQRC1_eq_true_iff {sig : Signature} (φ ψ : Formula sig) :
    decideQRC1 φ ψ = true ↔ QRC1Proof φ ψ := by
  rw [decideQRC1_def, Bool.not_eq_true', hasCountermodelBool_eq_false_iff]

/-- Refutation characterization of `decideQRC1`: `decideQRC1 φ ψ = false` if and only if
`¬ QRC1Proof φ ψ`. -/
@[simp, grind =]
theorem decideQRC1_eq_false_iff {sig : Signature} (φ ψ : Formula sig) :
    decideQRC1 φ ψ = false ↔ ¬ QRC1Proof φ ψ := by
  rw [decideQRC1_def, Bool.not_eq_false', hasCountermodelBool_eq_true_iff]

/-- Computable global `Decidable` instance for $\mathsf{QRC}_1$ derivability `QRC1Proof φ ψ`. -/
instance instDecidableQRC1Proof {sig : Signature} (φ ψ : Formula sig) :
    Decidable (QRC1Proof φ ψ) :=
  decidable_of_bool (decideQRC1 φ ψ) (decideQRC1_eq_true_iff φ ψ)

/-- Computable Boolean decision procedure for mutual $\mathsf{QRC}_1$-equivalence
`QRC1Equiv φ ψ`. -/
def decideQRC1Equiv {sig : Signature} (φ ψ : Formula sig) : Bool :=
  decideQRC1 φ ψ && decideQRC1 ψ φ

theorem decideQRC1Equiv_def {sig : Signature} (φ ψ : Formula sig) :
    decideQRC1Equiv φ ψ = (decideQRC1 φ ψ && decideQRC1 ψ φ) := rfl

/-- `decideQRC1Equiv φ ψ = true` holds if and only if `QRC1Equiv φ ψ`. -/
@[simp, grind =]
theorem decideQRC1Equiv_eq_true_iff {sig : Signature} (φ ψ : Formula sig) :
    decideQRC1Equiv φ ψ = true ↔ QRC1Equiv φ ψ := by
  rw [decideQRC1Equiv_def, Bool.and_eq_true, decideQRC1_eq_true_iff, decideQRC1_eq_true_iff,
    qrc1Equiv_iff]

/-- Computable global `Decidable` instance for `QRC1Equiv φ ψ`. -/
instance instDecidableQRC1Equiv {sig : Signature} (φ ψ : Formula sig) :
    Decidable (QRC1Equiv φ ψ) :=
  decidable_of_bool (decideQRC1Equiv φ ψ) (decideQRC1Equiv_eq_true_iff φ ψ)

/-! ### Kernel-decidable benchmarks and semantic adequacy examples -/

/-- Purely propositional modal signature with no constants and a single nullary predicate `()`. -/
@[reducible]
def propositionalSig : Signature where
  Consts := Empty
  Preds := Unit
  arity _ := 0

/-- Kernel evaluation of `instDecidableQRC1Proof` (`by decide`) verifying provability of
$P \wedge \top \leadsto P$ over `propositionalSig`. -/
theorem propositional_conj_top_decided :
    QRC1Proof (sig := propositionalSig) (.conj (.atom () ![]) .top) (.atom () ![]) := by
  decide

/-- Kernel evaluation of `instDecidableQRC1Proof` (`by decide`) refuting irreflexive modal step
$P \leadsto \Diamond P$ over `propositionalSig`. -/
theorem propositional_atom_not_diam_decided :
    ¬ QRC1Proof (sig := propositionalSig) (.atom () ![]) (.diam (.atom () ![])) := by
  decide

/-- Signature with no constants and a single unary predicate `()`, exercising quantified kernel
decision. -/
@[reducible]
def unaryPredSig : Signature where
  Consts := Empty
  Preds := Unit
  arity _ := 1

/-- Kernel evaluation of `instDecidableQRC1Proof` (`by decide`) verifying universal instantiation
$\forall x_0\, P(x_0) \leadsto P(x_1)$ over `unaryPredSig`. -/
theorem unaryPred_all_inst_decided :
    QRC1Proof (sig := unaryPredSig)
      (.all 0 (.atom () ![.var 0]))
      (.atom () ![.var 1]) := by
  decide

/-- Kernel evaluation of `instDecidableQRC1Proof` (`by decide`) refuting invalid universal
generalization $P(x_1) \leadsto \forall x_0\, P(x_0)$ over `unaryPredSig`. -/
theorem unaryPred_not_all_gen_decided :
    ¬ QRC1Proof (sig := unaryPredSig)
      (.atom () ![.var 1])
      (.all 0 (.atom () ![.var 0])) := by
  decide

/-- Semantic collapse application of `validInAllModels_iff_validInConstantIrreflModels`:
although the Converse Barcan Formula $\forall x\, \Diamond S(x, x) \leadsto
\Diamond \forall x\, S(x, x)$ holds in every constant-domain model on a reflexive frame, it fails in
some finite adequate constant-domain irreflexive Kripke model (`¬ ValidInConstantIrreflModels`). -/
theorem not_validInConstantIrreflModels_converse_barcan :
    ¬ ValidInConstantIrreflModels (sig := binaryPredSig)
      (.all 0 (.diam (.atom () ![.var 0, .var 0])))
      (.diam (.all 0 (.atom () ![.var 0, .var 0]))) :=
  fun h ↦ not_qrc1Proof_converse_barcan ((QRC1Proof.iff_validInConstantIrreflModels _ _).mpr h)

end Papers.arxiv_2206_03358
