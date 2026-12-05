module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana de Almeida Borges, "Towards a Coq
   formalization of a quantified modal logic", arXiv:2206.03358 (v1),
   https://arxiv.org/abs/2206.03358v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03358.ProofSystem
public import Papers.arxiv_2206_03358.Semantics

/-!
# Constant-Replacement World Restriction and Soundness of $\mathsf{QRC}_1$

This module formalizes the constant-replacement and world-restriction constructions on finite
varying-domain Kripke models together with the modal soundness theorem for the Quantified Reflection
Calculus with one modality ($\mathsf{QRC}_1$) under standard Lean axioms.

The subtle step in proving soundness of $\mathsf{QRC}_1$ is the constant elimination rule
($\varphi[x \leftarrow c] \leadsto \psi[x \leftarrow c] \implies \varphi \leadsto \psi$ when $c$
occurs in neither $\varphi$ nor $\psi$). Given an adequate model $\mathcal{M}$, a world $w$, and a
$w$-assignment $g$, one first modifies the constant interpretation on the raw model so that $c$
evaluates to $\eta_{w, u}(g(x))$ at every world $u$ (`RawModel.replaceInterp`,
`RawModel.replaceConst`). Exploiting the presence of total compatibility functions $\eta_{w, u}$
between all pairs of worlds, this intermediate raw model already satisfies the constant-replacement
equivalence at $w$ (`Model.sat_replace`), even though it fails concordance in general when $w$ is
not a root (`exists_model_not_isAdequate_replaceConst`). Restricting worlds to $w$ and its
$R$-successors (`RawFrame.RestrictWorld`, `RawModel.restrict`) restores concordance and adequacy
(`Model.isAdequate_restrict_replaceConst`, `Model.restrictReplace`) while preserving satisfaction
along transitive accessibility relations (`RawModel.satisfies_restrict_iff`), yielding the
restricted constant-replacement equivalence (`Model.sat_restrict_replace`) and the full soundness
theorem (`QRC1Proof.soundness`).

Finally, we apply `QRC1Proof.soundness` to establish semantic unprovability results in
$\mathsf{QRC}_1$—including failure of the Converse Barcan Formula on varying-domain models and
indispensability of both constant-freshness hypotheses in constant elimination—and provide a
three-world strictly growing-domain benchmark exercising multi-rule derivations and semantic
transport simultaneously.

## Main declarations

* `Papers.arxiv_2206_03358.RawModel.replaceInterp`, `RawModel.replaceConst`,
  `Model.replaceConst_interpConst_self`, `Model.isAdequate_replaceConst_of_isRoot`: reinterpreting
  a constant $c$ via $\eta_{w, u}(d)$ across all worlds, self-evaluation at $w$ in adequate models,
  and adequacy when $w$ is a root.
* `Papers.arxiv_2206_03358.exists_model_not_isAdequate_replaceConst`: concrete two-world adequate
  varying-domain counterexample showing that `RawModel.replaceConst` need not be concordant (hence
  not adequate) when $w$ is not a root.
* `Papers.arxiv_2206_03358.RawModel.satisfies_replaceConst_of_notMem_consts`,
  `Model.sat_replace_of_reachable`, `Model.sat_replace`: satisfaction invariance for $c$-free
  formulas and constant-substitution equivalence on reachable worlds of `RawModel.replaceConst`.
* `Papers.arxiv_2206_03358.RawFrame.RestrictWorld`, `RawFrame.restrictRoot`,
  `RawFrame.restrict`, `RawModel.restrict`, `RawModel.satisfies_restrict_iff`: restriction of a
  frame or model to a world $w$ and its accessible successors, rootedness at `restrictRoot`, and
  satisfaction invariance along transitive accessibility relations.
* `Papers.arxiv_2206_03358.Model.isAdequate_restrict_replaceConst`, `Model.restrictReplace`,
  `Model.sat_restrict_replace`: adequacy of $\mathcal{M}[w, c \leftarrow d]\!\upharpoonright_w$ and
  restricted constant-replacement satisfaction equivalence.
* `Papers.arxiv_2206_03358.QRC1Proof.soundness`, `QRC1Equiv.satisfies_iff`: modal soundness of
  $\mathsf{QRC}_1$ over adequate varying-domain Kripke models and semantic equivalence of
  $\mathsf{QRC}_1$-equivalent formulas.
* `Papers.arxiv_2206_03358.not_qrc1Proof_converse_barcan`, `unaryConstSig`,
  `not_qrc1Proof_const_all_of_mem_consts_left`, `not_qrc1Proof_const_of_mem_consts_right`,
  `growingChainModel`: semantic unprovability of the Converse Barcan Formula, sharpness of constant
  freshness in constant elimination, and a three-world growing-domain non-vacuity benchmark.

## Source correspondence

* Section 4 (`\label{sec:semantics}`, Theorem 4.4, lines 449–458):
  `QRC1Proof.soundness`, `QRC1Equiv.satisfies_iff`.
* Section 5 (`\label{sec:soundness}`, lines 516–545): inductive soundness proof across modal
  transitivity (`diam_trans`), universal quantifier rules (`all_intro_right`, `all_intro_left`),
  term instantiation (`term_inst`), and constant elimination (`const_elim`).
* Section 5.2 (`\label{sec:ConstE}`, lines 571–608):
  * Definition 5.5 (`\label{def:replace_I}`, lines 588–596): `RawModel.replaceInterp`,
    `RawModel.replaceConst`, `Model.replaceConst_interpConst_self`,
    `Model.isAdequate_replaceConst_of_isRoot`, `exists_model_not_isAdequate_replaceConst`.
  * Intermediate `sat_replace` and `restrict_replace` constructions (line 597):
    `Model.sat_replace_of_reachable`, `Model.sat_replace`, `RawFrame.RestrictWorld`,
    `RawModel.restrict`, `RawModel.satisfies_restrict_iff`,
    `Model.isAdequate_restrict_replaceConst`, `Model.restrictReplace`.
  * Lemma 5.6 (`\label{lem:sat_restrict_replace}`, lines 599–608): `Model.sat_restrict_replace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_03358

/-! ### Constant reinterpretation `replaceInterp` and `replaceConst` -/

/-- Reinterprets constant symbol `c` at every world `u` of raw model `M` as `M.eta w u d` for a
fixed source world `w` and domain element `d : M.Dom w`, leaving all other constant symbols
unchanged. -/
def RawModel.replaceInterp {sig : Signature} (M : RawModel sig) (w : M.World) (c : sig.Consts)
    (d : M.Dom w) (u : M.World) (c' : sig.Consts) : M.Dom u :=
  if c' = c then M.eta w u d else M.interpConst u c'

theorem RawModel.replaceInterp_def {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (u : M.World) (c' : sig.Consts) :
    M.replaceInterp w c d u c' = if c' = c then M.eta w u d else M.interpConst u c' := rfl

/-- At the replaced constant `c`, `RawModel.replaceInterp w c d u` evaluates to `M.eta w u d`. -/
@[simp, grind =]
theorem RawModel.replaceInterp_same {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (u : M.World) :
    M.replaceInterp w c d u c = M.eta w u d := by
  simp [replaceInterp_def]

/-- At any constant `c' ≠ c`, `RawModel.replaceInterp w c d u` agrees with `M.interpConst u c'`. -/
@[grind =]
theorem RawModel.replaceInterp_of_ne {sig : Signature} (M : RawModel sig) (w : M.World)
    {c : sig.Consts} (d : M.Dom w) (u : M.World) {c' : sig.Consts} (h : c' ≠ c) :
    M.replaceInterp w c d u c' = M.interpConst u c' := by
  simp [replaceInterp_def, h]

/-- Raw model $\mathcal{M}[w, c \leftarrow d]$ obtained from `M` by replacing the constant
interpretation with `M.replaceInterp w c d` while preserving the underlying frame and predicate
interpretations. -/
def RawModel.replaceConst {sig : Signature} (M : RawModel sig) (w : M.World) (c : sig.Consts)
    (d : M.Dom w) : RawModel sig where
  toRawFrame := M.toRawFrame
  interpConst := M.replaceInterp w c d
  interpPred := M.interpPred

theorem RawModel.replaceConst_def {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    M.replaceConst w c d =
      { toRawFrame := M.toRawFrame
        interpConst := M.replaceInterp w c d
        interpPred := M.interpPred } := rfl

/-- `RawModel.replaceConst` preserves the underlying `RawFrame`. -/
@[simp, grind =]
theorem RawModel.replaceConst_toRawFrame {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.replaceConst w c d).toRawFrame = M.toRawFrame := rfl

/-- `RawModel.replaceConst` preserves the world type `World`. -/
@[grind =]
theorem RawModel.replaceConst_world {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.replaceConst w c d).World = M.World := rfl

/-- `RawModel.replaceConst` preserves the world-indexed domain family `Dom`. -/
@[grind =]
theorem RawModel.replaceConst_dom {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (u : M.World) :
    (M.replaceConst w c d).Dom u = M.Dom u := rfl

/-- `RawModel.replaceConst` preserves the accessibility relation `rel`. -/
@[grind =]
theorem RawModel.replaceConst_rel {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.replaceConst w c d).rel = M.rel := rfl

/-- `RawModel.replaceConst` preserves the compatibility functions `eta`. -/
@[grind =]
theorem RawModel.replaceConst_eta {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (u v : M.World) :
    (M.replaceConst w c d).eta u v = M.eta u v := rfl

/-- Constant interpretation in `M.replaceConst w c d` at world `u` and constant `c'`. -/
@[simp, grind =]
theorem RawModel.replaceConst_interpConst {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (u : M.World) (c' : sig.Consts) :
    (M.replaceConst w c d).interpConst u c' = M.replaceInterp w c d u c' := rfl

/-- `RawModel.replaceConst` preserves predicate interpretations `interpPred`. -/
@[simp, grind =]
theorem RawModel.replaceConst_interpPred {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.replaceConst w c d).interpPred = M.interpPred := rfl

/-- In an adequate model `M`, the replaced constant `c` evaluates at the anchor world `w` to `d`
itself because `M.eta w w` is the identity. -/
@[grind =]
theorem Model.replaceConst_interpConst_self {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.toRawModel.replaceConst w c d).interpConst w c = d := by
  rw [RawModel.replaceConst_interpConst, RawModel.replaceInterp_same]
  exact M.isAdequate.eta_id w d

/-- When `w` is a root of an adequate model `M`, replacing constant `c` at `w` yields an adequate
raw model without needing world restriction. -/
theorem Model.isAdequate_replaceConst_of_isRoot {sig : Signature} (M : Model sig) {w : M.World}
    (hw : M.toRawFrame.IsRoot w) (c : sig.Consts) (d : M.Dom w) :
    (M.toRawModel.replaceConst w c d).IsAdequate := by
  refine (RawModel.isAdequate_iff (M.toRawModel.replaceConst w c d)).mpr
    ⟨M.isAdequate.toFrame, (RawModel.isConcordant_iff (M.toRawModel.replaceConst w c d)).mpr ?_⟩
  intro (u : M.World) (v : M.World) huv c'
  have huv' : (u, v) ∈ M.rel := huv
  change M.replaceInterp w c d v c' = M.eta u v (M.replaceInterp w c d u c')
  by_cases hc' : c' = c
  · subst hc'
    rw [RawModel.replaceInterp_same, RawModel.replaceInterp_same]
    rcases (RawFrame.isRoot_iff M.toRawFrame w).mp hw u with rfl | hwu
    · rw [M.eta_id u d]
    · exact M.eta_trans hwu huv' d
  · rw [RawModel.replaceInterp_of_ne _ _ _ _ hc', RawModel.replaceInterp_of_ne _ _ _ _ hc']
    exact M.concordant huv' c'

/-- Concrete two-world adequate varying-domain model over an arbitrary signature `sig`, built on
`varyingBenchmarkRawFrame` (`Dom false = Unit`, `Dom true = Bool`, `rel = {(false, true)}`) by
interpreting every constant as `()` at `false` and `false` at `true`. -/
@[reducible]
def nonRootReplaceModel (sig : Signature) : Model sig where
  toRawFrame := varyingBenchmarkRawFrame
  interpConst
    | false, _ => ()
    | true, _ => false
  interpPred _ _ := ∅
  isAdequate := by
    rw [RawModel.isAdequate_iff]
    refine ⟨varyingBenchmarkRawFrame_isAdequate, ?_⟩
    rw [RawModel.isConcordant_iff]
    intro w u hwu _
    change (w, u) = (false, true) at hwu
    injection hwu with hw hu
    subst hw hu
    rfl

/-- When `w` is not a root of an adequate model `M`, `M.toRawModel.replaceConst w c d` need not be
concordant (and hence need not be adequate): on the two-world adequate model `nonRootReplaceModel`
with non-root world `true` and element `true : Bool`, `replaceConst` interprets `c` as `()` at
`false` and `true` at `true`, violating concordance along `(false, true)`. -/
theorem exists_model_not_isAdequate_replaceConst {sig : Signature} (c : sig.Consts) :
    ∃ (M : Model sig) (w : M.World) (d : M.Dom w),
      Fintype.card M.World = 2 ∧
        ¬ M.toRawFrame.IsRoot w ∧
        ¬ (M.toRawModel.replaceConst w c d).IsConcordant ∧
        ¬ (M.toRawModel.replaceConst w c d).IsAdequate := by
  let M₀ := nonRootReplaceModel sig
  have hnot_conc : ¬ (M₀.toRawModel.replaceConst true c true).IsConcordant := by
    intro hconc
    have hconc' := (RawModel.isConcordant_iff (M₀.toRawModel.replaceConst true c true)).mp hconc
    have hstep : (false, true) ∈ (M₀.toRawModel.replaceConst true c true).rel := rfl
    have heq : M₀.replaceInterp true c true true c =
        M₀.eta false true (M₀.replaceInterp true c true false c) := hconc' hstep c
    rw [RawModel.replaceInterp_same, RawModel.replaceInterp_same] at heq
    change true = false at heq
    cases heq
  refine ⟨M₀, true, true, Fintype.card_bool, ?_, hnot_conc, ?_⟩
  · rw [RawFrame.isRoot_iff]
    intro hroot
    rcases hroot false with hft | hrel
    · cases hft
    · change (true, false) = (false, true) at hrel
      cases hrel
  · intro had
    exact hnot_conc ((RawModel.isAdequate_iff _).mp had).2

/-! ### Intermediate constant-replacement satisfaction theorem `sat_replace` -/

/-- Evaluating a term `t` in `M.replaceConst w c d` agrees with `M` whenever `c ∉ t.consts`. -/
theorem RawModel.evalTerm_replaceConst_of_notMem_consts {sig : Signature} (M : RawModel sig)
    (w : M.World) (c : sig.Consts) (d : M.Dom w) (u : M.World) (g : M.Assignment u)
    {t : Term sig} (hc : c ∉ t.consts) :
    (M.replaceConst w c d).evalTerm g t = M.evalTerm g t := by
  cases t with
  | var x =>
    exact (evalTerm_var (M.replaceConst w c d) g x).trans (evalTerm_var M g x).symm
  | const c' =>
    have hne : c' ≠ c := fun h ↦ hc (by simp [h])
    exact (evalTerm_const (M.replaceConst w c d) g c').trans
      ((replaceInterp_of_ne M w d u hne).trans (evalTerm_const M g c').symm)

/-- Satisfaction in `M.replaceConst w c d` agrees with `M` at every world `u` on formulas in which
`c` does not occur. -/
theorem RawModel.satisfies_replaceConst_of_notMem_consts {sig : Signature} (M : RawModel sig)
    (w : M.World) (c : sig.Consts) (d : M.Dom w) (u : M.World) (g : M.Assignment u)
    {φ : Formula sig} (hc : c ∉ φ.consts) :
    (M.replaceConst w c d).Satisfies u g φ ↔ M.Satisfies u g φ := by
  let M' := M.replaceConst w c d
  induction φ generalizing u with
  | top =>
    exact (satisfies_top M' u g).trans (satisfies_top M u g).symm
  | atom P ts =>
    rw [Formula.consts_atom] at hc
    refine (satisfies_atom M' u g P ts).trans (Iff.trans ?_ (satisfies_atom M u g P ts).symm)
    have hts : (fun i ↦ M'.evalTerm g (ts i)) = fun i ↦ M.evalTerm g (ts i) := by
      funext i
      exact M.evalTerm_replaceConst_of_notMem_consts w c d u g fun hmem ↦
        hc (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    change (fun i ↦ M'.evalTerm g (ts i)) ∈ M.interpPred u P ↔
      (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred u P
    rw [hts]
    exact Iff.rfl
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.consts_conj, Finset.mem_union, not_or] at hc
    exact (satisfies_conj M' u g φ₁ φ₂).trans
      ((and_congr (ih₁ u g hc.1) (ih₂ u g hc.2)).trans (satisfies_conj M u g φ₁ φ₂).symm)
  | diam φ₁ ih =>
    rw [Formula.consts_diam] at hc
    refine (satisfies_diam M' u g φ₁).trans (Iff.trans ?_ (satisfies_diam M u g φ₁).symm)
    exact exists_congr fun v ↦ and_congr_right fun _ ↦ ih v (M.eta u v ∘ g) hc
  | all x φ₁ ih =>
    rw [Formula.consts_all] at hc
    refine (satisfies_all M' u g x φ₁).trans (Iff.trans ?_ (satisfies_all M u g x φ₁).symm)
    exact forall_congr' fun h ↦ imp_congr_right fun _ ↦ ih u h hc

/-- Evaluating a $c$-free term `s` under `g` in `M` agrees with evaluating `s[x ← c]` in
`M.replaceConst w c d` whenever `g x = M.eta w u d`. -/
private lemma evalTerm_sub_const_replaceConst {sig : Signature} (M : RawModel sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (x : VarName) {u : M.World} {g : M.Assignment u}
    (hg : g x = M.eta w u d) {s : Term sig} (hc : c ∉ s.consts) :
    M.evalTerm g s = (M.replaceConst w c d).evalTerm g (s.sub (.var x) (.const c)) := by
  let M' := M.replaceConst w c d
  cases s with
  | var y =>
    by_cases hyx : y = x
    · subst hyx
      rw [Term.sub_self, RawModel.evalTerm_var, hg]
      exact ((M.replaceInterp_same w c d u).symm).trans (RawModel.evalTerm_const M' g c).symm
    · rw [Term.sub_of_ne (fun h ↦ hyx (Term.var.inj h)), RawModel.evalTerm_var]
      exact (RawModel.evalTerm_var M' g y).symm
  | const c' =>
    have hne : c' ≠ c := fun h ↦ hc (by simp [h])
    rw [Term.const_sub_var, RawModel.evalTerm_const]
    exact ((M.replaceInterp_of_ne w d u hne).symm).trans (RawModel.evalTerm_const M' g c').symm

/-- Reachable-world constant-replacement invariant: in an adequate model `M`, at any world `u`
with `u = w` or `(w, u) ∈ M.rel` and any `u`-assignment `g` with `g x = M.eta w u d`, a $c$-free
formula `φ` holds in `M` at `(u, g)` if and only if `φ[x ← c]` holds in
`M.toRawModel.replaceConst w c d` at `(u, g)`. -/
theorem Model.sat_replace_of_reachable {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) (x : VarName) {φ : Formula sig} (hc : c ∉ φ.consts)
    {u : M.World} (hu : u = w ∨ (w, u) ∈ M.rel) {g : M.Assignment u} (hg : g x = M.eta w u d) :
    M.Satisfies u g φ ↔
      (M.toRawModel.replaceConst w c d).Satisfies u g (φ.sub (.var x) (.const c)) := by
  let M' := M.toRawModel.replaceConst w c d
  induction φ generalizing u with
  | top =>
    rw [Formula.sub_top]
    exact (RawModel.satisfies_top M.toRawModel u g).trans (RawModel.satisfies_top M' u g).symm
  | atom P ts =>
    rw [Formula.consts_atom] at hc
    rw [Formula.sub_atom]
    refine (RawModel.satisfies_atom M.toRawModel u g P ts).trans
      (Iff.trans ?_
        (RawModel.satisfies_atom M' u g P fun i ↦ (ts i).sub (.var x) (.const c)).symm)
    have hts :
        (fun i ↦ M.evalTerm g (ts i)) =
          fun i ↦ M'.evalTerm g ((ts i).sub (.var x) (.const c)) := by
      funext i
      exact evalTerm_sub_const_replaceConst M.toRawModel w c d x hg fun hmem ↦
        hc (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    change (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred u P ↔
      (fun i ↦ M'.evalTerm g ((ts i).sub (.var x) (.const c))) ∈ M.interpPred u P
    rw [hts]
    exact Iff.rfl
  | conj φ₁ φ₂ ih₁ ih₂ =>
    rw [Formula.consts_conj, Finset.mem_union, not_or] at hc
    rw [Formula.sub_conj]
    exact (RawModel.satisfies_conj M.toRawModel u g φ₁ φ₂).trans
      ((and_congr (ih₁ hc.1 hu hg) (ih₂ hc.2 hu hg)).trans
        (RawModel.satisfies_conj M' u g _ _).symm)
  | diam φ₁ ih =>
    rw [Formula.consts_diam] at hc
    rw [Formula.sub_diam]
    refine (RawModel.satisfies_diam M.toRawModel u g φ₁).trans
      (Iff.trans ?_ (RawModel.satisfies_diam M' u g _).symm)
    refine exists_congr fun v ↦ and_congr_right fun huv ↦ ?_
    have hv : v = w ∨ (w, v) ∈ M.rel := by
      rcases hu with huw | hwu
      · exact Or.inr (huw ▸ huv)
      · exact Or.inr (M.rel_trans hwu huv)
    have hgv : (M.eta u v ∘ g) x = M.eta w v d := by
      rw [Function.comp_apply, hg]
      rcases hu with huw | hwu
      · rw [huw, M.eta_id w d]
      · exact (M.eta_trans hwu huv d).symm
    exact ih hc hv hgv
  | all y φ₁ ih =>
    rw [Formula.consts_all] at hc
    by_cases hxy : x = y
    · subst hxy
      rw [Formula.sub_all_same]
      exact (M.toRawModel.satisfies_replaceConst_of_notMem_consts w c d u g
        (by rwa [Formula.consts_all])).symm
    · rw [Formula.sub_all_var_of_ne hxy]
      refine (M.satisfies_all_iff_forall_update u g y φ₁).trans
        (Iff.trans ?_ (RawModel.satisfies_all_iff_forall_update M' u g y _).symm)
      refine forall_congr' fun e ↦ ?_
      exact ih hc hu (by rw [Function.update_of_ne hxy, hg])

/-- Unadjusted constant-replacement equivalence at world `w`: for any adequate model `M`, world
`w`, `w`-assignment `g`, variable `x`, and constant `c ∉ φ.consts`, `M, w ⊩^g φ` holds if and
only if `M[w, c ← g(x)], w ⊩^g φ[x ← c]`. -/
theorem Model.sat_replace {sig : Signature} (M : Model sig) (w : M.World) (g : M.Assignment w)
    (x : VarName) {c : sig.Consts} {φ : Formula sig} (hc : c ∉ φ.consts) :
    M.Satisfies w g φ ↔
      (M.toRawModel.replaceConst w c (g x)).Satisfies w g (φ.sub (.var x) (.const c)) :=
  M.sat_replace_of_reachable w c (g x) x hc (Or.inl rfl) (M.eta_id w (g x)).symm

/-! ### World restriction `restrict` and adequate restricted replacement `restrictReplace` -/

/-- Subtype of worlds of a raw frame `F` that are either equal to `w` or directly accessible from
`w` along `F.rel`. -/
def RawFrame.RestrictWorld (F : RawFrame) (w : F.World) : Type :=
  { u : F.World // u = w ∨ (w, u) ∈ F.rel }

/-- Finite world instance on `F.RestrictWorld w`. -/
noncomputable instance RawFrame.instFintypeRestrictWorld (F : RawFrame) (w : F.World) :
    Fintype (F.RestrictWorld w) := by
  classical
  exact Subtype.fintype _

/-- The base world `w` viewed as the canonical root of `F.RestrictWorld w`. -/
def RawFrame.restrictRoot (F : RawFrame) (w : F.World) : F.RestrictWorld w :=
  ⟨w, Or.inl rfl⟩

theorem RawFrame.restrictRoot_def (F : RawFrame) (w : F.World) :
    F.restrictRoot w = ⟨w, Or.inl rfl⟩ := rfl

/-- Underlying world of `F.restrictRoot w` is `w`. -/
@[simp, grind =]
theorem RawFrame.val_restrictRoot (F : RawFrame) (w : F.World) :
    (F.restrictRoot w).1 = w := rfl

/-- Canonical inhabitant of `F.RestrictWorld w`, given by `F.restrictRoot w`. -/
instance RawFrame.instInhabitedRestrictWorld (F : RawFrame) (w : F.World) :
    Inhabited (F.RestrictWorld w) :=
  ⟨F.restrictRoot w⟩

/-- Restricts a raw frame `F` to `F.RestrictWorld w` with induced accessibility relation, domains,
and compatibility functions. -/
noncomputable def RawFrame.restrict (F : RawFrame) (w : F.World) : RawFrame where
  World := F.RestrictWorld w
  rel := { p | (p.1.1, p.2.1) ∈ F.rel }
  Dom u := F.Dom u.1
  eta u v := F.eta u.1 v.1

theorem RawFrame.restrict_def (F : RawFrame) (w : F.World) :
    F.restrict w =
      { World := F.RestrictWorld w
        rel := { p | (p.1.1, p.2.1) ∈ F.rel }
        Dom := fun u ↦ F.Dom u.1
        eta := fun u v ↦ F.eta u.1 v.1 } := rfl

@[simp, grind =]
theorem RawFrame.restrict_world (F : RawFrame) (w : F.World) :
    (F.restrict w).World = F.RestrictWorld w := rfl

theorem RawFrame.restrict_rel (F : RawFrame) (w : F.World) :
    (F.restrict w).rel = { p | (p.1.1, p.2.1) ∈ F.rel } := rfl

@[simp, grind =]
theorem RawFrame.mem_restrict_rel_iff (F : RawFrame) (w : F.World) (u v : F.RestrictWorld w) :
    (u, v) ∈ (F.restrict w).rel ↔ (u.1, v.1) ∈ F.rel := Iff.rfl

@[simp, grind =]
theorem RawFrame.restrict_dom (F : RawFrame) (w : F.World) (u : F.RestrictWorld w) :
    (F.restrict w).Dom u = F.Dom u.1 := rfl

@[simp, grind =]
theorem RawFrame.restrict_eta (F : RawFrame) (w : F.World) (u v : F.RestrictWorld w) :
    (F.restrict w).eta u v = F.eta u.1 v.1 := rfl

/-- The restricted raw frame `F.restrict w` is rooted at `F.restrictRoot w`. -/
theorem RawFrame.isRoot_restrictRoot (F : RawFrame) (w : F.World) :
    (F.restrict w).IsRoot (F.restrictRoot w) := by
  refine (isRoot_iff (F.restrict w) (F.restrictRoot w)).mpr ?_
  rintro ⟨u, rfl | hwu⟩
  · exact Or.inl rfl
  · exact Or.inr hwu

/-- Restricting an adequate raw frame to `F.RestrictWorld w` preserves frame adequacy. -/
theorem RawFrame.IsAdequate.restrict {F : RawFrame} (hF : F.IsAdequate) (w : F.World) :
    (F.restrict w).IsAdequate := by
  rw [isAdequate_iff]
  refine ⟨⟨fun u v z huv hvz ↦ hF.rel_trans huv hvz⟩, ?_, ?_⟩
  · intro u v z huv hvz d
    exact hF.eta_trans huv hvz d
  · intro u d
    exact hF.eta_id u.1 d

/-- Restricts a raw model `M` to `M.toRawFrame.RestrictWorld w` ($\mathcal{M}\!\upharpoonright_w$),
forwarding constant and predicate interpretations along the subtype projection. -/
noncomputable def RawModel.restrict {sig : Signature} (M : RawModel sig) (w : M.World) :
    RawModel sig where
  toRawFrame := M.toRawFrame.restrict w
  interpConst u := M.interpConst u.1
  interpPred u := M.interpPred u.1

theorem RawModel.restrict_def {sig : Signature} (M : RawModel sig) (w : M.World) :
    M.restrict w =
      { toRawFrame := M.toRawFrame.restrict w
        interpConst := fun u ↦ M.interpConst u.1
        interpPred := fun u ↦ M.interpPred u.1 } := rfl

@[simp, grind =]
theorem RawModel.restrict_toRawFrame {sig : Signature} (M : RawModel sig) (w : M.World) :
    (M.restrict w).toRawFrame = M.toRawFrame.restrict w := rfl

@[grind =]
theorem RawModel.restrict_world {sig : Signature} (M : RawModel sig) (w : M.World) :
    (M.restrict w).World = M.toRawFrame.RestrictWorld w := rfl

@[grind =]
theorem RawModel.restrict_dom {sig : Signature} (M : RawModel sig) (w : M.World)
    (u : M.toRawFrame.RestrictWorld w) :
    (M.restrict w).Dom u = M.Dom u.1 := rfl

theorem RawModel.restrict_rel {sig : Signature} (M : RawModel sig) (w : M.World) :
    (M.restrict w).rel = { p | (p.1.1, p.2.1) ∈ M.rel } := rfl

@[grind =]
theorem RawModel.restrict_eta {sig : Signature} (M : RawModel sig) (w : M.World)
    (u v : M.toRawFrame.RestrictWorld w) :
    (M.restrict w).eta u v = M.eta u.1 v.1 := rfl

@[simp, grind =]
theorem RawModel.restrict_interpConst {sig : Signature} (M : RawModel sig) (w : M.World)
    (u : M.toRawFrame.RestrictWorld w) (c : sig.Consts) :
    (M.restrict w).interpConst u c = M.interpConst u.1 c := rfl

@[simp, grind =]
theorem RawModel.restrict_interpPred {sig : Signature} (M : RawModel sig) (w : M.World)
    (u : M.toRawFrame.RestrictWorld w) (P : sig.Preds) :
    (M.restrict w).interpPred u P = M.interpPred u.1 P := rfl

/-- The restricted raw model `M.restrict w` is rooted at `M.toRawFrame.restrictRoot w`. -/
theorem RawModel.isRoot_restrictRoot {sig : Signature} (M : RawModel sig) (w : M.World) :
    (M.restrict w).toRawFrame.IsRoot (M.toRawFrame.restrictRoot w) :=
  M.toRawFrame.isRoot_restrictRoot w

/-- Term evaluation at world `u` in `M.restrict w` agrees with term evaluation at `u.1` in `M`. -/
@[simp, grind =]
theorem RawModel.evalTerm_restrict {sig : Signature} (M : RawModel sig) (w : M.World)
    (u : M.toRawFrame.RestrictWorld w) (g : M.Assignment u.1) (t : Term sig) :
    (M.restrict w).evalTerm g t = M.evalTerm g t := by
  cases t with
  | var x => exact (evalTerm_var (M.restrict w) g x).trans (evalTerm_var M g x).symm
  | const c => exact (evalTerm_const (M.restrict w) g c).trans (evalTerm_const M g c).symm

/-- Along a transitive accessibility relation `M.rel`, formula satisfaction in the world-restricted
model `M.restrict w` at any reachable world `u` is equivalent to satisfaction in `M` at `u.1`. -/
theorem RawModel.satisfies_restrict_iff {sig : Signature} (M : RawModel sig)
    (hTrans : M.rel.IsTrans) (w : M.World) (u : M.toRawFrame.RestrictWorld w)
    (g : M.Assignment u.1) (φ : Formula sig) :
    (M.restrict w).Satisfies u g φ ↔ M.Satisfies u.1 g φ := by
  let M' := M.restrict w
  induction φ generalizing u with
  | top =>
    exact (satisfies_top M' u g).trans (satisfies_top M u.1 g).symm
  | atom P ts =>
    refine (satisfies_atom M' u g P ts).trans (Iff.trans ?_ (satisfies_atom M u.1 g P ts).symm)
    have hts : (fun i ↦ M'.evalTerm g (ts i)) = fun i ↦ M.evalTerm g (ts i) :=
      funext fun i ↦ M.evalTerm_restrict w u g (ts i)
    change (fun i ↦ M'.evalTerm g (ts i)) ∈ M.interpPred u.1 P ↔
      (fun i ↦ M.evalTerm g (ts i)) ∈ M.interpPred u.1 P
    rw [hts]
    exact Iff.rfl
  | conj φ₁ φ₂ ih₁ ih₂ =>
    exact (satisfies_conj M' u g φ₁ φ₂).trans
      ((and_congr (ih₁ u g) (ih₂ u g)).trans (satisfies_conj M u.1 g φ₁ φ₂).symm)
  | diam φ₁ ih =>
    refine (satisfies_diam M' u g φ₁).trans (Iff.trans ?_ (satisfies_diam M u.1 g φ₁).symm)
    constructor
    · rintro ⟨v, huv, hsat⟩
      exact ⟨v.1, huv, (ih v (M.eta u.1 v.1 ∘ g)).mp hsat⟩
    · rintro ⟨v', huv', hsat⟩
      have hv' : v' = w ∨ (w, v') ∈ M.rel := by
        rcases u.2 with huw | hwu
        · exact Or.inr (huw ▸ huv')
        · let _ := hTrans
          exact Or.inr (M.rel.trans hwu huv')
      exact ⟨⟨v', hv'⟩, huv', (ih ⟨v', hv'⟩ (M.eta u.1 v' ∘ g)).mpr hsat⟩
  | all x φ₁ ih =>
    refine (satisfies_all_iff_forall_update M' u g x φ₁).trans
      (Iff.trans ?_ (satisfies_all_iff_forall_update M u.1 g x φ₁).symm)
    exact forall_congr' fun d ↦ ih u (Function.update g x d)

/-- Restricting `M.toRawModel.replaceConst w c d` to `w` and its accessible successors yields an
adequate raw model for any adequate model `M`. -/
theorem Model.isAdequate_restrict_replaceConst {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    ((M.toRawModel.replaceConst w c d).restrict w).IsAdequate := by
  let M' := (M.toRawModel.replaceConst w c d).restrict w
  refine (RawModel.isAdequate_iff M').mpr
    ⟨M.isAdequate.toFrame.restrict w, (RawModel.isConcordant_iff M').mpr ?_⟩
  intro (u : M.toRawFrame.RestrictWorld w) (v : M.toRawFrame.RestrictWorld w) huv c'
  have huv' : (u.1, v.1) ∈ M.rel := huv
  change M.replaceInterp w c d v.1 c' = M.eta u.1 v.1 (M.replaceInterp w c d u.1 c')
  by_cases hc' : c' = c
  · subst hc'
    rw [RawModel.replaceInterp_same, RawModel.replaceInterp_same]
    rcases u.2 with huw | hwu
    · rw [huw, M.eta_id w d]
    · exact M.eta_trans hwu huv' d
  · rw [RawModel.replaceInterp_of_ne _ _ _ _ hc', RawModel.replaceInterp_of_ne _ _ _ _ hc']
    exact M.concordant huv' c'

/-- Adequate model $\mathcal{M}[w, c \leftarrow d]\!\upharpoonright_w$ obtained by replacing the
interpretation of `c` via `M.eta w · d` and restricting worlds to `w` and its $R$-successors. -/
noncomputable def Model.restrictReplace {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) : Model sig where
  toRawModel := (M.toRawModel.replaceConst w c d).restrict w
  isAdequate := by exact M.isAdequate_restrict_replaceConst w c d

theorem Model.restrictReplace_def {sig : Signature} (M : Model sig) (w : M.World) (c : sig.Consts)
    (d : M.Dom w) :
    M.restrictReplace w c d =
      { toRawModel := (M.toRawModel.replaceConst w c d).restrict w
        isAdequate := M.isAdequate_restrict_replaceConst w c d } := rfl

@[simp, grind =]
theorem Model.restrictReplace_toRawModel {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.restrictReplace w c d).toRawModel = (M.toRawModel.replaceConst w c d).restrict w := rfl

theorem Model.restrictReplace_toRawFrame {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.restrictReplace w c d).toRawFrame = M.toRawFrame.restrict w := rfl

/-- `M.restrictReplace w c d` is rooted at `M.toRawFrame.restrictRoot w`. -/
theorem Model.isRoot_restrictReplace {sig : Signature} (M : Model sig) (w : M.World)
    (c : sig.Consts) (d : M.Dom w) :
    (M.restrictReplace w c d).toRawFrame.IsRoot (M.toRawFrame.restrictRoot w) :=
  M.toRawFrame.isRoot_restrictRoot w

/-! ### Restricted constant-replacement lemma `sat_restrict_replace` -/

/-- Restricted constant-replacement equivalence: for any adequate model `M`, world `w`,
`w`-assignment `g`, variable `x`, and constant `c ∉ φ.consts`, `φ` holds in `M` at `(w, g)` if and
only if `φ[x ← c]` holds in the adequate model `M.restrictReplace w c (g x)` at
`(M.toRawFrame.restrictRoot w, g)`. -/
theorem Model.sat_restrict_replace {sig : Signature} (M : Model sig) (w : M.World)
    (g : M.Assignment w) (x : VarName) {c : sig.Consts} {φ : Formula sig} (hc : c ∉ φ.consts) :
    M.Satisfies w g φ ↔
      (M.restrictReplace w c (g x)).Satisfies
        (M.toRawFrame.restrictRoot w) g (φ.sub (.var x) (.const c)) :=
  (M.sat_replace w g x hc).trans
    ((M.toRawModel.replaceConst w c (g x)).satisfies_restrict_iff
      M.isAdequate.toFrame.isTrans w (M.toRawFrame.restrictRoot w) g
      (φ.sub (.var x) (.const c))).symm

/-! ### Modal soundness of $\mathsf{QRC}_1$ -/

/-- Soundness of $\mathsf{QRC}_1$ with respect to finite adequate varying-domain Kripke models:
whenever $\varphi \leadsto \psi$ is derivable in $\mathsf{QRC}_1$, every adequate model `M`, world
`w`, and `w`-assignment `g` satisfying `φ` also satisfies `ψ`. -/
theorem QRC1Proof.soundness {sig : Signature} {φ ψ : Formula sig} (h : QRC1Proof φ ψ)
    (M : Model sig) (w : M.World) (g : M.Assignment w) :
    M.Satisfies w g φ → M.Satisfies w g ψ := by
  induction h generalizing M with
  | top_right _ =>
    intro _
    simp
  | refl _ =>
    exact id
  | conj_left _ _ =>
    intro hsat
    exact ((RawModel.satisfies_conj _ _ _ _ _).mp hsat).1
  | conj_right _ _ =>
    intro hsat
    exact ((RawModel.satisfies_conj _ _ _ _ _).mp hsat).2
  | conj_intro _ _ ih₁ ih₂ =>
    intro hsat
    rw [RawModel.satisfies_conj]
    exact ⟨ih₁ M w g hsat, ih₂ M w g hsat⟩
  | cut _ _ ih₁ ih₂ =>
    intro hsat
    exact ih₂ M w g (ih₁ M w g hsat)
  | diam_mono _ ih =>
    rw [RawModel.satisfies_diam, RawModel.satisfies_diam]
    rintro ⟨u, hwu, hsat⟩
    exact ⟨u, hwu, ih M u (M.eta w u ∘ g) hsat⟩
  | diam_trans φ =>
    rw [RawModel.satisfies_diam, RawModel.satisfies_diam]
    rintro ⟨u, hwu, hsat_u⟩
    rw [RawModel.satisfies_diam] at hsat_u
    rcases hsat_u with ⟨v, huv, hsat_v⟩
    refine ⟨v, M.rel_trans hwu huv, ?_⟩
    have hxeq : Xeq (M.eta u v ∘ (M.eta w u ∘ g)) (M.eta w v ∘ g) φ.fv :=
      fun y _ ↦ (M.eta_trans hwu huv (g y)).symm
    exact (M.sat_xeq_fv v φ hxeq).mp hsat_v
  | all_intro_right hx _ ih =>
    intro hsat
    rw [RawModel.satisfies_all]
    intro h' hhg
    have hsat_h' : M.Satisfies w h' _ :=
      (M.sat_xaltern_fv w hhg.symm fun y hy ↦ (Finset.mem_singleton.mp hy) ▸ hx).mp hsat
    exact ih M w h' hsat_h'
  | all_intro_left ht _ ih =>
    intro hsat
    have hall := (M.satisfies_all_iff_forall_update w g _ _).mp hsat
    exact ih M w g ((M.satisfies_sub_iff w g _ _ ht).mpr (hall (M.evalTerm g _)))
  | term_inst hφt hψt _ ih =>
    intro hsat
    exact (M.satisfies_sub_iff w g _ _ hψt).mpr
      (ih M w _ ((M.satisfies_sub_iff w g _ _ hφt).mp hsat))
  | const_elim hcφ hcψ _ ih =>
    intro hsat
    exact (M.sat_restrict_replace w g _ hcψ).mpr
      (ih (M.restrictReplace w _ (g _)) (M.toRawFrame.restrictRoot w) g
        ((M.sat_restrict_replace w g _ hcφ).mp hsat))

/-- Mutual $\mathsf{QRC}_1$-derivability (`QRC1Equiv`) implies semantic equivalence across all
adequate models, worlds, and assignments. -/
theorem QRC1Equiv.satisfies_iff {sig : Signature} {φ ψ : Formula sig} (h : QRC1Equiv φ ψ)
    (M : Model sig) (w : M.World) (g : M.Assignment w) :
    M.Satisfies w g φ ↔ M.Satisfies w g ψ := by
  rw [qrc1Equiv_iff] at h
  exact ⟨h.1.soundness M w g, h.2.soundness M w g⟩

/-! ### Semantic unprovability applications and intended-domain benchmarks -/

/-- Failure of the Converse Barcan Formula in $\mathsf{QRC}_1$: while
$\Diamond \forall x\, S(x, x) \leadsto \forall x\, \Diamond S(x, x)$ is derivable, the converse
$\forall x\, \Diamond S(x, x) \leadsto \Diamond \forall x\, S(x, x)$ is not derivable in
$\mathsf{QRC}_1$, refuted semantically via `QRC1Proof.soundness` on the two-world varying-domain
adequate model `varyingBenchmarkModel`. -/
theorem not_qrc1Proof_converse_barcan :
    ¬ QRC1Proof (sig := binaryPredSig)
      (.all 0 (.diam (.atom () ![.var 0, .var 0])))
      (.diam (.all 0 (.atom () ![.var 0, .var 0]))) :=
  fun h ↦
    varyingBenchmarkModel_not_sat_diam_all
      (h.soundness varyingBenchmarkModel false (fun _ ↦ ()) varyingBenchmarkModel_sat_all_diam)

/-- Relational signature with a single constant symbol `()` and a single unary predicate symbol
`()`. -/
@[reducible]
def unaryConstSig : Signature where
  Consts := Unit
  Preds := Unit
  arity _ := 1

/-- Adequate one-world model over `unaryConstSig` with two-element domain `Bool`, interpreting the
constant `()` as `true` and the unary predicate `()` as `{ts | ts 0 = true}`. -/
def unaryConstSeparationModel : Model unaryConstSig :=
  Model.ofConstantDomain Unit ∅ SetRel.isTrans_empty Bool
    (fun () ↦ true) (fun () () ↦ {ts | ts 0 = true})

/-- Necessity of the antecedent freshness condition $c \notin \mathrm{consts}(\varphi)$ in constant
elimination: over `unaryConstSig`, even though $(P(c))[x_0 \leftarrow c] \leadsto
(P(x_0))[x_0 \leftarrow c]$ holds by reflexivity and $c \notin \mathrm{consts}(P(x_0))$, the
generalized consequence $P(c) \leadsto \forall x_0\, P(x_0)$ is not derivable in
$\mathsf{QRC}_1$. -/
theorem not_qrc1Proof_const_all_of_mem_consts_left :
    ¬ QRC1Proof (sig := unaryConstSig)
      (.atom () ![.const ()])
      (.all 0 (.atom () ![.var 0])) := by
  intro h
  have hpc : unaryConstSeparationModel.Satisfies () (fun _ ↦ true) (.atom () ![.const ()]) :=
    (RawModel.satisfies_atom unaryConstSeparationModel.toRawModel ()
      (fun _ ↦ true) () ![.const ()]).mpr rfl
  have hall := h.soundness unaryConstSeparationModel () (fun _ ↦ true) hpc
  have hall' :=
    (unaryConstSeparationModel.satisfies_all_iff_forall_update ()
      (fun _ ↦ true) 0 (.atom () ![.var 0])).mp hall
  have hfalse : false = true :=
    (RawModel.satisfies_atom unaryConstSeparationModel.toRawModel ()
      (Function.update (fun _ ↦ true) 0 false) () ![.var 0]).mp (hall' false)
  cases hfalse

/-- Sharpness of $c \notin \mathrm{consts}(\varphi)$ directly on the unquantified conclusion of
constant elimination: $(P(c))[x_0 \leftarrow c] \leadsto (P(x_0))[x_0 \leftarrow c]$ is derivable
and $c \notin \mathrm{consts}(P(x_0))$, yet $P(c) \not\leadsto P(x_0)$. -/
theorem not_qrc1Proof_const_of_mem_consts_left :
    QRC1Proof (sig := unaryConstSig)
      ((Formula.atom () ![.const ()]).sub (.var 0) (.const ()))
      ((Formula.atom () ![.var 0]).sub (.var 0) (.const ())) ∧
      () ∉ (Formula.atom (sig := unaryConstSig) () ![.var 0]).consts ∧
      ¬ QRC1Proof (sig := unaryConstSig) (.atom () ![.const ()]) (.atom () ![.var 0]) := by
  refine ⟨?_, by simp, fun h ↦ ?_⟩
  · have hsub :
        (Formula.atom (sig := unaryConstSig) () ![.const ()]).sub (.var 0) (.const ()) =
          (Formula.atom () ![.var 0]).sub (.var 0) (.const ()) := by
      simp only [Formula.sub_atom, Formula.atom.injEq, heq_eq_eq, true_and]
      funext ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    rw [hsub]
    exact QRC1Proof.refl _
  · exact not_qrc1Proof_const_all_of_mem_consts_left
      (QRC1Proof.all_intro_right (by simp) h)

/-- Sharpness of the succedent freshness condition $c \notin \mathrm{consts}(\psi)$ in constant
elimination: $(P(x_0))[x_0 \leftarrow c] \leadsto (P(c))[x_0 \leftarrow c]$ is derivable and
$c \notin \mathrm{consts}(P(x_0))$, yet $P(x_0) \not\leadsto P(c)$. -/
theorem not_qrc1Proof_const_of_mem_consts_right :
    QRC1Proof (sig := unaryConstSig)
      ((Formula.atom () ![.var 0]).sub (.var 0) (.const ()))
      ((Formula.atom () ![.const ()]).sub (.var 0) (.const ())) ∧
      () ∉ (Formula.atom (sig := unaryConstSig) () ![.var 0]).consts ∧
      ¬ QRC1Proof (sig := unaryConstSig) (.atom () ![.var 0]) (.atom () ![.const ()]) := by
  refine ⟨?_, by simp, fun h ↦ ?_⟩
  · have hsub :
        (Formula.atom (sig := unaryConstSig) () ![.var 0]).sub (.var 0) (.const ()) =
          (Formula.atom () ![.const ()]).sub (.var 0) (.const ()) := by
      simp only [Formula.sub_atom, Formula.atom.injEq, heq_eq_eq, true_and]
      funext ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    rw [hsub]
    exact QRC1Proof.refl _
  · let M : Model unaryConstSig :=
      Model.ofConstantDomain Unit ∅ SetRel.isTrans_empty Bool
        (fun () ↦ false) (fun () () ↦ {ts | ts 0 = true})
    have hpx : M.Satisfies () (fun _ ↦ true) (.atom () ![.var 0]) :=
      (RawModel.satisfies_atom M.toRawModel () (fun _ ↦ true) () ![.var 0]).mpr rfl
    have hpc := h.soundness M () (fun _ ↦ true) hpx
    have hfalse : false = true :=
      (RawModel.satisfies_atom M.toRawModel () (fun _ ↦ true) () ![.const ()]).mp hpc
    cases hfalse

/-- Three-world raw frame with worlds `Fin 3`, strict linear accessibility `w < u`, strictly
growing finite domains `Fin (w + 1)` of sizes `1, 2, 3`, and order-preserving compatibility
inclusions along `w ≤ u` (clamping to `0` when `u < w`). -/
@[reducible]
def growingChainRawFrame : RawFrame where
  World := Fin 3
  rel := { p | p.1 < p.2 }
  Dom w := Fin (w.1 + 1)
  eta _ u d :=
    if h : d.1 < u.1 + 1 then ⟨d.1, h⟩ else ⟨0, Nat.zero_lt_succ u.1⟩

/-- `growingChainRawFrame` is an adequate raw frame. -/
theorem growingChainRawFrame_isAdequate : growingChainRawFrame.IsAdequate := by
  rw [RawFrame.isAdequate_iff]
  refine ⟨⟨fun _ _ _ hwu huv ↦ Nat.lt_trans hwu huv⟩, ?_, ?_⟩
  · intro w u v hwu huv d
    have hwu' : w.1 < u.1 := hwu
    have huv' : u.1 < v.1 := huv
    have hdu : d.1 < u.1 + 1 := by omega
    have hdv : d.1 < v.1 + 1 := by omega
    apply Fin.ext
    simp [hdu, hdv]
  · intro w d
    apply Fin.ext
    simp [d.2]

/-- `growingChainRawFrame` is irreflexive and genuinely varying-domain (`¬ IsConstantDomain`). -/
theorem growingChainRawFrame_irrefl_and_not_constantDomain :
    growingChainRawFrame.IsIrrefl ∧ ¬ growingChainRawFrame.IsConstantDomain := by
  refine ⟨?_, ?_⟩
  · rw [RawFrame.isIrrefl_iff]
    intro w hww
    exact Nat.lt_irrefl w.1 hww
  · intro hconst
    have hcard := hconst.card_dom_eq 0 2
    have h0 : Fintype.card (growingChainRawFrame.Dom 0) = 1 := Fintype.card_fin 1
    have h2 : Fintype.card (growingChainRawFrame.Dom 2) = 3 := Fintype.card_fin 3
    omega

/-- Three-world adequate irreflexive varying-domain model over `unaryConstSig`, interpreting `()`
as `0` at every world and the unary predicate `()` as `{ts | ts 0 = 0}` solely at the leaf world
`2` (and empty at worlds `0` and `1`). -/
@[reducible]
def growingChainModel : Model unaryConstSig where
  toRawFrame := growingChainRawFrame
  interpConst w _ := ⟨0, Nat.zero_lt_succ w.1⟩
  interpPred w _ := if w = 2 then {ts | (ts 0).1 = 0} else ∅
  isAdequate := by
    rw [RawModel.isAdequate_iff]
    refine ⟨growingChainRawFrame_isAdequate, ?_⟩
    rw [RawModel.isConcordant_iff]
    intro _ u _ _
    apply Fin.ext
    simp

/-- Non-vacuous multi-rule soundness benchmark on `growingChainModel`:
$\forall x_0\, \Diamond \Diamond P(x_0) \leadsto \forall x_1\, \Diamond P(x_1)$ is derived via
fresh-constant instantiation, modal transitivity, cut, constant elimination, and right universal
introduction, and `QRC1Proof.soundness` transports two-step modal satisfaction along `0 → 1 → 2` at
the root world `0` of the strictly growing-domain adequate model `growingChainModel`. -/
theorem growingChainModel_soundness_benchmark :
    let φ : Formula unaryConstSig := .all 0 (.diam (.diam (.atom () ![.var 0])))
    let ψ : Formula unaryConstSig := .all 1 (.diam (.atom () ![.var 1]))
    let g₀ : growingChainModel.Assignment 0 := fun _ ↦ 0
    ¬ growingChainModel.IsConstantDomain ∧
      growingChainModel.IsIrrefl ∧
      QRC1Proof φ ψ ∧
      growingChainModel.Satisfies 0 g₀ φ ∧
      growingChainModel.Satisfies 0 g₀ ψ := by
  intro φ ψ g₀
  have hframe := growingChainRawFrame_irrefl_and_not_constantDomain
  have hderiv : QRC1Proof φ ψ := by
    have hinst :
        QRC1Proof φ
          ((Formula.diam (.diam (.atom () ![.var 0]))).sub (.var 0) (.const ())) :=
      QRC1Proof.all_sub (Formula.freeFor_const (sig := unaryConstSig) _ 0 ())
    have hsub₀ :
        (Formula.diam (.diam (.atom (sig := unaryConstSig) () ![.var 0]))).sub
            (.var 0) (.const ()) =
          .diam (.diam (.atom () ![.const ()])) := by
      simp only [Formula.sub_diam, Formula.sub_atom, Formula.diam.injEq, Formula.atom.injEq,
        heq_eq_eq, true_and]
      funext ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    rw [hsub₀] at hinst
    have hstep : QRC1Proof φ (.diam (.atom () ![.const ()])) :=
      hinst.cut (QRC1Proof.diam_trans _)
    have hsub₁ :
        (Formula.diam (.atom (sig := unaryConstSig) () ![.var 1])).sub (.var 1) (.const ()) =
          .diam (.atom () ![.const ()]) := by
      simp only [Formula.sub_diam, Formula.sub_atom, Formula.diam.injEq, Formula.atom.injEq,
        heq_eq_eq, true_and]
      funext ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    rw [← hsub₁] at hstep
    have h1_not_fv : (1 : VarName) ∉ φ.fv := by
      simp only [φ, Formula.fv_all, Formula.fv_diam, Formula.fv_atom, Finset.mem_erase,
        Finset.mem_biUnion, Finset.mem_univ, true_and, not_and, not_exists]
      intro _ ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    have hc_not_φ : () ∉ φ.consts := by
      simp only [φ, Formula.consts_all, Formula.consts_diam, Formula.consts_atom,
        Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      intro ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    have hc_not_body :
        () ∉ (Formula.diam (.atom (sig := unaryConstSig) () ![.var 1])).consts := by
      simp only [Formula.consts_diam, Formula.consts_atom, Finset.mem_biUnion, Finset.mem_univ,
        true_and, not_exists]
      intro ⟨k, hk⟩
      rcases k with _ | k <;> [simp; omega]
    exact QRC1Proof.const_all_intro_right h1_not_fv hc_not_φ hc_not_body hstep
  have hsatφ : growingChainModel.Satisfies 0 g₀ φ := by
    rw [Model.satisfies_all_iff_forall_update]
    intro d
    have hd : d = 0 := Fin.ext (by have := d.2; omega)
    subst hd
    rw [RawModel.satisfies_diam]
    refine ⟨1, by decide, ?_⟩
    rw [RawModel.satisfies_diam]
    refine ⟨2, by decide, ?_⟩
    rw [RawModel.satisfies_atom]
    simp [growingChainModel, growingChainRawFrame]
  refine ⟨hframe.2, hframe.1, hderiv, hsatφ, hderiv.soundness growingChainModel 0 g₀ hsatφ⟩

end Papers.arxiv_2206_03358
