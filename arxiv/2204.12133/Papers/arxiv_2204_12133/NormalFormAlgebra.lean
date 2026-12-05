module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import PaperLib.ModelTheory.ManySorted.Algebra.Initial
public import Papers.arxiv_2204_12133.Rewriting

/-!
# Normal-Form Algebras and Convergent Equational Rewriting Modulo Axioms

Formalization of Sections 5.1 and 5.2 (through normal-form quotient isomorphisms) of Răzvan
Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`), under
standard Lean axioms: normal-form sub-carriers and normal-form homomorphisms (`NFAlgebra`,
`NFHom`), constructive oriented equational rewriting on arbitrary and initial many-sorted algebras
(`eqStep`, `eqRewRel`, `IsNormalForm`, `IsLocallyConfluent`, `IsConfluent`, `IsTerminating`,
`normalFormOf`, `eqNFAlgebra`, `eqNFHom`), and canonical algebra isomorphisms between initial
equational quotients and normal-form algebras for convergent rewriting both on ground terms and
modulo structural axioms (`termEqNFIsoInitial`, `eqNFIsoInitial`).

## Main declarations

- `Papers.arxiv_2204_12133.NFAlgebra`, `Papers.arxiv_2204_12133.NFAlgebra.toMS`,
  `Papers.arxiv_2204_12133.NFAlgebra.incl`, `Papers.arxiv_2204_12133.NFHom`
- `Papers.arxiv_2204_12133.eqStep`, `Papers.arxiv_2204_12133.eqRewRel`,
  `Papers.arxiv_2204_12133.IsNormalForm`, `Papers.arxiv_2204_12133.IsLocallyConfluent`,
  `Papers.arxiv_2204_12133.IsConfluent`, `Papers.arxiv_2204_12133.IsTerminating`,
  `Papers.arxiv_2204_12133.normalFormOf`, `Papers.arxiv_2204_12133.eqNFAlgebra`,
  `Papers.arxiv_2204_12133.eqNFHom`, `Papers.arxiv_2204_12133.termEqNFIsoInitial`,
  `Papers.arxiv_2204_12133.eqNFIsoInitial`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Sections 5.1–5.2:
  - Section 5.1 (hybrid computing modulo equations, lines 1839–1864 & 1916–1967): `eqStep`,
    `eqRewRel`, `IsNormalForm`, `IsConfluent`, `IsTerminating`, `normalFormOf`, `eqNFAlgebra`,
    `eqNFHom`.
  - Definition (, lines 1995–1999): `NFAlgebra`, `NFHom`.
  - Example (Normal forms of common term rewriting, lines 2001–2012): `termEqNFIsoInitial`.
  - Example (Normal forms of term rewriting modulo axioms, lines 2014–2025): `eqNFIsoInitial`.

## Formalization Notes

See `README.md#formalization-notes` item 6 (counterexamples in
`Papers/arxiv_2204_12133/NormalFormErrata.lean`): Section 5 states `N_E ≅ 0_E` and
`N_{E₁ / E₀} ≅ 0_{E₀ ∪ E₁}` without specifying unconditionality of equations despite the
standing convention (`RewAdj.tex:546-548`); `termEqNFIsoInitial`, `eqNFAlgebra_models_union`, and
`eqNFIsoInitial` explicitly require `e.IsUnconditional`.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-! ### 1. Normal-Form Algebras and Normal-Form Homomorphisms -/

/-- A normal-form algebra `N` inside an ambient many-sorted algebra `B` consists of a sort-indexed
subset `subset u ⊆ B.carrier u` equipped with algebra operations on the subtype family
`fun u ↦ ↥(subset u)` (not necessarily closed under the ambient operations of `B` prior to
normalization). -/
@[ext] structure NFAlgebra {msig : MSASignature.{u}} (B : MSAlgebra.{u, v} msig) :
    Type (max u v) where
  /-- Sort-indexed subset of normal-form elements in `B`. -/
  subset : ∀ u : msig.Sorts, Set (B.carrier u)
  /-- Interpretation of each operation symbol on the normal-form sub-carriers. -/
  op : ∀ {w : List msig.Sorts} {u : msig.Sorts},
    msig.op w u → ArgList (fun t ↦ ↥(subset t)) w → ↥(subset u)

namespace NFAlgebra

/-- Underlying many-sorted algebra on the subtype carriers `fun u ↦ ↥(N.subset u)`. -/
@[reducible] def toMS {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    (N : NFAlgebra B) : MSAlgebra.{u, v} msig where
  carrier u := ↥(N.subset u)
  op := N.op

@[simp] lemma toMS_carrier {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    (N : NFAlgebra B) (u : msig.Sorts) : N.toMS.carrier u = ↥(N.subset u) := rfl

@[simp] lemma toMS_op {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    (N : NFAlgebra B) {w : List msig.Sorts} {u : msig.Sorts} (f : msig.op w u)
    (args : ArgList N.toMS.carrier w) : N.toMS.op f args = N.op f args := rfl

/-- Canonical sort-indexed inclusion of `N.toMS.carrier` into `B.carrier`. -/
def incl {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig} (N : NFAlgebra B)
    (u : msig.Sorts) (n : N.toMS.carrier u) : B.carrier u := n.1

@[simp] lemma incl_apply {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    (N : NFAlgebra B) (u : msig.Sorts) (n : N.toMS.carrier u) : N.incl u n = n.1 := rfl

lemma incl_injective {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    (N : NFAlgebra B) (u : msig.Sorts) : Function.Injective (N.incl u) :=
  Subtype.val_injective

/-- Trivial full normal-form algebra on `B` where every element of `B` is in normal form. -/
protected def id {msig : MSASignature.{u}} (B : MSAlgebra.{u, v} msig) : NFAlgebra B where
  subset _ := Set.univ
  op f args := ⟨B.op f (args.map fun _ x ↦ x.1), trivial⟩

end NFAlgebra

/-- A normal-form homomorphism `β : B → N` is a many-sorted algebra homomorphism `B → N.toMS`
fixing every element of `N` (`β u n.1 = n`). -/
@[ext] structure NFHom {msig : MSASignature.{u}} (B : MSAlgebra.{u, v} msig)
    (N : NFAlgebra B) : Type (max u v) where
  /-- Underlying many-sorted algebra homomorphism `B → N.toMS`. -/
  hom : MSHom B N.toMS
  /-- Pointwise invariance of `N` under `hom`: `hom u n.1 = n` for every `n : N.toMS.carrier u`. -/
  invariant : ∀ (u : msig.Sorts) (n : N.toMS.carrier u), hom u n.1 = n

namespace NFHom

/-- Coercion from an `NFHom B N` to its underlying sort-indexed function family. -/
instance instCoeFun {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig} {N : NFAlgebra B} :
    CoeFun (NFHom B N) (fun _ ↦ ∀ u, B.carrier u → N.toMS.carrier u) :=
  ⟨fun β ↦ β.hom⟩

@[simp] lemma apply_incl {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {N : NFAlgebra B} (β : NFHom B N) (u : msig.Sorts) (n : N.toMS.carrier u) :
    β u n.1 = n :=
  β.invariant u n

/-- Idempotence of a normal-form homomorphism: normalizing `(β u b).1` yields `β u b`. -/
theorem idempotent {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {N : NFAlgebra B} (β : NFHom B N) (u : msig.Sorts) (b : B.carrier u) :
    β u (β u b).1 = β u b :=
  β.apply_incl u (β u b)

/-- Every normal-form homomorphism `β : B → N` is sortwise surjective. -/
theorem surjective {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {N : NFAlgebra B} (β : NFHom B N) (u : msig.Sorts) : Function.Surjective (β u) :=
  fun n ↦ ⟨n.1, β.apply_incl u n⟩

lemma map_op {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig} {N : NFAlgebra B}
    (β : NFHom B N) {w : List msig.Sorts} {u : msig.Sorts} (f : msig.op w u)
    (args : ArgList B.carrier w) :
    β u (B.op f args) = N.op f (args.map β) :=
  β.hom.map_op f args

/-- Whenever `B.op c .nil` belongs to `N.subset u`, `N.op c .nil` coincides with
`⟨B.op c .nil, hc⟩`. -/
theorem op_const_eq {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {N : NFAlgebra B} (β : NFHom B N) {u : msig.Sorts} (c : msig.op [] u)
    (hc : B.op c .nil ∈ N.subset u) :
    N.op c .nil = ⟨B.op c .nil, hc⟩ :=
  (β.hom.map_op c .nil).symm.trans (β.apply_incl u ⟨B.op c .nil, hc⟩)

/-- Trivial identity normal-form homomorphism `B → NFAlgebra.id B`. -/
protected def id {msig : MSASignature.{u}} (B : MSAlgebra.{u, v} msig) :
    NFHom B (NFAlgebra.id B) where
  hom :=
    { toFun := fun _ b ↦ ⟨b, trivial⟩
      map_op' := fun f args ↦ Subtype.ext (congrArg (B.op f)
        ((ArgList.map_comp _ _ args).trans (ArgList.map_id args)).symm) }
  invariant _ _ := rfl

end NFHom

/-! ### 2. Convergent Equational Rewriting and Normal-Form Algebras -/

namespace AlgContext

lemma argList_map_append {S : Type u} {M₁ : S → Type v₁} {M₂ : S → Type v₂}
    (f : ∀ s, M₁ s → M₂ s) :
    ∀ {w₁ w₂ : List S} (xs : ArgList M₁ w₁) (ys : ArgList M₁ w₂),
      (xs.append ys).map f = (xs.map f).append (ys.map f)
  | _, _, .nil, _ => rfl
  | _, _, .cons _ xs, ys => by simp [argList_map_append f xs ys]

/-- Composes outer context `c₂ : AlgContext msig B mid out` with inner context
`c₁ : AlgContext msig B hole mid`. -/
def comp {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {hole mid : msig.Sorts} (c₁ : AlgContext msig B hole mid) :
    ∀ {out : msig.Sorts}, AlgContext msig B mid out → AlgContext msig B hole out
  | _, .hole => c₁
  | _, .step f left sub right => .step f left (c₁.comp sub) right

@[simp] lemma eval_comp {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {hole mid : msig.Sorts} (c₁ : AlgContext msig B hole mid) :
    ∀ {out : msig.Sorts} (c₂ : AlgContext msig B mid out) (b : B.carrier hole),
      (c₁.comp c₂).eval b = c₂.eval (c₁.eval b)
  | _, .hole, _ => rfl
  | _, .step f left sub right, b => by simp [comp, eval_comp c₁ sub b]

/-- Pushes an `AlgContext` forward along a many-sorted algebra homomorphism `h : MSHom B A`. -/
def mapHom {msig : MSASignature.{u}} {B : MSAlgebra.{u, v₁} msig}
    {A : MSAlgebra.{u, v₂} msig} (h : MSHom B A) {hole : msig.Sorts} :
    ∀ {out : msig.Sorts}, AlgContext msig B hole out → AlgContext msig A hole out
  | _, .hole => .hole
  | _, .step f left sub right => .step f (left.map h) (sub.mapHom h) (right.map h)

@[simp] lemma mapHom_eval {msig : MSASignature.{u}} {B : MSAlgebra.{u, v₁} msig}
    {A : MSAlgebra.{u, v₂} msig} (h : MSHom B A) {hole : msig.Sorts} :
    ∀ {out : msig.Sorts} (c : AlgContext msig B hole out) (b : B.carrier hole),
      h out (c.eval b) = (c.mapHom h).eval (h hole b)
  | _, .hole, _ => rfl
  | _, .step f left sub right, b => by simp [mapHom, argList_map_append, mapHom_eval h sub b]

end AlgContext

/-- One-step oriented equational rewriting relation on `B` induced by orienting equations in `E₁`
from left to right inside arbitrary `B`-contexts `AlgContext msig B`. -/
def eqStep {msig : MSASignature.{u}} (E₁ : Set (CondEq msig)) (B : MSAlgebra.{u, v} msig)
    (u : msig.Sorts) (b b' : B.carrier u) : Prop :=
  ∃ (e : CondEq msig) (_ : e ∈ E₁) (θ : ∀ t, e.vars t → B.carrier t)
    (c : AlgContext msig B e.sort u),
    (∀ a ∈ e.premises,
      (B.expandConstants θ).eval a.lhs = (B.expandConstants θ).eval a.rhs) ∧
    b = c.eval ((B.expandConstants θ).eval e.lhs) ∧
    b' = c.eval ((B.expandConstants θ).eval e.rhs)

lemma eqStep_iff {msig : MSASignature.{u}} (E₁ : Set (CondEq msig)) (B : MSAlgebra.{u, v} msig)
    (u : msig.Sorts) (b b' : B.carrier u) :
    eqStep E₁ B u b b' ↔
      ∃ (e : CondEq msig) (_ : e ∈ E₁) (θ : ∀ t, e.vars t → B.carrier t)
        (c : AlgContext msig B e.sort u),
        (∀ a ∈ e.premises,
          (B.expandConstants θ).eval a.lhs = (B.expandConstants θ).eval a.rhs) ∧
        b = c.eval ((B.expandConstants θ).eval e.lhs) ∧
        b' = c.eval ((B.expandConstants θ).eval e.rhs) := Iff.rfl

/-- Reflexive-transitive closure of `eqStep E₁ B u` on sort `u`. -/
def eqRewRel {msig : MSASignature.{u}} (E₁ : Set (CondEq msig)) (B : MSAlgebra.{u, v} msig)
    (u : msig.Sorts) (b b' : B.carrier u) : Prop :=
  Relation.ReflTransGen (eqStep E₁ B u) b b'

lemma eqRewRel_def {msig : MSASignature.{u}} (E₁ : Set (CondEq msig)) (B : MSAlgebra.{u, v} msig)
    (u : msig.Sorts) (b b' : B.carrier u) :
    eqRewRel E₁ B u b b' ↔ Relation.ReflTransGen (eqStep E₁ B u) b b' := Iff.rfl

lemma AlgContext.eqStep_congr {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} {u₁ u₂ : msig.Sorts} (c : AlgContext msig B u₁ u₂)
    {b b' : B.carrier u₁} (h : eqStep E₁ B u₁ b b') :
    eqStep E₁ B u₂ (c.eval b) (c.eval b') := by
  rcases h with ⟨e, he, θ, c₀, hprem, hb, hb'⟩
  exact ⟨e, he, θ, c₀.comp c, hprem,
    (congrArg c.eval hb).trans (c₀.eval_comp c _).symm,
    (congrArg c.eval hb').trans (c₀.eval_comp c _).symm⟩

/-- Context closure of `eqRewRel E₁ B` under `AlgContext`. -/
theorem AlgContext.eqRewRel_congr {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} {u₁ u₂ : msig.Sorts} (c : AlgContext msig B u₁ u₂)
    {b b' : B.carrier u₁} (h : eqRewRel E₁ B u₁ b b') :
    eqRewRel E₁ B u₂ (c.eval b) (c.eval b') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (c.eqStep_congr hstep)

/-- An element `b : B.carrier u` is in `E₁`-normal form if it has no `eqStep E₁ B u`-reducts. -/
def IsNormalForm {msig : MSASignature.{u}} (E₁ : Set (CondEq msig)) (B : MSAlgebra.{u, v} msig)
    (u : msig.Sorts) (b : B.carrier u) : Prop :=
  Relation.IsNormalForm (eqStep E₁ B u) b

@[simp] lemma isNormalForm_iff {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) (u : msig.Sorts) (b : B.carrier u) :
    IsNormalForm E₁ B u b ↔ ∀ b', ¬ eqStep E₁ B u b b' := Iff.rfl

/-- Sortwise local confluence of `eqStep E₁ B`. -/
def IsLocallyConfluent {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) : Prop :=
  ∀ u : msig.Sorts, Relation.IsLocallyConfluent (eqStep E₁ B u)

lemma isLocallyConfluent_iff {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) :
    IsLocallyConfluent E₁ B ↔
      ∀ u (a b c : B.carrier u), eqStep E₁ B u a b → eqStep E₁ B u a c →
        ∃ d, eqRewRel E₁ B u b d ∧ eqRewRel E₁ B u c d := Iff.rfl

/-- Sortwise global confluence of `eqStep E₁ B`. -/
def IsConfluent {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) : Prop :=
  ∀ u : msig.Sorts, Relation.IsConfluent (eqStep E₁ B u)

lemma isConfluent_iff {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) :
    IsConfluent E₁ B ↔
      ∀ u (a b c : B.carrier u), eqRewRel E₁ B u a b → eqRewRel E₁ B u a c →
        ∃ d, eqRewRel E₁ B u b d ∧ eqRewRel E₁ B u c d := Iff.rfl

/-- Sortwise strong normalization (termination) of `eqStep E₁ B`. -/
def IsTerminating {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) : Prop :=
  ∀ u : msig.Sorts, Relation.IsTerminating (eqStep E₁ B u)

lemma isTerminating_iff {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) :
    IsTerminating E₁ B ↔ ∀ u : msig.Sorts, WellFounded (fun y x ↦ eqStep E₁ B u x y) := Iff.rfl

/-- Sortwise Newman's Lemma: termination and local confluence of `eqStep E₁ B` imply global
confluence. -/
theorem IsTerminating.isConfluent_of_isLocallyConfluent {msig : MSASignature.{u}}
    {E₁ : Set (CondEq msig)} {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B)
    (hLoc : IsLocallyConfluent E₁ B) : IsConfluent E₁ B :=
  fun u ↦ Relation.isConfluent_of_isTerminating_of_isLocallyConfluent (hTerm u) (hLoc u)

/-- Canonical normal form of `b : B.carrier u` under a terminating system `eqStep E₁ B`. -/
noncomputable def normalFormOf {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) (u : msig.Sorts) (b : B.carrier u) :
    { n : B.carrier u // IsNormalForm E₁ B u n } :=
  ⟨(hTerm u).normalForm b, ((hTerm u).hasNormalForm_normalForm b).2⟩

/-- Every element `b` reduces via `eqRewRel E₁ B u` to `(normalFormOf hTerm u b).1`. -/
theorem normalFormOf_spec {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) (u : msig.Sorts) (b : B.carrier u) :
    eqRewRel E₁ B u b (normalFormOf hTerm u b).1 :=
  ((hTerm u).hasNormalForm_normalForm b).1

/-- Any element already in normal form equals its `normalFormOf` image. -/
theorem normalFormOf_eq_self {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) {u : msig.Sorts}
    {n : B.carrier u} (hn : IsNormalForm E₁ B u n) :
    normalFormOf hTerm u n = ⟨n, hn⟩ :=
  Subtype.ext (Relation.eq_of_isNormalForm_of_reflTransGen hn (normalFormOf_spec hTerm u n)).symm

/-- Under confluence and termination, any normal form reachable from `b` equals
`normalFormOf hTerm u b`. -/
theorem normalFormOf_unique {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hConf : IsConfluent E₁ B) (hTerm : IsTerminating E₁ B)
    {u : msig.Sorts} {b n : B.carrier u} (hred : eqRewRel E₁ B u b n)
    (hn : IsNormalForm E₁ B u n) :
    normalFormOf hTerm u b = ⟨n, hn⟩ :=
  Subtype.ext (Relation.normalForm_unique_of_isConfluent (hConf u)
    ((hTerm u).hasNormalForm_normalForm b) ⟨hred, hn⟩)

/-- Under confluence and termination, two elements have equal normal forms iff they are
convertible under `Relation.EqvGen (eqStep E₁ B u)`. -/
theorem normalFormOf_eq_iff {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hConf : IsConfluent E₁ B) (hTerm : IsTerminating E₁ B)
    {u : msig.Sorts} {b₁ b₂ : B.carrier u} :
    normalFormOf hTerm u b₁ = normalFormOf hTerm u b₂ ↔
      Relation.EqvGen (eqStep E₁ B u) b₁ b₂ :=
  Subtype.ext_iff.trans ((hTerm u).eqvGen_iff_normalForm_eq (hConf u)).symm

lemma eq_heq_cons {S : Type u} {M : S → Type v} {a : S} {w₁ w₂ : List S}
    (hw : w₁ = w₂) (x : M a) {xs : ArgList M w₁} {ys : ArgList M w₂}
    (h : HEq xs ys) : HEq (ArgList.cons x xs) (ArgList.cons x ys) := by
  subst hw; cases eq_of_heq h; rfl

lemma eq_op_of_heq {msig : MSASignature.{u}} {B : MSAlgebra.{u, v} msig}
    {w₁ w₂ : List msig.Sorts} {u : msig.Sorts} (hw : w₁ = w₂)
    {f₁ : msig.op w₁ u} {f₂ : msig.op w₂ u} (hf : HEq f₁ f₂)
    {xs₁ : ArgList B.carrier w₁} {xs₂ : ArgList B.carrier w₂} (hx : HEq xs₁ xs₂) :
    B.op f₁ xs₁ = B.op f₂ xs₂ := by
  subst hw; cases eq_of_heq hf; cases eq_of_heq hx; rfl

lemma eq_append_snoc_heq {S : Type u} {M : S → Type v} {u : S} {w₂ : List S}
    (z : M u) (zs : ArgList M w₂) :
    ∀ {w₁ : List S} (left : ArgList M w₁),
      HEq (left.append (.cons z zs)) ((left.append (.cons z .nil)).append zs)
  | [], .nil => HEq.rfl
  | _ :: w₁, .cons a as => by
      simp only [ArgList.cons_append]
      exact eq_heq_cons (List.append_assoc w₁ [u] w₂).symm a (eq_append_snoc_heq z zs as)

private lemma eqRewRel_op_congr_aux {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    (B : MSAlgebra.{u, v} msig) {u : msig.Sorts} :
    ∀ {w₁ w₂ : List msig.Sorts} (f : msig.op (w₁ ++ w₂) u)
      (left : ArgList B.carrier w₁) {xs ys : ArgList B.carrier w₂},
      ArgList.All₂ (eqRewRel E₁ B) xs ys →
      eqRewRel E₁ B u (B.op f (left.append xs)) (B.op f (left.append ys))
  | _, [], _, _, .nil, .nil, _ => .refl
  | w₁, t :: w₂, f, left, .cons x xs, .cons y ys, .cons hxy hrest => by
      let f' : msig.op ((w₁ ++ [t]) ++ w₂) u :=
        cast (congrArg (fun w ↦ msig.op w u) (List.append_assoc w₁ [t] w₂).symm) f
      have hcast : ∀ (zs : ArgList B.carrier w₂) (z : B.carrier t),
          B.op f (left.append (.cons z zs)) =
            B.op f' ((left.append (.cons z .nil)).append zs) := fun zs z ↦
        eq_op_of_heq (List.append_assoc w₁ [t] w₂).symm (cast_heq _ f).symm
          (eq_append_snoc_heq z zs left)
      let ctx : AlgContext msig B t u := .step f left .hole xs
      have h1 := ctx.eqRewRel_congr hxy
      have h2 : eqRewRel E₁ B u
          (B.op f (left.append (.cons y xs))) (B.op f (left.append (.cons y ys))) := by
        rw [hcast xs y, hcast ys y]
        exact eqRewRel_op_congr_aux E₁ B f' (left.append (.cons y .nil)) hrest
      exact h1.trans h2

/-- Pointwise argument congruence of `eqRewRel E₁ B` on operation applications. -/
theorem eqRewRel_op_congr {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} {w : List msig.Sorts} {u : msig.Sorts} (f : msig.op w u)
    {xs ys : ArgList B.carrier w} (h : ArgList.All₂ (eqRewRel E₁ B) xs ys) :
    eqRewRel E₁ B u (B.op f xs) (B.op f ys) :=
  eqRewRel_op_congr_aux E₁ B (w₁ := []) (w₂ := w) f .nil h

/-- Normal-form algebra `N_{E₁ / B}` of a terminating equational rewrite system `E₁` on `B`. -/
noncomputable def eqNFAlgebra {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) : NFAlgebra B where
  subset u := { b : B.carrier u | IsNormalForm E₁ B u b }
  op {_ u} f args := normalFormOf hTerm u (B.op f (args.map fun _ n ↦ n.1))

@[simp] lemma eqNFAlgebra_subset {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) (u : msig.Sorts)
    (b : B.carrier u) : b ∈ (eqNFAlgebra E₁ hTerm).subset u ↔ IsNormalForm E₁ B u b := Iff.rfl

@[simp] lemma eqNFAlgebra_op {msig : MSASignature.{u}} (E₁ : Set (CondEq msig))
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) {w : List msig.Sorts}
    {u : msig.Sorts} (f : msig.op w u)
    (args : ArgList (eqNFAlgebra E₁ hTerm).toMS.carrier w) :
    (eqNFAlgebra E₁ hTerm).op f args =
      normalFormOf hTerm u (B.op f (args.map fun _ n ↦ n.1)) := rfl

private lemma all₂_normalFormOf_spec {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hTerm : IsTerminating E₁ B) :
    ∀ {w : List msig.Sorts} (args : ArgList B.carrier w),
      ArgList.All₂ (eqRewRel E₁ B) args (args.map fun t x ↦ (normalFormOf hTerm t x).1)
  | _, .nil => .nil
  | _, .cons x xs => .cons (normalFormOf_spec hTerm _ x) (all₂_normalFormOf_spec hTerm xs)

/-- Canonical normal-form homomorphism `B → eqNFAlgebra E₁ hTerm` mapping each element to its
unique `E₁`-normal form when `eqStep E₁ B` is confluent and terminating. -/
noncomputable def eqNFHom {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hConf : IsConfluent E₁ B) (hTerm : IsTerminating E₁ B) :
    NFHom B (eqNFAlgebra E₁ hTerm) where
  hom :=
    { toFun := fun u b ↦ normalFormOf hTerm u b
      map_op' := fun {w u} f args ↦ by
        let args' : ArgList B.carrier w := args.map fun t x ↦ (normalFormOf hTerm t x).1
        have h1 : eqRewRel E₁ B u (B.op f args) (B.op f args') :=
          eqRewRel_op_congr f (all₂_normalFormOf_spec hTerm args)
        have h2 : eqRewRel E₁ B u (B.op f args') (normalFormOf hTerm u (B.op f args')).1 :=
          normalFormOf_spec hTerm u (B.op f args')
        have huniq := normalFormOf_unique hConf hTerm (h1.trans h2)
          (normalFormOf hTerm u (B.op f args')).2
        refine Subtype.ext ((congrArg Subtype.val huniq).trans ?_)
        change (normalFormOf hTerm u (B.op f args')).1 =
          (normalFormOf hTerm u
            (B.op f ((args.map fun t b ↦ normalFormOf hTerm t b).map fun _ n ↦ n.1))).1
        rw [ArgList.map_comp] }
  invariant u n := normalFormOf_eq_self hTerm n.2

@[simp] lemma eqNFHom_apply {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hConf : IsConfluent E₁ B) (hTerm : IsTerminating E₁ B)
    (u : msig.Sorts) (b : B.carrier u) :
    eqNFHom hConf hTerm u b = normalFormOf hTerm u b := rfl

/-- Any homomorphism `f : MSHom B A` into a model `A` of `E₁` identifies `eqRewRel E₁ B`-related
elements. -/
theorem eqRewRel_map_eq_of_models {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v₁} msig} {A : MSAlgebra.{u, v₂} msig} (hA : ∀ e ∈ E₁, e.HoldsIn A)
    (f : MSHom B A) {u : msig.Sorts} {b b' : B.carrier u} (h : eqRewRel E₁ B u b b') :
    f u b = f u b' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep with ⟨e, he, θ, c, hprem, rfl, rfl⟩
      let lhsB : B.carrier e.sort := (B.expandConstants θ).eval e.lhs
      let rhsB : B.carrier e.sort := (B.expandConstants θ).eval e.rhs
      change f u (c.eval lhsB) = f u (c.eval rhsB)
      rw [c.mapHom_eval f lhsB, c.mapHom_eval f rhsB]
      congr 1
      let θA : ∀ t, e.vars t → A.carrier t := fun t x ↦ f t (θ t x)
      have hpres : ∀ {t} (g : GroundTerm (msig.addConstants e.vars) t),
          (A.expandConstants θA).eval g = f t ((B.expandConstants θ).eval g) :=
        fun g ↦ ((f.expandConstants θ).term_pres g).symm
      change f e.sort ((B.expandConstants θ).eval e.lhs) =
        f e.sort ((B.expandConstants θ).eval e.rhs)
      erw [← hpres e.lhs, ← hpres e.rhs]
      refine hA e he θA fun a ha ↦ ?_
      erw [hpres a.lhs, hpres a.rhs, hprem a ha]

/-- Surjective homomorphisms preserve satisfaction of unconditional equations. -/
theorem holdsIn_of_surjective_hom {msig : MSASignature.{u}} {B : MSAlgebra.{u, v₁} msig}
    {A : MSAlgebra.{u, v₂} msig} (f : MSHom B A) (hsurj : ∀ u, Function.Surjective (f u))
    {e : CondEq msig} (hUncond : e.IsUnconditional) (hB : e.HoldsIn B) : e.HoldsIn A := by
  classical
  intro θA _
  choose θB hθB using fun t (x : e.vars t) ↦ hsurj t (θA t x)
  have hθeq : (fun t x ↦ f t (θB t x)) = θA := funext fun t ↦ funext fun x ↦ hθB t x
  have hpres : ∀ {t} (g : GroundTerm (msig.addConstants e.vars) t),
      (A.expandConstants θA).eval g = f t ((B.expandConstants θB).eval g) := by
    intro t g; rw [← hθeq]; exact ((f.expandConstants θB).term_pres g).symm
  erw [hpres e.lhs, hpres e.rhs]
  congr 1
  refine hB θB fun a ha ↦ ?_
  rw [(CondEq.isUnconditional_iff e).mp hUncond] at ha; cases ha

/-- When `eqStep E₁ B` is confluent and terminating, `(eqNFAlgebra E₁ hTerm).toMS` models every
unconditional equation in `E₁`. -/
theorem eqNFAlgebra_models_of_isUnconditional {msig : MSASignature.{u}} {E₁ : Set (CondEq msig)}
    {B : MSAlgebra.{u, v} msig} (hConf : IsConfluent E₁ B) (hTerm : IsTerminating E₁ B)
    {e : CondEq msig} (he : e ∈ E₁) (hUncond : e.IsUnconditional) :
    e.HoldsIn (eqNFAlgebra E₁ hTerm).toMS := by
  let β := eqNFHom hConf hTerm
  intro θN _
  let θB : ∀ t, e.vars t → B.carrier t := fun t x ↦ (θN t x).1
  have hθ : (fun t x ↦ β.hom t (θB t x)) = θN :=
    funext fun t ↦ funext fun x ↦ β.apply_incl t (θN t x)
  have hpres : ∀ {t} (g : GroundTerm (msig.addConstants e.vars) t),
      ((eqNFAlgebra E₁ hTerm).toMS.expandConstants θN).eval g =
        β.hom t ((B.expandConstants θB).eval g) := by
    intro t g; rw [← hθ]; exact ((β.hom.expandConstants θB).term_pres g).symm
  erw [hpres e.lhs, hpres e.rhs]
  change normalFormOf hTerm e.sort ((B.expandConstants θB).eval e.lhs) =
    normalFormOf hTerm e.sort ((B.expandConstants θB).eval e.rhs)
  refine (normalFormOf_eq_iff hConf hTerm).mpr (.rel _ _ ⟨e, he, θB, .hole, fun a ha ↦ ?_,
    rfl, rfl⟩)
  rw [(CondEq.isUnconditional_iff e).mp hUncond] at ha; cases ha

/-- Canonical isomorphism `initialAlgebra E ≅ (eqNFAlgebra E hTerm).toMS` for convergent
unconditional term rewriting on `termAlgebra msig`. -/
noncomputable def termEqNFIsoInitial {msig : MSASignature.{u}} {E : Set (CondEq msig)}
    (hE : ∀ e ∈ E, e.IsUnconditional)
    (hConf : IsConfluent E (termAlgebra msig))
    (hTerm : IsTerminating E (termAlgebra msig)) :
    MSIso (initialAlgebra E) (eqNFAlgebra E hTerm).toMS :=
  let N := eqNFAlgebra E hTerm
  let β := eqNFHom hConf hTerm
  let q := initialAlgebra.quotHom E
  have hMod : ∀ e ∈ E, e.HoldsIn N.toMS :=
    fun e he ↦ eqNFAlgebra_models_of_isUnconditional hConf hTerm he (hE e he)
  let fwd : MSHom (initialAlgebra E) N.toMS := initialAlgebra.lift E hMod
  have hq_nf : ∀ u (t : (termAlgebra msig).carrier u), q u (normalFormOf hTerm u t).1 = q u t :=
    fun u t ↦ (eqRewRel_map_eq_of_models (initialAlgebra_models_condEq E) q
      (normalFormOf_spec hTerm u t)).symm
  let bwd : MSHom N.toMS (initialAlgebra E) :=
    { toFun := fun u n ↦ q u n.1
      map_op' := fun f args ↦
        (hq_nf _ _).trans ((q.map_op f _).trans (congrArg ((initialAlgebra E).op f)
          (ArgList.map_comp _ _ args))) }
  have hcomp_q : fwd.comp q = β.hom := by
    obtain ⟨uT⟩ := isInitial_termAlgebra.{u, u} msig N.toMS
    exact (uT.uniq (fwd.comp q)).trans (uT.uniq β.hom).symm
  { hom := fwd
    inv := bwd
    hom_inv_id := by
      obtain ⟨uI⟩ := initialAlgebra.uniqueHom E (initialAlgebra_models_condEq E)
      exact (uI.uniq (bwd.comp fwd)).trans (uI.uniq (MSHom.id (initialAlgebra E))).symm
    inv_hom_id := MSHom.ext (funext fun u ↦ funext fun n ↦ by
      change (fwd.comp q) u n.1 = n
      rw [hcomp_q]; exact β.apply_incl u n) }

/-- For unconditional theories `E₀` and `E₁` such that `E₁` is confluent and terminating on
`initialAlgebra E₀`, `(eqNFAlgebra E₁ hTerm).toMS` models `E₀ ∪ E₁`. -/
theorem eqNFAlgebra_models_union {msig : MSASignature.{u}} {E₀ E₁ : Set (CondEq msig)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    ∀ e ∈ E₀ ∪ E₁, e.HoldsIn (eqNFAlgebra E₁ hTerm).toMS := by
  rintro e (he₀ | he₁)
  · exact holdsIn_of_surjective_hom (eqNFHom hConf hTerm).hom
      (eqNFHom hConf hTerm).surjective (hE₀ e he₀) (initialAlgebra_models_condEq E₀ e he₀)
  · exact eqNFAlgebra_models_of_isUnconditional hConf hTerm he₁ (hE₁ e he₁)

/-- Canonical quotient homomorphism `initialAlgebra E₀ → initialAlgebra (E₀ ∪ E₁)`. -/
def initialQuotUnionHom {msig : MSASignature.{u}} (E₀ E₁ : Set (CondEq msig)) :
    MSHom (initialAlgebra E₀) (initialAlgebra (E₀ ∪ E₁)) :=
  initialAlgebra.lift E₀ fun e he ↦ initialAlgebra_models_condEq (E₀ ∪ E₁) e (Or.inl he)

@[simp] lemma initialQuotUnionHom_mk {msig : MSASignature.{u}} (E₀ E₁ : Set (CondEq msig))
    {u : msig.Sorts} (t : GroundTerm msig u) :
    initialQuotUnionHom E₀ E₁ u (Quot.mk (EqCon E₀ u) t) = Quot.mk (EqCon (E₀ ∪ E₁) u) t :=
  initialAlgebra_eval_eq (E₀ ∪ E₁) t

/-- Canonical isomorphism `initialAlgebra (E₀ ∪ E₁) ≅ (eqNFAlgebra E₁ hTerm).toMS` between the
initial algebra of `E₀ ∪ E₁` and the normal-form algebra `N_{E₁ / E₀}` of convergent rewriting
modulo `E₀`. -/
noncomputable def eqNFIsoInitial {msig : MSASignature.{u}} {E₀ E₁ : Set (CondEq msig)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    MSIso (initialAlgebra (E₀ ∪ E₁)) (eqNFAlgebra E₁ hTerm).toMS :=
  let N := eqNFAlgebra E₁ hTerm
  let β := eqNFHom hConf hTerm
  let q := initialQuotUnionHom E₀ E₁
  have hMod := eqNFAlgebra_models_union hE₀ hE₁ hConf hTerm
  let fwd : MSHom (initialAlgebra (E₀ ∪ E₁)) N.toMS := initialAlgebra.lift (E₀ ∪ E₁) hMod
  have hModE₁ : ∀ e ∈ E₁, e.HoldsIn (initialAlgebra (E₀ ∪ E₁)) :=
    fun e he ↦ initialAlgebra_models_condEq (E₀ ∪ E₁) e (Or.inr he)
  have hq_nf : ∀ u (b : (initialAlgebra E₀).carrier u), q u (normalFormOf hTerm u b).1 = q u b :=
    fun u b ↦ (eqRewRel_map_eq_of_models hModE₁ q (normalFormOf_spec hTerm u b)).symm
  let bwd : MSHom N.toMS (initialAlgebra (E₀ ∪ E₁)) :=
    { toFun := fun u n ↦ q u n.1
      map_op' := fun f args ↦
        (hq_nf _ _).trans ((q.map_op f _).trans (congrArg ((initialAlgebra (E₀ ∪ E₁)).op f)
          (ArgList.map_comp _ _ args))) }
  have hcomp_q : fwd.comp q = β.hom := by
    obtain ⟨uI₀⟩ := initialAlgebra.uniqueHom E₀ (fun e he ↦ hMod e (Or.inl he))
    exact (uI₀.uniq (fwd.comp q)).trans (uI₀.uniq β.hom).symm
  { hom := fwd
    inv := bwd
    hom_inv_id := by
      obtain ⟨uI⟩ := initialAlgebra.uniqueHom (E₀ ∪ E₁) (initialAlgebra_models_condEq (E₀ ∪ E₁))
      exact (uI.uniq (bwd.comp fwd)).trans (uI.uniq (MSHom.id (initialAlgebra (E₀ ∪ E₁)))).symm
    inv_hom_id := MSHom.ext (funext fun u ↦ funext fun n ↦ by
      change (fwd.comp q) u n.1 = n
      rw [hcomp_q]; exact β.apply_incl u n) }

/-- The forward isomorphism of `eqNFIsoInitial` composed with `initialQuotUnionHom E₀ E₁` equals
`(eqNFHom hConf hTerm).hom`. -/
@[simp] theorem eqNFIsoInitial_hom_comp_quot {msig : MSASignature.{u}} {E₀ E₁ : Set (CondEq msig)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    (eqNFIsoInitial hE₀ hE₁ hConf hTerm).hom.comp (initialQuotUnionHom E₀ E₁) =
      (eqNFHom hConf hTerm).hom := by
  have hMod := eqNFAlgebra_models_union hE₀ hE₁ hConf hTerm
  obtain ⟨uI₀⟩ := initialAlgebra.uniqueHom E₀ (fun e he ↦ hMod e (Or.inl he))
  exact (uI₀.uniq _).trans (uI₀.uniq _).symm

@[simp] lemma eqNFIsoInitial_inv_apply {msig : MSASignature.{u}} {E₀ E₁ : Set (CondEq msig)}
    (hE₀ : ∀ e ∈ E₀, e.IsUnconditional) (hE₁ : ∀ e ∈ E₁, e.IsUnconditional)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) (u : msig.Sorts)
    (n : (eqNFAlgebra E₁ hTerm).toMS.carrier u) :
    (eqNFIsoInitial hE₀ hE₁ hConf hTerm).inv u n = initialQuotUnionHom E₀ E₁ u n.1 := rfl


end Papers.arxiv_2204_12133
