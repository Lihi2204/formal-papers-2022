module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Runge, Tabea Bordis, Alex Potanin,
   Thomas Thüm, Ina Schaefer, "Flexible Correct-by-Construction Programming", arXiv:2211.15261,
   https://arxiv.org/abs/2211.15261v2, DOI: https://doi.org/10.46298/lmcs-19(2:16)2023. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Forall2
public import Mathlib.Data.List.Nodup
public import Papers.arxiv_2211_15261.TraitSyntaxAndTyping

/-!
# TraitCbC Flattening Semantics and Soundness Proofs

Formalizes Sections 4.2.4--4.2.5 (`def:allmeth`--`def:bodyabs`, `f:flattening`, `lemma:flattening`,
`lemma:makeAbstract`, `theorem:soundness`, and `theorem:cbcsound`) of Runge, Bordis, Potanin,
Thüm, and Schaefer (*Flexible Correct-by-Construction Programming*, `arXiv:2211.15261`,
LMCS 19(2:16), 2023).

## Main declarations

- `Papers.arxiv_2211_15261.allMeth`, `Papers.arxiv_2211_15261.makeBodyAbstract`: auxiliary
  flattening helpers (`def:allmeth`, `def:bodyabs`).
- `Papers.arxiv_2211_15261.ComposeMethod`, `Papers.arxiv_2211_15261.ComposeMethods`,
  `Papers.arxiv_2211_15261.ComposeBody`: symmetric trait composition (`def:mplus`, `def:msplus`,
  `def:bodyplus`) with Liskov contract refinement checks.
- `Papers.arxiv_2211_15261.FlattensExpr`, `Papers.arxiv_2211_15261.FlattensDecl`,
  `Papers.arxiv_2211_15261.FlattensProg`: big-step flattening rules (`FlatTop`, `DFlat`, `BFlat`,
  `tFlat`, `+Flat`, `AbsFlat` in `f:flattening`).
- `Papers.arxiv_2211_15261.composeMethod_det`, `Papers.arxiv_2211_15261.composeBody_det`,
  `Papers.arxiv_2211_15261.flattensExpr_det`, `Papers.arxiv_2211_15261.flattensDecl_det`,
  `Papers.arxiv_2211_15261.flattensProg_det`: uniqueness/determinism of trait composition and
  flattening.
- `Papers.arxiv_2211_15261.composition_correct`, `Papers.arxiv_2211_15261.makeAbstract_correct`:
  composition and `makeAbstract` preservation lemmas (`lemma:flattening`, `lemma:makeAbstract`).
- `Papers.arxiv_2211_15261.general_soundness`, `Papers.arxiv_2211_15261.cbcProcessDecls`,
  `Papers.arxiv_2211_15261.sound_cbc_process`: general soundness of flattening
  (`theorem:soundness`) and end-to-end soundness of the `TraitCbC` incremental construction
  process (`theorem:cbcsound`).
-/

@[expose] public section

namespace Papers.arxiv_2211_15261

universe u

section FlatteningDefinitions

/-- Collects all abstract declarations of method `m` from a list of bodies `bodies`
(`def:allmeth`: `allMeth(m, Bodys) = {MH; | Body ∈ Bodys, Body(m) = MH;}`). -/
def allMeth {Formula : Type u} (m : MethodName) (bodies : List (TraitBody Formula)) :
    List (MethodDecl Formula) :=
  bodies.filterMap (fun b ↦
    match b.lookupMethod? m with
    | some d => if d.body.isNone then some d.toAbstract else none
    | none => none)

/-- Makes method `m` abstract inside `b` (`def:bodyabs`: `Body[makeAbstract m]`), returning
`none` if `m` is not declared in `b`. -/
def makeBodyAbstract {Formula : Type u} (b : TraitBody Formula) (m : MethodName) :
    Option (TraitBody Formula) :=
  if b.methods.any (fun d ↦ d.header.name == m) then
    some
      { isInterface := b.isInterface
        interfaces := b.interfaces
        methods := b.methods.map (fun d ↦ if d.header.name == m then d.toAbstract else d) }
  else
    none

/-- Method-level symmetric composition `M₁ + M₂ = M` (`def:mplus`):
- A concrete method and an abstract method compose to the concrete method when the concrete
  contract refines the abstract contract (`Pre(S') ⊨ Pre(S)` and `Post(S) ⊨ Post(S')`).
- Two abstract methods compose to whichever has the stronger specification, breaking ties in favor
  of the left operand.
- Two concrete methods have no composition (conflict). -/
inductive ComposeMethod {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) :
    MethodDecl Formula → MethodDecl Formula → MethodDecl Formula → Prop where
  /-- Concrete left + abstract right: keeps left when left refines right. -/
  | concreteLeft (mh₁ mh₂ : MethodHeader Formula) (e : TraitExprSyntax) :
      RefinesMethod Ds { header := mh₂, body := none } { header := mh₁, body := some e } →
      ComposeMethod Ds { header := mh₁, body := some e } { header := mh₂, body := none }
        { header := mh₁, body := some e }
  /-- Abstract left + concrete right: keeps right when right refines left. -/
  | concreteRight (mh₁ mh₂ : MethodHeader Formula) (e : TraitExprSyntax) :
      RefinesMethod Ds { header := mh₁, body := none } { header := mh₂, body := some e } →
      ComposeMethod Ds { header := mh₁, body := none } { header := mh₂, body := some e }
        { header := mh₂, body := some e }
  /-- Abstract left + abstract right where left refines right: keeps left. -/
  | absLeft (mh₁ mh₂ : MethodHeader Formula) :
      RefinesMethod Ds { header := mh₂, body := none } { header := mh₁, body := none } →
      ComposeMethod Ds { header := mh₁, body := none } { header := mh₂, body := none }
        { header := mh₁, body := none }
  /-- Abstract left + abstract right where right strictly refines left: keeps right. -/
  | absRight (mh₁ mh₂ : MethodHeader Formula) :
      RefinesMethod Ds { header := mh₁, body := none } { header := mh₂, body := none } →
      ¬ RefinesMethod Ds { header := mh₂, body := none } { header := mh₁, body := none } →
      ComposeMethod Ds { header := mh₁, body := none } { header := mh₂, body := none }
        { header := mh₂, body := none }

/-- Methods-list symmetric composition `Ms₁ + Ms₂ = Ms` (`def:msplus`). -/
inductive ComposeMethods {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) :
    List (MethodDecl Formula) → List (MethodDecl Formula) → List (MethodDecl Formula) →
    Prop where
  /-- Empty left method list yields right list (`∅ + Ms = Ms`). -/
  | nil (ms₂ : List (MethodDecl Formula)) :
      ComposeMethods Ds [] ms₂ ms₂
  /-- Method `m₁` occurring only in left list is kept directly. -/
  | consOnly (m₁ : MethodDecl Formula) (ms₁ ms₂ ms : List (MethodDecl Formula)) :
      m₁.header.name ∉ ms₂.map (fun d ↦ d.header.name) →
      ComposeMethods Ds ms₁ ms₂ ms →
      ComposeMethods Ds (m₁ :: ms₁) ms₂ (m₁ :: ms)
  /-- Method `m₁` occurring in both lists is composed via `ComposeMethod`. -/
  | consShared (m₁ m₂ m : MethodDecl Formula) (ms₁ ms₂ ms : List (MethodDecl Formula)) :
      ms₂.find? (fun d ↦ d.header.name == m₁.header.name) = some m₂ →
      ComposeMethod Ds m₁ m₂ m →
      ComposeMethods Ds ms₁ (ms₂.filter (fun d ↦ d.header.name != m₁.header.name)) ms →
      ComposeMethods Ds (m₁ :: ms₁) ms₂ (m :: ms)

/-- Body-level symmetric composition `Body₁ + Body₂ = Body` (`def:bodyplus`): unites implemented
interfaces and composes method declarations via `ComposeMethods`. -/
@[ext]
structure ComposeBody {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) (b₁ b₂ b : TraitBody Formula) : Prop where
  /-- Interface flags match across composed bodies. -/
  ifaceFlag_eq : b.isInterface = b₁.isInterface ∧ b₁.isInterface = b₂.isInterface
  /-- Implemented interfaces are the deduplicated union of `b₁.interfaces` and `b₂.interfaces`. -/
  interfaces_eq : b.interfaces = b₁.interfaces ++ b₂.interfaces.filter (· ∉ b₁.interfaces)
  /-- Methods are composed via `ComposeMethods`. -/
  methods_comp : ComposeMethods Ds b₁.methods b₂.methods b.methods

/-- Folds a non-empty list of abstract interface method declarations via `ComposeMethod`
(`Σ allMeth(Ds, Cs, m)` in `BFlat`). -/
inductive ComposeMethodList {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) :
    List (MethodDecl Formula) → MethodDecl Formula → Prop where
  /-- Single interface method declaration reduces to itself. -/
  | singleton (d : MethodDecl Formula) :
      ComposeMethodList Ds [d] d
  /-- Multiple interface method declarations compose pairwise via `ComposeMethod`. -/
  | cons (d₁ d₂ d₂' d : MethodDecl Formula) (ds : List (MethodDecl Formula)) :
      ComposeMethodList Ds (d₂ :: ds) d₂' →
      ComposeMethod Ds d₁ d₂' d →
      ComposeMethodList Ds (d₁ :: d₂ :: ds) d

/-- Pairwise interface-body lookup and method import relation for `BFlat`: looks up all
implemented interface bodies `ifaceBodies` for `b.interfaces`, imports all missing interface
methods via `ComposeMethodList Ds (allMeth m ifaceBodies) imp`, and checks that every method
already declared in `b` refines every corresponding interface method in `ifaceBodies`. -/
structure ImportsInterfaces {Formula : Type u} [AssertionEntails Formula]
    (Ds : DeclTable Formula) (b : TraitBody Formula) (imported : List (MethodDecl Formula)) :
    Type u where
  /-- Looked-up bodies for `b.interfaces` in `Ds`. -/
  ifaceBodies : List (TraitBody Formula)
  /-- Pointwise correspondence between `b.interfaces` and `ifaceBodies`. -/
  ifaceBodies_spec : List.Forall₂
    (fun C ib ↦ Ds.lookupBody? (Sum.inr C) = some ib ∧ ib.isInterface = true)
    b.interfaces ifaceBodies
  /-- Every method present in both `b` and an implemented interface refines the interface spec. -/
  declared_refines_ifaces : ∀ d ∈ b.methods, ∀ ib ∈ ifaceBodies, ∀ d_i,
    ib.lookupMethod? d.header.name = some d_i → RefinesMethod Ds d_i d
  /-- Missing interface method names imported into `b'`. -/
  missingNames : List MethodName
  /-- Exact list of interface method names not already declared in `b`. -/
  missingNames_eq :
    missingNames = ((ifaceBodies.flatMap TraitBody.dom).dedup).filter (fun m ↦ m ∉ b.dom)
  /-- Pointwise composition of `allMeth m ifaceBodies` for each `m ∈ missingNames`. -/
  imported_spec : List.Forall₂
    (fun m imp ↦ ComposeMethodList Ds (allMeth m ifaceBodies) imp)
    missingNames imported

/-- Big-step trait-expression flattening judgment `Ds; Name ⊢ E ⇓ Body` (`f:flattening`:
rules `BFlat`, `tFlat`, `+Flat`, `AbsFlat`). -/
inductive FlattensExpr {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (name : DeclName) :
    TraitExpr Formula → TraitBody Formula → Prop where
  /-- Rule `BFlat`: imports missing interface methods, checks interface refinement, and verifies
  `Ds; Name ⊢ Body' : OK`. -/
  | body (b b' : TraitBody Formula) (imported : List (MethodDecl Formula)) :
      ImportsInterfaces Ds b imported →
      b' = { isInterface := b.isInterface, interfaces := b.interfaces,
             methods := b.methods ++ imported } →
      BodyOK Ds name b' →
      FlattensExpr Ds name (.body b) b'
  /-- Rule `tFlat`: looks up flattened trait body `Ds(t)`. -/
  | traitRef (t : TraitName) (b : TraitBody Formula) :
      Ds.lookupBody? (Sum.inl t) = some b →
      FlattensExpr Ds name (.traitRef t) b
  /-- Rule `+Flat`: flattens both subexpressions and composes their bodies via `ComposeBody`. -/
  | comp (E₁ E₂ : TraitExpr Formula) (b₁ b₂ b : TraitBody Formula) :
      FlattensExpr Ds name E₁ b₁ →
      FlattensExpr Ds name E₂ b₂ →
      ComposeBody Ds b₁ b₂ b →
      FlattensExpr Ds name (.comp E₁ E₂) b
  /-- Rule `AbsFlat`: flattens `E` and makes method `m` abstract via `makeBodyAbstract`. -/
  | makeAbstract (E : TraitExpr Formula) (m : MethodName) (b b' : TraitBody Formula) :
      FlattensExpr Ds name E b →
      makeBodyAbstract b m = some b' →
      FlattensExpr Ds name (.makeAbstract E m) b'

/-- Top-level declaration flattening judgment `Ds ⊢ Name = E ⇓ Name = Body` (`DFlat` in
`f:flattening`): flattens `E` to `Body`, and for classes (`Name = Sum.inr C`), checks that every
abstract method of `Body` is a valid zero-argument getter (`Body.allAbsAreGetters`). -/
structure FlattensDecl {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (d : DeclItem Formula) (d' : FlatDeclItem Formula) : Prop where
  /-- Declaration names match (`Name`). -/
  name_eq : d'.name = d.name
  /-- Defining trait expression flattens to `d'.body`. -/
  expr_flattens : FlattensExpr Ds d.name d.expr d'.body
  /-- Every abstract method of a flattened concrete class is a zero-argument getter. -/
  class_getters : ∀ C : ClassName,
    d.name = Sum.inr C → d'.body.isInterface = false → d'.body.allAbsAreGetters

/-- Program-level flattening judgment `D₁ ... Dₙ ⇓ D'₁ ... D'ₙ` (`FlatTop` in `f:flattening`). -/
def FlattensProg {Formula : Type u} [AssertionEntails Formula] [AssertionSyntax Formula]
    (decls : List (DeclItem Formula)) (Ds' : DeclTable Formula) : Prop :=
  List.Forall₂ (FlattensDecl Ds') decls Ds'

end FlatteningDefinitions

section DeterminismAndRefinementLemmas

variable {Formula : Type u}

private theorem forall₂_det {α β : Type*} {R : α → β → Prop}
    (hdet : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂) :
    ∀ {xs : List α} {ys₁ ys₂ : List β},
      List.Forall₂ R xs ys₁ → List.Forall₂ R xs ys₂ → ys₁ = ys₂
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons h₁ t₁, .cons h₂ t₂ =>
      congrArg₂ List.cons (hdet _ _ _ h₁ h₂) (forall₂_det hdet t₁ t₂)

/-- `ComposeMethod` is deterministic: `ComposeMethod Ds m₁ m₂ m` and `ComposeMethod Ds m₁ m₂ m'`
imply `m = m'`. -/
theorem composeMethod_det [AssertionEntails Formula] (Ds : DeclTable Formula)
    {m₁ m₂ m m' : MethodDecl Formula}
    (h₁ : ComposeMethod Ds m₁ m₂ m) (h₂ : ComposeMethod Ds m₁ m₂ m') : m = m' := by
  cases h₁ <;> cases h₂
  · rfl
  · rfl
  · rfl
  · contradiction
  · contradiction
  · rfl

private theorem find?_pred_true {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hpx : p x with
      | true =>
          simp only [hpx] at h
          cases h
          exact hpx
      | false =>
          simp only [hpx] at h
          exact find?_pred_true p h

private theorem mem_of_find?_some {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → a ∈ l
  | [], _, h => by simp at h
  | x :: xs, a, h => by
      simp only [List.find?] at h
      cases hpx : p x with
      | true =>
          simp only [hpx] at h
          cases h
          exact List.mem_cons_self
      | false =>
          simp only [hpx] at h
          exact List.mem_cons_of_mem _ (mem_of_find?_some p h)

private theorem composeMethods_det [AssertionEntails Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms ms' : List (MethodDecl Formula)},
      ComposeMethods Ds ms₁ ms₂ ms → ComposeMethods Ds ms₁ ms₂ ms' → ms = ms'
  | [], _, _, _, .nil _, .nil _ => rfl
  | _ :: _, _, _, _, .consOnly _ _ _ _ _ ht₁, .consOnly _ _ _ _ _ ht₂ =>
      congrArg _ (composeMethods_det Ds ht₁ ht₂)
  | m₁ :: _, _, _, _, .consOnly _ _ _ _ hnotin _, .consShared _ _ _ _ _ _ hfind _ _ =>
      False.elim (hnotin (List.mem_map.2
        ⟨_, mem_of_find?_some (fun d : MethodDecl Formula ↦ d.header.name == m₁.header.name) hfind,
          beq_iff_eq.1 (find?_pred_true
            (fun d : MethodDecl Formula ↦ d.header.name == m₁.header.name) hfind)⟩))
  | m₁ :: _, _, _, _, .consShared _ _ _ _ _ _ hfind _ _, .consOnly _ _ _ _ hnotin _ =>
      False.elim (hnotin (List.mem_map.2
        ⟨_, mem_of_find?_some (fun d : MethodDecl Formula ↦ d.header.name == m₁.header.name) hfind,
          beq_iff_eq.1 (find?_pred_true
            (fun d : MethodDecl Formula ↦ d.header.name == m₁.header.name) hfind)⟩))
  | _ :: _, _, _, _, .consShared _ _ _ _ _ _ hf₁ hc₁ ht₁,
      .consShared _ _ _ _ _ _ hf₂ hc₂ ht₂ => by
      have hm₂ : _ = _ := Option.some.inj (hf₁.symm.trans hf₂)
      subst hm₂
      exact congrArg₂ List.cons (composeMethod_det Ds hc₁ hc₂) (composeMethods_det Ds ht₁ ht₂)

/-- `ComposeBody` is deterministic: `ComposeBody Ds b₁ b₂ b` and `ComposeBody Ds b₁ b₂ b'` imply
`b = b'`. -/
theorem composeBody_det [AssertionEntails Formula] (Ds : DeclTable Formula)
    {b₁ b₂ b b' : TraitBody Formula}
    (h₁ : ComposeBody Ds b₁ b₂ b) (h₂ : ComposeBody Ds b₁ b₂ b') : b = b' := by
  rcases b with ⟨i₁, if₁, m₁⟩
  rcases b' with ⟨i₂, if₂, m₂⟩
  have hi : i₁ = i₂ := h₁.ifaceFlag_eq.1.trans h₂.ifaceFlag_eq.1.symm
  have hif : if₁ = if₂ := h₁.interfaces_eq.trans h₂.interfaces_eq.symm
  have hm : m₁ = m₂ := composeMethods_det Ds h₁.methods_comp h₂.methods_comp
  subst hi hif hm
  rfl

private theorem composeMethodList_det [AssertionEntails Formula] (Ds : DeclTable Formula) :
    ∀ {ds : List (MethodDecl Formula)} {d d' : MethodDecl Formula},
      ComposeMethodList Ds ds d → ComposeMethodList Ds ds d' → d = d'
  | [_], _, _, .singleton _, .singleton _ => rfl
  | _ :: _ :: _, _, _, .cons _ _ _ _ _ ht₁ hc₁, .cons _ _ _ _ _ ht₂ hc₂ => by
      have hd : _ = _ := composeMethodList_det Ds ht₁ ht₂
      subst hd
      exact composeMethod_det Ds hc₁ hc₂

private theorem importsInterfaces_det [AssertionEntails Formula] (Ds : DeclTable Formula)
    {b : TraitBody Formula} {imp₁ imp₂ : List (MethodDecl Formula)}
    (h₁ : ImportsInterfaces Ds b imp₁) (h₂ : ImportsInterfaces Ds b imp₂) : imp₁ = imp₂ := by
  have hib : h₁.ifaceBodies = h₂.ifaceBodies :=
    forall₂_det (fun C ib₁ ib₂ ha hb ↦ Option.some.inj (ha.1.symm.trans hb.1))
      h₁.ifaceBodies_spec h₂.ifaceBodies_spec
  have hmiss : h₁.missingNames = h₂.missingNames := by
    rw [h₁.missingNames_eq, h₂.missingNames_eq, hib]
  have himp₂ : List.Forall₂ (fun m imp ↦ ComposeMethodList Ds (allMeth m h₁.ifaceBodies) imp)
      h₁.missingNames imp₂ := by
    rw [hmiss, hib]
    exact h₂.imported_spec
  exact @forall₂_det MethodName (MethodDecl Formula)
    (fun m imp ↦ ComposeMethodList Ds (allMeth m h₁.ifaceBodies) imp)
    (fun _ d₁ d₂ ha hb ↦ composeMethodList_det Ds ha hb)
    h₁.missingNames imp₁ imp₂ h₁.imported_spec himp₂

/-- `FlattensExpr` is deterministic for a given flattened declaration table `Ds`. -/
theorem flattensExpr_det [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) (name : DeclName) :
    ∀ {E : TraitExpr Formula} {b₁ b₂ : TraitBody Formula},
      FlattensExpr Ds name E b₁ → FlattensExpr Ds name E b₂ → b₁ = b₂
  | .body _, _, _, .body _ _ _ hi₁ heq₁ _, .body _ _ _ hi₂ heq₂ _ => by
      have himp := importsInterfaces_det Ds hi₁ hi₂
      rw [heq₁, heq₂, himp]
  | .traitRef _, _, _, .traitRef _ _ hl₁, .traitRef _ _ hl₂ =>
      Option.some.inj (hl₁.symm.trans hl₂)
  | .comp _ _, _, _, .comp _ _ _ _ _ ha₁ hb₁ hc₁, .comp _ _ _ _ _ ha₂ hb₂ hc₂ => by
      have heqa := flattensExpr_det Ds name ha₁ ha₂
      have heqb := flattensExpr_det Ds name hb₁ hb₂
      subst heqa heqb
      exact composeBody_det Ds hc₁ hc₂
  | .makeAbstract _ _, _, _, .makeAbstract _ _ _ _ ha₁ hm₁, .makeAbstract _ _ _ _ ha₂ hm₂ => by
      have heqa := flattensExpr_det Ds name ha₁ ha₂
      subst heqa
      exact Option.some.inj (hm₁.symm.trans hm₂)

/-- `FlattensDecl` is deterministic for a given flattened declaration table `Ds`. -/
theorem flattensDecl_det [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) {d : DeclItem Formula} {d'₁ d'₂ : FlatDeclItem Formula}
    (h₁ : FlattensDecl Ds d d'₁) (h₂ : FlattensDecl Ds d d'₂) : d'₁ = d'₂ := by
  rcases d'₁ with ⟨n₁, b₁⟩
  rcases d'₂ with ⟨n₂, b₂⟩
  have hn₁ : n₁ = d.name := h₁.name_eq
  have hn₂ : n₂ = d.name := h₂.name_eq
  subst hn₁ hn₂
  have hb : b₁ = b₂ := flattensExpr_det Ds d.name h₁.expr_flattens h₂.expr_flattens
  subst hb
  rfl

/-- `FlattensProg` is deterministic relative to the verification table `Ds`: any two flat tables
`Ds'₁` and `Ds'₂` flattening `decls` against `Ds` are equal. -/
theorem flattensProg_det [AssertionEntails Formula] [AssertionSyntax Formula]
    (Ds : DeclTable Formula) :
    ∀ {decls : List (DeclItem Formula)} {Ds'₁ Ds'₂ : DeclTable Formula},
      List.Forall₂ (FlattensDecl Ds) decls Ds'₁ →
      List.Forall₂ (FlattensDecl Ds) decls Ds'₂ →
      Ds'₁ = Ds'₂ :=
  fun h₁ h₂ ↦ @forall₂_det (DeclItem Formula) (FlatDeclItem Formula) (FlattensDecl Ds)
    (fun _ _ _ ha hb ↦ flattensDecl_det Ds ha hb) _ _ _ h₁ h₂

private theorem refinesSpec_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (S : MethodSpecPair Formula) : RefinesSpec Ds S S :=
  ⟨AssertionLogic.entails_refl Ds S.pre, AssertionLogic.entails_refl Ds S.post⟩

private theorem refinesSpec_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {S₁ S₂ S₃ : MethodSpecPair Formula}
    (h₁₂ : RefinesSpec Ds S₁ S₂) (h₂₃ : RefinesSpec Ds S₂ S₃) : RefinesSpec Ds S₁ S₃ :=
  ⟨AssertionLogic.entails_trans h₁₂.1 h₂₃.1, AssertionLogic.entails_trans h₂₃.2 h₁₂.2⟩

private theorem refinesMethod_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (m : MethodDecl Formula) : RefinesMethod Ds m m :=
  ⟨rfl, rfl, rfl, refinesSpec_refl Ds m.header.spec⟩

private theorem refinesMethod_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {m₁ m₂ m₃ : MethodDecl Formula}
    (h₁₂ : RefinesMethod Ds m₁ m₂) (h₂₃ : RefinesMethod Ds m₂ m₃) : RefinesMethod Ds m₁ m₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, h₁₂.2.2.1.trans h₂₃.2.2.1,
    refinesSpec_trans Ds h₁₂.2.2.2 h₂₃.2.2.2⟩

private theorem refinesBody_refl [AssertionLogic Formula] (Ds : DeclTable Formula)
    (b : TraitBody Formula) : RefinesBody Ds b b :=
  ⟨fun _ hc ↦ hc, fun m hm ↦ ⟨m, hm, refinesMethod_refl Ds m⟩⟩

private theorem refinesBody_trans [AssertionLogic Formula] (Ds : DeclTable Formula)
    {b₃ b₂ b₁ : TraitBody Formula}
    (h₃₂ : RefinesBody Ds b₃ b₂) (h₂₁ : RefinesBody Ds b₂ b₁) : RefinesBody Ds b₃ b₁ :=
  ⟨fun c hc ↦ h₃₂.1 c (h₂₁.1 c hc), fun m₁ hm₁ ↦ by
    obtain ⟨m₂, hm₂, hr₁₂⟩ := h₂₁.2 m₁ hm₁
    obtain ⟨m₃, hm₃, hr₂₃⟩ := h₃₂.2 m₂ hm₂
    exact ⟨m₃, hm₃, refinesMethod_trans Ds hr₁₂ hr₂₃⟩⟩

private theorem composeMethod_header_name [AssertionEntails Formula] {Ds : DeclTable Formula}
    {m₁ m₂ m : MethodDecl Formula} (h : ComposeMethod Ds m₁ m₂ m) :
    m.header.name = m₁.header.name ∧ m₁.header.name = m₂.header.name := by
  cases h with
  | concreteLeft _ _ _ hr => exact ⟨rfl, hr.1.symm⟩
  | concreteRight _ _ _ hr => exact ⟨hr.1.symm, hr.1⟩
  | absLeft _ _ hr => exact ⟨rfl, hr.1.symm⟩
  | absRight _ _ hr _ => exact ⟨hr.1.symm, hr.1⟩

private theorem composeMethod_refines_left [AssertionLogic Formula] (Ds : DeclTable Formula)
    {m₁ m₂ m : MethodDecl Formula} (h : ComposeMethod Ds m₁ m₂ m) :
    RefinesMethod Ds m₁ m := by
  cases h with
  | concreteLeft => exact refinesMethod_refl Ds _
  | concreteRight _ _ _ href => exact href
  | absLeft => exact refinesMethod_refl Ds _
  | absRight _ _ href _ => exact href

private theorem composeMethod_refines_right [AssertionLogic Formula] (Ds : DeclTable Formula)
    {m₁ m₂ m : MethodDecl Formula} (h : ComposeMethod Ds m₁ m₂ m) :
    RefinesMethod Ds m₂ m := by
  cases h with
  | concreteLeft _ _ _ href => exact href
  | concreteRight => exact refinesMethod_refl Ds _
  | absLeft _ _ href => exact href
  | absRight => exact refinesMethod_refl Ds _

private theorem composeMethod_concrete_mem [AssertionEntails Formula] {Ds : DeclTable Formula}
    {m₁ m₂ m : MethodDecl Formula} (h : ComposeMethod Ds m₁ m₂ m) (hconc : m.body.isSome = true) :
    m = m₁ ∨ m = m₂ := by
  cases h with
  | concreteLeft => exact Or.inl rfl
  | concreteRight => exact Or.inr rfl
  | absLeft => simp at hconc
  | absRight => simp at hconc

private theorem eq_of_find?_eq_some_of_mem_of_nodup {α β : Type*} [BEq β] [LawfulBEq β]
    (f : α → β) {k : β} {a : α} :
    ∀ {xs : List α}, (xs.map f).Nodup → xs.find? (fun x ↦ f x == k) = some a →
      ∀ b ∈ xs, f b = k → b = a
  | [], _, hfind, _, hb, _ => False.elim (List.not_mem_nil hb)
  | x :: xs, hnd, hfind, b, hb, hfb => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.find?] at hfind
      cases hx : (f x == k) with
      | true =>
          simp only [hx] at hfind
          cases hfind
          rcases List.mem_cons.1 hb with rfl | hmem
          · rfl
          · exact False.elim (hnd.1 ((beq_iff_eq.1 hx).symm ▸ hfb ▸ List.mem_map.2 ⟨b, hmem, rfl⟩))
      | false =>
          simp only [hx] at hfind
          rcases List.mem_cons.1 hb with rfl | hmem
          · exact False.elim (Bool.false_ne_true (hx ▸ beq_iff_eq.2 hfb))
          · exact eq_of_find?_eq_some_of_mem_of_nodup f hnd.2 hfind b hmem hfb

private theorem composeMethods_refines_left [AssertionLogic Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms : List (MethodDecl Formula)},
      ComposeMethods Ds ms₁ ms₂ ms →
      ∀ m₁ ∈ ms₁, ∃ m ∈ ms, RefinesMethod Ds m₁ m
  | [], _, _, .nil _, _, hm => False.elim (List.not_mem_nil hm)
  | _ :: _, _, _, .consOnly _ _ _ _ _ ht, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact ⟨x, List.mem_cons_self, refinesMethod_refl Ds x⟩
      · obtain ⟨m, hm, hr⟩ := composeMethods_refines_left Ds ht x hmem
        exact ⟨m, List.mem_cons_of_mem _ hm, hr⟩
  | _ :: _, _, _, .consShared _ _ _ _ _ _ _ hc ht, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact ⟨_, List.mem_cons_self, composeMethod_refines_left Ds hc⟩
      · obtain ⟨m, hm, hr⟩ := composeMethods_refines_left Ds ht x hmem
        exact ⟨m, List.mem_cons_of_mem _ hm, hr⟩

private theorem map_filter_nodup {α β : Type*} (f : α → β) (p : α → Bool) :
    ∀ {xs : List α}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], h => h
  | x :: xs, h => by
      simp only [List.map_cons, List.nodup_cons] at h
      simp only [List.filter]
      cases p x with
      | false => exact map_filter_nodup f p h.2
      | true =>
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem ↦ h.1 ?_, map_filter_nodup f p h.2⟩
          rcases List.mem_map.1 hmem with ⟨y, hy, hyx⟩
          exact hyx ▸ List.mem_map.2 ⟨y, (List.mem_filter.1 hy).1, rfl⟩

private theorem composeMethods_refines_right [AssertionLogic Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms : List (MethodDecl Formula)},
      (ms₂.map (fun d ↦ d.header.name)).Nodup →
      ComposeMethods Ds ms₁ ms₂ ms →
      ∀ m₂ ∈ ms₂, ∃ m ∈ ms, RefinesMethod Ds m₂ m
  | [], ms₂, _, _, .nil _, m₂, hm₂ =>
      ⟨m₂, hm₂, refinesMethod_refl Ds m₂⟩
  | _ :: _, ms₂, _, hnodup, .consOnly _ _ _ _ _ ht, m₂, hm₂ => by
      obtain ⟨m, hm, hr⟩ := composeMethods_refines_right Ds hnodup ht m₂ hm₂
      exact ⟨m, List.mem_cons_of_mem _ hm, hr⟩
  | m₁ :: _, ms₂, _, hnodup, .consShared _ m₂' _ _ _ _ hfind hc ht, m₂, hm₂ => by
      by_cases hname : m₂.header.name = m₁.header.name
      · have heq := eq_of_find?_eq_some_of_mem_of_nodup (fun d : MethodDecl Formula ↦ d.header.name)
          hnodup hfind m₂ hm₂ hname
        subst heq
        exact ⟨_, List.mem_cons_self, composeMethod_refines_right Ds hc⟩
      · have hfilt : m₂ ∈ ms₂.filter (fun d ↦ d.header.name != m₁.header.name) :=
          List.mem_filter.2 ⟨hm₂, by simp [bne, hname]⟩
        have hnodup' :
            ((ms₂.filter (fun d ↦ d.header.name != m₁.header.name)).map
              (fun d ↦ d.header.name)).Nodup :=
          map_filter_nodup (fun d : MethodDecl Formula ↦ d.header.name)
            (fun d ↦ d.header.name != m₁.header.name) hnodup
        obtain ⟨m, hm, hr⟩ := composeMethods_refines_right Ds hnodup' ht m₂ hfilt
        exact ⟨m, List.mem_cons_of_mem _ hm, hr⟩

private theorem composeMethods_concrete_mem [AssertionEntails Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms : List (MethodDecl Formula)},
      ComposeMethods Ds ms₁ ms₂ ms →
      ∀ m ∈ ms, m.body.isSome = true → m ∈ ms₁ ∨ m ∈ ms₂
  | [], _, _, .nil _, _, hm, _ => Or.inr hm
  | m₁ :: _, _, _, .consOnly _ _ _ _ _ ht, m, hm, hconc => by
      rcases List.mem_cons.1 hm with rfl | hmem
      · exact Or.inl List.mem_cons_self
      · rcases composeMethods_concrete_mem Ds ht m hmem hconc with h₁ | h₂
        · exact Or.inl (List.mem_cons_of_mem _ h₁)
        · exact Or.inr h₂
  | m₁ :: _, _, _, .consShared _ _ _ _ _ _ hfind hc ht, m, hm, hconc => by
      rcases List.mem_cons.1 hm with rfl | hmem
      · rcases composeMethod_concrete_mem hc hconc with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr
            (mem_of_find?_some (fun d : MethodDecl Formula ↦ d.header.name == m₁.header.name) hfind)
      · rcases composeMethods_concrete_mem Ds ht m hmem hconc with h₁ | h₂
        · exact Or.inl (List.mem_cons_of_mem _ h₁)
        · exact Or.inr (List.mem_filter.1 h₂).1

private theorem composeMethods_dom_subset [AssertionEntails Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms : List (MethodDecl Formula)},
      ComposeMethods Ds ms₁ ms₂ ms →
      ∀ x ∈ ms.map (fun d ↦ d.header.name),
        x ∈ ms₁.map (fun d ↦ d.header.name) ∨ x ∈ ms₂.map (fun d ↦ d.header.name)
  | [], _, _, .nil _, _, hx => Or.inr hx
  | _ :: _, _, _, .consOnly _ _ _ _ _ ht, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · exact Or.inl List.mem_cons_self
      · rcases composeMethods_dom_subset Ds ht x hmem with h₁ | h₂
        · exact Or.inl (List.mem_cons_of_mem _ h₁)
        · exact Or.inr h₂
  | _ :: _, _, _, .consShared _ _ _ _ _ _ _ hc ht, x, hx => by
      rcases List.mem_cons.1 hx with rfl | hmem
      · simp only [(composeMethod_header_name hc).1]
        exact Or.inl List.mem_cons_self
      · rcases composeMethods_dom_subset Ds ht x hmem with h₁ | h₂
        · exact Or.inl (List.mem_cons_of_mem _ h₁)
        · rcases List.mem_map.1 h₂ with ⟨d, hd, rfl⟩
          exact Or.inr (List.mem_map.2 ⟨d, (List.mem_filter.1 hd).1, rfl⟩)

private theorem composeMethods_dom_nodup [AssertionEntails Formula] (Ds : DeclTable Formula) :
    ∀ {ms₁ ms₂ ms : List (MethodDecl Formula)},
      (ms₁.map (fun d ↦ d.header.name)).Nodup →
      (ms₂.map (fun d ↦ d.header.name)).Nodup →
      ComposeMethods Ds ms₁ ms₂ ms →
      (ms.map (fun d ↦ d.header.name)).Nodup
  | [], _, _, _, hn₂, .nil _ => hn₂
  | m₁ :: _, _, _, hn₁, hn₂, .consOnly _ _ _ _ hnotin ht => by
      simp only [List.map_cons, List.nodup_cons] at hn₁ ⊢
      refine ⟨fun hmem ↦ ?_, composeMethods_dom_nodup Ds hn₁.2 hn₂ ht⟩
      rcases composeMethods_dom_subset Ds ht m₁.header.name hmem with h₁ | h₂
      · exact hn₁.1 h₁
      · exact hnotin h₂
  | m₁ :: _, ms₂, _, hn₁, hn₂, .consShared _ _ _ _ _ _ _ hc ht => by
      simp only [List.map_cons, List.nodup_cons] at hn₁ ⊢
      have hn₂' : ((ms₂.filter (fun d ↦ d.header.name != m₁.header.name)).map
          (fun d ↦ d.header.name)).Nodup :=
        map_filter_nodup (fun d : MethodDecl Formula ↦ d.header.name)
          (fun d ↦ d.header.name != m₁.header.name) hn₂
      refine ⟨fun hmem ↦ ?_, composeMethods_dom_nodup Ds hn₁.2 hn₂' ht⟩
      rw [(composeMethod_header_name hc).1] at hmem
      rcases composeMethods_dom_subset Ds ht m₁.header.name hmem with h₁ | h₂
      · exact hn₁.1 h₁
      · rcases List.mem_map.1 h₂ with ⟨d, hd, hdeq⟩
        have hne : d.header.name ≠ m₁.header.name := by
          simpa [bne] using (List.mem_filter.1 hd).2
        exact hne hdeq

private theorem composeBody_refines_left [AssertionLogic Formula] (Ds : DeclTable Formula)
    {b₁ b₂ b : TraitBody Formula} (h : ComposeBody Ds b₁ b₂ b) :
    RefinesBody Ds b b₁ :=
  ⟨fun c hc ↦ by rw [h.interfaces_eq]; exact List.mem_append_left _ hc,
    composeMethods_refines_left Ds h.methods_comp⟩

private theorem composeBody_refines_right [AssertionLogic Formula] (Ds : DeclTable Formula)
    {b₁ b₂ b : TraitBody Formula} (hnodup : b₂.dom.Nodup) (h : ComposeBody Ds b₁ b₂ b) :
    RefinesBody Ds b b₂ :=
  ⟨fun c hc ↦ by
    rw [h.interfaces_eq]
    by_cases hc₁ : c ∈ b₁.interfaces
    · exact List.mem_append_left _ hc₁
    · exact List.mem_append_right _ (List.mem_filter.2 ⟨hc, decide_eq_true hc₁⟩),
    composeMethods_refines_right Ds hnodup h.methods_comp⟩

private theorem composeBody_concrete_mem [AssertionEntails Formula] (Ds : DeclTable Formula)
    {b₁ b₂ b : TraitBody Formula} (h : ComposeBody Ds b₁ b₂ b)
    {m : MethodDecl Formula} (hm : m ∈ b.methods) (hconc : m.body.isSome = true) :
    m ∈ b₁.methods ∨ m ∈ b₂.methods :=
  composeMethods_concrete_mem Ds h.methods_comp m hm hconc

private theorem composeBody_dom_nodup [AssertionEntails Formula] (Ds : DeclTable Formula)
    {b₁ b₂ b : TraitBody Formula} (hn₁ : b₁.dom.Nodup) (hn₂ : b₂.dom.Nodup)
    (h : ComposeBody Ds b₁ b₂ b) : b.dom.Nodup :=
  composeMethods_dom_nodup Ds hn₁ hn₂ h.methods_comp

private theorem composeMethodList_header_name [AssertionEntails Formula] (Ds : DeclTable Formula)
    (m : MethodName) :
    ∀ {ds : List (MethodDecl Formula)} {d : MethodDecl Formula},
      (∀ x ∈ ds, x.header.name = m) → ComposeMethodList Ds ds d → d.header.name = m
  | [_], _, hds, .singleton _ => hds _ List.mem_cons_self
  | d₁ :: _ :: _, _, hds, .cons _ _ _ _ _ _ hc =>
      (composeMethod_header_name hc).1.trans (hds d₁ List.mem_cons_self)

private theorem allMeth_header_name (m : MethodName) (bodies : List (TraitBody Formula)) :
    ∀ x ∈ allMeth m bodies, x.header.name = m := by
  intro x hx
  simp only [allMeth, List.mem_filterMap] at hx
  rcases hx with ⟨b, _, hmatch⟩
  cases hlook : b.lookupMethod? m with
  | none => simp [hlook] at hmatch
  | some d =>
      simp only [hlook] at hmatch
      split_ifs at hmatch
      cases hmatch
      have hp : (d.header.name == m) = true :=
        find?_pred_true (fun d : MethodDecl Formula ↦ d.header.name == m) hlook
      exact beq_iff_eq.1 hp

private theorem forall₂_map_right_eq_left {α β : Type*} {R : α → β → Prop} {g : β → α}
    (hg : ∀ a b, R a b → g b = a) :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ys.map g = xs
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hab hrest =>
      congrArg₂ List.cons (hg _ _ hab) (forall₂_map_right_eq_left hg hrest)

private theorem importsInterfaces_dom_nodup [AssertionEntails Formula] (Ds : DeclTable Formula)
    {b : TraitBody Formula} {imported : List (MethodDecl Formula)}
    (hnodup : b.dom.Nodup) (himp : ImportsInterfaces Ds b imported) :
    ((b.methods ++ imported).map (fun d ↦ d.header.name)).Nodup := by
  have hmap : imported.map (fun d ↦ d.header.name) = himp.missingNames :=
    forall₂_map_right_eq_left (fun m d hd ↦
      composeMethodList_header_name Ds m (allMeth_header_name m himp.ifaceBodies) hd)
      himp.imported_spec
  have hmiss_nodup : himp.missingNames.Nodup := by
    rw [himp.missingNames_eq]
    exact (List.nodup_dedup _).filter _
  have hdisj : List.Disjoint b.dom (imported.map (fun d ↦ d.header.name)) := by
    intro x hxb hxi
    rw [hmap, himp.missingNames_eq] at hxi
    exact (decide_eq_true_iff.1 (List.mem_filter.1 hxi).2) hxb
  rw [List.map_append]
  exact List.Nodup.append hnodup (hmap ▸ hmiss_nodup) hdisj

private theorem makeBodyAbstract_refines [AssertionLogic Formula] (Ds : DeclTable Formula)
    {b b' : TraitBody Formula} {m : MethodName} (h : makeBodyAbstract b m = some b') :
    RefinesBody Ds b' b := by
  simp only [makeBodyAbstract] at h
  split_ifs at h
  cases h
  refine ⟨fun _ hc ↦ hc, fun m₁ hm₁ ↦ ?_⟩
  refine ⟨if m₁.header.name == m then m₁.toAbstract else m₁,
    List.mem_map.2 ⟨m₁, hm₁, rfl⟩, ?_⟩
  split_ifs <;> exact refinesMethod_refl Ds _

private theorem makeBodyAbstract_concrete_mem {b b' : TraitBody Formula} {m : MethodName}
    (h : makeBodyAbstract b m = some b')
    {d : MethodDecl Formula} (hd : d ∈ b'.methods) (hconc : d.body.isSome = true) :
    d ∈ b.methods := by
  simp only [makeBodyAbstract] at h
  split_ifs at h
  cases h
  rcases List.mem_map.1 hd with ⟨d₀, hd₀, rfl⟩
  split_ifs at hconc ⊢
  · simp at hconc
  · exact hd₀

private theorem makeBodyAbstract_dom {b b' : TraitBody Formula} {m : MethodName}
    (h : makeBodyAbstract b m = some b') : b'.dom = b.dom := by
  simp only [makeBodyAbstract] at h
  split_ifs at h
  cases h
  simp only [TraitBody.dom_def]
  induction b.methods with
  | nil => rfl
  | cons d ds ih =>
      simp only [List.map_cons] at ih ⊢
      rw [ih]
      split_ifs <;> rfl

end DeterminismAndRefinementLemmas

section TypingMonotonicityAndSoundness

variable {Formula : Type u} [AssertionLogic Formula]

/-- Subtyping preorder on typing environments: `Γ₂` has the same declared variable names as `Γ₁`
and assigns each variable in `Γ₁` a subtype `T₂ instanceof T₁`. -/
def SubTypeEnv (Ds : DeclTable Formula) (Γ₂ Γ₁ : TypeEnv) : Prop :=
  Γ₂.vars = Γ₁.vars ∧
  ∀ x T₁, Γ₁.lookup? x = some T₁ → ∃ T₂, Γ₂.lookup? x = some T₂ ∧ InstanceOf Ds T₂ T₁

private theorem subTypeEnv_methodTypeEnv (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    (mh : MethodHeader Formula) :
    SubTypeEnv Ds (methodTypeEnv name₂ mh) (methodTypeEnv name₁ mh) := by
  refine ⟨rfl, fun x T₁ hx ↦ ?_⟩
  rw [methodTypeEnv_def, TypeEnv.lookup?_def] at hx ⊢
  simp only [List.find?] at hx ⊢
  cases hcmp : (thisVar == x) <;> simp only [hcmp] at hx ⊢
  · exact ⟨T₁, hx, InstanceOf.refl T₁⟩
  · cases hx
    exact ⟨name₂, rfl, hsub⟩

private theorem methodTypeEnv_toFormula_entails (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    (mh : MethodHeader Formula) :
    AssertionEntails.entails Ds (methodTypeEnv name₂ mh).toFormula
      (methodTypeEnv name₁ mh).toFormula := by
  rw [TypeEnv.toFormula_def, TypeEnv.toFormula_def, methodTypeEnv_def, methodTypeEnv_def]
  simp only [List.map_cons, foldAnd_cons]
  exact entails_and_mono (AssertionLogic.entails_hasType_of_instanceOf hsub)
    (AssertionLogic.entails_refl Ds _)

private theorem pointwiseEntails_renameArgKnowledge {Ds : DeclTable Formula} :
    ∀ {Ps Qs : List Formula} (xs : List VarName),
      PointwiseEntails Ds Ps Qs →
      PointwiseEntails Ds (renameArgKnowledge Ps xs) (renameArgKnowledge Qs xs)
  | [], _, _, .nil => by rw [renameArgKnowledge]; exact .nil
  | _ :: _, _ :: _, [], .cons _ _ => by rw [renameArgKnowledge]; exact .nil
  | P :: Ps, Q :: Qs, x :: xs, .cons hp hps => by
      simp only [renameArgKnowledge, List.zipWith_cons_cons]
      exact .cons (AssertionLogic.entails_rename _ hp) (pointwiseEntails_renameArgKnowledge xs hps)

private theorem pointwiseEntails_newConstructorKnowledge {Ds : DeclTable Formula} :
    ∀ (getters : List (MethodHeader Formula)) {Ps Qs : List Formula} (xs : List VarName),
      PointwiseEntails Ds Ps Qs →
      PointwiseEntails Ds (newConstructorKnowledge getters Ps xs)
        (newConstructorKnowledge getters Qs xs)
  | [], _, _, _, _ => .nil
  | _ :: _, _, _, _, .nil => .nil
  | _ :: _, _, _, [], .cons _ _ => .nil
  | g :: gs, P :: Ps, Q :: Qs, x :: xs, .cons hp hps => by
      simp only [newConstructorKnowledge]
      exact .cons
        (entails_and_mono (AssertionLogic.entails_rename _ hp) (AssertionLogic.entails_refl Ds _))
        (pointwiseEntails_newConstructorKnowledge gs xs hps)

mutual
  /-- Fresh-variable-preserving monotonicity of expression typing (`ExprHasTypeWith`) under
  context narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
  theorem exprHasTypeWith_mono_env (Ds : DeclTable Formula)
      {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁) :
      ∀ {e : TraitExprSyntax} {C : DeclName} {P₁ P'₁ : Formula} {fresh : List VarName},
        ExprHasTypeWith Ds Γ₁ e C P₁ P'₁ fresh →
        ∃ P₂ P'₂ : Formula,
          ExprHasTypeWith Ds Γ₂ e C P₂ P'₂ fresh ∧
          AssertionEntails.entails Ds P₂ P₁ ∧
          AssertionEntails.entails Ds P'₁ P'₂ ∧
          (∀ w, w ∈ AssertionSyntax.vars P₂ ↔ w ∈ AssertionSyntax.vars P₁) ∧
          (∀ w, w ∈ AssertionSyntax.vars P'₂ ↔ w ∈ AssertionSyntax.vars P'₁)
    | _, _, _, _, _, .var _ x T hlook => by
        obtain ⟨T₂, hlook₂, hsub⟩ := hΓ.2 x T hlook
        refine ⟨_, _, ExprHasTypeWith.sub Γ₂ (.var x) T₂ T _ _ []
          (ExprHasTypeWith.var Γ₂ x T₂ hlook₂) hsub, ?_, AssertionLogic.entails_refl Ds _,
          ?_, fun _ ↦ Iff.rfl⟩
        · exact entails_and_mono (AssertionLogic.entails_hasType_of_instanceOf hsub)
            (AssertionLogic.entails_refl Ds _)
        · intro w
          simp only [AssertionLogic.vars_and, AssertionLogic.vars_hasType,
            AssertionLogic.vars_varEq]
    | _, _, _, _, _, .method _ e₀ C₀ m args decl P₀ P'₀ Ps P's x'₀ xs' f₀ fargs
        hlook he₀ heargs hlen hnodup hfresh hf₀ hfargs => by
        obtain ⟨Q₀, Q'₀, hq₀, hkp₀, hkop₀, hv₀, hv'₀⟩ := exprHasTypeWith_mono_env Ds hΓ he₀
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ heargs
        have hfresh₂ : ∀ v ∈ x'₀ :: xs',
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ₂.vars ∧
            v ∉ f₀ ∧ v ∉ fargs ∧
            v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            v ∉ AssertionSyntax.vars decl.header.spec.pre ∧
            v ∉ AssertionSyntax.vars decl.header.spec.post := by
          intro v hv
          have hv₁ := hfresh v hv
          refine ⟨hv₁.1, hv₁.2.1, ?_, hv₁.2.2.2.1, hv₁.2.2.2.2.1, ?_, ?_, ?_, ?_,
            hv₁.2.2.2.2.2.2.2.2.2.1, hv₁.2.2.2.2.2.2.2.2.2.2⟩
          · rw [hΓ.1]; exact hv₁.2.2.1
          · exact fun h ↦ hv₁.2.2.2.2.2.1 ((hv₀ v).1 h)
          · exact fun h ↦ hv₁.2.2.2.2.2.2.1 ((hv'₀ v).1 h)
          · exact not_mem_vars_forall_of_forall₂ hvs hv₁.2.2.2.2.2.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hv's hv₁.2.2.2.2.2.2.2.2.1
        have hf₀₂ : ∀ v ∈ f₀, v ∉ fargs ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') := by
          intro v hv
          have hv₁ := hf₀ v hv
          exact ⟨hv₁.1, not_mem_vars_forall_of_forall₂ hvs hv₁.2.1,
            not_mem_vars_forall_of_forall₂ hv's hv₁.2.2⟩
        have hfargs₂ : ∀ v ∈ fargs,
            v ∉ AssertionSyntax.vars Q₀ ∧ v ∉ AssertionSyntax.vars Q'₀ := by
          intro v hv
          have hv₁ := hfargs v hv
          exact ⟨fun h ↦ hv₁.1 ((hv₀ v).1 h), fun h ↦ hv₁.2 ((hv'₀ v).1 h)⟩
        refine ⟨methodCallKnowledge decl Q₀ Qs x'₀ xs',
          methodCallObligation decl Q'₀ Q's x'₀ xs',
          ExprHasTypeWith.method Γ₂ e₀ C₀ m args decl Q₀ Q'₀ Qs Q's x'₀ xs' f₀ fargs
            hlook hq₀ hqs hlen hnodup hfresh₂ hf₀₂ hfargs₂, ?_, ?_,
          vars_methodCallKnowledge_congr decl x'₀ xs' hv₀ hvs,
          vars_methodCallObligation_congr decl x'₀ xs' hv'₀ hv's⟩
        · simp only [methodCallKnowledge]
          exact entails_and_mono (AssertionLogic.entails_refl Ds _)
            (entails_and_mono (AssertionLogic.entails_rename _ hkp₀)
              (entails_and_mono
                (entails_foldAnd_of_pointwise (pointwiseEntails_renameArgKnowledge xs' hkps))
                (AssertionLogic.entails_refl Ds _)))
        · simp only [methodCallObligation]
          exact entails_and_mono hkop₀
            (entails_and_mono (entails_foldAnd_of_pointwise hkops)
              (AssertionLogic.entails_refl Ds _))
    | _, _, _, _, _, .new _ C body args Ps P's xs' fargs
        hlook heargs hlen hnodup hfresh => by
        obtain ⟨Qs, Q's, hqs, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ heargs
        have hfresh₂ : ∀ v ∈ xs',
            v ≠ thisVar ∧ v ≠ resultVar ∧ v ∉ Γ₂.vars ∧
            v ∉ fargs ∧
            (∀ Q ∈ Qs, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ Q's, v ∉ AssertionSyntax.vars Q') ∧
            (∀ g ∈ body.getters,
              v ∉ AssertionSyntax.vars g.spec.pre ∧
              v ∉ AssertionSyntax.vars g.spec.post) := by
          intro v hv
          have hv₁ := hfresh v hv
          refine ⟨hv₁.1, hv₁.2.1, ?_, hv₁.2.2.2.1, ?_, ?_, hv₁.2.2.2.2.2.2⟩
          · rw [hΓ.1]; exact hv₁.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hvs hv₁.2.2.2.2.1
          · exact not_mem_vars_forall_of_forall₂ hv's hv₁.2.2.2.2.2.1
        refine ⟨newObjKnowledge C body.getters Qs xs', newObjObligation body.getters Q's,
          ExprHasTypeWith.new Γ₂ C body args Qs Q's xs' fargs
            hlook hqs hlen hnodup hfresh₂, ?_, ?_,
          vars_newObjKnowledge_congr C body.getters xs' hvs,
          vars_newObjObligation_congr body.getters hv's⟩
        · simp only [newObjKnowledge]
          exact entails_and_mono (AssertionLogic.entails_refl Ds _)
            (entails_foldAnd_of_pointwise
              (pointwiseEntails_newConstructorKnowledge body.getters xs' hkps))
        · simp only [newObjObligation]
          exact entails_and_mono (entails_foldAnd_of_pointwise hkops)
            (AssertionLogic.entails_refl Ds _)
    | _, _, _, _, _, .sub _ e C' C P₁ P'₁ fresh he hsub => by
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := exprHasTypeWith_mono_env Ds hΓ he
        exact ⟨P₂, P'₂, ExprHasTypeWith.sub Γ₂ e C' C P₂ P'₂ fresh he₂ hsub,
          hkp, hkop, hv, hv'⟩

  /-- List-valued fresh-variable-preserving monotonicity of `ExprHasTypeListWith` under context
  narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
  theorem exprHasTypeListWith_mono_env (Ds : DeclTable Formula)
      {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁) :
      ∀ {es : List TraitExprSyntax} {Ts : List DeclName} {Ps₁ P's₁ : List Formula}
        {fresh : List VarName},
        ExprHasTypeListWith Ds Γ₁ es Ts Ps₁ P's₁ fresh →
        ∃ Ps₂ P's₂ : List Formula,
          ExprHasTypeListWith Ds Γ₂ es Ts Ps₂ P's₂ fresh ∧
          PointwiseEntails Ds Ps₂ Ps₁ ∧
          PointwiseEntails Ds P's₁ P's₂ ∧
          List.Forall₂
            (fun Q P ↦ ∀ w, w ∈ AssertionSyntax.vars Q ↔ w ∈ AssertionSyntax.vars P)
            Ps₂ Ps₁ ∧
          List.Forall₂
            (fun Q' P' ↦ ∀ w, w ∈ AssertionSyntax.vars Q' ↔ w ∈ AssertionSyntax.vars P')
            P's₂ P's₁
    | _, _, _, _, _, .nil _ =>
        ⟨[], [], ExprHasTypeListWith.nil Γ₂, .nil, .nil, .nil, .nil⟩
    | _, _, _, _, _, .cons he hes hf₀ hfrest => by
        obtain ⟨P₂, P'₂, he₂, hkp, hkop, hv, hv'⟩ := exprHasTypeWith_mono_env Ds hΓ he
        obtain ⟨Ps₂, P's₂, hes₂, hkps, hkops, hvs, hv's⟩ :=
          exprHasTypeListWith_mono_env Ds hΓ hes
        have hf₀₂ : ∀ v ∈ _, v ∉ _ ∧
            (∀ Q ∈ Ps₂, v ∉ AssertionSyntax.vars Q) ∧
            (∀ Q' ∈ P's₂, v ∉ AssertionSyntax.vars Q') := fun v hvmem ↦
          ⟨(hf₀ v hvmem).1, not_mem_vars_forall_of_forall₂ hvs (hf₀ v hvmem).2.1,
            not_mem_vars_forall_of_forall₂ hv's (hf₀ v hvmem).2.2⟩
        have hfrest₂ : ∀ v ∈ _,
            v ∉ AssertionSyntax.vars P₂ ∧ v ∉ AssertionSyntax.vars P'₂ := fun v hvmem ↦
          ⟨fun h ↦ (hfrest v hvmem).1 ((hv v).1 h), fun h ↦ (hfrest v hvmem).2 ((hv' v).1 h)⟩
        exact ⟨P₂ :: Ps₂, P'₂ :: P's₂,
          ExprHasTypeListWith.cons he₂ hes₂ hf₀₂ hfrest₂,
          .cons hkp hkps, .cons hkop hkops, .cons hv hvs, .cons hv' hv's⟩
end

/-- Monotonicity of expression typing and verification (`ExprHasType`) under context narrowing
(`SubTypeEnv Ds Γ₂ Γ₁`). -/
theorem exprHasType_mono_env (Ds : DeclTable Formula)
    {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁)
    {e : TraitExprSyntax} {C : DeclName} {P₁ P'₁ : Formula}
    (h : ExprHasType Ds Γ₁ e C P₁ P'₁) :
    ∃ P₂ P'₂ : Formula,
      ExprHasType Ds Γ₂ e C P₂ P'₂ ∧
      AssertionEntails.entails Ds P₂ P₁ ∧
      AssertionEntails.entails Ds P'₁ P'₂ :=
  let ⟨fresh, hf⟩ := h
  let ⟨P₂, P'₂, hf₂, hkp, hkop, _, _⟩ := exprHasTypeWith_mono_env Ds hΓ hf
  ⟨P₂, P'₂, ⟨fresh, hf₂⟩, hkp, hkop⟩

/-- List-valued monotonicity of expression typing and verification (`ExprHasTypeList`) under
context narrowing (`SubTypeEnv Ds Γ₂ Γ₁`). -/
theorem exprHasTypeList_mono_env (Ds : DeclTable Formula)
    {Γ₁ Γ₂ : TypeEnv} (hΓ : SubTypeEnv Ds Γ₂ Γ₁)
    {es : List TraitExprSyntax} {Ts : List DeclName} {Ps₁ P's₁ : List Formula}
    (h : ExprHasTypeList Ds Γ₁ es Ts Ps₁ P's₁) :
    ∃ Ps₂ P's₂ : List Formula,
      ExprHasTypeList Ds Γ₂ es Ts Ps₂ P's₂ ∧
      PointwiseEntails Ds Ps₂ Ps₁ ∧
      PointwiseEntails Ds P's₁ P's₂ :=
  let ⟨fresh, hf⟩ := h
  let ⟨Ps₂, P's₂, hf₂, hkps, hkops, _, _⟩ := exprHasTypeListWith_mono_env Ds hΓ hf
  ⟨Ps₂, P's₂, ⟨fresh, hf₂⟩, hkps, hkops⟩

/-- Upgrading receiver declaration type along `InstanceOf Ds name₂ name₁` preserves
`MethodOK`. -/
theorem methodOK_of_instanceOf (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    {m : MethodDecl Formula} (hm : MethodOK Ds name₁ m) :
    MethodOK Ds name₂ m := by
  cases hm with
  | abstract mh => exact MethodOK.abstract mh
  | concrete mh e P₁ P'₁ he hent =>
      obtain ⟨P₂, P'₂, he₂, hkp, hkop⟩ :=
        exprHasType_mono_env Ds (subTypeEnv_methodTypeEnv Ds hsub mh) he
      refine MethodOK.concrete mh e P₂ P'₂ he₂ ?_
      exact AssertionLogic.entails_trans
        (entails_and_mono (methodTypeEnv_toFormula_entails Ds hsub mh)
          (entails_and_mono (AssertionLogic.entails_refl Ds _) hkp))
        (AssertionLogic.entails_trans hent
          (entails_and_mono hkop (AssertionLogic.entails_refl Ds _)))

/-- Upgrading declaration type along `InstanceOf Ds name₂ name₁` preserves `BodyOK`. -/
theorem bodyOK_of_instanceOf (Ds : DeclTable Formula)
    {name₁ name₂ : DeclName} (hsub : InstanceOf Ds name₂ name₁)
    {b : TraitBody Formula} (hb : BodyOK Ds name₁ b) :
    BodyOK Ds name₂ b :=
  fun m hm ↦ methodOK_of_instanceOf Ds hsub (hb m hm)

/-- **Composition correctness (`lemma:flattening`)**: if `Ds(t₁) = Body₁`, `Ds(t₂) = Body₂`,
`Ds(Name) = Body`, `Ds; t₁ ⊢ Body₁ : OK`, `Ds; t₂ ⊢ Body₂ : OK`, and `Body₁ + Body₂ = Body`, then
`Ds; Name ⊢ Body : OK`. -/
theorem composition_correct (Ds : DeclTable Formula)
    (t₁ t₂ : TraitName) (name : DeclName)
    (b₁ b₂ b : TraitBody Formula)
    (ht₁ : Ds.lookupBody? (Sum.inl t₁) = some b₁)
    (ht₂ : Ds.lookupBody? (Sum.inl t₂) = some b₂)
    (hname : Ds.lookupBody? name = some b)
    (hok₁ : BodyOK Ds (Sum.inl t₁) b₁)
    (hok₂ : BodyOK Ds (Sum.inl t₂) b₂)
    (hwf₂ : b₂.dom.Nodup)
    (hcomp : ComposeBody Ds b₁ b₂ b) :
    BodyOK Ds name b := by
  have hsub₁ : InstanceOf Ds name (Sum.inl t₁) :=
    InstanceOf.refine hname ht₁ (composeBody_refines_left Ds hcomp)
  have hsub₂ : InstanceOf Ds name (Sum.inl t₂) :=
    InstanceOf.refine hname ht₂ (composeBody_refines_right Ds hwf₂ hcomp)
  intro m hm
  cases hbody : m.body with
  | none =>
      rcases m with ⟨mh, _⟩
      cases hbody
      exact MethodOK.abstract mh
  | some _ =>
      have hconc : m.body.isSome = true := by simp [hbody]
      rcases composeBody_concrete_mem Ds hcomp hm hconc with hm₁ | hm₂
      · exact methodOK_of_instanceOf Ds hsub₁ (hok₁ m hm₁)
      · exact methodOK_of_instanceOf Ds hsub₂ (hok₂ m hm₂)

/-- **`makeAbstract` correctness (`lemma:makeAbstract`)**: if `Ds(t) = Body`, `Ds(Name) = Body'`,
`Ds; t ⊢ Body : OK`, and `Body[makeAbstract m] = Body'`, then `Ds; Name ⊢ Body' : OK`. -/
theorem makeAbstract_correct (Ds : DeclTable Formula)
    (t : TraitName) (name : DeclName) (m : MethodName)
    (b b' : TraitBody Formula)
    (ht : Ds.lookupBody? (Sum.inl t) = some b)
    (hname : Ds.lookupBody? name = some b')
    (hok : BodyOK Ds (Sum.inl t) b)
    (habs : makeBodyAbstract b m = some b') :
    BodyOK Ds name b' := by
  have hsub : InstanceOf Ds name (Sum.inl t) :=
    InstanceOf.refine hname ht (makeBodyAbstract_refines Ds habs)
  intro d hd
  cases hbody : d.body with
  | none =>
      rcases d with ⟨mh, _⟩
      cases hbody
      exact MethodOK.abstract mh
  | some _ =>
      have hd_orig : d ∈ b.methods :=
        makeBodyAbstract_concrete_mem habs hd (by simp [hbody])
      exact methodOK_of_instanceOf Ds hsub (hok d hd_orig)

private theorem flattensExpr_referencedTraits_lookup (Ds : DeclTable Formula) (name : DeclName) :
    ∀ {E : TraitExpr Formula} {b : TraitBody Formula},
      FlattensExpr Ds name E b →
      ∀ t ∈ E.referencedTraits, ∃ b_t, Ds.lookupBody? (Sum.inl t) = some b_t
  | .body _, _, _, t, ht => False.elim (List.not_mem_nil ht)
  | .traitRef t₀, b, .traitRef _ _ hlook, t, ht => by
      rcases List.mem_singleton.1 ht with rfl
      exact ⟨b, hlook⟩
  | .comp E₁ E₂, _, .comp _ _ _ _ _ hf₁ hf₂ _, t, ht => by
      rcases List.mem_append.1 ht with h₁ | h₂
      · exact flattensExpr_referencedTraits_lookup Ds name hf₁ t h₁
      · exact flattensExpr_referencedTraits_lookup Ds name hf₂ t h₂
  | .makeAbstract E₁ _, _, .makeAbstract _ _ _ _ hf _, t, ht =>
      flattensExpr_referencedTraits_lookup Ds name hf t ht

private theorem flattensExpr_dom_nodup (Ds : DeclTable Formula) (name : DeclName) :
    ∀ {E : TraitExpr Formula} {b : TraitBody Formula},
      FlattensExpr Ds name E b →
      E.WellFormedBodies →
      (∀ t ∈ E.referencedTraits, ∀ b_t,
        Ds.lookupBody? (Sum.inl t) = some b_t → b_t.dom.Nodup) →
      b.dom.Nodup
  | .body _, _, .body _ _ _ himp rfl _, hwf, _ =>
      importsInterfaces_dom_nodup Ds hwf.2.1 himp
  | .traitRef t, _, .traitRef _ _ hlook, _, htraits =>
      htraits t (List.mem_singleton.2 rfl) _ hlook
  | .comp E₁ E₂, _, .comp _ _ _ _ _ hf₁ hf₂ hcomp, ⟨hwf₁, hwf₂⟩, htraits =>
      composeBody_dom_nodup Ds
        (flattensExpr_dom_nodup Ds name hf₁ hwf₁
          (fun t ht ↦ htraits t (List.mem_append_left _ ht)))
        (flattensExpr_dom_nodup Ds name hf₂ hwf₂
          (fun t ht ↦ htraits t (List.mem_append_right _ ht)))
        hcomp
  | .makeAbstract E₁ _, _, .makeAbstract _ _ _ _ hf habs, hwf, htraits => by
      rw [makeBodyAbstract_dom habs]
      exact flattensExpr_dom_nodup Ds name hf hwf htraits

private def ConcreteMethodOrigin (Ds : DeclTable Formula) (name : DeclName)
    (b : TraitBody Formula) (m : MethodDecl Formula) : Prop :=
  MethodOK Ds name m ∨
  ∃ (t : TraitName) (b_t : TraitBody Formula),
    Ds.lookupBody? (Sum.inl t) = some b_t ∧
    MethodOK Ds (Sum.inl t) m ∧
    RefinesBody Ds b b_t

private theorem flattensExpr_concrete_origins (Ds : DeclTable Formula) (name : DeclName) :
    ∀ {E : TraitExpr Formula} {b : TraitBody Formula},
      FlattensExpr Ds name E b →
      E.WellFormedBodies →
      (∀ t ∈ E.referencedTraits, ∃ b_t,
        Ds.lookupBody? (Sum.inl t) = some b_t ∧
        BodyOK Ds (Sum.inl t) b_t ∧
        b_t.dom.Nodup) →
      ∀ m ∈ b.methods, m.body.isSome = true → ConcreteMethodOrigin Ds name b m
  | .body _, _, .body _ _ _ _ heq hok, _, _, m, hm, _ => by
      subst heq
      exact Or.inl (hok m hm)
  | .traitRef t, b, .traitRef _ _ hlook, _, htraits, m, hm, _ => by
      obtain ⟨b_t, hlook_t, hok_t, _⟩ := htraits t (List.mem_singleton.2 rfl)
      have heq : b = b_t := Option.some.inj (hlook.symm.trans hlook_t)
      subst heq
      exact Or.inr ⟨t, b, hlook, hok_t m hm, refinesBody_refl Ds b⟩
  | .comp E₁ E₂, b, .comp _ _ b₁ b₂ _ hf₁ hf₂ hcomp, ⟨hwf₁, hwf₂⟩, htraits, m, hm, hconc => by
      have htr₁ : ∀ t ∈ E₁.referencedTraits, ∃ b_t,
          Ds.lookupBody? (Sum.inl t) = some b_t ∧ BodyOK Ds (Sum.inl t) b_t ∧ b_t.dom.Nodup :=
        fun t ht ↦ htraits t (List.mem_append_left _ ht)
      have htr₂ : ∀ t ∈ E₂.referencedTraits, ∃ b_t,
          Ds.lookupBody? (Sum.inl t) = some b_t ∧ BodyOK Ds (Sum.inl t) b_t ∧ b_t.dom.Nodup :=
        fun t ht ↦ htraits t (List.mem_append_right _ ht)
      have hnodup₂ : b₂.dom.Nodup :=
        flattensExpr_dom_nodup Ds name hf₂ hwf₂ (fun t ht b_t hlt ↦ by
          obtain ⟨b_t', hlt', _, hnd⟩ := htr₂ t ht
          exact (Option.some.inj (hlt.symm.trans hlt')) ▸ hnd)
      rcases composeBody_concrete_mem Ds hcomp hm hconc with hm₁ | hm₂
      · rcases flattensExpr_concrete_origins Ds name hf₁ hwf₁ htr₁ m hm₁ hconc with
          hloc | ⟨t, b_t, hlt, hok_t, href⟩
        · exact Or.inl hloc
        · exact Or.inr ⟨t, b_t, hlt, hok_t,
            refinesBody_trans Ds (composeBody_refines_left Ds hcomp) href⟩
      · rcases flattensExpr_concrete_origins Ds name hf₂ hwf₂ htr₂ m hm₂ hconc with
          hloc | ⟨t, b_t, hlt, hok_t, href⟩
        · exact Or.inl hloc
        · exact Or.inr ⟨t, b_t, hlt, hok_t,
            refinesBody_trans Ds (composeBody_refines_right Ds hnodup₂ hcomp) href⟩
  | .makeAbstract E₁ _, b', .makeAbstract _ _ b _ hf habs, hwf, htraits, m, hm, hconc => by
      have hm₁ : m ∈ b.methods := makeBodyAbstract_concrete_mem habs hm hconc
      rcases flattensExpr_concrete_origins Ds name hf hwf htraits m hm₁ hconc with
        hloc | ⟨t, b_t, hlt, hok_t, href⟩
      · exact Or.inl hloc
      · exact Or.inr ⟨t, b_t, hlt, hok_t,
          refinesBody_trans Ds (makeBodyAbstract_refines Ds habs) href⟩

omit [AssertionLogic Formula] in
private theorem lookupBody?_mem_of_nodup {Ds : DeclTable Formula}
    (hnodup : (Ds.map FlatDeclItem.name).Nodup)
    {d : FlatDeclItem Formula} (hd : d ∈ Ds) :
    Ds.lookupBody? d.name = some d.body := by
  induction Ds with
  | nil => exact False.elim (List.not_mem_nil hd)
  | cons d₀ Ds ih =>
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.1 hd with rfl | hmem
      · rw [DeclTable.lookupBody?_def]
        simp
      · have hne : (d₀.name == d.name) = false :=
          beq_false_of_ne (fun h ↦ hnodup.1 (h ▸ List.mem_map.2 ⟨d, hmem, rfl⟩))
        rw [DeclTable.lookupBody?_def]
        simpa [DeclTable.lookupBody?_def, hne] using ih hnodup.2 hmem

omit [AssertionLogic Formula] in
private theorem lookupBody?_some_mem {Ds : DeclTable Formula} {name : DeclName}
    {b : TraitBody Formula} (hlook : Ds.lookupBody? name = some b) :
    FlatDeclItem.mk name b ∈ Ds := by
  rw [DeclTable.lookupBody?_def, Option.map_eq_some_iff] at hlook
  rcases hlook with ⟨⟨n', b'⟩, hfind, hbody_eq⟩
  have hbeq : (n' == name) = true :=
    find?_pred_true (fun d : FlatDeclItem Formula ↦ d.name == name) hfind
  have heq : n' = name := beq_iff_eq.1 hbeq
  subst heq
  cases hbody_eq
  exact mem_of_find?_some (fun d : FlatDeclItem Formula ↦ d.name == n') hfind

private theorem flattensDecl_bodyOK_and_nodup_of_traits
    {Ds' : DeclTable Formula} (hnodup : (Ds'.map FlatDeclItem.name).Nodup)
    {d : DeclItem Formula} {d' : FlatDeclItem Formula}
    (hd' : d' ∈ Ds') (hf : FlattensDecl Ds' d d') (hwf : d.expr.WellFormedBodies)
    (htraits : ∀ t ∈ d.expr.referencedTraits, ∃ b_t,
      Ds'.lookupBody? (Sum.inl t) = some b_t ∧
      BodyOK Ds' (Sum.inl t) b_t ∧
      b_t.dom.Nodup) :
    BodyOK Ds' d'.name d'.body ∧ d'.body.dom.Nodup := by
  have hlook_self : Ds'.lookupBody? d'.name = some d'.body :=
    lookupBody?_mem_of_nodup hnodup hd'
  have hhf : FlattensExpr Ds' d'.name d.expr d'.body := by
    rw [hf.name_eq]
    exact hf.expr_flattens
  have hdom : d'.body.dom.Nodup :=
    flattensExpr_dom_nodup Ds' d'.name hhf hwf (fun t ht b_t hlt ↦ by
      obtain ⟨b_t', hlt', _, hnd⟩ := htraits t ht
      exact (Option.some.inj (hlt.symm.trans hlt')) ▸ hnd)
  refine ⟨fun m hm ↦ ?_, hdom⟩
  cases hbody : m.body with
  | none =>
      rcases m with ⟨mh, _⟩
      cases hbody
      exact MethodOK.abstract mh
  | some _ =>
      have hconc : m.body.isSome = true := by simp [hbody]
      rcases flattensExpr_concrete_origins Ds' d'.name hhf hwf htraits m hm hconc with
        hloc | ⟨t, b_t, hlt, hok_t, href⟩
      · exact hloc
      · exact methodOK_of_instanceOf Ds' (InstanceOf.refine hlook_self hlt href) hok_t

omit [AssertionLogic Formula] in
private theorem forall₂_mem_pair {α β : Type*} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
      (∀ y ∈ ys, ∃ x ∈ xs, R x y) ∧ (∀ x ∈ xs, ∃ y ∈ ys, R x y)
  | [], [], .nil => ⟨fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | x :: _, y :: _, .cons hxy hrest => by
      obtain ⟨ih₁, ih₂⟩ := forall₂_mem_pair hrest
      refine ⟨fun z hz ↦ ?_, fun w hw ↦ ?_⟩
      · rcases List.mem_cons.1 hz with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hxy⟩
        · obtain ⟨x', hx', hr⟩ := ih₁ z hmem
          exact ⟨x', List.mem_cons_of_mem _ hx', hr⟩
      · rcases List.mem_cons.1 hw with rfl | hmem
        · exact ⟨y, List.mem_cons_self, hxy⟩
        · obtain ⟨y', hy', hr⟩ := ih₂ w hmem
          exact ⟨y', List.mem_cons_of_mem _ hy', hr⟩

private theorem flattensProg_names_eq_aux {Ds : DeclTable Formula} :
    ∀ {decls : List (DeclItem Formula)} {Ds' : DeclTable Formula},
      List.Forall₂ (FlattensDecl Ds) decls Ds' →
      Ds'.map FlatDeclItem.name = decls.map DeclItem.name
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons hd hrest => by
      simp only [List.map_cons, hd.name_eq, flattensProg_names_eq_aux hrest]

private theorem flattensProg_names_eq {decls : List (DeclItem Formula)}
    {Ds' : DeclTable Formula} (hflat : FlattensProg decls Ds') :
    Ds'.map FlatDeclItem.name = decls.map DeclItem.name :=
  flattensProg_names_eq_aux hflat

/-- **General Soundness (`theorem:soundness`)**: for every well-formed program `decls` that
flattens to `Ds'` (`decls ⇓ Ds'`), the flattened table `Ds'` is well-typed and verified
(`ProgramOK Ds'`, i.e., `Ds'; Name ⊢ Body : OK` for every `Name = Body ∈ Ds'`). -/
theorem general_soundness {decls : List (DeclItem Formula)} {Ds' : DeclTable Formula}
    (hwf : WellFormedDecls decls) (hflat : FlattensProg decls Ds') :
    ProgramOK Ds' := by
  rcases hwf with ⟨hnodup_decls, wfDep, hwf_bodies⟩
  have hnodup_Ds' : (Ds'.map FlatDeclItem.name).Nodup := by
    rw [flattensProg_names_eq hflat]
    exact hnodup_decls
  obtain ⟨hmem_Ds', _⟩ :=
    @forall₂_mem_pair (DeclItem Formula) (FlatDeclItem Formula) (FlattensDecl Ds') decls Ds' hflat
  have htrait_ok : ∀ t : TraitName, ∀ b_t : TraitBody Formula,
      Ds'.lookupBody? (Sum.inl t) = some b_t →
      BodyOK Ds' (Sum.inl t) b_t ∧ b_t.dom.Nodup := by
    intro t
    induction t using wfDep.induction with
    | h t ih =>
        intro b_t hlook_t
        have hd'_mem : FlatDeclItem.mk (Sum.inl t) b_t ∈ Ds' := lookupBody?_some_mem hlook_t
        obtain ⟨d, hd_mem, hfd⟩ := hmem_Ds' (FlatDeclItem.mk (Sum.inl t) b_t) hd'_mem
        rcases d with ⟨d_name, E⟩
        have hd_eq : d_name = Sum.inl t := hfd.name_eq.symm
        subst hd_eq
        have hwfE : E.WellFormedBodies := hwf_bodies _ hd_mem
        have htraits : ∀ t₂ ∈ E.referencedTraits, ∃ b₂,
            Ds'.lookupBody? (Sum.inl t₂) = some b₂ ∧
            BodyOK Ds' (Sum.inl t₂) b₂ ∧
            b₂.dom.Nodup := by
          intro t₂ ht₂
          obtain ⟨b₂, hlook₂⟩ := flattensExpr_referencedTraits_lookup Ds' (Sum.inl t)
            hfd.expr_flattens t₂ ht₂
          obtain ⟨hok₂, hnd₂⟩ := ih t₂ ⟨E, hd_mem, ht₂⟩ b₂ hlook₂
          exact ⟨b₂, hlook₂, hok₂, hnd₂⟩
        exact flattensDecl_bodyOK_and_nodup_of_traits hnodup_Ds' hd'_mem hfd hwfE htraits
  intro d' hd'_mem
  obtain ⟨d, hd_mem, hfd⟩ := hmem_Ds' d' hd'_mem
  have hwfE : d.expr.WellFormedBodies := hwf_bodies d hd_mem
  have htraits : ∀ t₂ ∈ d.expr.referencedTraits, ∃ b₂,
      Ds'.lookupBody? (Sum.inl t₂) = some b₂ ∧
      BodyOK Ds' (Sum.inl t₂) b₂ ∧
      b₂.dom.Nodup := by
    intro t₂ ht₂
    obtain ⟨b₂, hlook₂⟩ := flattensExpr_referencedTraits_lookup Ds' d.name
      hfd.expr_flattens t₂ ht₂
    obtain ⟨hok₂, hnd₂⟩ := htrait_ok t₂ b₂ hlook₂
    exact ⟨b₂, hlook₂, hok₂, hnd₂⟩
  exact (flattensDecl_bodyOK_and_nodup_of_traits hnodup_Ds' hd'_mem hfd hwfE htraits).1

/-- Left-associative trait-sum expression `e₀ + t₁ + ... + tₙ` (`theorem:cbcsound`). -/
def traitSumExpr (e₀ : TraitExpr Formula) : List TraitName → TraitExpr Formula
  | [] => e₀
  | t :: ts => traitSumExpr (.comp e₀ (.traitRef t)) ts

omit [AssertionLogic Formula] in
private theorem traitSumExpr_wellFormedBodies :
    ∀ (ts : List TraitName) {e₀ : TraitExpr Formula},
      e₀.WellFormedBodies → (traitSumExpr e₀ ts).WellFormedBodies
  | [], _, he => he
  | _ :: ts, _, he => traitSumExpr_wellFormedBodies ts ⟨he, trivial⟩

/-- Program declarations for an incremental `TraitCbC` construction process starting from an
initial abstract trait `t₀ = { MH; }`, followed by concrete/helper traits `t₁ = { Ms₁ }, ...,
tₙ = { Msₙ }`, composed into target class `C = t₀ + t₁ + ... + tₙ` (`theorem:cbcsound`). -/
def cbcProcessDecls (t₀ : TraitName) (mh : MethodHeader Formula)
    (steps : List (TraitName × TraitBody Formula)) (C : ClassName) :
    List (DeclItem Formula) :=
  { name := Sum.inl t₀
    expr := .body { isInterface := false, interfaces := [],
                    methods := [{ header := mh, body := none }] } } ::
  (steps.map fun s ↦ { name := Sum.inl s.1, expr := .body s.2 }) ++
  [{ name := Sum.inr C, expr := traitSumExpr (.traitRef t₀) (steps.map Prod.fst) }]

omit [AssertionLogic Formula] in
/-- Defining equation for `cbcProcessDecls`. -/
theorem cbcProcessDecls_def (t₀ : TraitName) (mh : MethodHeader Formula)
    (steps : List (TraitName × TraitBody Formula)) (C : ClassName) :
    cbcProcessDecls t₀ mh steps C =
      { name := Sum.inl t₀
        expr := .body { isInterface := false, interfaces := [],
                        methods := [{ header := mh, body := none }] } } ::
      (steps.map fun s ↦ { name := Sum.inl s.1, expr := .body s.2 }) ++
      [{ name := Sum.inr C, expr := traitSumExpr (.traitRef t₀) (steps.map Prod.fst) }] :=
  rfl

omit [AssertionLogic Formula] in
private theorem cbcProcessDecls_wellFormed
    (t₀ : TraitName) (mh : MethodHeader Formula)
    (steps : List (TraitName × TraitBody Formula)) (C : ClassName)
    (hnodup : ((cbcProcessDecls t₀ mh steps C).map DeclItem.name).Nodup)
    (hmh : WellFormedHeader mh)
    (hsteps : ∀ s ∈ steps, WellFormedBody s.2) :
    WellFormedDecls (cbcProcessDecls t₀ mh steps C) := by
  refine ⟨hnodup, ⟨fun t ↦ Acc.intro t (fun t₂ hdep ↦ ?_)⟩, fun d hd ↦ ?_⟩
  · rcases hdep with ⟨E, hmem, ht₂⟩
    simp only [cbcProcessDecls, List.mem_append, List.mem_cons, List.mem_map] at hmem
    rcases hmem with (h₀ | ⟨s, _, hs_eq⟩) | (hC | hnil)
    · cases h₀
      exact False.elim (List.not_mem_nil ht₂)
    · cases hs_eq
      exact False.elim (List.not_mem_nil ht₂)
    · injection hC with hname
      cases hname
    · exact False.elim (List.not_mem_nil hnil)
  · simp only [cbcProcessDecls, List.mem_append, List.mem_cons, List.mem_map] at hd
    rcases hd with (rfl | ⟨s, hs, rfl⟩) | (rfl | hnil)
    · exact ⟨List.nodup_nil, by simp, fun m hm ↦ by
        rcases List.mem_singleton.1 hm with rfl
        exact hmh⟩
    · exact hsteps s hs
    · exact traitSumExpr_wellFormedBodies (steps.map Prod.fst) trivial
    · exact False.elim (List.not_mem_nil hnil)

/-- **Sound CbC Process (`theorem:cbcsound`)**: starting from an initial abstract specification
`t₀ = { MH; }` and verified trait construction steps `t₁ = { Ms₁ }, ..., tₙ = { Msₙ }`,
flattening the composed class declaration `C = t₀ + t₁ + ... + tₙ` to `Ds'` guarantees that `Ds'` is
well-typed (`ProgramOK Ds'`) and in particular that the resulting class `C = Body ∈ Ds'` satisfies
`Ds'; C ⊢ Body : OK`. -/
theorem sound_cbc_process
    (t₀ : TraitName) (mh : MethodHeader Formula)
    (steps : List (TraitName × TraitBody Formula)) (C : ClassName)
    (hnodup : ((cbcProcessDecls t₀ mh steps C).map DeclItem.name).Nodup)
    (hmh : WellFormedHeader mh)
    (hsteps : ∀ s ∈ steps, WellFormedBody s.2)
    {Ds' : DeclTable Formula}
    (hflat : FlattensProg (cbcProcessDecls t₀ mh steps C) Ds') :
    ProgramOK Ds' ∧
    ∀ body : TraitBody Formula, FlatDeclItem.mk (Sum.inr C) body ∈ Ds' →
      BodyOK Ds' (Sum.inr C) body := by
  have hok : ProgramOK Ds' :=
    general_soundness (cbcProcessDecls_wellFormed t₀ mh steps C hnodup hmh hsteps) hflat
  exact ⟨hok, fun body hmem ↦ hok ⟨Sum.inr C, body⟩ hmem⟩

end TypingMonotonicityAndSoundness

end Papers.arxiv_2211_15261
