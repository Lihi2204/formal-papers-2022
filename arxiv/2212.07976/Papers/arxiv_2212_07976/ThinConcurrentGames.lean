module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v1), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07976.UniformStrategies

/-!
# Thin Concurrent Games, Isomorphism Families, and Local Uniformity

This module formalizes the connection between bi-invariant uniform strategies and thin concurrent
games from Hugo Paquet, "Bi-invariance for Uniform Strategies on Event Structures"
(`arXiv:2212.07976v1`).

## Main declarations

- `ConfigIso`, `IsoFamily`, `SymEventStructure`, `SymHom`: Polarity-preserving configuration
  bijections, isomorphism families, event structures with symmetry, and symmetry-preserving maps.
- `ThinConcurrentGame`, `symGroupIsoFamily`, `fixesConfig_of_eqOn_of_isNegAut_of_isPosAut`,
  `Game.toThinConcurrentGame`, `CompClosure`, `toThinConcurrentGame_mem_sym_iff_compClosure`:
  Thin concurrent games and the canonical passage from `Game` to `ThinConcurrentGame`, where
  total symmetry equals the composition closure of negative and positive group symmetries.
- `IsThin`, `IsSimReceptive`, `SimStrategy`, `uniformIsoFamily`, `uniformSymHom`:
  `~`-strategies, the isomorphism family induced by a uniform strategy, and symmetry preservation
  of its projection.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v1`):
- `§6.1` (symmetry in event structures and games): `ConfigIso`, `IsoFamily`, `SymEventStructure`,
  `SymHom`, `ThinConcurrentGame`, `symGroupIsoFamily`, `Game.toThinConcurrentGame`,
  `CompClosure`, `toThinConcurrentGame_mem_sym_iff_compClosure`.
- `§6.2` (`~`-strategies and induced symmetry of a uniform strategy): `IsThin`,
  `IsSimReceptive`, `SimStrategy`, `uniformIsoFamily`, `uniformSymHom`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Configuration isomorphisms and isomorphism families -/

/-- A polarity-preserving bijection `dom ≃ cod` between finite configurations of `E`. -/
@[ext]
structure ConfigIso (E : EventStructure.{u}) : Type u where
  /-- Source finite configuration. -/
  dom : Config E
  /-- Target finite configuration. -/
  cod : Config E
  /-- Underlying bijection between configuration event sets. -/
  toEquiv : dom.1 ≃ cod.1
  /-- Preservation of event polarities. -/
  map_pol : ∀ a : dom.1, E.pol (toEquiv a).1 = E.pol a.1

namespace ConfigIso

/-- Coerce a configuration isomorphism `θ : ConfigIso E` to a function `θ.dom.1 → θ.cod.1`. -/
instance instCoeFun {E : EventStructure.{u}} :
    CoeFun (ConfigIso E) (fun θ ↦ θ.dom.1 → θ.cod.1) where
  coe θ := θ.toEquiv

/-- Extensionality for `ConfigIso E` from equal domains, equal codomains, and equal values on
events. -/
theorem ext_apply {E : EventStructure.{u}} {θ₁ θ₂ : ConfigIso E}
    (hdom : θ₁.dom = θ₂.dom) (hcod : θ₁.cod = θ₂.cod)
    (happ : ∀ (a : E.Event) (ha₁ : a ∈ θ₁.dom.1) (ha₂ : a ∈ θ₂.dom.1),
      (θ₁ ⟨a, ha₁⟩).1 = (θ₂ ⟨a, ha₂⟩).1) : θ₁ = θ₂ := by
  cases θ₁
  cases θ₂
  dsimp only at hdom hcod
  subst hdom hcod
  congr
  ext a
  exact happ a.1 a.2 a.2

/-- Identity configuration isomorphism on a finite configuration `x`. -/
protected def id {E : EventStructure.{u}} (x : Config E) : ConfigIso E where
  dom := x
  cod := x
  toEquiv := Equiv.refl x.1
  map_pol _ := rfl

@[simp]
theorem id_dom {E : EventStructure.{u}} (x : Config E) : (ConfigIso.id x).dom = x :=
  rfl

@[simp]
theorem id_cod {E : EventStructure.{u}} (x : Config E) : (ConfigIso.id x).cod = x :=
  rfl

theorem id_apply {E : EventStructure.{u}} (x : Config E) (a : x.1) :
    (ConfigIso.id x a).1 = a.1 :=
  rfl

/-- Inverse configuration isomorphism `θ.cod ≃ θ.dom`. -/
protected def symm {E : EventStructure.{u}} (θ : ConfigIso E) : ConfigIso E where
  dom := θ.cod
  cod := θ.dom
  toEquiv := θ.toEquiv.symm
  map_pol b := by
    have h := θ.map_pol (θ.toEquiv.symm b)
    simpa only [Equiv.apply_symm_apply] using h.symm

@[simp]
theorem symm_dom {E : EventStructure.{u}} (θ : ConfigIso E) : θ.symm.dom = θ.cod :=
  rfl

@[simp]
theorem symm_cod {E : EventStructure.{u}} (θ : ConfigIso E) : θ.symm.cod = θ.dom :=
  rfl

@[simp]
theorem symm_symm {E : EventStructure.{u}} (θ : ConfigIso E) : θ.symm.symm = θ := by
  refine ext_apply rfl rfl fun a ha _ ↦ rfl

theorem symm_apply_apply {E : EventStructure.{u}} (θ : ConfigIso E) (a : θ.dom.1) :
    (θ.symm (θ a)).1 = a.1 :=
  congrArg Subtype.val (θ.toEquiv.symm_apply_apply a)

theorem apply_symm_apply {E : EventStructure.{u}} (θ : ConfigIso E) (b : θ.cod.1) :
    (θ (θ.symm b)).1 = b.1 :=
  congrArg Subtype.val (θ.toEquiv.apply_symm_apply b)

/-- Diagrammatic composition `θ₁` followed by `θ₂` whenever `θ₁.cod = θ₂.dom`. -/
protected def comp {E : EventStructure.{u}} (θ₁ θ₂ : ConfigIso E) (h : θ₁.cod = θ₂.dom) :
    ConfigIso E where
  dom := θ₁.dom
  cod := θ₂.cod
  toEquiv :=
    { toFun := fun a ↦ θ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩
      invFun := fun c ↦ θ₁.toEquiv.symm ⟨(θ₂.toEquiv.symm c).1, h.symm ▸ (θ₂.toEquiv.symm c).2⟩
      left_inv := fun a ↦ by
        rcases θ₁ with ⟨d₁, c₁, e₁, _⟩
        rcases θ₂ with ⟨d₂, c₂, e₂, _⟩
        dsimp only at h a ⊢
        subst h
        change e₁.symm ⟨(e₂.symm (e₂ (e₁ a))).1, (e₂.symm (e₂ (e₁ a))).2⟩ = a
        simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
      right_inv := fun c ↦ by
        rcases θ₁ with ⟨d₁, c₁, e₁, _⟩
        rcases θ₂ with ⟨d₂, c₂, e₂, _⟩
        dsimp only at h c ⊢
        subst h
        change e₂ ⟨(e₁ (e₁.symm (e₂.symm c))).1, (e₁ (e₁.symm (e₂.symm c))).2⟩ = c
        simp only [Subtype.coe_eta, Equiv.apply_symm_apply] }
  map_pol a := (θ₂.map_pol ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩).trans (θ₁.map_pol a)

@[simp]
theorem comp_dom {E : EventStructure.{u}} (θ₁ θ₂ : ConfigIso E) (h : θ₁.cod = θ₂.dom) :
    (ConfigIso.comp θ₁ θ₂ h).dom = θ₁.dom :=
  rfl

@[simp]
theorem comp_cod {E : EventStructure.{u}} (θ₁ θ₂ : ConfigIso E) (h : θ₁.cod = θ₂.dom) :
    (ConfigIso.comp θ₁ θ₂ h).cod = θ₂.cod :=
  rfl

theorem comp_apply {E : EventStructure.{u}} (θ₁ θ₂ : ConfigIso E) (h : θ₁.cod = θ₂.dom)
    (a : θ₁.dom.1) :
    (ConfigIso.comp θ₁ θ₂ h a).1 = (θ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩).1 :=
  rfl

/-- `θ.RestrictsTo θ'` means `θ` is the restriction of `θ'` to `θ.dom ≤ θ'.dom` (with
`θ.cod ≤ θ'.cod`). -/
def RestrictsTo {E : EventStructure.{u}} (θ θ' : ConfigIso E) : Prop :=
  θ.dom ≤ θ'.dom ∧ θ.cod ≤ θ'.cod ∧
    ∀ (a : E.Event) (ha : a ∈ θ.dom.1) (ha' : a ∈ θ'.dom.1),
      (θ' ⟨a, ha'⟩).1 = (θ ⟨a, ha⟩).1

theorem restrictsTo_def {E : EventStructure.{u}} (θ θ' : ConfigIso E) :
    θ.RestrictsTo θ' ↔
      θ.dom ≤ θ'.dom ∧ θ.cod ≤ θ'.cod ∧
        ∀ (a : E.Event) (ha : a ∈ θ.dom.1) (ha' : a ∈ θ'.dom.1),
          (θ' ⟨a, ha'⟩).1 = (θ ⟨a, ha⟩).1 :=
  Iff.rfl

theorem RestrictsTo.dom_le {E : EventStructure.{u}} {θ θ' : ConfigIso E}
    (h : θ.RestrictsTo θ') : θ.dom ≤ θ'.dom :=
  h.1

theorem RestrictsTo.cod_le {E : EventStructure.{u}} {θ θ' : ConfigIso E}
    (h : θ.RestrictsTo θ') : θ.cod ≤ θ'.cod :=
  h.2.1

theorem RestrictsTo.apply {E : EventStructure.{u}} {θ θ' : ConfigIso E}
    (h : θ.RestrictsTo θ') {a : E.Event} (ha : a ∈ θ.dom.1) :
    (θ' ⟨a, h.1 ha⟩).1 = (θ ⟨a, ha⟩).1 :=
  h.2.2 a ha (h.1 ha)

/-- Reflexivity of `ConfigIso.RestrictsTo`. -/
theorem RestrictsTo.refl {E : EventStructure.{u}} (θ : ConfigIso E) : θ.RestrictsTo θ :=
  ⟨le_rfl, le_rfl, fun _ _ _ ↦ rfl⟩

/-- Transitivity of `ConfigIso.RestrictsTo`. -/
theorem RestrictsTo.trans {E : EventStructure.{u}} {θ₁ θ₂ θ₃ : ConfigIso E}
    (h₁ : θ₁.RestrictsTo θ₂) (h₂ : θ₂.RestrictsTo θ₃) : θ₁.RestrictsTo θ₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, fun a ha ha₃ ↦
    (h₂.2.2 a (h₁.1 ha) ha₃).trans (h₁.2.2 a ha (h₁.1 ha))⟩

/-- `θ.PosExt θ'` holds when `θ` restricts to `θ'` and `θ.dom ⊆⁺ θ'.dom`. -/
def PosExt {E : EventStructure.{u}} (θ θ' : ConfigIso E) : Prop :=
  θ.RestrictsTo θ' ∧ θ.dom ⊆⁺ θ'.dom

/-- `θ.NegExt θ'` holds when `θ` restricts to `θ'` and `θ.dom ⊆⁻ θ'.dom`. -/
def NegExt {E : EventStructure.{u}} (θ θ' : ConfigIso E) : Prop :=
  θ.RestrictsTo θ' ∧ θ.dom ⊆⁻ θ'.dom

theorem posExt_def {E : EventStructure.{u}} (θ θ' : ConfigIso E) :
    θ.PosExt θ' ↔ θ.RestrictsTo θ' ∧ θ.dom ⊆⁺ θ'.dom :=
  Iff.rfl

theorem negExt_def {E : EventStructure.{u}} (θ θ' : ConfigIso E) :
    θ.NegExt θ' ↔ θ.RestrictsTo θ' ∧ θ.dom ⊆⁻ θ'.dom :=
  Iff.rfl

/-- Restriction of an endomorphism `f : EventStructure.Hom E E` to a configuration `x : Config E`.
-/
noncomputable def homRestrict {E : EventStructure.{u}} (f : EventStructure.Hom E E)
    (x : Config E) : ConfigIso E where
  dom := x
  cod := f.mapConfig x
  toEquiv := f.localEquiv x
  map_pol a := f.map_pol a.1

@[simp]
theorem homRestrict_dom {E : EventStructure.{u}} (f : EventStructure.Hom E E) (x : Config E) :
    (homRestrict f x).dom = x :=
  rfl

@[simp]
theorem homRestrict_cod {E : EventStructure.{u}} (f : EventStructure.Hom E E) (x : Config E) :
    (homRestrict f x).cod = f.mapConfig x :=
  rfl

theorem homRestrict_apply {E : EventStructure.{u}} (f : EventStructure.Hom E E) (x : Config E)
    (a : x.1) : (homRestrict f x a).1 = f a.1 :=
  rfl

/-- Pushforward of a configuration isomorphism `θ : ConfigIso E` along `p : EventStructure.Hom E F`.
-/
noncomputable def homImage {E F : EventStructure.{u}} (θ : ConfigIso E)
    (p : EventStructure.Hom E F) : ConfigIso F where
  dom := p.mapConfig θ.dom
  cod := p.mapConfig θ.cod
  toEquiv := (p.localEquiv θ.dom).symm.trans (θ.toEquiv.trans (p.localEquiv θ.cod))
  map_pol b := by
    let a := (p.localEquiv θ.dom).symm b
    have hp1 : F.pol (p (θ a).1) = E.pol (θ a).1 := p.map_pol (θ a).1
    have hp2 : E.pol (θ a).1 = E.pol a.1 := θ.map_pol a
    have hp3 : E.pol a.1 = F.pol (p a.1) := (p.map_pol a.1).symm
    have hp4 : p a.1 = b.1 := p.apply_localEquiv_symm θ.dom b
    exact hp1.trans (hp2.trans (hp3.trans (congrArg F.pol hp4)))

@[simp]
theorem homImage_dom {E F : EventStructure.{u}} (θ : ConfigIso E) (p : EventStructure.Hom E F) :
    (θ.homImage p).dom = p.mapConfig θ.dom :=
  rfl

@[simp]
theorem homImage_cod {E F : EventStructure.{u}} (θ : ConfigIso E) (p : EventStructure.Hom E F) :
    (θ.homImage p).cod = p.mapConfig θ.cod :=
  rfl

theorem homImage_apply {E F : EventStructure.{u}} (θ : ConfigIso E) (p : EventStructure.Hom E F)
    (a : θ.dom.1) :
    ((θ.homImage p) ⟨p a.1, ⟨a.1, a.2, rfl⟩⟩).1 = p (θ a).1 := by
  change p (θ ((p.localEquiv θ.dom).symm ⟨p a.1, ⟨a.1, a.2, rfl⟩⟩)).1 = p (θ a).1
  rw [EventStructure.Hom.localEquiv_symm_apply]

end ConfigIso

/-- An isomorphism family on an event structure `E` is a set of polarity-preserving bijections
between configurations containing identities and closed under composition, inversion, restriction,
and extension. -/
@[ext]
structure IsoFamily (E : EventStructure.{u}) : Type u where
  /-- Membership predicate on configuration isomorphisms. -/
  mem : ConfigIso E → Prop
  /-- Closure under identity configuration isomorphisms. -/
  id_mem : ∀ x : Config E, mem (ConfigIso.id x)
  /-- Closure under diagrammatic composition. -/
  comp_mem : ∀ {θ₁ θ₂ : ConfigIso E} (h : θ₁.cod = θ₂.dom),
    mem θ₁ → mem θ₂ → mem (ConfigIso.comp θ₁ θ₂ h)
  /-- Closure under inverses. -/
  symm_mem : ∀ {θ : ConfigIso E}, mem θ → mem θ.symm
  /-- Closure under restriction to any subconfiguration `x' ≤ θ.dom`. -/
  restrict_mem : ∀ {θ : ConfigIso E}, mem θ → ∀ x' : Config E, x' ≤ θ.dom →
    ∃ θ' : ConfigIso E, mem θ' ∧ θ'.dom = x' ∧ θ'.RestrictsTo θ
  /-- Closure under extension to any superconfiguration `θ.dom ≤ x'`. -/
  extend_mem : ∀ {θ : ConfigIso E}, mem θ → ∀ x' : Config E, θ.dom ≤ x' →
    ∃ θ' : ConfigIso E, mem θ' ∧ θ'.dom = x' ∧ θ.RestrictsTo θ'

/-- Membership of a `ConfigIso E` in an `IsoFamily E`. -/
instance instMembershipConfigIsoIsoFamily {E : EventStructure.{u}} :
    Membership (ConfigIso E) (IsoFamily E) where
  mem S θ := S.mem θ

/-- An event structure equipped with an isomorphism family. -/
structure SymEventStructure : Type (u + 1) where
  /-- The underlying event structure with polarity. -/
  es : EventStructure.{u}
  /-- The isomorphism family specifying symmetric configurations. -/
  sym : IsoFamily es

/-- A map of event structures with symmetry is a map of event structures preserving the
isomorphism family. -/
@[ext]
structure SymHom (E F : SymEventStructure.{u}) : Type u where
  /-- The underlying map of event structures. -/
  toHom : EventStructure.Hom E.es F.es
  /-- Preservation of configuration isomorphisms under `homImage`. -/
  map_sym : ∀ {θ : ConfigIso E.es}, θ ∈ E.sym → θ.homImage toHom ∈ F.sym

namespace SymHom

/-- Coerce a symmetry-preserving map to its underlying function on events. -/
instance instCoeFun {E F : SymEventStructure.{u}} :
    CoeFun (SymHom E F) (fun _ ↦ E.es.Event → F.es.Event) where
  coe f := f.toHom

/-- Identity morphism of event structures with symmetry. -/
protected def id (E : SymEventStructure.{u}) : SymHom E E where
  toHom := EventStructure.Hom.id E.es
  map_sym {θ} hθ := by
    have heq : θ.homImage (EventStructure.Hom.id E.es) = θ := by
      refine ConfigIso.ext_apply (EventStructure.Hom.mapConfig_id E.es θ.dom)
        (EventStructure.Hom.mapConfig_id E.es θ.cod) fun a ha₁ ha₂ ↦ ?_
      have h := ConfigIso.homImage_apply θ (EventStructure.Hom.id E.es) ⟨a, ha₂⟩
      simpa only [EventStructure.Hom.id_apply] using h
    rw [heq]
    exact hθ

/-- Composition of symmetry-preserving maps (`g ∘ f`). -/
protected def comp {E F G : SymEventStructure.{u}} (g : SymHom F G) (f : SymHom E F) :
    SymHom E G where
  toHom := EventStructure.Hom.comp g.toHom f.toHom
  map_sym {θ} hθ := by
    have heq : θ.homImage (EventStructure.Hom.comp g.toHom f.toHom) =
        (θ.homImage f.toHom).homImage g.toHom := by
      refine ConfigIso.ext_apply (EventStructure.Hom.mapConfig_comp f.toHom g.toHom θ.dom)
        (EventStructure.Hom.mapConfig_comp f.toHom g.toHom θ.cod) fun c hc₁ hc₂ ↦ ?_
      rcases hc₂ with ⟨b, ⟨a, ha, rfl⟩, rfl⟩
      have h1 := ConfigIso.homImage_apply θ (EventStructure.Hom.comp g.toHom f.toHom) ⟨a, ha⟩
      have h2 := ConfigIso.homImage_apply (θ.homImage f.toHom) g.toHom
        ⟨f.toHom a, ⟨a, ha, rfl⟩⟩
      have h3 := ConfigIso.homImage_apply θ f.toHom ⟨a, ha⟩
      dsimp only [EventStructure.Hom.comp_apply] at h1
      rw [h1, h2]
      exact congrArg g.toHom h3.symm
    rw [heq]
    exact g.map_sym (f.map_sym hθ)

end SymHom

/-! ## Thin concurrent games and group-action isomorphism families -/

/-- A thin concurrent game is an event structure `es` equipped with three isomorphism families
`sym`, `posSym`, and `negSym` such that `posSym, negSym ⊆ sym`, `posSym ∩ negSym` contains only
identities, `posSym` is closed under positive extensions inside `sym`, and `negSym` is closed under
negative extensions inside `sym`. -/
structure ThinConcurrentGame : Type (u + 1) where
  /-- The underlying event structure. -/
  es : EventStructure.{u}
  /-- The total symmetry isomorphism family. -/
  sym : IsoFamily es
  /-- The positive symmetry isomorphism family. -/
  posSym : IsoFamily es
  /-- The negative symmetry isomorphism family. -/
  negSym : IsoFamily es
  /-- Inclusion `posSym ⊆ sym`. -/
  pos_le : ∀ {θ : ConfigIso es}, θ ∈ posSym → θ ∈ sym
  /-- Inclusion `negSym ⊆ sym`. -/
  neg_le : ∀ {θ : ConfigIso es}, θ ∈ negSym → θ ∈ sym
  /-- Intersection of `posSym` and `negSym` consists solely of identity bijections. -/
  pos_inter_neg : ∀ {θ : ConfigIso es},
    θ ∈ posSym → θ ∈ negSym → ∃ x : Config es, θ = ConfigIso.id x
  /-- Closure of `posSym` under positive extensions inside `sym`. -/
  pos_ext_closed : ∀ {θ θ' : ConfigIso es},
    θ ∈ posSym → θ' ∈ sym → θ.PosExt θ' → θ' ∈ posSym
  /-- Closure of `negSym` under negative extensions inside `sym`. -/
  neg_ext_closed : ∀ {θ θ' : ConfigIso es},
    θ ∈ negSym → θ' ∈ sym → θ.NegExt θ' → θ' ∈ negSym

/-- Forget the positive and negative subfamilies of a `ThinConcurrentGame` to obtain its
underlying `SymEventStructure`. -/
def ThinConcurrentGame.toSymEventStructure (A : ThinConcurrentGame.{u}) :
    SymEventStructure.{u} :=
  ⟨A.es, A.sym⟩

/-- The isomorphism family `S_G(E)` induced by a group action `ρ : G →* EventStructure.Aut E`,
consisting of all local restrictions of automorphisms `ρ g` to finite configurations of `E`. -/
def symGroupIsoFamily {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) : IsoFamily E where
  mem θ := ∃ g : G, ρ g • θ.dom = θ.cod ∧ ∀ a : θ.dom.1, (θ a).1 = ρ g a.1
  id_mem x := ⟨1, by simp, fun a ↦ by simp; rfl⟩
  comp_mem {θ₁ θ₂} h := by
    rintro ⟨g₁, hcod₁, happ₁⟩ ⟨g₂, hcod₂, happ₂⟩
    refine ⟨g₂ * g₁, ?_, fun a ↦ ?_⟩
    · dsimp only [ConfigIso.comp_dom, ConfigIso.comp_cod]
      rw [map_mul, mul_smul, hcod₁, h, hcod₂]
    · change (θ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩).1 = ρ (g₂ * g₁) a.1
      rw [map_mul, EventStructure.Aut.mul_apply, happ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩, happ₁ a]
  symm_mem {θ} := by
    rintro ⟨g, hcod, happ⟩
    refine ⟨g⁻¹, ?_, fun b ↦ ?_⟩
    · dsimp only [ConfigIso.symm_dom, ConfigIso.symm_cod]
      rw [map_inv, ← hcod, inv_smul_smul]
    · let b' : θ.cod.1 := b
      have h1 := happ (θ.symm b')
      rw [θ.apply_symm_apply b'] at h1
      have h3 := congrArg (fun e ↦ ρ g⁻¹ e) h1.symm
      rw [← EventStructure.Aut.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        EventStructure.Aut.one_apply] at h3
      exact h3
  restrict_mem {θ} hθ x' hx' := by
    rcases hθ with ⟨g, hcod, happ⟩
    classical
    refine ⟨ConfigIso.homRestrict (ρ g).hom x', ⟨g, rfl, fun _ ↦ rfl⟩, rfl,
      ⟨hx', ?_, fun a ha ha' ↦ happ ⟨a, ha'⟩⟩⟩
    rw [← hcod]
    exact (ρ g).hom.mapConfig_mono hx'
  extend_mem {θ} hθ x' hx' := by
    rcases hθ with ⟨g, hcod, happ⟩
    classical
    refine ⟨ConfigIso.homRestrict (ρ g).hom x', ⟨g, rfl, fun _ ↦ rfl⟩, rfl,
      ⟨hx', ?_, fun a ha ha' ↦ (happ ⟨a, ha⟩).symm⟩⟩
    rw [← hcod]
    exact (ρ g).hom.mapConfig_mono hx'

@[simp]
theorem symGroupIsoFamily_mem_iff {E : EventStructure.{u}} {G : Type*} [Group G]
    (ρ : G →* EventStructure.Aut E) (θ : ConfigIso E) :
    θ ∈ symGroupIsoFamily ρ ↔
      ∃ g : G, ρ g • θ.dom = θ.cod ∧ ∀ a : θ.dom.1, (θ a).1 = ρ g a.1 :=
  Iff.rfl

/-- If a negative automorphism `α` and a positive automorphism `β` agree pointwise on a finite
configuration `x`, then both fix `x` pointwise. -/
theorem fixesConfig_of_eqOn_of_isNegAut_of_isPosAut {E : EventStructure.{u}}
    {α β : EventStructure.Aut E} (hα : IsNegAut α) (hβ : IsPosAut β) {x : Config E}
    (heq : ∀ a ∈ x.1, α a = β a) : FixesConfig α x ∧ FixesConfig β x := by
  have hmain : ∀ a : E.Event, a ∈ x.1 → α a = a ∧ β a = a := by
    intro a
    induction a using E.lt_wf.induction with
    | h a ih =>
      intro ha
      have hfixα : FixesConfig α (E.puncturedDownClosure a) := fun b hb ↦
        (ih b hb (x.downClosed ha (le_of_lt hb))).1
      have hfixβ : FixesConfig β (E.puncturedDownClosure a) := fun b hb ↦
        (ih b hb (x.downClosed ha (le_of_lt hb))).2
      have hle : E.puncturedDownClosure a ≤ E.downClosure a :=
        E.puncturedDownClosure_le_downClosure a
      have hba : ∀ {b}, b ∈ (E.downClosure a).1 → b ∉ (E.puncturedDownClosure a).1 → b = a :=
        fun hb hnb ↦ by
          rcases lt_or_eq_of_le hb with hlt | rfl
          · exact False.elim (hnb hlt)
          · rfl
      cases hpol : E.pol a with
      | pos =>
        have haα : α a = a :=
          hα hfixα ⟨hle, fun _ hb hnb ↦ (hba hb hnb) ▸ hpol⟩ a le_rfl
        exact ⟨haα, (heq a ha).symm.trans haα⟩
      | neg =>
        have haβ : β a = a :=
          hβ hfixβ ⟨hle, fun _ hb hnb ↦ (hba hb hnb) ▸ hpol⟩ a le_rfl
        exact ⟨(heq a ha).trans haβ, haβ⟩
  exact ⟨fun a ha ↦ (hmain a ha).1, fun a ha ↦ (hmain a ha).2⟩

/-- Every game `A` induces a thin concurrent game `A.toThinConcurrentGame` whose negative, positive,
and total isomorphism families come from `A.negAct`, `A.posAct`, and `A.zappaHom`. -/
def Game.toThinConcurrentGame (A : Game.{u}) : ThinConcurrentGame.{u} where
  es := A.es
  sym := symGroupIsoFamily A.zappaHom
  posSym := symGroupIsoFamily A.posAct
  negSym := symGroupIsoFamily A.negAct
  pos_le {θ} := by
    rintro ⟨β, hcod, happ⟩
    refine ⟨ZappaSzepProduct.inl A.distLaw.toMatchedPair β, ?_, ?_⟩
    · simpa only [A.zappaHom_inl] using hcod
    · intro a
      simpa only [A.zappaHom_inl] using happ a
  neg_le {θ} := by
    rintro ⟨α, hcod, happ⟩
    refine ⟨ZappaSzepProduct.inr A.distLaw.toMatchedPair α, ?_, ?_⟩
    · simpa only [A.zappaHom_inr] using hcod
    · intro a
      simpa only [A.zappaHom_inr] using happ a
  pos_inter_neg {θ} := by
    rintro ⟨β, hcodβ, happβ⟩ ⟨α, _, happα⟩
    have heq : ∀ a ∈ θ.dom.1, A.negAct α a = A.posAct β a := fun a ha ↦
      (happα ⟨a, ha⟩).symm.trans (happβ ⟨a, ha⟩)
    have hfix : FixesConfig (A.posAct β) θ.dom :=
      (fixesConfig_of_eqOn_of_isNegAut_of_isPosAut (A.isNegAction α) (A.isPosAction β) heq).2
    refine ⟨θ.dom, ConfigIso.ext_apply rfl (hcodβ.symm.trans hfix.smul_eq) fun a ha₁ ha₂ ↦ ?_⟩
    exact (happβ ⟨a, ha₁⟩).trans (hfix a ha₁)
  pos_ext_closed {θ θ'} := by
    rintro ⟨β, _, happβ⟩ ⟨⟨β', α'⟩, hcod', happ'⟩ ⟨hres, hdom_pos⟩
    have heq : ∀ a ∈ θ.dom.1, A.negAct α' a = A.posAct (β'⁻¹ * β) a := fun a ha ↦ by
      have h1 := happ' ⟨a, hres.dom_le ha⟩
      have h2 := happβ ⟨a, ha⟩
      have h3 := hres.apply ha
      rw [h1, h2] at h3
      have h4 : A.posAct β' (A.negAct α' a) = A.posAct β a := by
        simpa only [A.zappaHom_apply, EventStructure.Aut.mul_apply] using h3
      have h5 := congrArg (fun e ↦ A.posAct β'⁻¹ e) h4
      rw [A.posAct_inv_apply, ← EventStructure.Aut.mul_apply, ← map_mul] at h5
      exact h5
    have hfix_dom : FixesConfig (A.negAct α') θ.dom :=
      (fixesConfig_of_eqOn_of_isNegAut_of_isPosAut
        (A.isNegAction α') (A.isPosAction (β'⁻¹ * β)) heq).1
    have hfix_dom' : FixesConfig (A.negAct α') θ'.dom :=
      A.isNegAction α' hfix_dom hdom_pos
    refine ⟨β', ?_, fun a ↦ ?_⟩
    · rw [← hcod', EventStructure.Aut.smul_config_def, A.zappaHom_apply,
        ← EventStructure.Aut.smul_config_def, mul_smul, hfix_dom'.smul_eq]
    · have h1 := happ' a
      simp only [A.zappaHom_apply, EventStructure.Aut.mul_apply] at h1
      rw [h1, hfix_dom' a.1 a.2]
  neg_ext_closed {θ θ'} := by
    rintro ⟨α, _, happα⟩ ⟨⟨β', α'⟩, hcod', happ'⟩ ⟨hres, hdom_neg⟩
    let p := A.distLaw.dual (β', α')
    have hdual : A.zappaHom ⟨β', α'⟩ = A.negAct p.1 * A.posAct p.2 := by
      rw [A.zappaHom_apply]
      exact A.act_dist_dual_aut β' α'
    have heq : ∀ a ∈ θ.dom.1, A.negAct (p.1⁻¹ * α) a = A.posAct p.2 a := fun a ha ↦ by
      have h1 := happ' ⟨a, hres.dom_le ha⟩
      have h2 := happα ⟨a, ha⟩
      have h3 := hres.apply ha
      rw [h1, h2, hdual, EventStructure.Aut.mul_apply] at h3
      have h4 := congrArg (fun e ↦ A.negAct p.1⁻¹ e) h3.symm
      rw [A.negAct_inv_apply, ← EventStructure.Aut.mul_apply, ← map_mul] at h4
      exact h4
    have hfix_dom : FixesConfig (A.posAct p.2) θ.dom :=
      (fixesConfig_of_eqOn_of_isNegAut_of_isPosAut
        (A.isNegAction (p.1⁻¹ * α)) (A.isPosAction p.2) heq).2
    have hfix_dom' : FixesConfig (A.posAct p.2) θ'.dom :=
      A.isPosAction p.2 hfix_dom hdom_neg
    refine ⟨p.1, ?_, fun a ↦ ?_⟩
    · rw [← hcod', EventStructure.Aut.smul_config_def, hdual,
        ← EventStructure.Aut.smul_config_def, mul_smul, hfix_dom'.smul_eq]
    · have h1 := happ' a
      rw [h1, hdual, EventStructure.Aut.mul_apply, hfix_dom' a.1 a.2]

/-- Closure of a family of configuration isomorphisms under diagrammatic composition. -/
inductive CompClosure {E : EventStructure.{u}} (base : ConfigIso E → Prop) : ConfigIso E → Prop
  | base {θ : ConfigIso E} : base θ → CompClosure base θ
  | comp {θ₁ θ₂ : ConfigIso E} (h : θ₁.cod = θ₂.dom) :
      CompClosure base θ₁ → CompClosure base θ₂ → CompClosure base (ConfigIso.comp θ₁ θ₂ h)

/-- The total isomorphism family of `A.toThinConcurrentGame` equals the closure of
`negSym ∪ posSym` under diagrammatic composition. -/
theorem toThinConcurrentGame_mem_sym_iff_compClosure (A : Game.{u})
    (θ : ConfigIso A.es) :
    θ ∈ A.toThinConcurrentGame.sym ↔
      CompClosure
        (fun η ↦ η ∈ A.toThinConcurrentGame.negSym ∨ η ∈ A.toThinConcurrentGame.posSym) θ := by
  constructor
  · rintro ⟨⟨β, α⟩, hcod, happ⟩
    classical
    let θ₁ := ConfigIso.homRestrict (A.negAct α).hom θ.dom
    let θ₂ := ConfigIso.homRestrict (A.posAct β).hom θ₁.cod
    have hθ₁ : θ₁ ∈ A.toThinConcurrentGame.negSym := ⟨α, rfl, fun _ ↦ rfl⟩
    have hθ₂ : θ₂ ∈ A.toThinConcurrentGame.posSym := ⟨β, rfl, fun _ ↦ rfl⟩
    have heq : θ = ConfigIso.comp θ₁ θ₂ rfl := by
      refine ConfigIso.ext_apply rfl ?_ fun a ha₁ ha₂ ↦ ?_
      · change θ.cod = A.posActConfig β (A.negActConfig α θ.dom)
        rw [← hcod, EventStructure.Aut.smul_config_def, A.zappaHom_apply,
          ← EventStructure.Aut.smul_config_def, mul_smul]
        rfl
      · have h1 := happ ⟨a, ha₁⟩
        rw [A.zappaHom_apply, EventStructure.Aut.mul_apply] at h1
        exact h1
    rw [heq]
    exact CompClosure.comp rfl (CompClosure.base (Or.inl hθ₁)) (CompClosure.base (Or.inr hθ₂))
  · intro hc
    induction hc with
    | base hb =>
      rcases hb with hneg | hpos
      · exact A.toThinConcurrentGame.neg_le hneg
      · exact A.toThinConcurrentGame.pos_le hpos
    | comp h _ _ ih₁ ih₂ =>
      exact A.toThinConcurrentGame.sym.comp_mem h ih₁ ih₂

/-! ## Symmetry in strategies and ~-strategies -/

/-- An isomorphism family `S` on `E` is thin when every positive extension of an identity
configuration isomorphism `id x` inside `S` is itself an identity configuration isomorphism. -/
def IsThin {E : EventStructure.{u}} (S : IsoFamily E) : Prop :=
  ∀ (x : Config E) (θ : ConfigIso E),
    θ ∈ S → ConfigIso.PosExt (ConfigIso.id x) θ → ∃ x' : Config E, θ = ConfigIso.id x'

theorem isThin_def {E : EventStructure.{u}} (S : IsoFamily E) :
    IsThin S ↔ ∀ (x : Config E) (θ : ConfigIso E),
      θ ∈ S → ConfigIso.PosExt (ConfigIso.id x) θ → ∃ x' : Config E, θ = ConfigIso.id x' :=
  Iff.rfl

/-- `~`-receptivity of an isomorphism family `S` over a projection `proj : Hom E A.es`:
negative extensions `x ⊆⁻ y, z` together with a symmetry `θ : proj y ≃ proj z` in `A.sym`
extending `id (proj x)` lift to a symmetry `χ : y ≃ z` in `S` extending `id x` with
`χ.homImage proj = θ`. -/
def IsSimReceptive {A : ThinConcurrentGame.{u}} {E : EventStructure.{u}} (S : IsoFamily E)
    (proj : EventStructure.Hom E A.es) : Prop :=
  ∀ (x y z : Config E), x ⊆⁻ y → x ⊆⁻ z →
    ∀ (θ : ConfigIso A.es), θ ∈ A.sym →
      θ.dom = proj.mapConfig y → θ.cod = proj.mapConfig z →
      (ConfigIso.id (proj.mapConfig x)).RestrictsTo θ →
      ∃ χ : ConfigIso E, χ ∈ S ∧ χ.dom = y ∧ χ.cod = z ∧
        (ConfigIso.id x).RestrictsTo χ ∧ χ.homImage proj = θ

theorem isSimReceptive_def {A : ThinConcurrentGame.{u}} {E : EventStructure.{u}}
    (S : IsoFamily E) (proj : EventStructure.Hom E A.es) :
    IsSimReceptive S proj ↔
      ∀ (x y z : Config E), x ⊆⁻ y → x ⊆⁻ z →
        ∀ (θ : ConfigIso A.es), θ ∈ A.sym →
          θ.dom = proj.mapConfig y → θ.cod = proj.mapConfig z →
          (ConfigIso.id (proj.mapConfig x)).RestrictsTo θ →
          ∃ χ : ConfigIso E, χ ∈ S ∧ χ.dom = y ∧ χ.cod = z ∧
            (ConfigIso.id x).RestrictsTo χ ∧ χ.homImage proj = θ :=
  Iff.rfl

/-- A `~`-strategy on a thin concurrent game `A`: an event structure with symmetry `(es, sym)`
and a symmetry-preserving strategy projection `proj : es → A.es` satisfying thinness and
`~`-receptivity. -/
structure SimStrategy (A : ThinConcurrentGame.{u}) : Type (u + 1) where
  /-- Underlying event structure of the `~`-strategy. -/
  es : EventStructure.{u}
  /-- Isomorphism family on `es`. -/
  sym : IsoFamily es
  /-- Strategy projection map into `A.es`. -/
  proj : EventStructure.Hom es A.es
  /-- Receptivity and courtesy of `proj`. -/
  isStrategy : IsStrategyMap proj
  /-- Symmetry preservation of `proj`. -/
  map_sym : ∀ {θ : ConfigIso es}, θ ∈ sym → θ.homImage proj ∈ A.sym
  /-- Thinness axiom on `sym`. -/
  thin : IsThin sym
  /-- `~`-receptivity axiom for `sym` over `proj`. -/
  simReceptive : IsSimReceptive sym proj

namespace SimStrategy

/-- Forget the strategy axioms of a `~`-strategy to obtain its `SymEventStructure`. -/
def toSymEventStructure {A : ThinConcurrentGame.{u}} (σ : SimStrategy A) :
    SymEventStructure.{u} :=
  ⟨σ.es, σ.sym⟩

/-- Projection of a `~`-strategy as a map of event structures with symmetry. -/
def toSymHom {A : ThinConcurrentGame.{u}} (σ : SimStrategy A) :
    SymHom σ.toSymEventStructure A.toSymEventStructure where
  toHom := σ.proj
  map_sym := σ.map_sym

end SimStrategy

/-- The isomorphism family `S_φ(σ)` induced on `σ.es` by a uniform strategy `σ`, consisting of all
local restrictions of `σ.phiMap α` (`α : A.Neg`) to finite configurations of `σ.es`. -/
def uniformIsoFamily {A : Game.{u}} (σ : UniformStrategy A) : IsoFamily σ.es where
  mem θ := ∃ α : A.Neg,
    (σ.phiMap α).toHom.mapConfig θ.dom = θ.cod ∧ ∀ a : θ.dom.1, (θ a).1 = σ.phiMap α a.1
  id_mem x := ⟨1, σ.unif.map_one_mapConfig x, fun a ↦ (σ.unif.map_one_apply a.1).symm⟩
  comp_mem {θ₁ θ₂} h := by
    rintro ⟨α, hcod₁, happ₁⟩ ⟨α', hcod₂, happ₂⟩
    let α₁ := (A.distLaw (α', ((σ.phiMap α).posIndex θ₁.dom)⁻¹)).2
    have hr : (A.distLaw (α₁, (σ.phiMap α).posIndex θ₁.dom)).2 = α' :=
      σ.unif.right_surj_distLaw α α' θ₁.dom
    refine ⟨α₁ * α, ?_, fun a ↦ ?_⟩
    · dsimp only [ConfigIso.comp_dom, ConfigIso.comp_cod]
      have hassoc : (σ.phiMap (α₁ * α)).toHom.mapConfig θ₁.dom =
          (σ.phiMap (A.distLaw (α₁, (σ.phiMap α).posIndex θ₁.dom)).2).toHom.mapConfig
            ((σ.phiMap α).toHom.mapConfig θ₁.dom) :=
        σ.unif.assoc_mapConfig α₁ α θ₁.dom
      rw [hr, hcod₁, h, hcod₂] at hassoc
      exact hassoc
    · have hassoc : (σ.phiMap (α₁ * α)) a.1 =
          (σ.phiMap (A.distLaw (α₁, (σ.phiMap α).posIndex θ₁.dom)).2) ((σ.phiMap α) a.1) :=
        σ.unif.assoc_apply α₁ α θ₁.dom a.2
      rw [hr] at hassoc
      change (θ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩).1 = σ.phiMap (α₁ * α) a.1
      rw [happ₂ ⟨(θ₁ a).1, h ▸ (θ₁ a).2⟩, happ₁ a]
      exact hassoc.symm
  symm_mem {θ} := by
    rintro ⟨α, hcod, happ⟩
    let β := (A.distLaw (α⁻¹, (σ.phiMap α).posIndex θ.dom)).2
    refine ⟨β, ?_, fun b ↦ ?_⟩
    · dsimp only [ConfigIso.symm_dom, ConfigIso.symm_cod]
      have hinv : (σ.phiMap β).toHom.mapConfig ((σ.phiMap α).toHom.mapConfig θ.dom) = θ.dom :=
        σ.unif.left_inv_mapConfig α θ.dom
      rw [hcod] at hinv
      exact hinv
    · let a := θ.toEquiv.symm b
      have hinv : (σ.phiMap β) ((σ.phiMap α) a.1) = a.1 :=
        σ.unif.left_inv_apply α θ.dom a.2
      have ha : (θ a).1 = b.1 := θ.apply_symm_apply b
      have hpa : (σ.phiMap α) a.1 = b.1 := (happ a).symm.trans ha
      have hsymm : (θ.symm b).1 = a.1 := rfl
      rw [hsymm, ← hpa]
      exact hinv.symm
  restrict_mem {θ} hθ x' hx' := by
    rcases hθ with ⟨α, hcod, happ⟩
    classical
    refine ⟨ConfigIso.homRestrict (σ.phiMap α).toHom x', ⟨α, rfl, fun _ ↦ rfl⟩, rfl,
      ⟨hx', ?_, fun a ha ha' ↦ happ ⟨a, ha'⟩⟩⟩
    rw [← hcod]
    exact (σ.phiMap α).toHom.mapConfig_mono hx'
  extend_mem {θ} hθ x' hx' := by
    rcases hθ with ⟨α, hcod, happ⟩
    classical
    refine ⟨ConfigIso.homRestrict (σ.phiMap α).toHom x', ⟨α, rfl, fun _ ↦ rfl⟩, rfl,
      ⟨hx', ?_, fun a ha ha' ↦ (happ ⟨a, ha⟩).symm⟩⟩
    rw [← hcod]
    exact (σ.phiMap α).toHom.mapConfig_mono hx'

@[simp]
theorem uniformIsoFamily_mem_iff {A : Game.{u}} (σ : UniformStrategy A) (θ : ConfigIso σ.es) :
    θ ∈ uniformIsoFamily σ ↔
      ∃ α : A.Neg, (σ.phiMap α).toHom.mapConfig θ.dom = θ.cod ∧
        ∀ a : θ.dom.1, (θ a).1 = σ.phiMap α a.1 :=
  Iff.rfl

/-- For any uniform strategy `σ` on `A`, its projection `σ.proj` is a map of event structures
with symmetry `(σ.es, uniformIsoFamily σ) → (A.es, A.toThinConcurrentGame.sym)`. -/
def uniformSymHom {A : Game.{u}} (σ : UniformStrategy A) :
    SymHom ⟨σ.es, uniformIsoFamily σ⟩ A.toThinConcurrentGame.toSymEventStructure where
  toHom := σ.proj
  map_sym {θ} hθ := by
    rcases hθ with ⟨α, hcod, happ⟩
    let β := (σ.phiMap α).posIndex θ.dom
    refine ⟨⟨β⁻¹, α⟩, ?_, fun a ↦ ?_⟩
    · have hmc := (σ.phiMap α).mapConfig_comm θ.dom
      have hmc' : A.posActConfig β (σ.proj.mapConfig ((σ.phiMap α).toHom.mapConfig θ.dom)) =
          A.negActConfig α (σ.proj.mapConfig θ.dom) :=
        hmc.trans (EventStructure.Hom.mapConfig_comp σ.proj (A.negAct α).hom θ.dom)
      have hcod' : (σ.phiMap α).toHom.mapConfig θ.dom = θ.cod := hcod
      rw [hcod'] at hmc'
      have h1 := congrArg (A.posActConfig β⁻¹) hmc'
      rw [A.posActConfig_inv_cancel] at h1
      change A.zappaHom ⟨β⁻¹, α⟩ • (θ.homImage σ.proj).dom = (θ.homImage σ.proj).cod
      rw [ConfigIso.homImage_dom, ConfigIso.homImage_cod, EventStructure.Aut.smul_config_def,
        A.zappaHom_apply, ← EventStructure.Aut.smul_config_def, mul_smul]
      exact h1.symm
    · rcases a.2 with ⟨e, he, hae⟩
      have ha_sub : a = ⟨σ.proj e, ⟨e, he, rfl⟩⟩ := Subtype.ext hae.symm
      rw [ha_sub]
      have him := ConfigIso.homImage_apply θ σ.proj ⟨e, he⟩
      change ((θ.homImage σ.proj) ⟨σ.proj e, ⟨e, he, rfl⟩⟩).1 =
          A.zappaHom ⟨β⁻¹, α⟩ (σ.proj e)
      rw [him, happ ⟨e, he⟩]
      have hc : A.posAct β (σ.proj (σ.phiMap α e)) = A.negAct α (σ.proj e) :=
        σ.unif.diagram_comm α θ.dom he
      have h1 := congrArg (fun b ↦ A.posAct β⁻¹ b) hc
      simp only [A.posAct_inv_apply, A.zappaHom_apply, EventStructure.Aut.mul_apply] at h1 ⊢
      exact h1

end Papers.arxiv_2212_07976
