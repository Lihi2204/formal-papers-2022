module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07976.Games

/-!
# Strategies, Strict and Weak Maps, and the Kleisli Functor

This module formalizes strategies on a game, strict and weak maps of strategies, the category
`Strategy A` of strategies and weak maps, and the faithful (non-injective on objects) Kleisli
functor into `Kleisli (writerTypeMonad A.Pos)` from Hugo Paquet, "Bi-invariance for Uniform
Strategies on Event Structures" (`arXiv:2212.07976v4`).

## Main declarations

- `IsStrategyMap`, `isStrategyMap_def`, `IsStrategyMap.courtesy_unique`,
  `IsStrategyMap.courtesy_existsUnique`, `IsStrategyMap.id`, `IsStrategyMap.comp`,
  `IsStrategyMap.comp_iso`, `IsStrategyMap.comp_aut`: Receptivity and courtesy axioms for
  strategy projection maps and stability under isomorphisms and automorphisms.
- `Strategy`, `Strategy.id`: Strategies on a game `A` and the canonical identity strategy.
- `StrictStrategyMap`, `StrictStrategyMap.id`, `StrictStrategyMap.comp`,
  `StrictStrategyMap.toHom_comp_proj`: Strict maps of strategies strictly commuting with
  projections.
- `WeakStrategyMap`, `WeakStrategyMap.mapConfig_comm`, `WeakStrategyMap.ofStrict`,
  `WeakStrategyMap.ofGlobal`, `WeakStrategyMap.ofGlobal_iff`: Weak maps of strategies allowing
  configuration-indexed positive symmetries, including strict and global special cases.
- `instCategoryStrategy`: The category structure on `Strategy A` with weak maps as morphisms.
- `stratToKleisliFunctor`, `instFaithfulStratToKleisliFunctor`: Faithful functor from
  `Strategy A` to `Kleisli (writerTypeMonad A.Pos)`.
- `onePosES`, `twoPosES`, `twoPosGame`, `twoPosStratFalse`, `twoPosStratTrue`,
  `exists_stratToKleisliFunctor_not_injective_on_obj`: Witness showing `stratToKleisliFunctor`
  is not injective on objects.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§3` (strategies on a game): `IsStrategyMap`, `IsStrategyMap.receptive`,
  `IsStrategyMap.courteous`, `IsStrategyMap.courtesy_unique`,
  `IsStrategyMap.courtesy_existsUnique`, `Strategy`, `Strategy.id`.
- `§3` (strict and weak maps of strategies, global reindexing): `StrictStrategyMap`,
  `StrictStrategyMap.toHom`, `StrictStrategyMap.comm`, `StrictStrategyMap.toHom_comp_proj`,
  `WeakStrategyMap`, `WeakStrategyMap.toHom`, `WeakStrategyMap.posIndex`,
  `WeakStrategyMap.comm`, `WeakStrategyMap.mapConfig_comm`, `WeakStrategyMap.ofStrict`,
  `WeakStrategyMap.ofGlobal`, `WeakStrategyMap.ofGlobal_iff`.
- `§3` (category of strategies and Kleisli functor): `instCategoryStrategy`,
  `stratToKleisliFunctor`, `instFaithfulStratToKleisliFunctor`, `onePosES`, `twoPosES`,
  `twoPosGame`, `twoPosStratFalse`, `twoPosStratTrue`,
  `exists_stratToKleisliFunctor_not_injective_on_obj`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Strategy maps and strategies -/

/-- A map of event structures `proj : EventStructure.Hom E B` is a strategy map when it satisfies
receptivity (`proj.mapConfig x ⊆⁻ z` lifts uniquely above `x`) and courtesy
(`z ⊆⁺ proj.mapConfig x` restricts below `x`). -/
structure IsStrategyMap {E B : EventStructure.{u}} (proj : EventStructure.Hom E B) : Prop where
  /-- Receptivity: negative extensions in `B` lift uniquely from `proj.mapConfig x`. -/
  receptive : ∀ (x : Config E) (z : Config B),
    proj.mapConfig x ⊆⁻ z → ∃! y : Config E, x ≤ y ∧ proj.mapConfig y = z
  /-- Courtesy: positive restrictions below `proj.mapConfig x` come from subconfigurations of `x`.
  -/
  courteous : ∀ (x : Config E) (z : Config B),
    z ⊆⁺ proj.mapConfig x → ∃ y : Config E, y ≤ x ∧ proj.mapConfig y = z

/-- Unfolding lemma for `IsStrategyMap`. -/
theorem isStrategyMap_def {E B : EventStructure.{u}} (proj : EventStructure.Hom E B) :
    IsStrategyMap proj ↔
      (∀ (x : Config E) (z : Config B),
        proj.mapConfig x ⊆⁻ z → ∃! y : Config E, x ≤ y ∧ proj.mapConfig y = z) ∧
      (∀ (x : Config E) (z : Config B),
        z ⊆⁺ proj.mapConfig x → ∃ y : Config E, y ≤ x ∧ proj.mapConfig y = z) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨hr, hc⟩ ↦ ⟨hr, hc⟩⟩

namespace IsStrategyMap

/-- Local injectivity of `proj` on `x` makes the subconfiguration `y ≤ x` in the courtesy axiom
necessarily unique. -/
theorem courtesy_unique {E B : EventStructure.{u}} {proj : EventStructure.Hom E B}
    {x y₁ y₂ : Config E} (hy₁ : y₁ ≤ x) (hy₂ : y₂ ≤ x)
    (heq : proj.mapConfig y₁ = proj.mapConfig y₂) : y₁ = y₂ := by
  refine Config.ext (Set.ext fun a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩)
  · have him : proj a ∈ (proj.mapConfig y₂).1 := by
      rw [← heq]
      exact ⟨a, ha, rfl⟩
    rcases him with ⟨b, hb, hba⟩
    exact (proj.injOn_config x (hy₂ hb) (hy₁ ha) hba) ▸ hb
  · have him : proj a ∈ (proj.mapConfig y₁).1 := by
      rw [heq]
      exact ⟨a, ha, rfl⟩
    rcases him with ⟨b, hb, hba⟩
    exact (proj.injOn_config x (hy₁ hb) (hy₂ ha) hba) ▸ hb

/-- Unique existence version of courtesy for a strategy map. -/
theorem courtesy_existsUnique {E B : EventStructure.{u}} {proj : EventStructure.Hom E B}
    (h : IsStrategyMap proj) (x : Config E) (z : Config B)
    (hz : z ⊆⁺ proj.mapConfig x) :
    ∃! y : Config E, y ≤ x ∧ proj.mapConfig y = z := by
  obtain ⟨y, hyx, hyz⟩ := h.courteous x z hz
  exact ⟨y, ⟨hyx, hyz⟩, fun y' ⟨hy'x, hy'z⟩ ↦ courtesy_unique hy'x hyx (hy'z.trans hyz.symm)⟩

/-- The identity map on any event structure is a strategy map. -/
theorem id (E : EventStructure.{u}) : IsStrategyMap (EventStructure.Hom.id E) where
  receptive x z hz := by
    rw [EventStructure.Hom.mapConfig_id] at hz
    refine ⟨z, ⟨hz.le, EventStructure.Hom.mapConfig_id E z⟩, fun y hy ↦ ?_⟩
    simpa only [EventStructure.Hom.mapConfig_id] using hy.2
  courteous x z hz := by
    rw [EventStructure.Hom.mapConfig_id] at hz
    exact ⟨z, hz.le, EventStructure.Hom.mapConfig_id E z⟩

/-- Every isomorphism of event structures is a strategy map. -/
theorem of_iso {B C : EventStructure.{u}} (e : B ≅ C) :
    IsStrategyMap (e.hom : EventStructure.Hom B C) := by
  let f : EventStructure.Hom B C := e.hom
  let g : EventStructure.Hom C B := e.inv
  have hgf : EventStructure.Hom.comp g f = EventStructure.Hom.id B := e.hom_inv_id
  have hfg : EventStructure.Hom.comp f g = EventStructure.Hom.id C := e.inv_hom_id
  have gf_cfg (w : Config B) : g.mapConfig (f.mapConfig w) = w := by
    rw [← EventStructure.Hom.mapConfig_comp, hgf, EventStructure.Hom.mapConfig_id]
  have fg_cfg (z : Config C) : f.mapConfig (g.mapConfig z) = z := by
    rw [← EventStructure.Hom.mapConfig_comp, hfg, EventStructure.Hom.mapConfig_id]
  refine ⟨fun x z hz ↦ ?_, fun x z hz ↦ ?_⟩
  · have hsub : x ⊆⁻ g.mapConfig z := by
      have h := g.map_negExt hz
      change g.mapConfig (f.mapConfig x) ⊆⁻ g.mapConfig z at h
      rwa [gf_cfg] at h
    refine ⟨g.mapConfig z, ⟨hsub.le, fg_cfg z⟩, fun y hy ↦ ?_⟩
    have hy' : f.mapConfig y = z := hy.2
    rw [← gf_cfg y, hy']
  · have hsub : g.mapConfig z ⊆⁺ x := by
      have h := g.map_posExt hz
      change g.mapConfig z ⊆⁺ g.mapConfig (f.mapConfig x) at h
      rwa [gf_cfg] at h
    exact ⟨g.mapConfig z, hsub.le, fg_cfg z⟩

/-- Composition of strategy maps is a strategy map. -/
theorem comp {E B C : EventStructure.{u}} {g : EventStructure.Hom B C}
    {f : EventStructure.Hom E B} (hg : IsStrategyMap g) (hf : IsStrategyMap f) :
    IsStrategyMap (EventStructure.Hom.comp g f) where
  receptive x z hz := by
    rw [EventStructure.Hom.mapConfig_comp] at hz
    obtain ⟨w, ⟨hw_le, hw_eq⟩, hw_uniq⟩ := hg.receptive (f.mapConfig x) z hz
    have hfx_neg : f.mapConfig x ⊆⁻ w := by
      refine ⟨hw_le, fun b hbw hbfx ↦ ?_⟩
      have hgbz : g b ∈ z.1 := by
        rw [← hw_eq]
        exact ⟨b, hbw, rfl⟩
      have hgbfx : g b ∉ (g.mapConfig (f.mapConfig x)).1 := by
        rintro ⟨b', hb', hbb'⟩
        exact hbfx ((g.injOn_config w (hw_le hb') hbw hbb') ▸ hb')
      exact (g.map_pol b).symm.trans (hz.2 (g b) hgbz hgbfx)
    obtain ⟨y, ⟨hy_le, hy_eq⟩, hy_uniq⟩ := hf.receptive x w hfx_neg
    refine ⟨y, ⟨hy_le, ?_⟩, fun y' ⟨hy'_le, hy'_eq⟩ ↦ ?_⟩
    · rw [EventStructure.Hom.mapConfig_comp, hy_eq, hw_eq]
    · rw [EventStructure.Hom.mapConfig_comp] at hy'_eq
      exact hy_uniq y' ⟨hy'_le, hw_uniq (f.mapConfig y') ⟨f.mapConfig_mono hy'_le, hy'_eq⟩⟩
  courteous x z hz := by
    rw [EventStructure.Hom.mapConfig_comp] at hz
    obtain ⟨w, hw_le, hw_eq⟩ := hg.courteous (f.mapConfig x) z hz
    have hw_pos : w ⊆⁺ f.mapConfig x := by
      refine ⟨hw_le, fun b hbfx hbw ↦ ?_⟩
      have hgb_mem : g b ∈ (g.mapConfig (f.mapConfig x)).1 := ⟨b, hbfx, rfl⟩
      have hgb_notin : g b ∉ z.1 := by
        intro hgbz
        rw [← hw_eq] at hgbz
        rcases hgbz with ⟨b', hb'w, hbb'⟩
        exact hbw ((g.injOn_config (f.mapConfig x) (hw_le hb'w) hbfx hbb') ▸ hb'w)
      exact (g.map_pol b).symm.trans (hz.2 (g b) hgb_mem hgb_notin)
    obtain ⟨y, hy_le, hy_eq⟩ := hf.courteous x w hw_pos
    exact ⟨y, hy_le, by rw [EventStructure.Hom.mapConfig_comp, hy_eq, hw_eq]⟩

/-- Post-composing a strategy map with an isomorphism of event structures yields a strategy map.
-/
theorem comp_iso {E B C : EventStructure.{u}} {proj : EventStructure.Hom E B}
    (h : IsStrategyMap proj) (e : B ≅ C) :
    IsStrategyMap (EventStructure.Hom.comp (e.hom : EventStructure.Hom B C) proj) :=
  (of_iso e).comp h

/-- Post-composing a strategy map with an automorphism of `B` yields a strategy map. -/
theorem comp_aut {E B : EventStructure.{u}} {proj : EventStructure.Hom E B}
    (h : IsStrategyMap proj) (α : EventStructure.Aut B) :
    IsStrategyMap (EventStructure.Hom.comp α.hom proj) :=
  h.comp_iso α.asIso

end IsStrategyMap

/-- A strategy on a game `A` consists of an event structure `es` together with a strategy
projection map `proj : EventStructure.Hom es A.es`. -/
structure Strategy (A : Game.{u}) : Type (u + 1) where
  /-- The underlying event structure of the strategy. -/
  es : EventStructure.{u}
  /-- The projection map from `es` into the underlying event structure of `A`. -/
  proj : EventStructure.Hom es A.es
  /-- Witness that `proj` satisfies receptivity and courtesy. -/
  isStrategy : IsStrategyMap proj

namespace Strategy

/-- The canonical identity strategy on a game `A`, with underlying event structure `A.es` and
identity projection. -/
def id (A : Game.{u}) : Strategy A where
  es := A.es
  proj := EventStructure.Hom.id A.es
  isStrategy := IsStrategyMap.id A.es

@[simp]
theorem id_es (A : Game.{u}) : (Strategy.id A).es = A.es :=
  rfl

@[simp]
theorem id_proj (A : Game.{u}) : (Strategy.id A).proj = EventStructure.Hom.id A.es :=
  rfl

/-- Every game admits at least its identity strategy. -/
instance instInhabited (A : Game.{u}) : Inhabited (Strategy A) :=
  ⟨Strategy.id A⟩

/-- Extensionality for strategies with equal underlying event structures and heterogeneous equal
projections. -/
theorem ext_of_eq {A : Game.{u}} {σ τ : Strategy A} (hes : σ.es = τ.es)
    (hproj : HEq σ.proj τ.proj) : σ = τ := by
  cases σ
  cases τ
  dsimp only at hes hproj
  subst hes
  cases eq_of_heq hproj
  rfl

end Strategy

/-! ## Strict maps of strategies -/

/-- A strict map of strategies `σ → τ` on a game `A` is a map of event structures
`toHom : σ.es → τ.es` strictly commuting with the strategy projections. -/
@[ext]
structure StrictStrategyMap {A : Game.{u}} (σ τ : Strategy A) : Type u where
  /-- The underlying map of event structures. -/
  toHom : EventStructure.Hom σ.es τ.es
  /-- Strict projection commutation `τ.proj ∘ toHom = σ.proj`. -/
  comm : ∀ e : σ.es.Event, τ.proj (toHom e) = σ.proj e

namespace StrictStrategyMap

/-- Coerce a strict map of strategies to its underlying function on events. -/
instance instFunLike {A : Game.{u}} {σ τ : Strategy A} :
    FunLike (StrictStrategyMap σ τ) σ.es.Event τ.es.Event where
  coe f := f.toHom
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact EventStructure.Hom.ext (congrFun h)

@[simp]
theorem coe_toHom {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ) :
    (f.toHom : σ.es.Event → τ.es.Event) = f :=
  rfl

/-- Extensionality for strict maps of strategies via evaluation on events. -/
theorem ext_apply {A : Game.{u}} {σ τ : Strategy A} {f g : StrictStrategyMap σ τ}
    (h : ∀ e : σ.es.Event, f e = g e) : f = g :=
  StrictStrategyMap.ext (EventStructure.Hom.ext h)

/-- The identity strict map on a strategy `σ`. -/
protected def id {A : Game.{u}} (σ : Strategy A) : StrictStrategyMap σ σ where
  toHom := EventStructure.Hom.id σ.es
  comm _ := rfl

/-- Composition of strict maps of strategies (`g ∘ f`). -/
protected def comp {A : Game.{u}} {σ τ ρ : Strategy A}
    (g : StrictStrategyMap τ ρ) (f : StrictStrategyMap σ τ) : StrictStrategyMap σ ρ where
  toHom := EventStructure.Hom.comp g.toHom f.toHom
  comm e := (g.comm (f.toHom e)).trans (f.comm e)

@[simp]
theorem id_toHom {A : Game.{u}} (σ : Strategy A) :
    (StrictStrategyMap.id σ).toHom = EventStructure.Hom.id σ.es :=
  rfl

@[simp]
theorem comp_toHom {A : Game.{u}} {σ τ ρ : Strategy A}
    (g : StrictStrategyMap τ ρ) (f : StrictStrategyMap σ τ) :
    (StrictStrategyMap.comp g f).toHom = EventStructure.Hom.comp g.toHom f.toHom :=
  rfl

@[simp]
theorem id_apply {A : Game.{u}} (σ : Strategy A) (e : σ.es.Event) :
    StrictStrategyMap.id σ e = e :=
  rfl

@[simp]
theorem comp_apply {A : Game.{u}} {σ τ ρ : Strategy A}
    (g : StrictStrategyMap τ ρ) (f : StrictStrategyMap σ τ) (e : σ.es.Event) :
    StrictStrategyMap.comp g f e = g (f e) :=
  rfl

/-- Strict projection triangle as an equality of maps of event structures. -/
@[simp]
theorem toHom_comp_proj {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ) :
    EventStructure.Hom.comp τ.proj f.toHom = σ.proj :=
  EventStructure.Hom.ext f.comm

/-- Strict projection commutation on finite configurations. -/
theorem mapConfig_comm {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ)
    (x : Config σ.es) : τ.proj.mapConfig (f.toHom.mapConfig x) = σ.proj.mapConfig x := by
  rw [← EventStructure.Hom.mapConfig_comp, toHom_comp_proj]

end StrictStrategyMap

/-! ## Weak maps of strategies -/

/-- A weak map of strategies `σ → τ` on a game `A` consists of a map of event structures
`toHom : σ.es → τ.es` together with a configuration-indexed positive symmetry `posIndex x : A.Pos`
satisfying `A.posAct (posIndex x) (τ.proj (toHom e)) = σ.proj e` for every `e ∈ x`. -/
@[ext]
structure WeakStrategyMap {A : Game.{u}} (σ τ : Strategy A) : Type u where
  /-- The underlying map of event structures. -/
  toHom : EventStructure.Hom σ.es τ.es
  /-- Configuration-indexed Player symmetry witnessing local projection compatibility. -/
  posIndex : Config σ.es → A.Pos
  /-- Local projection commutation `p_σ = f[x] ∘ p_τ ∘ f` on every event of `x`. -/
  comm : ∀ (x : Config σ.es) (e : σ.es.Event),
    e ∈ x.1 → A.posAct (posIndex x) (τ.proj (toHom e)) = σ.proj e

namespace WeakStrategyMap

/-- Coerce a weak map of strategies to its underlying function on events. -/
instance instCoeFun {A : Game.{u}} {σ τ : Strategy A} :
    CoeFun (WeakStrategyMap σ τ) (fun _ ↦ σ.es.Event → τ.es.Event) where
  coe f := f.toHom

/-- Extensionality for weak maps of strategies via event images and `posIndex`. -/
theorem ext_apply {A : Game.{u}} {σ τ : Strategy A} {f g : WeakStrategyMap σ τ}
    (htom : ∀ e : σ.es.Event, f e = g e)
    (hpos : ∀ x : Config σ.es, f.posIndex x = g.posIndex x) : f = g :=
  WeakStrategyMap.ext (EventStructure.Hom.ext htom) (funext hpos)

/-- Coerced event form of the local projection commutation condition `comm`. -/
theorem apply_comm {A : Game.{u}} {σ τ : Strategy A} (f : WeakStrategyMap σ τ)
    (x : Config σ.es) {e : σ.es.Event} (he : e ∈ x.1) :
    A.posAct (f.posIndex x) (τ.proj (f e)) = σ.proj e :=
  f.comm x e he

/-- Local configuration-level projection commutation:
`A.posActConfig (f.posIndex x) (τ.proj.mapConfig (f.toHom.mapConfig x)) = σ.proj.mapConfig x`. -/
theorem mapConfig_comm {A : Game.{u}} {σ τ : Strategy A} (f : WeakStrategyMap σ τ)
    (x : Config σ.es) :
    A.posActConfig (f.posIndex x) (τ.proj.mapConfig (f.toHom.mapConfig x)) =
      σ.proj.mapConfig x := by
  refine Config.ext (Set.ext fun a ↦ ?_)
  rw [A.mem_posActConfig_iff]
  simp only [EventStructure.Hom.mem_mapConfig_iff]
  constructor
  · rintro ⟨b, ⟨e, he, rfl⟩, hba⟩
    refine ⟨e, he, ?_⟩
    rw [← f.comm x e he, hba, Game.posAct_apply_inv]
  · rintro ⟨e, he, rfl⟩
    refine ⟨f.toHom e, ⟨e, he, rfl⟩, ?_⟩
    rw [← f.comm x e he, Game.posAct_inv_apply]

/-- View a strict map of strategies as a weak map with constant trivial `posIndex := 1`. -/
def ofStrict {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ) :
    WeakStrategyMap σ τ where
  toHom := f.toHom
  posIndex := fun _ ↦ 1
  comm _ e _ := by
    simp only [map_one, EventStructure.Aut.one_apply]
    exact f.comm e

@[simp]
theorem ofStrict_toHom {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ) :
    (ofStrict f).toHom = f.toHom :=
  rfl

@[simp]
theorem ofStrict_posIndex {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ)
    (x : Config σ.es) : (ofStrict f).posIndex x = 1 :=
  rfl

@[simp]
theorem ofStrict_apply {A : Game.{u}} {σ τ : Strategy A} (f : StrictStrategyMap σ τ)
    (e : σ.es.Event) : ofStrict f e = f e :=
  rfl

/-- Embedding strict maps as weak maps is injective. -/
theorem ofStrict_injective {A : Game.{u}} {σ τ : Strategy A} :
    Function.Injective (ofStrict (A := A) (σ := σ) (τ := τ)) := by
  intro f g h
  exact StrictStrategyMap.ext (congrArg WeakStrategyMap.toHom h)

/-- Construct a weak map of strategies with global Player reindexing `posIndex := fun _ ↦ β`
from `∀ e, A.posAct β (τ.proj (h e)) = σ.proj e`. -/
def ofGlobal {A : Game.{u}} {σ τ : Strategy A} (h : EventStructure.Hom σ.es τ.es)
    (β : A.Pos) (hcomm : ∀ e : σ.es.Event, A.posAct β (τ.proj (h e)) = σ.proj e) :
    WeakStrategyMap σ τ where
  toHom := h
  posIndex := fun _ ↦ β
  comm _ e _ := hcomm e

@[simp]
theorem ofGlobal_toHom {A : Game.{u}} {σ τ : Strategy A} (h : EventStructure.Hom σ.es τ.es)
    (β : A.Pos) (hcomm : ∀ e : σ.es.Event, A.posAct β (τ.proj (h e)) = σ.proj e) :
    (ofGlobal h β hcomm).toHom = h :=
  rfl

@[simp]
theorem ofGlobal_posIndex {A : Game.{u}} {σ τ : Strategy A} (h : EventStructure.Hom σ.es τ.es)
    (β : A.Pos) (hcomm : ∀ e : σ.es.Event, A.posAct β (τ.proj (h e)) = σ.proj e)
    (x : Config σ.es) :
    (ofGlobal h β hcomm).posIndex x = β :=
  rfl

@[simp]
theorem ofGlobal_apply {A : Game.{u}} {σ τ : Strategy A} (h : EventStructure.Hom σ.es τ.es)
    (β : A.Pos) (hcomm : ∀ e : σ.es.Event, A.posAct β (τ.proj (h e)) = σ.proj e)
    (e : σ.es.Event) :
    ofGlobal h β hcomm e = h e :=
  rfl

/-- A weak map whose `posIndex` is constantly `β` satisfies global projection commutation
`A.posAct β (τ.proj (f.toHom e)) = σ.proj e` for every event `e`. -/
theorem global_comm {A : Game.{u}} {σ τ : Strategy A} (f : WeakStrategyMap σ τ) (β : A.Pos)
    (hβ : ∀ x : Config σ.es, f.posIndex x = β) (e : σ.es.Event) :
    A.posAct β (τ.proj (f.toHom e)) = σ.proj e := by
  have h := f.comm (σ.es.downClosure e) e (EventStructure.mem_downClosure_iff.mpr le_rfl)
  rwa [hβ] at h

/-- A map of event structures `h : σ.es → τ.es` lifts to a weak map of strategies with constant
`posIndex := fun _ ↦ β` if and only if `A.posAct β (τ.proj (h e)) = σ.proj e` for all `e`. -/
theorem ofGlobal_iff {A : Game.{u}} {σ τ : Strategy A}
    (h : EventStructure.Hom σ.es τ.es) (β : A.Pos) :
    (∃ f : WeakStrategyMap σ τ, f.toHom = h ∧ ∀ x : Config σ.es, f.posIndex x = β) ↔
      ∀ e : σ.es.Event, A.posAct β (τ.proj (h e)) = σ.proj e := by
  refine ⟨fun ⟨f, hfh, hfβ⟩ e ↦ ?_, fun hcomm ↦ ⟨ofGlobal h β hcomm, rfl, fun _ ↦ rfl⟩⟩
  simpa only [hfh] using f.global_comm β hfβ e

end WeakStrategyMap

/-! ## Category of strategies and weak maps -/

/-- Category `Strat(A)` of strategies on `A` and weak maps between them, with identity
`posIndex := fun _ ↦ 1` and composition `(f ≫ g).posIndex x = f.posIndex x * g.posIndex (f x)`.
-/
instance instCategoryStrategy (A : Game.{u}) : CategoryTheory.Category.{u} (Strategy A) where
  Hom := WeakStrategyMap
  id σ :=
    { toHom := EventStructure.Hom.id σ.es
      posIndex := fun _ ↦ 1
      comm := fun _ e _ ↦ by
        change A.posAct 1 (σ.proj e) = σ.proj e
        simp }
  comp {σ τ ρ} f g :=
    { toHom := EventStructure.Hom.comp g.toHom f.toHom
      posIndex := fun x ↦ f.posIndex x * g.posIndex (f.toHom.mapConfig x)
      comm := fun x e he ↦ by
        change A.posAct (f.posIndex x * g.posIndex (f.toHom.mapConfig x))
          (ρ.proj (g.toHom (f.toHom e))) = σ.proj e
        rw [map_mul, EventStructure.Aut.mul_apply,
          g.comm (f.toHom.mapConfig x) (f.toHom e) ⟨e, he, rfl⟩, f.comm x e he] }
  id_comp f := by
    ext
    · rfl
    · simp [EventStructure.Hom.mapConfig_id]
  comp_id f := by
    ext
    · rfl
    · simp
  assoc f g h := by
    ext
    · rfl
    · simp [mul_assoc, EventStructure.Hom.mapConfig_comp]

namespace WeakStrategyMap

section CategoryAPI

open CategoryTheory

/-- Coerce a morphism in `Strategy A` (`σ ⟶ τ`) to its underlying function on events. -/
instance instCoeFunHom {A : Game.{u}} {σ τ : Strategy A} :
    CoeFun (σ ⟶ τ) (fun _ ↦ σ.es.Event → τ.es.Event) where
  coe f := f.toHom

@[simp]
theorem id_toHom {A : Game.{u}} (σ : Strategy A) :
    (𝟙 σ : σ ⟶ σ).toHom = EventStructure.Hom.id σ.es :=
  rfl

@[simp]
theorem id_posIndex {A : Game.{u}} (σ : Strategy A) (x : Config σ.es) :
    (𝟙 σ : σ ⟶ σ).posIndex x = 1 :=
  rfl

@[simp]
theorem comp_toHom {A : Game.{u}} {σ τ ρ : Strategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ) :
    (f ≫ g).toHom = EventStructure.Hom.comp g.toHom f.toHom :=
  rfl

@[simp]
theorem comp_posIndex {A : Game.{u}} {σ τ ρ : Strategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ)
    (x : Config σ.es) :
    (f ≫ g).posIndex x = f.posIndex x * g.posIndex (f.toHom.mapConfig x) :=
  rfl

@[simp]
theorem id_apply {A : Game.{u}} (σ : Strategy A) (e : σ.es.Event) :
    (𝟙 σ : σ ⟶ σ) e = e :=
  rfl

@[simp]
theorem comp_apply {A : Game.{u}} {σ τ ρ : Strategy A} (f : σ ⟶ τ) (g : τ ⟶ ρ)
    (e : σ.es.Event) :
    (f ≫ g) e = g (f e) :=
  rfl

/-- `ofStrict` preserves identity morphisms. -/
theorem ofStrict_id {A : Game.{u}} (σ : Strategy A) :
    ofStrict (StrictStrategyMap.id σ) = 𝟙 σ :=
  rfl

/-- `ofStrict` preserves composition of strict maps. -/
theorem ofStrict_comp {A : Game.{u}} {σ τ ρ : Strategy A}
    (g : StrictStrategyMap τ ρ) (f : StrictStrategyMap σ τ) :
    ofStrict (StrictStrategyMap.comp g f) =
      CategoryStruct.comp (X := σ) (Y := τ) (Z := ρ) (ofStrict f) (ofStrict g) := by
  ext <;> simp

end CategoryAPI

end WeakStrategyMap

/-! ## Kleisli functor and non-injectivity on objects -/

/-- Two maps of event structures inducing the same action on all finite configurations are equal,
proved using principal and punctured down-closures together with local injectivity. -/
theorem hom_ext_of_mapConfig_eq {E B : EventStructure.{u}} {f g : EventStructure.Hom E B}
    (hcfg : ∀ x : Config E, f.mapConfig x = g.mapConfig x) : f = g := by
  refine EventStructure.Hom.ext fun e ↦ ?_
  have hmem : f e ∈ (g.mapConfig (E.downClosure e)).1 := by
    rw [← hcfg (E.downClosure e)]
    exact ⟨e, le_rfl, rfl⟩
  rcases hmem with ⟨e', he', hfe'⟩
  rcases lt_or_eq_of_le (EventStructure.mem_downClosure_iff.mp he') with hlt | rfl
  · have hpmem : f e ∈ (f.mapConfig (E.puncturedDownClosure e)).1 := by
      rw [hcfg (E.puncturedDownClosure e)]
      exact ⟨e', hlt, hfe'⟩
    rcases hpmem with ⟨e'', he'', hfe''⟩
    have hee : e'' = e :=
      f.injOn_config (E.downClosure e) (le_of_lt he'') le_rfl hfe''
    exact False.elim (lt_irrefl e (hee ▸ he''))
  · exact hfe'.symm

section KleisliFunctor

open CategoryTheory

/-- The canonical functor from `Strategy A` to the Kleisli category of `writerTypeMonad A.Pos`,
sending a strategy `σ` to `Config σ.es` and a weak map `f` to `x ↦ (f.posIndex x, f.toHom x)`. -/
def stratToKleisliFunctor (A : Game.{u}) :
    Strategy A ⥤ CategoryTheory.Kleisli (CategoryTheory.Monad.writerTypeMonad A.Pos) where
  obj σ := .mk _ (Config σ.es)
  map f := CategoryTheory.Kleisli.Hom.mk (↾fun x ↦ (f.posIndex x, f.toHom.mapConfig x))
  map_id σ := by
    ext x
    change ((𝟙 σ : σ ⟶ σ).posIndex x, (𝟙 σ : σ ⟶ σ).toHom.mapConfig x) = (1, x)
    simp
  map_comp f g := by
    ext x
    change ((f ≫ g).posIndex x, (f ≫ g).toHom.mapConfig x) =
      (f.posIndex x * g.posIndex (f.toHom.mapConfig x),
        g.toHom.mapConfig (f.toHom.mapConfig x))
    simp

@[simp]
theorem stratToKleisliFunctor_obj (A : Game.{u}) (σ : Strategy A) :
    (stratToKleisliFunctor A).obj σ = .mk _ (Config σ.es) :=
  rfl

@[simp]
theorem stratToKleisliFunctor_map (A : Game.{u}) {σ τ : Strategy A} (f : σ ⟶ τ) :
    (stratToKleisliFunctor A).map f =
      CategoryTheory.Kleisli.Hom.mk (↾fun x ↦ (f.posIndex x, f.toHom.mapConfig x)) :=
  rfl

/-- `stratToKleisliFunctor A` is faithful. -/
instance instFaithfulStratToKleisliFunctor (A : Game.{u}) :
    (stratToKleisliFunctor A).Faithful where
  map_injective {σ τ f g} h := by
    have hpos : ∀ x : Config σ.es, f.posIndex x = g.posIndex x := fun x ↦
      congrArg (fun k : (stratToKleisliFunctor A).obj σ ⟶
        (stratToKleisliFunctor A).obj τ ↦ (k.of x).1) h
    have hcfg : ∀ x : Config σ.es, f.toHom.mapConfig x = g.toHom.mapConfig x := fun x ↦
      congrArg (fun k : (stratToKleisliFunctor A).obj σ ⟶
        (stratToKleisliFunctor A).obj τ ↦ (k.of x).2) h
    exact WeakStrategyMap.ext (hom_ext_of_mapConfig_eq hcfg) (funext hpos)

end KleisliFunctor

/-! ### Non-injectivity on objects -/

/-- Event structure with a single positive event `()` and no conflict. -/
def onePosES : EventStructure.{0} where
  Event := Unit
  partialOrder :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ by simp
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes _ := Set.finite_univ.subset (Set.subset_univ _)
  pol _ := .pos
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- Event structure with two discrete positive events `Bool` and no conflict. -/
def twoPosES : EventStructure.{0} where
  Event := Bool
  partialOrder :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun _ _ ↦ by simp [eq_comm]
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes _ := Set.finite_univ.subset (Set.subset_univ _)
  pol _ := .pos
  conflict _ _ := False
  conflict_irrefl _ h := h
  conflict_symm h := h
  conflict_hereditary _ h := h

/-- The trivial game on `twoPosES`. -/
def twoPosGame : Game.{0} :=
  Game.trivial twoPosES

/-- Every subset of `onePosES.Event` is a finite configuration. -/
theorem isConfig_onePosES (s : Set onePosES.Event) : IsConfig onePosES s :=
  ⟨(Set.finite_univ : (Set.univ : Set Unit).Finite).subset (Set.subset_univ _),
    fun _ _ ha hba ↦ (hba : _ = _) ▸ ha, fun _ _ _ _ hc ↦ hc⟩

/-- Every subset of `twoPosES.Event` is a finite configuration. -/
theorem isConfig_twoPosES (s : Set twoPosES.Event) : IsConfig twoPosES s :=
  ⟨(Set.finite_univ : (Set.univ : Set Bool).Finite).subset (Set.subset_univ _),
    fun _ _ ha hba ↦ (hba : _ = _) ▸ ha, fun _ _ _ _ hc ↦ hc⟩

/-- Constant map from `onePosES` to `twoPosGame.es` sending `()` to `b : Bool`. -/
def constOnePosToTwoPosHom (b : Bool) : EventStructure.Hom onePosES twoPosGame.es where
  toFun := fun _ ↦ b
  map_pol _ := rfl
  map_config _ := isConfig_twoPosES _
  injOn_config _ _ _ _ _ _ := rfl

/-- Each constant map `constOnePosToTwoPosHom b` is a strategy map into `twoPosGame.es`. -/
theorem isStrategyMap_constOnePosToTwoPosHom (b : Bool) :
    IsStrategyMap (constOnePosToTwoPosHom b) where
  receptive x z hz := by
    have hzx : z = (constOnePosToTwoPosHom b).mapConfig x := by
      refine le_antisymm (fun c hcz ↦ by_contra fun hc ↦ ?_) hz.le
      exact Polarity.noConfusion (hz.2 c hcz hc)
    subst hzx
    refine ⟨x, ⟨le_rfl, rfl⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
    refine Config.ext (Set.ext fun u ↦ ?_)
    have hmem : ∀ (w : Config onePosES) (v : onePosES.Event),
        v ∈ w.1 ↔ b ∈ ((constOnePosToTwoPosHom b).mapConfig w).1 := fun w v ↦
      ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨v', hv', _⟩ ↦ by
        have hv : v' = v := Subsingleton.elim (α := Unit) v' v
        exact hv ▸ hv'⟩
    rw [hmem y u, hmem x u, hy]
  courteous x z hz := by
    refine ⟨⟨constOnePosToTwoPosHom b ⁻¹' z.1, isConfig_onePosES _⟩, ?_, ?_⟩
    · intro u hmem
      rcases hz.le (hmem : b ∈ z.1) with ⟨v, hvx, _⟩
      have huv : v = u := Subsingleton.elim (α := Unit) v u
      exact huv ▸ hvx
    · refine Config.ext (Set.ext fun _ ↦
        ⟨fun ⟨_, hcz, hbc⟩ ↦ hbc ▸ (hcz : b ∈ z.1), fun hcz ↦ ?_⟩)
      rcases hz.le hcz with ⟨v, _, hv⟩
      refine ⟨v, ?_, hv⟩
      change b ∈ z.1
      rw [← show constOnePosToTwoPosHom b v = b from rfl, hv]
      exact hcz

/-- First strategy on `twoPosGame` with underlying event structure `onePosES` and projection
`() ↦ false`. -/
def twoPosStratFalse : Strategy twoPosGame where
  es := onePosES
  proj := constOnePosToTwoPosHom false
  isStrategy := isStrategyMap_constOnePosToTwoPosHom false

/-- Second strategy on `twoPosGame` with underlying event structure `onePosES` and projection
`() ↦ true`. -/
def twoPosStratTrue : Strategy twoPosGame where
  es := onePosES
  proj := constOnePosToTwoPosHom true
  isStrategy := isStrategyMap_constOnePosToTwoPosHom true

/-- The two constant strategies on `twoPosGame` are distinct. -/
theorem twoPosStratFalse_ne_twoPosStratTrue : twoPosStratFalse ≠ twoPosStratTrue := by
  intro h
  have hmem : ∃ e : twoPosStratFalse.es.Event, twoPosStratFalse.proj e = false := ⟨(), rfl⟩
  rw [h] at hmem
  rcases hmem with ⟨_, htrue⟩
  exact Bool.false_ne_true htrue.symm

/-- The two distinct strategies `twoPosStratFalse` and `twoPosStratTrue` have the same image under
`stratToKleisliFunctor twoPosGame`. -/
theorem stratToKleisliFunctor_twoPosGame_obj_eq :
    (stratToKleisliFunctor twoPosGame).obj twoPosStratFalse =
      (stratToKleisliFunctor twoPosGame).obj twoPosStratTrue :=
  rfl

/-- `stratToKleisliFunctor twoPosGame` is not injective on objects. -/
theorem stratToKleisliFunctor_twoPosGame_not_injective_on_obj :
    ¬ Function.Injective (stratToKleisliFunctor twoPosGame).obj :=
  fun hinj ↦ twoPosStratFalse_ne_twoPosStratTrue (hinj stratToKleisliFunctor_twoPosGame_obj_eq)

/-- There exists a game `A` for which the object map of `stratToKleisliFunctor A` is not
injective. -/
theorem exists_stratToKleisliFunctor_not_injective_on_obj :
    ∃ A : Game.{0}, ¬ Function.Injective (stratToKleisliFunctor A).obj :=
  ⟨twoPosGame, stratToKleisliFunctor_twoPosGame_not_injective_on_obj⟩

end Papers.arxiv_2212_07976
