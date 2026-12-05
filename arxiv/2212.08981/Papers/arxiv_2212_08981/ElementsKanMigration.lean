module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sridhar Mahadevan, "A Layered Architecture
   for Universal Causality", arXiv:2212.08981 (v1), https://arxiv.org/abs/2212.08981. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08981.Defs
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Category of Elements, Causal Query Lifting, and Kan Migration Functors

This module formalizes the categorical synchronization between the causal-schema tier and the
instance-table tier of Sridhar Mahadevan, *A Layered Architecture for Universal Causality*
(`arXiv:2212.08981v1`): universal elements and quotient-map universality, Grothendieck's category
of elements with fiber discreteness and Grothendieck opfibration lifting, the California
climate-change relational dataset instance, directed-graph lifting queries for source-edge
existence and collider discovery, left/right Kan extensions, adjunctions, Spivak's causal
data-migration functors $(\Delta_F, \Sigma_F, \Pi_F)$, the fiber-product characterization of
migrated categories of elements, and the pointed-set pullback presentation of $\int \delta$.

## Main declarations

* `Papers.arxiv_2212_08981.IsUniversalElement`, `isUniversalElement_iff_isInitial_elements`,
  `isUniversalElement_iff_isUniversalArrow`, `respectingMapsFunctor`, `isUniversalElement_quotient`:
  Universal elements and quotient-set universality.
* `Papers.arxiv_2212_08981.elements_fiber_eq_of_proj_eqToHom`,
  `elements_fiber_endomorphism_eq_id`, `opcartesianLift`, `existsUnique_factor_opcartesianLift`,
  `isStronglyCocartesian_opcartesianLift`: Fiber identity property and Grothendieck opfibration
  lifting for `Functor.Elements.π δ`.
* `Papers.arxiv_2212_08981.ClimateNode`, `RainfallLevel`, `WindLevel`, `WildfirePercentage`,
  `climateInstance`, `exists_commuting_paths_in_climateElements`: California climate-change causal
  schema and relational table functor.
* `Papers.arxiv_2212_08981.DigraphSchema`, `vertexQueryInc`, `srcEdgeDiagram`,
  `forall_srcEdge_lift_iff_surjective`, `ColliderQueryCat`, `colliderLiftEquiv`: Directed-graph
  lifting characterizations for source-edge surjectivity and collider (`v₀ → v₁ ← v₂`) queries.
* `Papers.arxiv_2212_08981.existsUnique_natTrans_of_isLeftKanExtension`,
  `existsUnique_natTrans_of_isRightKanExtension`, `adjunctionHomEquiv`, `causalPullback`,
  `causalSigma`, `causalPi`, `causalSigmaAdjunction`, `causalPiAdjunction`: Kan extensions,
  adjunction hom-set bijections, and causal migration adjunctions $\Sigma_F \dashv \Delta_F \dashv
  \Pi_F$.
* `Papers.arxiv_2212_08981.isEmpty_functor_elements_const_unit_to_empty`,
  `isEmpty_equiv_elements_edgeDeletion_const_bool_unit`, `StrictCatPullback`,
  `pullbackElementsIsoStrictPullback`, `isPullback_causalPullback_elements_in_cat`,
  `migrationNatTransEquivElementsSquare`: Counterexamples to unmigrated elements squares and sharp
  pullback/natural-transformation characterizations for $\Delta_F(\varepsilon)$.
* `Papers.arxiv_2212_08981.elementsPointedFunctor`,
  `π_comp_eq_elementsPointedFunctor_comp_forget`, `existsUnique_elements_lift_over_pointed`,
  `elementsIsoStrictPullbackIdElements`: Pointed-types pullback presentation of $\int \delta$.

## Source correspondence

* `uci.tex`, lines 279, 869–876, 879–907 (`\label{climate-change}`),
  913–956, 958–1045 (`\label{kan-causal-intervention}`), and 1116–1132 (`\label{univpr}`).
-/

public section

namespace Papers.arxiv_2212_08981

open CategoryTheory Category Limits

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

section UniversalElements

/-- A pair `(r, e)` with `r : D` and `e : H.obj r` is a *universal element* of `H : D ⥤ Type w` if
every `x : H.obj d` is the image `H.map f e` for a unique morphism `f : r ⟶ d`. -/
def IsUniversalElement {D : Type u} [Category.{v} D] (H : D ⥤ Type w) (r : D) (e : H.obj r) :
    Prop :=
  ∀ (d : D) (x : H.obj d), ∃! f : r ⟶ d, H.map f e = x

lemma isUniversalElement_def {D : Type u} [Category.{v} D] (H : D ⥤ Type w) (r : D) (e : H.obj r) :
    IsUniversalElement H r e = ∀ (d : D) (x : H.obj d), ∃! f : r ⟶ d, H.map f e = x := by rfl

@[simp] lemma isUniversalElement_iff {D : Type u} [Category.{v} D] {H : D ⥤ Type w} {r : D}
    {e : H.obj r} :
    IsUniversalElement H r e ↔ ∀ (d : D) (x : H.obj d), ∃! f : r ⟶ d, H.map f e = x := by rfl

/-- `IsUniversalElement H r e` holds iff `H.elementsMk r e` is initial in `H.Elements`. -/
theorem isUniversalElement_iff_isInitial_elements {D : Type u} [Category.{v} D] (H : D ⥤ Type w)
    (r : D) (e : H.obj r) :
    IsUniversalElement H r e ↔ Nonempty (Limits.IsInitial (H.elementsMk r e)) := by
  refine ⟨fun he ↦ ⟨Limits.IsInitial.ofUniqueHom
    (fun y ↦ Functor.Elements.homMk (he y.obj y.val).choose (he y.obj y.val).choose_spec.1)
    (fun y m ↦ Functor.Elements.hom_ext ((he y.obj y.val).choose_spec.2 m.hom m.map_val))⟩,
    fun ⟨hInit⟩ d x ↦ ⟨(hInit.to (H.elementsMk d x)).hom, (hInit.to (H.elementsMk d x)).map_val,
      fun f hf ↦ congrArg Functor.Elements.Hom.hom
        (hInit.hom_ext (Functor.Elements.homMk f hf) (hInit.to (H.elementsMk d x)))⟩⟩

/-- `IsUniversalElement H r e` holds iff `↾fun _ : PUnit.{w + 1} ↦ e` is a universal arrow to `H`.
-/
theorem isUniversalElement_iff_isUniversalArrow {D : Type u} [Category.{v} D] (H : D ⥤ Type w)
    (r : D) (e : H.obj r) :
    IsUniversalElement H r e ↔ IsUniversalArrow H PUnit.{w + 1} r (↾fun _ ↦ e) := by
  rw [isUniversalArrow_iff, isUniversalElement_iff]
  refine ⟨fun he d g ↦ ?_, fun hu d x ↦ ?_⟩
  · obtain ⟨f, hf, huniq⟩ := he d (g PUnit.unit)
    exact ⟨f, by ext ⟨⟩; exact hf, fun f' hf' ↦ huniq f' congr(($hf') PUnit.unit)⟩
  · obtain ⟨f, hf, huniq⟩ := hu d (↾fun _ ↦ x)
    exact ⟨f, congr(($hf) PUnit.unit), fun f' hf' ↦ huniq f' (by ext ⟨⟩; exact hf')⟩

/-- Functor `Type u ⥤ Type u` sending `X` to `{ f : S → X // ∀ a b, E.r a b → f a = f b }`. -/
@[expose] def respectingMapsFunctor {S : Type u} (E : Setoid S) : Type u ⥤ Type u where
  obj X := { f : S → X // ∀ a b : S, E.r a b → f a = f b }
  map g := ↾fun f ↦ ⟨fun s ↦ g (f.1 s), fun a b hab ↦ congrArg g (f.2 a b hab)⟩

/-- `(Quotient E, Quotient.mk E)` is a universal element of `respectingMapsFunctor E`. -/
theorem isUniversalElement_quotient {S : Type u} (E : Setoid S) :
    IsUniversalElement (respectingMapsFunctor E) (Quotient E)
      ⟨Quotient.mk E, fun _ _ h ↦ Quotient.sound h⟩ := fun X x ↦
  ⟨↾Quotient.lift x.1 x.2, Subtype.ext (funext fun _ ↦ rfl), fun _ hg ↦ by
    ext q; exact Quotient.inductionOn q fun s ↦
      congrArg (fun u : (respectingMapsFunctor E).obj X ↦ u.1 s) hg⟩

end UniversalElements

section GrothendieckElementsAndClimate

/-- Any morphism `f : x ⟶ y` in `δ.Elements` in the fiber over `c : C` projecting to
`eqToHom (hx.trans hy.symm)` satisfies `x = y` and `f = eqToHom ‹x = y›`. -/
theorem elements_fiber_eq_of_proj_eqToHom {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) {c : C}
    {x y : δ.Elements} (hx : x.obj = c) (hy : y.obj = c) (f : x ⟶ y)
    (hf : (Functor.Elements.π δ).map f = eqToHom (hx.trans hy.symm)) :
    ∃ hxy : x = y, f = eqToHom hxy := by
  have hxy : x = y := Functor.Elements.ext x y (hx.trans hy.symm) <| by
    have hf' : f.hom = eqToHom (hx.trans hy.symm) := hf; rw [← hf', f.map_val]
  subst hxy; exact ⟨rfl, Functor.Elements.hom_ext (by simpa using hf)⟩

/-- Every endomorphism `f : x ⟶ x` in `δ.Elements` projecting to `𝟙 x.obj` equals `𝟙 x`. -/
theorem elements_fiber_endomorphism_eq_id {C : Type u} [Category.{v} C] (δ : C ⥤ Type w)
    (x : δ.Elements) (f : x ⟶ x) (hf : (Functor.Elements.π δ).map f = 𝟙 x.obj) : f = 𝟙 x :=
  Functor.Elements.hom_ext hf

/-- Canonical opcartesian lift `e ⟶ δ.elementsMk c' (δ.map u e.val)` in `δ.Elements` over `u`. -/
@[expose] def opcartesianLift {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) (e : δ.Elements)
    {c' : C} (u : e.obj ⟶ c') : e ⟶ δ.elementsMk c' (δ.map u e.val) :=
  Functor.Elements.homMk u rfl

lemma opcartesianLift_def {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) (e : δ.Elements) {c' : C}
    (u : e.obj ⟶ c') : opcartesianLift δ e u = Functor.Elements.homMk u rfl := by rfl

@[simp] lemma opcartesianLift_hom {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) (e : δ.Elements)
    {c' : C} (u : e.obj ⟶ c') : (opcartesianLift δ e u).hom = u := by rfl

lemma π_map_opcartesianLift {C : Type u} [Category.{v} C] (δ : C ⥤ Type w) (e : δ.Elements)
    {c' : C} (u : e.obj ⟶ c') : (Functor.Elements.π δ).map (opcartesianLift δ e u) = u := by rfl

/-- Universal property of `opcartesianLift`: every `g : e ⟶ e''` whose projection factors as
`u ≫ w` factors uniquely through `opcartesianLift δ e u` over `w`. -/
theorem existsUnique_factor_opcartesianLift {C : Type u} [Category.{v} C] (δ : C ⥤ Type w)
    (e e'' : δ.Elements) {c' : C} (u : e.obj ⟶ c') (w : c' ⟶ e''.obj) (g : e ⟶ e'')
    (hg : (Functor.Elements.π δ).map g = u ≫ w) :
    ∃! k : δ.elementsMk c' (δ.map u e.val) ⟶ e'',
      (Functor.Elements.π δ).map k = w ∧ opcartesianLift δ e u ≫ k = g := by
  have hw : δ.map w (δ.map u e.val) = e''.val := by
    have hg' : g.hom = u ≫ w := hg; rw [← Functor.map_comp_apply, ← hg', g.map_val]
  exact ⟨Functor.Elements.homMk w hw, ⟨rfl, Functor.Elements.hom_ext hg.symm⟩,
    fun k ⟨hk, _⟩ ↦ Functor.Elements.hom_ext hk⟩

/-- Every `opcartesianLift δ e u` is strongly `(Functor.Elements.π δ)`-cocartesian, exhibiting
`Functor.Elements.π δ` as a Grothendieck opfibration. -/
theorem isStronglyCocartesian_opcartesianLift {C : Type u} [Category.{v} C] (δ : C ⥤ Type w)
    (e : δ.Elements) {c' : C} (u : e.obj ⟶ c') :
    (Functor.Elements.π δ).IsStronglyCocartesian u (opcartesianLift δ e u) where
  toIsHomLift := IsHomLift.of_fac (Functor.Elements.π δ) u (opcartesianLift δ e u) rfl rfl
    (by simp)
  universal_property' {e''} w g _ := by
    obtain ⟨k, ⟨hkw, hkg⟩, huniq⟩ := existsUnique_factor_opcartesianLift δ e e'' u w g
      (by simpa using IsHomLift.fac' (Functor.Elements.π δ) (u ≫ w) g)
    exact ⟨k, ⟨by rw [← hkw]; infer_instance, hkg⟩, fun k' ⟨_, hk'₂⟩ ↦
      huniq k' ⟨by simpa using IsHomLift.fac' (Functor.Elements.π δ) w k', hk'₂⟩⟩

/-- Nodes of the four-variable California climate-change causal DAG schema. -/
inductive ClimateNode : Type
  /-- Multinomial climate-change severity variable (`1`, `2`, `3`). -/
  | climateChange
  /-- Discretized California rainfall variable (`L`, `M`, `H`, `E`). -/
  | rainfall
  /-- Discretized Diablo wind speed variable (`W`, `S`). -/
  | diabloWinds
  /-- Binned California wildfire percentage (`5` to `30`). -/
  | wildfires
  deriving DecidableEq, Repr

/-- Partial order realizing `ClimateNode` as a small diamond category. -/
instance instPartialOrderClimateNode : PartialOrder ClimateNode where
  le
    | .climateChange, _ | .rainfall, .rainfall | .rainfall, .wildfires
    | .diabloWinds, .diabloWinds | .diabloWinds, .wildfires | .wildfires, .wildfires => True
    | _, _ => False
  le_refl x := by cases x <;> trivial
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;>
      first | exact False.elim hab | exact False.elim hbc | trivial
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> first | rfl | exact False.elim hab | exact False.elim hba

/-- Discretized California rainfall categories (`L`, `M`, `H`, `E`). -/
inductive RainfallLevel : Type
  /-- Low rainfall (`L`). -/
  | low
  /-- Medium rainfall (`M`). -/
  | medium
  /-- High rainfall (`H`). -/
  | high
  /-- Extreme rainfall (`E`). -/
  | extreme
  deriving DecidableEq, Repr

/-- Discretized Diablo wind categories (`W`, `S`). -/
inductive WindLevel : Type
  /-- Weak winds (`W`). -/
  | weak
  /-- Strong winds (`S`). -/
  | strong
  deriving DecidableEq, Repr

/-- Percentage of California wildfires binned in `[5, 30]`. -/
abbrev WildfirePercentage : Type := { p : ℕ // 5 ≤ p ∧ p ≤ 30 }

/-- Causal table map from climate-change severity (`Fin 3`) to `RainfallLevel`. -/
@[expose] def climateToRainfall : Fin 3 → RainfallLevel
  | ⟨0, _⟩ => .medium | ⟨1, _⟩ => .low | ⟨2, _⟩ => .extreme

/-- Causal table map from climate-change severity (`Fin 3`) to `WindLevel`. -/
@[expose] def climateToWinds : Fin 3 → WindLevel
  | ⟨0, _⟩ => .weak | ⟨1, _⟩ => .strong | ⟨2, _⟩ => .strong

/-- Causal table map from `RainfallLevel` to `WildfirePercentage`. -/
@[expose] def rainfallToWildfires : RainfallLevel → WildfirePercentage
  | .low => ⟨30, by omega⟩ | .medium => ⟨10, by omega⟩
  | .high => ⟨5, by omega⟩ | .extreme => ⟨30, by omega⟩

/-- Causal table map from `WindLevel` to `WildfirePercentage`. -/
@[expose] def windsToWildfires : WindLevel → WildfirePercentage
  | .weak => ⟨10, by omega⟩ | .strong => ⟨30, by omega⟩

/-- Relational dataset instance `ClimateNode ⥤ Type` for the California climate-change example. -/
@[expose] def climateInstance : ClimateNode ⥤ Type where
  obj
    | .climateChange => Fin 3 | .rainfall => RainfallLevel
    | .diabloWinds => WindLevel | .wildfires => WildfirePercentage
  map {u v} f := match u, v, leOfHom f with
    | .climateChange, .climateChange, _ | .rainfall, .rainfall, _
    | .diabloWinds, .diabloWinds, _ | .wildfires, .wildfires, _ => 𝟙 _
    | .climateChange, .rainfall, _ => ↾climateToRainfall
    | .climateChange, .diabloWinds, _ => ↾climateToWinds
    | .climateChange, .wildfires, _ => ↾fun i ↦ windsToWildfires (climateToWinds i)
    | .rainfall, .wildfires, _ => ↾rainfallToWildfires
    | .diabloWinds, .wildfires, _ => ↾windsToWildfires
  map_id u := by cases u <;> rfl
  map_comp {a b c} f g := by
    cases a <;> cases b <;> cases c <;>
      first
      | exact False.elim (leOfHom f)
      | exact False.elim (leOfHom g)
      | rfl
      | (ext ⟨n, hn⟩; exact match n, hn with | 0, _ | 1, _ | 2, _ => rfl | _ + 3, hn => by omega)

/-- Explicit element `(climateChange, 1)` in `climateInstance.Elements`. -/
@[expose] def climateLevelTwoElem : climateInstance.Elements :=
  climateInstance.elementsMk .climateChange (1 : Fin 3)

/-- Explicit element `(rainfall, low)` in `climateInstance.Elements`. -/
@[expose] def lowRainfallElem : climateInstance.Elements :=
  climateInstance.elementsMk .rainfall .low

/-- Explicit element `(diabloWinds, strong)` in `climateInstance.Elements`. -/
@[expose] def strongWindElem : climateInstance.Elements :=
  climateInstance.elementsMk .diabloWinds .strong

/-- Explicit element `(wildfires, 30)` in `climateInstance.Elements`. -/
@[expose] def severeWildfireElem : climateInstance.Elements :=
  climateInstance.elementsMk .wildfires ⟨30, by omega⟩

/-- Commuting causal diamond paths `(climateChange, 1) → (rainfall, low) → (wildfires, 30)` and
`(climateChange, 1) → (diabloWinds, strong) → (wildfires, 30)` in `climateInstance.Elements`,
together with absence of morphisms `rainfall ⟶ diabloWinds`. -/
theorem exists_commuting_paths_in_climateElements :
    (∃ (f₁ : climateLevelTwoElem ⟶ lowRainfallElem) (g₁ : lowRainfallElem ⟶ severeWildfireElem)
        (f₂ : climateLevelTwoElem ⟶ strongWindElem) (g₂ : strongWindElem ⟶ severeWildfireElem),
        f₁ ≫ g₁ = f₂ ≫ g₂) ∧ IsEmpty (ClimateNode.rainfall ⟶ .diabloWinds) :=
  ⟨⟨Functor.Elements.homMk (homOfLE trivial) (hf := rfl),
    Functor.Elements.homMk (homOfLE trivial) (hf := rfl),
    Functor.Elements.homMk (homOfLE trivial) (hf := rfl),
    Functor.Elements.homMk (homOfLE trivial) (hf := rfl),
    Functor.Elements.hom_ext (Subsingleton.elim _ _)⟩, ⟨fun f ↦ False.elim (leOfHom f)⟩⟩

end GrothendieckElementsAndClimate

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by omega
private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

private lemma elements_eqToHom_hom {C : Type u₁} [Category.{v₁} C] {G : C ⥤ Type w}
    {x y : G.Elements} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg Functor.Elements.obj h) := by cases h; rfl

private lemma elements_val_of_eq_mk {C : Type u₁} [Category.{v₁} C] {G : C ⥤ Type w}
    {z : G.Elements} {c : C} {v : G.obj c} (hz : z = G.elementsMk c v) (hc : z.obj = c) :
    G.map (eqToHom hc) z.val = v := by
  subst hz; have hcr : hc = rfl := Subsingleton.elim _ _; subst hcr; simp

private lemma elements_functor_ext {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
    {δ : C ⥤ Type w} {F₁ F₂ : J ⥤ δ.Elements}
    (hπ : F₁ ⋙ Functor.Elements.π δ = F₂ ⋙ Functor.Elements.π δ)
    (hobj : ∀ j : J, F₁.obj j = F₂.obj j) : F₁ = F₂ := by
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ Functor.Elements.hom_ext ?_
  have hm : (F₁.map f).hom = eqToHom (congrArg Functor.Elements.obj (hobj X)) ≫ (F₂.map f).hom ≫
      eqToHom (congrArg Functor.Elements.obj (hobj Y).symm) := Functor.congr_hom hπ f
  rw [Functor.Elements.comp_hom, Functor.Elements.comp_hom, elements_eqToHom_hom,
    elements_eqToHom_hom, hm]

section GraphQueryLifting

/-- Directed-graph schema category $\mathcal{G}$ (`WalkingParallelPair`). -/
abbrev DigraphSchema : Type := WalkingParallelPair

/-- Inclusion `Discrete PUnit ⥤ Fin 2` selecting the target vertex `1 : Fin 2`. -/
@[expose, implicit_reducible]
def vertexQueryInc : Discrete PUnit.{1} ⥤ Fin 2 := Discrete.functor fun _ ↦ (1 : Fin 2)

/-- Diagram `Fin 2 ⥤ WalkingParallelPair` sending `(0 ⟶ 1)` to `WalkingParallelPairHom.left`. -/
@[expose, implicit_reducible]
def srcEdgeDiagram : Fin 2 ⥤ WalkingParallelPair where
  obj i := if i = 0 then WalkingParallelPair.zero else WalkingParallelPair.one
  map {i j} f :=
    if hi : i = 0 then
      if hj : j = 0 then eqToHom (by simp [hi, hj])
      else eqToHom (by simp [hi]) ≫ WalkingParallelPairHom.left ≫ eqToHom (by simp [hj])
    else if hj : j = 0 then
      absurd (leOfHom f) (by rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp_all)
    else eqToHom (by simp [hi, hj])
  map_id i := by rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  map_comp {i j k} f g := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
      rcases fin2_eq_zero_or_one k with rfl | rfl <;>
      first | exact absurd (leOfHom f) (by decide) | exact absurd (leOfHom g) (by decide) | rfl

@[simp] lemma srcEdgeDiagram_map_zero_one :
    srcEdgeDiagram.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) =
      WalkingParallelPairHom.left := by
  rfl

/-- Every commutative square `(μ, srcEdgeDiagram)` from `vertexQueryInc` into `Functor.Elements.π δ`
admits a functorial lift `h : Fin 2 ⥤ δ.Elements` iff `δ.map WalkingParallelPairHom.left` is
surjective. -/
theorem forall_srcEdge_lift_iff_surjective (δ : WalkingParallelPair ⥤ Type u) :
    (∀ μ : Discrete PUnit.{1} ⥤ δ.Elements,
      vertexQueryInc ⋙ srcEdgeDiagram = μ ⋙ Functor.Elements.π δ →
      ∃ h : Fin 2 ⥤ δ.Elements,
        vertexQueryInc ⋙ h = μ ∧ h ⋙ Functor.Elements.π δ = srcEdgeDiagram) ↔
      Function.Surjective (δ.map WalkingParallelPairHom.left) := by
  constructor
  · intro hLift v
    let μ : Discrete PUnit.{1} ⥤ δ.Elements := Discrete.functor fun _ ↦ δ.elementsMk .one v
    have hsq : vertexQueryInc ⋙ srcEdgeDiagram = μ ⋙ Functor.Elements.π δ :=
      CategoryTheory.Functor.ext (fun _ ↦ rfl) fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp [vertexQueryInc, srcEdgeDiagram, μ]
    obtain ⟨h, hμ, hπ⟩ := hLift μ hsq
    have h0 : (h.obj 0).obj = .zero := Functor.congr_obj hπ 0
    have h1_elem : h.obj 1 = δ.elementsMk .one v := Functor.congr_obj hμ ⟨PUnit.unit⟩
    have h1 : (h.obj 1).obj = .one := congrArg Functor.Elements.obj h1_elem
    let u01 : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have hmap : (h.map u01).hom = eqToHom h0 ≫ WalkingParallelPairHom.left ≫ eqToHom h1.symm := by
      have e0 : Functor.congr_obj hπ 0 = h0 := Subsingleton.elim _ _
      have e1 : Functor.congr_obj hπ 1 = h1 := Subsingleton.elim _ _
      simpa [u01, srcEdgeDiagram, e0, e1] using Functor.congr_hom hπ u01
    refine ⟨δ.map (eqToHom h0) (h.obj 0).val, ?_⟩
    calc
      δ.map WalkingParallelPairHom.left (δ.map (eqToHom h0) (h.obj 0).val)
          = δ.map ((h.map u01).hom ≫ eqToHom h1) (h.obj 0).val := by simp [hmap]
      _ = δ.map (eqToHom h1) (h.obj 1).val := by simp [(h.map u01).map_val]
      _ = v := elements_val_of_eq_mk h1_elem h1
  · intro hSurj μ hsq
    let x₁ : δ.Elements := μ.obj ⟨PUnit.unit⟩
    have hx₁ : x₁.obj = .one := (Functor.congr_obj hsq ⟨PUnit.unit⟩).symm
    let v : δ.obj .one := δ.map (eqToHom hx₁) x₁.val
    obtain ⟨e, he⟩ := hSurj v
    let m01 : δ.elementsMk .zero e ⟶ δ.elementsMk .one v :=
      Functor.Elements.homMk WalkingParallelPairHom.left he
    let h : Fin 2 ⥤ δ.Elements :=
      { obj := fun i ↦ if i = 0 then δ.elementsMk .zero e else δ.elementsMk .one v
        map := fun {i j} f ↦
          if hi : i = 0 then
            if hj : j = 0 then eqToHom (by simp [hi, hj])
            else eqToHom (by simp [hi]) ≫ m01 ≫ eqToHom (by simp [hj])
          else if hj : j = 0 then
            absurd (leOfHom f) (by rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp_all)
          else eqToHom (by simp [hi, hj])
        map_id := fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
        map_comp := fun {i j k} f g ↦ by
          rcases fin2_eq_zero_or_one i with rfl | rfl <;>
            rcases fin2_eq_zero_or_one j with rfl | rfl <;>
            rcases fin2_eq_zero_or_one k with rfl | rfl
          all_goals
            first
            | exact absurd (leOfHom f) (by decide)
            | exact absurd (leOfHom g) (by decide)
            | rfl }
    refine ⟨h, CategoryTheory.Functor.ext
      (fun _ ↦ (Functor.Elements.ext x₁ (δ.elementsMk .one v) hx₁ rfl).symm)
      (fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ f ↦ by
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp [vertexQueryInc, h]),
      CategoryTheory.Functor.ext
        (fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl) fun i j f ↦ ?_⟩
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> rcases fin2_eq_zero_or_one j with rfl | rfl
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp [h, srcEdgeDiagram]
    · obtain rfl : f = homOfLE (by decide) := Subsingleton.elim _ _; simp [h, m01]
    · exact absurd (leOfHom f) (by decide)
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _; simp [h, srcEdgeDiagram]

/-- Objects of the collider-pattern query category representing `v₀ → v₁ ← v₂`. -/
inductive ColliderQueryCat : Type
  /-- Left outer vertex $A$. -/
  | v₀
  /-- Middle collider vertex $B$. -/
  | v₁
  /-- Right outer vertex $C$. -/
  | v₂
  /-- Edge witness for $A \to B$. -/
  | e₀₁
  /-- Edge witness for $C \to B$. -/
  | e₂₁
  deriving DecidableEq, Repr

/-- Morphisms of `ColliderQueryCat`, generated by source/target arrows from `e₀₁` and `e₂₁`. -/
inductive ColliderQueryHom : ColliderQueryCat → ColliderQueryCat → Type
  /-- Identity morphism on any object of `ColliderQueryCat`. -/
  | id (X : ColliderQueryCat) : ColliderQueryHom X X
  /-- Source incidence `e₀₁ ⟶ v₀`. -/
  | srcLeft : ColliderQueryHom .e₀₁ .v₀
  /-- Target incidence `e₀₁ ⟶ v₁`. -/
  | tgtLeft : ColliderQueryHom .e₀₁ .v₁
  /-- Source incidence `e₂₁ ⟶ v₂`. -/
  | srcRight : ColliderQueryHom .e₂₁ .v₂
  /-- Target incidence `e₂₁ ⟶ v₁`. -/
  | tgtRight : ColliderQueryHom .e₂₁ .v₁
  deriving DecidableEq

/-- Composition of morphisms in `ColliderQueryCat`. -/
@[expose] def ColliderQueryHom.comp {X Y Z : ColliderQueryCat} :
    ColliderQueryHom X Y → ColliderQueryHom Y Z → ColliderQueryHom X Z
  | .id _, g => g
  | .srcLeft, .id _ => .srcLeft | .tgtLeft, .id _ => .tgtLeft
  | .srcRight, .id _ => .srcRight | .tgtRight, .id _ => .tgtRight

/-- Small category structure on `ColliderQueryCat`. -/
instance instSmallCategoryColliderQueryCat : SmallCategory ColliderQueryCat where
  Hom := ColliderQueryHom
  id := ColliderQueryHom.id
  comp := ColliderQueryHom.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

/-- Inclusion `Discrete (Fin 3) ⥤ ColliderQueryCat` binding `(0, 1, 2)` to `(v₀, v₁, v₂)`. -/
@[expose, implicit_reducible] def colliderVerticesInc : Discrete (Fin 3) ⥤ ColliderQueryCat :=
  Discrete.functor fun | 0 => .v₀ | 1 => .v₁ | 2 => .v₂

/-- Schema projection `ColliderQueryCat ⥤ WalkingParallelPair`. -/
@[expose, implicit_reducible]
def colliderSchemaFunctor : ColliderQueryCat ⥤ WalkingParallelPair where
  obj | .v₀ | .v₁ | .v₂ => .one | .e₀₁ | .e₂₁ => .zero
  map
    | .id _ => 𝟙 _
    | .srcLeft | .srcRight => WalkingParallelPairHom.left
    | .tgtLeft | .tgtRight => WalkingParallelPairHom.right
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

/-- Vertex-binding functor `Discrete (Fin 3) ⥤ δ.Elements` for `(v₀, v₁, v₂)`. -/
@[expose, implicit_reducible]
def colliderVertexBinding (δ : WalkingParallelPair ⥤ Type u) (v₀ v₁ v₂ : δ.obj .one) :
    Discrete (Fin 3) ⥤ δ.Elements :=
  Discrete.functor fun
    | 0 => δ.elementsMk .one v₀ | 1 => δ.elementsMk .one v₁ | 2 => δ.elementsMk .one v₂

private lemma collider_edge_endpoint {δ : WalkingParallelPair ⥤ Type u}
    {h : ColliderQueryCat ⥤ δ.Elements} (hπ : h ⋙ Functor.Elements.π δ = colliderSchemaFunctor)
    {eObj vObj : ColliderQueryCat} (f : eObj ⟶ vObj)
    {s : WalkingParallelPair.zero ⟶ WalkingParallelPair.one}
    (he₀ : colliderSchemaFunctor.obj eObj = .zero) (hv₀ : colliderSchemaFunctor.obj vObj = .one)
    (hs : colliderSchemaFunctor.map f = eqToHom he₀ ≫ s ≫ eqToHom hv₀.symm)
    (he : (h.obj eObj).obj = .zero) {v : δ.obj .one} (hv : h.obj vObj = δ.elementsMk .one v) :
    δ.map s (δ.map (eqToHom he) (h.obj eObj).val) = v := by
  have hv' : (h.obj vObj).obj = .one := congrArg Functor.Elements.obj hv
  have ee : Functor.congr_obj hπ eObj = he.trans he₀.symm := Subsingleton.elim _ _
  have ev : Functor.congr_obj hπ vObj = hv'.trans hv₀.symm := Subsingleton.elim _ _
  have hf : (h.map f).hom ≫ eqToHom hv' = eqToHom he ≫ s := by
    simpa [ee, ev, hs, Category.assoc] using congrArg (· ≫ eqToHom hv') (Functor.congr_hom hπ f)
  calc
    δ.map s (δ.map (eqToHom he) (h.obj eObj).val)
        = δ.map (eqToHom he ≫ s) (h.obj eObj).val := by simp
    _ = δ.map ((h.map f).hom ≫ eqToHom hv') (h.obj eObj).val := by rw [hf]
    _ = δ.map (eqToHom hv') (h.obj vObj).val := by simp [(h.map f).map_val]
    _ = v := elements_val_of_eq_mk hv hv'

@[implicit_reducible]
private def mkColliderLiftFunctor {δ : WalkingParallelPair ⥤ Type u} {v₀ v₁ v₂ : δ.obj .one}
    {e₁ e₂ : δ.obj .zero} (hs₁ : δ.map WalkingParallelPairHom.left e₁ = v₀)
    (ht₁ : δ.map WalkingParallelPairHom.right e₁ = v₁)
    (hs₂ : δ.map WalkingParallelPairHom.left e₂ = v₂)
    (ht₂ : δ.map WalkingParallelPairHom.right e₂ = v₁) : ColliderQueryCat ⥤ δ.Elements where
  obj
    | .v₀ => δ.elementsMk .one v₀ | .v₁ => δ.elementsMk .one v₁ | .v₂ => δ.elementsMk .one v₂
    | .e₀₁ => δ.elementsMk .zero e₁ | .e₂₁ => δ.elementsMk .zero e₂
  map
    | .id _ => 𝟙 _
    | .srcLeft => Functor.Elements.homMk WalkingParallelPairHom.left hs₁
    | .tgtLeft => Functor.Elements.homMk WalkingParallelPairHom.right ht₁
    | .srcRight => Functor.Elements.homMk WalkingParallelPairHom.left hs₂
    | .tgtRight => Functor.Elements.homMk WalkingParallelPairHom.right ht₂
  map_id X := by cases X <;> rfl
  map_comp f g := by cases f <;> cases g <;> rfl

private lemma mkColliderLiftFunctor_comp_π {δ : WalkingParallelPair ⥤ Type u}
    {v₀ v₁ v₂ : δ.obj .one} {e₁ e₂ : δ.obj .zero}
    (hs₁ : δ.map WalkingParallelPairHom.left e₁ = v₀)
    (ht₁ : δ.map WalkingParallelPairHom.right e₁ = v₁)
    (hs₂ : δ.map WalkingParallelPairHom.left e₂ = v₂)
    (ht₂ : δ.map WalkingParallelPairHom.right e₂ = v₁) :
    mkColliderLiftFunctor hs₁ ht₁ hs₂ ht₂ ⋙ Functor.Elements.π δ = colliderSchemaFunctor := by
  refine CategoryTheory.Functor.ext (fun X ↦ by cases X <;> rfl) fun _ _ f ↦ ?_
  cases f
  · rename_i X; cases X <;> simp [mkColliderLiftFunctor, colliderSchemaFunctor]
  all_goals simp [mkColliderLiftFunctor, colliderSchemaFunctor]

/-- Functorial lifts `h : ColliderQueryCat ⥤ δ.Elements` extending `colliderVertexBinding δ v₀ v₁
v₂` over `colliderSchemaFunctor` correspond bijectively to edge pairs `(e₁, e₂)` witnessing
`v₀ → v₁ ← v₂`. -/
def colliderLiftEquiv (δ : WalkingParallelPair ⥤ Type u) (v₀ v₁ v₂ : δ.obj .one) :
    { h : ColliderQueryCat ⥤ δ.Elements //
        colliderVerticesInc ⋙ h = colliderVertexBinding δ v₀ v₁ v₂ ∧
          h ⋙ Functor.Elements.π δ = colliderSchemaFunctor } ≃
      { p : δ.obj .zero × δ.obj .zero //
        δ.map WalkingParallelPairHom.left p.1 = v₀ ∧ δ.map WalkingParallelPairHom.right p.1 = v₁ ∧
          δ.map WalkingParallelPairHom.left p.2 = v₂ ∧
          δ.map WalkingParallelPairHom.right p.2 = v₁ } where
  toFun := fun ⟨h, hμ, hπ⟩ ↦
    let he₁ : (h.obj .e₀₁).obj = .zero := Functor.congr_obj hπ .e₀₁
    let he₂ : (h.obj .e₂₁).obj = .zero := Functor.congr_obj hπ .e₂₁
    ⟨(δ.map (eqToHom he₁) (h.obj .e₀₁).val, δ.map (eqToHom he₂) (h.obj .e₂₁).val),
      collider_edge_endpoint hπ ColliderQueryHom.srcLeft rfl rfl (by simp [colliderSchemaFunctor])
        he₁ (Functor.congr_obj hμ ⟨0⟩),
      collider_edge_endpoint hπ ColliderQueryHom.tgtLeft rfl rfl (by simp [colliderSchemaFunctor])
        he₁ (Functor.congr_obj hμ ⟨1⟩),
      collider_edge_endpoint hπ ColliderQueryHom.srcRight rfl rfl (by simp [colliderSchemaFunctor])
        he₂ (Functor.congr_obj hμ ⟨2⟩),
      collider_edge_endpoint hπ ColliderQueryHom.tgtRight rfl rfl (by simp [colliderSchemaFunctor])
        he₂ (Functor.congr_obj hμ ⟨1⟩)⟩
  invFun := fun ⟨⟨_, _⟩, hs₁, ht₁, hs₂, ht₂⟩ ↦
    ⟨mkColliderLiftFunctor hs₁ ht₁ hs₂ ht₂,
      CategoryTheory.Functor.ext
        (fun ⟨i⟩ ↦ by rcases fin3_eq_cases i with rfl | rfl | rfl <;> rfl)
        (fun ⟨i⟩ ⟨j⟩ f ↦ by
          obtain rfl : i = j := Discrete.eq_of_hom f
          obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
          rcases fin3_eq_cases i with rfl | rfl | rfl <;> simp [mkColliderLiftFunctor]),
      mkColliderLiftFunctor_comp_π hs₁ ht₁ hs₂ ht₂⟩
  left_inv := fun ⟨h, hμ, hπ⟩ ↦ Subtype.ext <| by
    let he₁ : (h.obj .e₀₁).obj = .zero := Functor.congr_obj hπ .e₀₁
    let he₂ : (h.obj .e₂₁).obj = .zero := Functor.congr_obj hπ .e₂₁
    exact elements_functor_ext ((mkColliderLiftFunctor_comp_π _ _ _ _).trans hπ.symm) fun
      | .v₀ => (Functor.congr_obj hμ ⟨0⟩).symm | .v₁ => (Functor.congr_obj hμ ⟨1⟩).symm
      | .v₂ => (Functor.congr_obj hμ ⟨2⟩).symm
      | .e₀₁ => (Functor.Elements.ext (h.obj .e₀₁) _ he₁ rfl).symm
      | .e₂₁ => (Functor.Elements.ext (h.obj .e₂₁) _ he₂ rfl).symm
  right_inv := fun ⟨⟨e₁, e₂⟩, hs₁, ht₁, hs₂, ht₂⟩ ↦ Subtype.ext <| Prod.ext
    (by change δ.map (eqToHom _) ((mkColliderLiftFunctor hs₁ ht₁ hs₂ ht₂).obj .e₀₁).val = e₁
        simp [mkColliderLiftFunctor])
    (by change δ.map (eqToHom _) ((mkColliderLiftFunctor hs₁ ht₁ hs₂ ht₂).obj .e₂₁).val = e₂
        simp [mkColliderLiftFunctor])

end GraphQueryLifting

section KanExtensionsAndCausalMigration

/-- Universal property of a left Kan extension `(Lan, η : F ⟶ K ⋙ Lan)`. -/
theorem existsUnique_natTrans_of_isLeftKanExtension {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] (K : C ⥤ D) (F : C ⥤ E)
    (Lan : D ⥤ E) (η : F ⟶ K ⋙ Lan) [Lan.IsLeftKanExtension η] (G : D ⥤ E) (γ : F ⟶ K ⋙ G) :
    ∃! α : Lan ⟶ G, η ≫ Functor.whiskerLeft K α = γ :=
  ⟨Lan.descOfIsLeftKanExtension η G γ, Lan.descOfIsLeftKanExtension_fac η G γ, fun α hα ↦
    Lan.hom_ext_of_isLeftKanExtension η α _
      (hα.trans (Lan.descOfIsLeftKanExtension_fac η G γ).symm)⟩

/-- Universal property of a right Kan extension `(Ran, ε : K ⋙ Ran ⟶ F)`. -/
theorem existsUnique_natTrans_of_isRightKanExtension {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u₃} [Category.{v₃} E] (K : C ⥤ D) (F : C ⥤ E)
    (Ran : D ⥤ E) (ε : K ⋙ Ran ⟶ F) [Ran.IsRightKanExtension ε] (G : D ⥤ E) (γ : K ⋙ G ⟶ F) :
    ∃! α : G ⟶ Ran, Functor.whiskerLeft K α ≫ ε = γ :=
  ⟨Ran.liftOfIsRightKanExtension ε G γ, Ran.liftOfIsRightKanExtension_fac ε G γ, fun α hα ↦
    Ran.hom_ext_of_isRightKanExtension ε α _
      (hα.trans (Ran.liftOfIsRightKanExtension_fac ε G γ).symm)⟩

/-- Natural hom-set bijection `(X ⟶ G.obj Y) ≃ (F.obj X ⟶ Y)` induced by `adj : F ⊣ G`. -/
def adjunctionHomEquiv {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D) : (X ⟶ G.obj Y) ≃ (F.obj X ⟶ Y) :=
  (adj.homEquiv X Y).symm

@[simp] lemma adjunctionHomEquiv_apply {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D)
    (f : X ⟶ G.obj Y) : adjunctionHomEquiv adj X Y f = (adj.homEquiv X Y).symm f := by rfl

@[simp] lemma adjunctionHomEquiv_symm_apply {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D)
    (g : F.obj X ⟶ Y) : (adjunctionHomEquiv adj X Y).symm g = adj.homEquiv X Y g := by rfl

/-- Pullback causal migration functor $\Delta_F$ along `F : S ⥤ T`, sending `ε ↦ F ⋙ ε`. -/
@[expose, implicit_reducible]
def causalPullback {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) :
    (T ⥤ Type w) ⥤ (S ⥤ Type w) :=
  (Functor.whiskeringLeft S T (Type w)).obj F

lemma causalPullback_def {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    (F : S ⥤ T) : causalPullback.{w} F = (Functor.whiskeringLeft S T (Type w)).obj F := by rfl

@[simp] lemma causalPullback_obj {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    (F : S ⥤ T) (ε : T ⥤ Type w) : (causalPullback F).obj ε = F ⋙ ε := by rfl

@[simp] lemma causalPullback_map {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    (F : S ⥤ T) {ε₁ ε₂ : T ⥤ Type w} (α : ε₁ ⟶ ε₂) :
    (causalPullback F).map α = Functor.whiskerLeft F α := by rfl

/-- Left pushforward causal migration functor $\Sigma_F := \mathrm{Lan}_F$. -/
@[expose] noncomputable def causalSigma {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) [∀ δ : S ⥤ Type w, F.HasLeftKanExtension δ] :
    (S ⥤ Type w) ⥤ (T ⥤ Type w) := F.lan

lemma causalSigma_def {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T)
    [∀ δ : S ⥤ Type w, F.HasLeftKanExtension δ] : causalSigma.{w} F = F.lan := by rfl

/-- Left causal migration adjunction $\Sigma_F \dashv \Delta_F$. -/
noncomputable def causalSigmaAdjunction {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) [∀ δ : S ⥤ Type w, F.HasLeftKanExtension δ] :
    causalSigma.{w} F ⊣ causalPullback.{w} F := F.lanAdjunction (Type w)

/-- Right pushforward causal migration functor $\Pi_F := \mathrm{Ran}_F$. -/
@[expose] noncomputable def causalPi {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) [∀ δ : S ⥤ Type w, F.HasRightKanExtension δ] :
    (S ⥤ Type w) ⥤ (T ⥤ Type w) := F.ran

lemma causalPi_def {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T)
    [∀ δ : S ⥤ Type w, F.HasRightKanExtension δ] : causalPi.{w} F = F.ran := by rfl

/-- Right causal migration adjunction $\Delta_F \dashv \Pi_F$. -/
noncomputable def causalPiAdjunction {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) [∀ δ : S ⥤ Type w, F.HasRightKanExtension δ] :
    causalPullback.{w} F ⊣ causalPi.{w} F := F.ranAdjunction (Type w)

/-- For unrelated singleton and empty instances on `Discrete PUnit`, no functor between their
categories of elements exists. -/
theorem isEmpty_functor_elements_const_unit_to_empty :
    IsEmpty (((Functor.const (Discrete PUnit.{1})).obj PUnit.{1}).Elements ⥤
      ((Functor.const (Discrete PUnit.{1})).obj PEmpty.{1}).Elements) :=
  ⟨fun G ↦ PEmpty.elim (G.obj (Functor.elementsMk _ ⟨PUnit.unit⟩ PUnit.unit)).val⟩

/-- Edge-deletion intervention `Discrete Bool ⥤ Fin 2` deleting the arrow `0 ⟶ 1`. -/
@[expose] def edgeDeletionFunctor : Discrete Bool ⥤ Fin 2 :=
  Discrete.functor fun b ↦ if b then 1 else 0

/-- Along `edgeDeletionFunctor`, nonempty finite constant `Bool` and `PUnit` instances admit no
equivalence between `δ.Elements` and `(edgeDeletionFunctor ⋙ ε).Elements`. -/
theorem isEmpty_equiv_elements_edgeDeletion_const_bool_unit :
    (∀ s : Discrete Bool, Nonempty (((Functor.const (Discrete Bool)).obj Bool).obj s) ∧
      Finite (((Functor.const (Discrete Bool)).obj Bool).obj s)) ∧
    (∀ t : Fin 2, Nonempty (((Functor.const (Fin 2)).obj PUnit.{1}).obj t) ∧
      Finite (((Functor.const (Fin 2)).obj PUnit.{1}).obj t)) ∧
    IsEmpty (((Functor.const (Discrete Bool)).obj Bool).Elements ≌
      (edgeDeletionFunctor ⋙ (Functor.const (Fin 2)).obj PUnit.{1}).Elements) := by
  refine ⟨fun _ ↦ ⟨⟨false⟩, inferInstanceAs (Finite Bool)⟩,
    fun _ ↦ ⟨⟨PUnit.unit⟩, inferInstanceAs (Finite PUnit.{1})⟩, ⟨fun eqv ↦ ?_⟩⟩
  let δ : Discrete Bool ⥤ Type := (Functor.const (Discrete Bool)).obj Bool
  let x₀ : δ.Elements := δ.elementsMk ⟨false⟩ false
  let x₁ : δ.Elements := δ.elementsMk ⟨false⟩ true
  let x₂ : δ.Elements := δ.elementsMk ⟨true⟩ false
  have hPair : ∀ a b : (edgeDeletionFunctor ⋙ (Functor.const (Fin 2)).obj PUnit.{1}).Elements,
      a.obj.as = b.obj.as → a = b := fun a b h ↦
    Functor.Elements.ext a b (Discrete.ext h) (by dsimp; apply Subsingleton.elim)
  have hIsoEq : ∀ a b : δ.Elements, (a ≅ b) → a = b := fun a b e ↦ by
    have hobj : a.obj = b.obj := Discrete.ext (Discrete.eq_of_hom e.hom.hom)
    refine Functor.Elements.ext a b hobj ?_
    have heq : e.hom.hom = eqToHom hobj := Subsingleton.elim _ _
    simpa [heq] using e.hom.map_val
  let b₀ : Bool := (eqv.functor.obj x₀).obj.as
  let b₁ : Bool := (eqv.functor.obj x₁).obj.as
  let b₂ : Bool := (eqv.functor.obj x₂).obj.as
  have htri : b₀ = b₁ ∨ b₀ = b₂ ∨ b₁ = b₂ := by cases b₀ <;> cases b₁ <;> cases b₂ <;> simp
  rcases htri with h01 | h02 | h12
  · exact Bool.false_ne_true <| congrArg Functor.Elements.val <| hIsoEq x₀ x₁
      (eqv.unitIso.app x₀ ≪≫ eqv.inverse.mapIso (eqToIso (hPair _ _ h01)) ≪≫
        (eqv.unitIso.app x₁).symm)
  · exact Bool.false_ne_true <| congrArg (fun z ↦ z.obj.as) <| hIsoEq x₀ x₂
      (eqv.unitIso.app x₀ ≪≫ eqv.inverse.mapIso (eqToIso (hPair _ _ h02)) ≪≫
        (eqv.unitIso.app x₂).symm)
  · exact Bool.false_ne_true <| congrArg (fun z ↦ z.obj.as) <| hIsoEq x₁ x₂
      (eqv.unitIso.app x₁ ≪≫ eqv.inverse.mapIso (eqToIso (hPair _ _ h12)) ≪≫
        (eqv.unitIso.app x₂).symm)

/-- Strict 1-categorical fiber product $S \times_T E$ of functors `F : S ⥤ T` and `P : E ⥤ T`. -/
structure StrictCatPullback {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    {E : Type u₃} [Category.{v₃} E] (F : S ⥤ T) (P : E ⥤ T) : Type (max u₁ u₃) where
  /-- Component in `S`. -/
  fst : S
  /-- Component in `E`. -/
  snd : E
  /-- Strict object equality `P.obj snd = F.obj fst`. -/
  eq : P.obj snd = F.obj fst

namespace StrictCatPullback

section
variable {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
  {E : Type u₃} [Category.{v₃} E]

private lemma obj_ext {F : S ⥤ T} {P : E ⥤ T} {x y : StrictCatPullback F P}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; dsimp at h₁ h₂; subst h₁ h₂; rfl

/-- Morphisms in `StrictCatPullback F P`. -/
@[ext] structure Hom {F : S ⥤ T} {P : E ⥤ T} (x y : StrictCatPullback F P) : Type (max v₁ v₃) where
  /-- Morphism on the first factor `S`. -/
  fst : x.fst ⟶ y.fst
  /-- Morphism on the second factor `E`. -/
  snd : x.snd ⟶ y.snd
  /-- Compatibility in `T` between `P.map snd` and `F.map fst`. -/
  w : P.map snd ≫ eqToHom y.eq = eqToHom x.eq ≫ F.map fst := by cat_disch

/-- Category structure on `StrictCatPullback F P`. -/
instance instCategory (F : S ⥤ T) (P : E ⥤ T) : Category.{max v₁ v₃} (StrictCatPullback F P) where
  Hom := Hom
  id x := { fst := 𝟙 x.fst, snd := 𝟙 x.snd }
  comp f g := { fst := f.fst ≫ g.fst, snd := f.snd ≫ g.snd, w := by simp [reassoc_of% f.w, g.w] }

@[simp] lemma id_fst {F : S ⥤ T} {P : E ⥤ T} (x : StrictCatPullback F P) :
    (𝟙 x : x ⟶ x).fst = 𝟙 x.fst := by rfl

@[simp] lemma id_snd {F : S ⥤ T} {P : E ⥤ T} (x : StrictCatPullback F P) :
    (𝟙 x : x ⟶ x).snd = 𝟙 x.snd := by rfl

@[simp] lemma comp_fst {F : S ⥤ T} {P : E ⥤ T} {x y z : StrictCatPullback F P}
    (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).fst = f.fst ≫ g.fst := by rfl

@[simp] lemma comp_snd {F : S ⥤ T} {P : E ⥤ T} {x y z : StrictCatPullback F P}
    (f : x ⟶ y) (g : y ⟶ z) : (f ≫ g).snd = f.snd ≫ g.snd := by rfl

@[ext] lemma hom_ext {F : S ⥤ T} {P : E ⥤ T} {x y : StrictCatPullback F P} {f g : x ⟶ y}
    (h₁ : f.fst = g.fst) (h₂ : f.snd = g.snd) : f = g := Hom.ext h₁ h₂

private lemma eqToHom_fst {F : S ⥤ T} {P : E ⥤ T} {x y : StrictCatPullback F P} (h : x = y) :
    (eqToHom h).fst = eqToHom (congrArg fst h) := by cases h; rfl

private lemma eqToHom_snd {F : S ⥤ T} {P : E ⥤ T} {x y : StrictCatPullback F P} (h : x = y) :
    (eqToHom h).snd = eqToHom (congrArg snd h) := by cases h; rfl

/-- First projection functor `StrictCatPullback F P ⥤ S`. -/
@[expose, implicit_reducible, simps]
def fstFunctor (F : S ⥤ T) (P : E ⥤ T) : StrictCatPullback F P ⥤ S where
  obj x := x.fst
  map f := f.fst

/-- Second projection functor `StrictCatPullback F P ⥤ E`. -/
@[expose, implicit_reducible, simps]
def sndFunctor (F : S ⥤ T) (P : E ⥤ T) : StrictCatPullback F P ⥤ E where
  obj x := x.snd
  map f := f.snd

/-- Strict commutativity `fstFunctor F P ⋙ F = sndFunctor F P ⋙ P`. -/
theorem fstFunctor_comp_eq_sndFunctor_comp (F : S ⥤ T) (P : E ⥤ T) :
    fstFunctor F P ⋙ F = sndFunctor F P ⋙ P :=
  CategoryTheory.Functor.ext (fun x ↦ x.eq.symm) fun x y f ↦ by
    change F.map f.fst = eqToHom x.eq.symm ≫ P.map f.snd ≫ eqToHom y.eq; rw [f.w]; simp

/-- Strict 1-categorical pullback universal property of `StrictCatPullback F P`. -/
theorem existsUnique_lift (F : S ⥤ T) (P : E ⥤ T) {Q : Type*} [Category* Q]
    (G₁ : Q ⥤ S) (G₂ : Q ⥤ E) (hG : G₁ ⋙ F = G₂ ⋙ P) :
    ∃! L : Q ⥤ StrictCatPullback F P, L ⋙ fstFunctor F P = G₁ ∧ L ⋙ sndFunctor F P = G₂ := by
  refine ⟨{
    obj := fun q ↦ ⟨G₁.obj q, G₂.obj q, (Functor.congr_obj hG q).symm⟩
    map := fun {q₁ q₂} f ↦
      { fst := G₁.map f, snd := G₂.map f
        w := by
          simpa using congrArg (· ≫ eqToHom (Functor.congr_obj hG q₂).symm)
            (Functor.congr_hom hG.symm f) }
    map_id := fun _ ↦ by ext <;> simp
    map_comp := fun _ _ ↦ by ext <;> simp }, ⟨rfl, rfl⟩, fun L' ⟨h₁, h₂⟩ ↦ ?_⟩
  have hobj : ∀ q : Q, L'.obj q = ⟨G₁.obj q, G₂.obj q, (Functor.congr_obj hG q).symm⟩ :=
    fun q ↦ obj_ext (Functor.congr_obj h₁ q) (Functor.congr_obj h₂ q)
  refine CategoryTheory.Functor.ext hobj fun q₁ q₂ f ↦ hom_ext ?_ ?_
  · have hm : (L'.map f).fst = eqToHom (congrArg fst (hobj q₁)) ≫ G₁.map f ≫
        eqToHom (congrArg fst (hobj q₂).symm) := by simpa using Functor.congr_hom h₁ f
    rw [comp_fst, comp_fst, eqToHom_fst, eqToHom_fst, hm]
  · have hm : (L'.map f).snd = eqToHom (congrArg snd (hobj q₁)) ≫ G₂.map f ≫
        eqToHom (congrArg snd (hobj q₂).symm) := by simpa using Functor.congr_hom h₂ f
    rw [comp_snd, comp_snd, eqToHom_snd, eqToHom_snd, hm]

end
end StrictCatPullback

/-- Forward functor from `((causalPullback F).obj ε).Elements` to `StrictCatPullback`. -/
@[expose, implicit_reducible, simps]
def pullbackElementsToStrictPullback {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    (F : S ⥤ T) (ε : T ⥤ Type w) :
    ((causalPullback F).obj ε).Elements ⥤ StrictCatPullback F (Functor.Elements.π ε) where
  obj x := ⟨x.obj, ε.elementsMk (F.obj x.obj) x.val, rfl⟩
  map f := ⟨f.hom, Functor.Elements.homMk (F.map f.hom) f.map_val, by simp⟩

/-- Inverse functor from `StrictCatPullback` to `((causalPullback F).obj ε).Elements`. -/
@[expose, implicit_reducible, simps]
def strictPullbackToPullbackElements {S : Type u₁} [Category.{v₁} S] {T : Type u₂} [Category.{v₂} T]
    (F : S ⥤ T) (ε : T ⥤ Type w) :
    StrictCatPullback F (Functor.Elements.π ε) ⥤ ((causalPullback F).obj ε).Elements where
  obj p := ((causalPullback F).obj ε).elementsMk p.fst (ε.map (eqToHom p.eq) p.snd.val)
  map {p q} g := Functor.Elements.homMk g.fst <| by
    have hw : g.snd.hom ≫ eqToHom q.eq = eqToHom p.eq ≫ F.map g.fst := g.w
    calc
      ε.map (F.map g.fst) (ε.map (eqToHom p.eq) p.snd.val)
          = ε.map (eqToHom p.eq ≫ F.map g.fst) p.snd.val := by simp
      _ = ε.map (g.snd.hom ≫ eqToHom q.eq) p.snd.val := by rw [← hw]
      _ = ε.map (eqToHom q.eq) q.snd.val := by simp [g.snd.map_val]

private lemma pullbackElements_comp_strictPullback {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) (ε : T ⥤ Type w) :
    pullbackElementsToStrictPullback F ε ⋙ strictPullbackToPullbackElements F ε =
      𝟭 ((causalPullback F).obj ε).Elements := by
  have hobj : ∀ x : ((causalPullback F).obj ε).Elements,
      (pullbackElementsToStrictPullback F ε ⋙ strictPullbackToPullbackElements F ε).obj x = x :=
    fun x ↦ calc
      (pullbackElementsToStrictPullback F ε ⋙ strictPullbackToPullbackElements F ε).obj x
          = ((causalPullback F).obj ε).elementsMk x.obj (ε.map (eqToHom rfl) x.val) := rfl
      _ = x := Functor.Elements.ext _ x rfl (by simp)
  refine CategoryTheory.Functor.ext hobj fun x y f ↦ Functor.Elements.hom_ext ?_
  have hl : ((pullbackElementsToStrictPullback F ε ⋙
      strictPullbackToPullbackElements F ε).map f).hom = f.hom := rfl
  rw [hl, Functor.Elements.comp_hom, Functor.Elements.comp_hom, elements_eqToHom_hom,
    elements_eqToHom_hom, eqToHom_refl, eqToHom_refl]; simp

private lemma strictPullback_comp_pullbackElements {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) (ε : T ⥤ Type w) :
    strictPullbackToPullbackElements F ε ⋙ pullbackElementsToStrictPullback F ε =
      𝟭 (StrictCatPullback F (Functor.Elements.π ε)) := by
  have hobj : ∀ p : StrictCatPullback F (Functor.Elements.π ε),
      (strictPullbackToPullbackElements F ε ⋙ pullbackElementsToStrictPullback F ε).obj p = p :=
    fun p ↦ StrictCatPullback.obj_ext rfl <|
      (calc
        p.snd = ε.elementsMk (F.obj p.fst) (ε.map (eqToHom p.eq) p.snd.val) :=
          Functor.Elements.ext p.snd _ p.eq rfl
        _ = ((strictPullbackToPullbackElements F ε ⋙
            pullbackElementsToStrictPullback F ε).obj p).snd := rfl).symm
  refine CategoryTheory.Functor.ext hobj fun p q g ↦
    StrictCatPullback.hom_ext ?_ (Functor.Elements.hom_ext ?_)
  · have hl : ((strictPullbackToPullbackElements F ε ⋙
        pullbackElementsToStrictPullback F ε).map g).fst = g.fst := rfl
    rw [hl, StrictCatPullback.comp_fst, StrictCatPullback.comp_fst,
      StrictCatPullback.eqToHom_fst, StrictCatPullback.eqToHom_fst, eqToHom_refl, eqToHom_refl]
    simp
  · have hl : ((strictPullbackToPullbackElements F ε ⋙
        pullbackElementsToStrictPullback F ε).map g).snd.hom = F.map g.fst := rfl
    have hid : ((𝟭 (StrictCatPullback F (Functor.Elements.π ε))).map g).snd.hom = g.snd.hom := rfl
    have e₁ : eqToHom (congrArg Functor.Elements.obj (congrArg StrictCatPullback.snd (hobj p))) =
        eqToHom p.eq.symm := rfl
    have e₂ : eqToHom (congrArg Functor.Elements.obj
        (congrArg StrictCatPullback.snd (hobj q).symm)) = eqToHom q.eq := rfl
    have hgw : g.snd.hom ≫ eqToHom q.eq = eqToHom p.eq ≫ F.map g.fst := g.w
    rw [hl, StrictCatPullback.comp_snd, StrictCatPullback.comp_snd, StrictCatPullback.eqToHom_snd,
      StrictCatPullback.eqToHom_snd, Functor.Elements.comp_hom, Functor.Elements.comp_hom,
      elements_eqToHom_hom, elements_eqToHom_hom, hid, e₁, e₂, hgw]; simp

/-- Strict isomorphism in `Cat` between `((causalPullback F).obj ε).Elements` and
`StrictCatPullback F (Functor.Elements.π ε)`. -/
def pullbackElementsIsoStrictPullback {S T : Type u} [SmallCategory S] [SmallCategory T]
    (F : S ⥤ T) (ε : T ⥤ Type u) :
    Cat.of ((causalPullback F).obj ε).Elements ≅
      Cat.of (StrictCatPullback F (Functor.Elements.π ε)) where
  hom := (pullbackElementsToStrictPullback F ε).toCatHom
  inv := (strictPullbackToPullbackElements F ε).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (pullbackElements_comp_strictPullback F ε)
  inv_hom_id := congrArg Functor.toCatHom (strictPullback_comp_pullbackElements F ε)

private lemma strictPullback_comp_precomp {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) (ε : T ⥤ Type w) :
    strictPullbackToPullbackElements F ε ⋙ Functor.Elements.precomp F ε =
      StrictCatPullback.sndFunctor F (Functor.Elements.π ε) := by
  have hobj : ∀ p : StrictCatPullback F (Functor.Elements.π ε),
      (strictPullbackToPullbackElements F ε ⋙ Functor.Elements.precomp F ε).obj p = p.snd :=
    fun p ↦ (calc
      p.snd = ε.elementsMk (F.obj p.fst) (ε.map (eqToHom p.eq) p.snd.val) :=
        Functor.Elements.ext p.snd _ p.eq rfl
      _ = (strictPullbackToPullbackElements F ε ⋙ Functor.Elements.precomp F ε).obj p := rfl).symm
  refine CategoryTheory.Functor.ext hobj fun p q g ↦ Functor.Elements.hom_ext ?_
  have hl : ((strictPullbackToPullbackElements F ε ⋙
      Functor.Elements.precomp F ε).map g).hom = F.map g.fst := rfl
  have hr : ((StrictCatPullback.sndFunctor F (Functor.Elements.π ε)).map g).hom = g.snd.hom := rfl
  have e₁ : eqToHom (congrArg Functor.Elements.obj (hobj p)) = eqToHom p.eq.symm := rfl
  have e₂ : eqToHom (congrArg Functor.Elements.obj (hobj q).symm) = eqToHom q.eq := rfl
  have hgw : g.snd.hom ≫ eqToHom q.eq = eqToHom p.eq ≫ F.map g.fst := g.w
  rw [hl, Functor.Elements.comp_hom, Functor.Elements.comp_hom, hr,
    elements_eqToHom_hom, elements_eqToHom_hom, e₁, e₂, hgw]; simp

/-- In `Cat`, `((causalPullback F).obj ε).Elements` forms a strict pullback square
(`CategoryTheory.IsPullback`) over `F` and `Functor.Elements.π ε`. -/
theorem isPullback_causalPullback_elements_in_cat {S T : Type u} [SmallCategory S]
    [SmallCategory T] (F : S ⥤ T) (ε : T ⥤ Type u) :
    IsPullback (Functor.Elements.π ((causalPullback F).obj ε)).toCatHom
      (Functor.Elements.precomp F ε).toCatHom F.toCatHom (Functor.Elements.π ε).toCatHom := by
  have hStrict : IsPullback (StrictCatPullback.fstFunctor F (Functor.Elements.π ε)).toCatHom
      (StrictCatPullback.sndFunctor F (Functor.Elements.π ε)).toCatHom
      F.toCatHom (Functor.Elements.π ε).toCatHom := by
    refine IsPullback.of_isLimit (c := PullbackCone.mk _ _
      (congrArg Functor.toCatHom (StrictCatPullback.fstFunctor_comp_eq_sndFunctor_comp _ _))) ?_
    refine PullbackCone.IsLimit.mk _
      (fun s ↦ (StrictCatPullback.existsUnique_lift F (Functor.Elements.π ε)
        s.fst.toFunctor s.snd.toFunctor congr(($s.condition).toFunctor)).choose.toCatHom)
      (fun s ↦ Cat.ext (StrictCatPullback.existsUnique_lift F (Functor.Elements.π ε)
        s.fst.toFunctor s.snd.toFunctor congr(($s.condition).toFunctor)).choose_spec.1.1)
      (fun s ↦ Cat.ext (StrictCatPullback.existsUnique_lift F (Functor.Elements.π ε)
        s.fst.toFunctor s.snd.toFunctor congr(($s.condition).toFunctor)).choose_spec.1.2)
      (fun s m h₁ h₂ ↦ Cat.ext <| (StrictCatPullback.existsUnique_lift F (Functor.Elements.π ε)
        s.fst.toFunctor s.snd.toFunctor congr(($s.condition).toFunctor)).choose_spec.2
        m.toFunctor ⟨congr(($h₁).toFunctor), congr(($h₂).toFunctor)⟩)
  refine IsPullback.of_iso hStrict (pullbackElementsIsoStrictPullback F ε).symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ (by simp) (by simp)
  · simp only [Iso.refl_hom, Category.comp_id]; rfl
  · simp only [Iso.refl_hom, Category.comp_id]
    exact (congrArg Functor.toCatHom (strictPullback_comp_precomp F ε)).symm

/-- Natural transformations `δ ⟶ (causalPullback F).obj ε` correspond bijectively to functors
`G : δ.Elements ⥤ ε.Elements` commuting strictly over `F`. -/
def migrationNatTransEquivElementsSquare {S : Type u₁} [Category.{v₁} S]
    {T : Type u₂} [Category.{v₂} T] (F : S ⥤ T) (δ : S ⥤ Type w) (ε : T ⥤ Type w) :
    (δ ⟶ (causalPullback F).obj ε) ≃
      { G : δ.Elements ⥤ ε.Elements // G ⋙ Functor.Elements.π ε = Functor.Elements.π δ ⋙ F } where
  toFun α := ⟨NatTrans.mapElements α ⋙ Functor.Elements.precomp F ε, rfl⟩
  invFun := fun ⟨G, hG⟩ ↦
    { app := fun s ↦ ↾fun x ↦
        ε.map (eqToHom (Functor.congr_obj hG (δ.elementsMk s x))) (G.obj (δ.elementsMk s x)).val
      naturality := fun {s₁ s₂} f ↦ by
        ext x
        let φ : δ.elementsMk s₁ x ⟶ δ.elementsMk s₂ (δ.map f x) := Functor.Elements.homMk f rfl
        have h₁ : (G.obj (δ.elementsMk s₁ x)).obj = F.obj s₁ :=
          Functor.congr_obj hG (δ.elementsMk s₁ x)
        have h₂ : (G.obj (δ.elementsMk s₂ (δ.map f x))).obj = F.obj s₂ :=
          Functor.congr_obj hG (δ.elementsMk s₂ (δ.map f x))
        have hmap : (G.map φ).hom ≫ eqToHom h₂ = eqToHom h₁ ≫ F.map f := by
          simpa using congrArg (· ≫ eqToHom h₂) (Functor.congr_hom hG φ)
        calc
          ε.map (eqToHom h₂) (G.obj (δ.elementsMk s₂ (δ.map f x))).val
              = ε.map ((G.map φ).hom ≫ eqToHom h₂) (G.obj (δ.elementsMk s₁ x)).val := by
                  simp [(G.map φ).map_val]
          _ = ε.map (F.map f) (ε.map (eqToHom h₁) (G.obj (δ.elementsMk s₁ x)).val) := by
                rw [hmap]; simp }
  left_inv α := by ext s x; change ε.map (eqToHom _) ((α.app s) x) = (α.app s) x; simp
  right_inv := fun ⟨G, hG⟩ ↦ Subtype.ext <| elements_functor_ext hG.symm fun x ↦ by
    have hx : (G.obj x).obj = F.obj x.obj := Functor.congr_obj hG x
    exact (Functor.Elements.ext (G.obj x)
      (ε.elementsMk (F.obj x.obj) (ε.map (eqToHom hx) (G.obj x).val)) hx rfl).symm

/-- Canonical functor $\delta' : \int \delta \to \mathbf{Set}_*$ sending `(s, x)` to `Pointed.of x`.
-/
@[expose] def elementsPointedFunctor {S : Type u₁} [Category.{v₁} S] (δ : S ⥤ Type u) :
    δ.Elements ⥤ Pointed.{u} where
  obj e := Pointed.of e.val
  map f := ⟨δ.map f.hom, f.map_val⟩

/-- Strict commutativity `Functor.Elements.π δ ⋙ δ = elementsPointedFunctor δ ⋙ forget Pointed`.
-/
theorem π_comp_eq_elementsPointedFunctor_comp_forget {S : Type u₁} [Category.{v₁} S]
    (δ : S ⥤ Type u) :
    Functor.Elements.π δ ⋙ δ = elementsPointedFunctor δ ⋙ forget Pointed := by
  rfl

private lemma pointed_of_eqToHom (P : Pointed.{u}) {Y : Type u} (h : P.X = Y) :
    Pointed.of (eqToHom h P.point) = P := by cases P; dsimp at h; subst h; rfl

private lemma pointed_map_point_eqToHom {P₁ P₂ : Pointed.{u}} {Y₁ Y₂ : Type u}
    (h₁ : P₁.X = Y₁) (h₂ : P₂.X = Y₂) (φ : P₁ ⟶ P₂) (ψ : Y₁ ⟶ Y₂)
    (hm : ψ = eqToHom h₁.symm ≫ (forget Pointed).map φ ≫ eqToHom h₂) :
    ψ (eqToHom h₁ P₁.point) = eqToHom h₂ P₂.point := by
  cases P₁; cases P₂; dsimp at h₁ h₂; subst h₁ h₂
  have hm' : ψ = (forget Pointed).map φ := by simpa using hm
  rw [hm']; exact φ.map_point

private lemma pointed_hom_eqToHom {P₁ P₂ : Pointed.{u}} {Y₁ Y₂ : Type u}
    (h₁ : P₁.X = Y₁) (h₂ : P₂.X = Y₂) (φ : P₁ ⟶ P₂) (ψ : Y₁ ⟶ Y₂)
    (hm : ψ = eqToHom h₁.symm ≫ (forget Pointed).map φ ≫ eqToHom h₂) :
    (⟨ψ, pointed_map_point_eqToHom h₁ h₂ φ ψ hm⟩ :
      Pointed.of (eqToHom h₁ P₁.point) ⟶ Pointed.of (eqToHom h₂ P₂.point)) =
      eqToHom (pointed_of_eqToHom P₁ h₁) ≫ φ ≫ eqToHom (pointed_of_eqToHom P₂ h₂).symm := by
  rcases P₁ with ⟨X₁, pt₁⟩; rcases P₂ with ⟨X₂, pt₂⟩; dsimp at h₁ h₂; subst h₁ h₂
  have hm' : ψ = (forget Pointed).map φ := by simpa using hm
  ext a
  change ConcreteCategory.hom ψ a = (eqToHom (pointed_of_eqToHom ⟨X₁, pt₁⟩ rfl) ≫ φ ≫
    eqToHom (pointed_of_eqToHom ⟨X₂, pt₂⟩ rfl).symm).toFun a
  have he₁ : eqToHom (pointed_of_eqToHom ⟨X₁, pt₁⟩ rfl) = 𝟙 _ := eqToHom_refl _ _
  have he₂ : eqToHom (pointed_of_eqToHom ⟨X₂, pt₂⟩ rfl).symm = 𝟙 _ := eqToHom_refl _ _
  rw [hm', he₁, he₂]; rfl

/-- Strict 1-categorical pullback universal property of `δ.Elements` over `δ : S ⥤ Type u` and
`forget Pointed : Pointed.{u} ⥤ Type u`. -/
theorem existsUnique_elements_lift_over_pointed {S : Type u₁} [Category.{v₁} S] (δ : S ⥤ Type u)
    {Q : Type u₂} [Category.{v₂} Q] (y : Q ⥤ S) (x : Q ⥤ Pointed.{u})
    (hxy : y ⋙ δ = x ⋙ forget Pointed) :
    ∃! k : Q ⥤ δ.Elements,
      k ⋙ Functor.Elements.π δ = y ∧ k ⋙ elementsPointedFunctor δ = x := by
  have hobj_eq : ∀ q : Q, (x.obj q).X = δ.obj (y.obj q) := fun q ↦ (Functor.congr_obj hxy q).symm
  have hmap_eq : ∀ {q₁ q₂ : Q} (f : q₁ ⟶ q₂), δ.map (y.map f) =
      eqToHom (hobj_eq q₁).symm ≫ (forget Pointed).map (x.map f) ≫ eqToHom (hobj_eq q₂) := by
    intro q₁ q₂ f
    have e₁ : Functor.congr_obj hxy q₁ = (hobj_eq q₁).symm := Subsingleton.elim _ _
    have e₂ : Functor.congr_obj hxy q₂ = (hobj_eq q₂).symm := Subsingleton.elim _ _
    simpa [e₁, e₂] using Functor.congr_hom hxy f
  refine ⟨{
    obj := fun q ↦ δ.elementsMk (y.obj q) (eqToHom (hobj_eq q) (x.obj q).point)
    map := fun {q₁ q₂} f ↦ Functor.Elements.homMk (y.map f)
      (pointed_map_point_eqToHom (hobj_eq q₁) (hobj_eq q₂) (x.map f) (δ.map (y.map f)) (hmap_eq f))
    map_id := fun _ ↦ by ext; simp
    map_comp := fun _ _ ↦ by ext; simp },
    ⟨rfl, CategoryTheory.Functor.ext (fun q ↦ pointed_of_eqToHom (x.obj q) (hobj_eq q))
      fun q₁ q₂ f ↦ pointed_hom_eqToHom (hobj_eq q₁) (hobj_eq q₂) (x.map f) (δ.map (y.map f))
        (hmap_eq f)⟩, fun k' ⟨hk₁, hk₂⟩ ↦ elements_functor_ext hk₁ fun q ↦ ?_⟩
  have hyq : (k'.obj q).obj = y.obj q := Functor.congr_obj hk₁ q
  have hxq : Pointed.of (k'.obj q).val = x.obj q := Functor.congr_obj hk₂ q
  refine Functor.Elements.ext (k'.obj q) _ hyq ?_
  have hpt : ∀ (e : δ.Elements) (s : S) (P : Pointed.{u}) (hs : e.obj = s)
      (hp : Pointed.of e.val = P) (hX : P.X = δ.obj s),
      δ.map (eqToHom hs) e.val = eqToHom hX P.point := by
    rintro ⟨val⟩ s P rfl rfl hX
    have hrfl : hX = rfl := Subsingleton.elim _ _; subst hrfl; simp
  exact hpt (k'.obj q) (y.obj q) (x.obj q) hyq hxq (hobj_eq q)

/-- Strict isomorphism in `Cat` between `δ.Elements` and the strict fiber product of `δ` along
`Functor.Elements.π (𝟭 (Type u)) : (𝟭 (Type u)).Elements ⥤ Type u`. -/
def elementsIsoStrictPullbackIdElements {S : Type (u + 1)} [Category.{u} S] (δ : S ⥤ Type u) :
    Cat.of δ.Elements ≅ Cat.of (StrictCatPullback δ (Functor.Elements.π (𝟭 (Type u)))) where
  hom := (pullbackElementsToStrictPullback δ (𝟭 (Type u))).toCatHom
  inv := (strictPullbackToPullbackElements δ (𝟭 (Type u))).toCatHom
  hom_inv_id := congrArg Functor.toCatHom (pullbackElements_comp_strictPullback δ (𝟭 (Type u)))
  inv_hom_id := congrArg Functor.toCatHom (strictPullback_comp_pullbackElements δ (𝟭 (Type u)))

end KanExtensionsAndCausalMigration

end Papers.arxiv_2212_08981
