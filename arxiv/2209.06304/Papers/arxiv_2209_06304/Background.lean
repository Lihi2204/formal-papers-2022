module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Morrison, "A note on conjectures
   generalizing the road colouring theorem", arXiv:2209.06304, https://arxiv.org/abs/2209.06304.
   Original paper copyright (c) 2022 Theo Morrison, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.ResolvingMorphism
public import PaperLib.Combinatorics.Quiver.MinimalResolvingFactor
public import PaperLib.Combinatorics.Quiver.BunchyFactor
public import PaperLib.Combinatorics.Quiver.SynchronizingExtension
public import PaperLib.Combinatorics.Quiver.RoadColouring

/-!
# Background, Synchronizing Factors, and Open Conjectures

This module formalizes the foundational definitions, cited background theorems, and open
conjectures from Theo Morrison, *"A note on conjectures generalizing the road colouring theorem"*
(`arXiv:2209.06304`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2209_06304.trahtman_road_colouring`: Trahtman's road colouring theorem for finite
  strongly connected aperiodic quivers of constant out-degree.
* `Papers.arxiv_2209_06304.PaperIsRightResolver`,
  `Papers.arxiv_2209_06304.PaperIsLeftResolver`,
  `Papers.arxiv_2209_06304.PaperIsBiResolver`,
  `Papers.arxiv_2209_06304.PaperIsRightResolvingFactor`,
  `Papers.arxiv_2209_06304.PaperIsSynchronizingFactor`: resolver classes and factor preorders
  with partial-order lemmas (`leR_refl`, `leR_trans`, `leR_antisymm`, `leS_partial_order`).
* `Papers.arxiv_2209_06304.ashley_marcus_tuncel_M_G`,
  `Papers.arxiv_2209_06304.minimalResolvingFactor_singleObj_of_constantOutDegree`: existence and
  uniqueness of the `≤_R`-minimal right-resolving factor `M(V)`, its canonical vertex projection
  `Σ_V`, and identification with `SingleObj (Fin k)` in the constant out-degree case.
* `Papers.arxiv_2209_06304.paperLiftEnd`, `Papers.arxiv_2209_06304.paperPreimageFiber`,
  `Papers.arxiv_2209_06304.PaperStabilityRel`, `Papers.arxiv_2209_06304.PaperIsSynchronizing`,
  `Papers.arxiv_2209_06304.PaperStabilityQuotient`: path lifting, stability relation,
  synchronizing right resolvers, and stability quotients.
* `Papers.arxiv_2209_06304.macdonald_stability_quotient`,
  `Papers.arxiv_2209_06304.macdonald_degMult`: MacDonald's stability-quotient factorization and
  composition-synchronization theorems.
* `Papers.arxiv_2209_06304.PaperOGConjecture`,
  `Papers.arxiv_2209_06304.agw_common_synchronizing_extension`,
  `Papers.arxiv_2209_06304.road_colouring_of_ogConjecture`: the `O(G)` conjecture and Morrison's
  direct Adler–Goodwyn–Weiss derivation of the road colouring theorem from `O(G)`.
* `Papers.arxiv_2209_06304.PaperIsBunchy`, `Papers.arxiv_2209_06304.PaperIsAlmostBunchy`,
  `Papers.arxiv_2209_06304.PaperIsWeaklyAlmostBunchy`,
  `Papers.arxiv_2209_06304.macdonald_bunchy_theorem`,
  `Papers.arxiv_2209_06304.PaperBFC0`, `Papers.arxiv_2209_06304.PaperBFC`,
  `Papers.arxiv_2209_06304.bfc0_imp_ogConjecture`, `Papers.arxiv_2209_06304.bfc0_iff_bfc`,
  `Papers.arxiv_2209_06304.bfc_imp_road_colouring`: bunchy hierarchy, MacDonald's `B(G)` theorem,
  and the bunchy factor conjectures.
-/

public section

namespace Papers.arxiv_2209_06304

open Quiver Prefunctor

universe u v u₁ v₁ u₂ v₂ u₃ v₃

section RoadColouringBackground

/-- **Trahtman's road colouring theorem** (factor form): every finite strongly connected
aperiodic quiver of constant out-degree `k` admits `SingleObj (Fin k)` as a synchronizing
right-resolving factor. -/
theorem trahtman_road_colouring {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V)
    (haper : IsAperiodic V) (hdeg : HasConstantOutDegree V k) :
    IsSynchronizingFactor (SingleObj (Fin k)) V :=
  isSynchronizingFactor_singleObj_of_isAperiodic hV haper hdeg

/-- **Trahtman's road colouring theorem** (explicit morphism form): every finite strongly
connected aperiodic quiver of constant out-degree `k` admits a synchronizing right-resolving
morphism onto `SingleObj (Fin k)`. -/
theorem trahtman_road_colouring_exists {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V)
    (haper : IsAperiodic V) (hdeg : HasConstantOutDegree V k) :
    ∃ (φ : V ⥤q SingleObj (Fin k)) (hφ : φ.IsRightResolver),
      Prefunctor.IsSynchronizing hφ :=
  exists_synchronizing_roadColouring hV haper hdeg

end RoadColouringBackground

section ResolversAndMinimalFactor

/-- A quiver morphism `φ : V ⥤q W` is *right-resolving* if `φ.obj` is surjective and `φ.star u`
is bijective at every vertex `u : V`. -/
abbrev PaperIsRightResolver {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) : Prop :=
  φ.IsRightResolver

/-- A quiver morphism `φ : V ⥤q W` is *left-resolving* if `φ.obj` is surjective and `φ.costar u`
is bijective at every vertex `u : V`. -/
abbrev PaperIsLeftResolver {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) : Prop :=
  φ.IsLeftResolver

/-- A quiver morphism `φ : V ⥤q W` is *bi-resolving* if it is both left- and right-resolving. -/
abbrev PaperIsBiResolver {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) : Prop :=
  φ.IsBiResolver

/-- `PaperIsRightResolvingFactor W V` (`W ≤_R V`) holds when there exists a right-resolving
morphism `V ⥤q W`. -/
abbrev PaperIsRightResolvingFactor (W : Type u₁) [Quiver.{v₁} W]
    (V : Type u) [Quiver.{v} V] : Prop :=
  IsRightResolvingFactor W V

/-- `PaperIsSynchronizingFactor W V` (`W ≤_S V`) holds when there exists a synchronizing
right-resolving morphism `V ⥤q W`. -/
abbrev PaperIsSynchronizingFactor (W : Type u₁) [Quiver.{v₁} W]
    (V : Type u) [Quiver.{v} V] : Prop :=
  IsSynchronizingFactor W V

/-- Unfolded characterization of `PaperIsBiResolver`. -/
theorem paperIsBiResolver_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) :
    PaperIsBiResolver φ ↔ PaperIsRightResolver φ ∧ PaperIsLeftResolver φ :=
  Prefunctor.isBiResolver_iff φ

/-- Right-resolving morphisms are closed under composition. -/
theorem paperIsRightResolver_comp {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : PaperIsRightResolver φ) (hψ : PaperIsRightResolver ψ) :
    PaperIsRightResolver (φ ⋙q ψ) :=
  hφ.comp hψ

/-- A right-resolving morphism between finite quivers with equal vertex cardinality is a quiver
isomorphism. -/
theorem isIso_of_rightResolver_card_eq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    [Finite V] {φ : V ⥤q W} (hφ : PaperIsRightResolver φ)
    (hcard : Nat.card V = Nat.card W) :
    φ.IsIso :=
  hφ.isIso_of_obj_bijective (hφ.obj_surjective.bijective_of_nat_card_le hcard.le)

/-- Reflexivity of `≤_R`. -/
theorem leR_refl (V : Type u) [Quiver.{v} V] : PaperIsRightResolvingFactor V V :=
  IsRightResolvingFactor.refl V

/-- Transitivity of `≤_R`. -/
theorem leR_trans {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W]
    (hUV : PaperIsRightResolvingFactor U V) (hVW : PaperIsRightResolvingFactor V W) :
    PaperIsRightResolvingFactor U W :=
  hUV.trans hVW

/-- Antisymmetry of `≤_R` on finite quivers up to quiver isomorphism. -/
theorem leR_antisymm {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    [Finite V] [Finite W]
    (hWV : PaperIsRightResolvingFactor W V) (hVW : PaperIsRightResolvingFactor V W) :
    Nonempty (Quiver.Equiv V W) :=
  hWV.antisymm hVW

/-- Partial-order properties (`refl`, `trans`, `antisymm`) of `≤_R` on finite quivers. -/
theorem leR_partial_order :
    (∀ (V : Type u) [Quiver.{v} V], PaperIsRightResolvingFactor V V) ∧
      (∀ {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
          {W : Type u₂} [Quiver.{v₂} W],
        PaperIsRightResolvingFactor U V → PaperIsRightResolvingFactor V W →
          PaperIsRightResolvingFactor U W) ∧
      (∀ {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W] [Finite V] [Finite W],
        PaperIsRightResolvingFactor W V → PaperIsRightResolvingFactor V W →
          Nonempty (Quiver.Equiv V W)) :=
  ⟨fun V ↦ leR_refl V, fun hUV hVW ↦ leR_trans hUV hVW,
    fun hWV hVW ↦ leR_antisymm hWV hVW⟩

/-- **Ashley–Marcus–Tuncel minimal right-resolving factor theorem**: every finite quiver `V`
has a unique `≤_R`-minimal right-resolving factor `MinimalResolvingFactor V` together with a
unique vertex map `minimalResolvingMap V` shared by every right resolver `V ⥤q
MinimalResolvingFactor V`. -/
theorem ashley_marcus_tuncel_M_G (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    PaperIsRightResolvingFactor (MinimalResolvingFactor V) V ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsRightResolvingFactor W V →
          PaperIsRightResolvingFactor (MinimalResolvingFactor V) W) ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsRightResolvingFactor W V →
          (∀ {U : Type u} [Quiver.{0} U] [Finite U] [∀ a b : U, Finite (a ⟶ b)],
            PaperIsRightResolvingFactor U V → PaperIsRightResolvingFactor W U) →
          Nonempty (Quiver.Equiv W (MinimalResolvingFactor V))) ∧
      (∀ φ : V ⥤q MinimalResolvingFactor V,
        PaperIsRightResolver φ → φ.obj = minimalResolvingMap V) := by
  obtain ⟨h1, h2, h3⟩ := exists_unique_minimalResolvingFactor.{u, v, u₁, v₁} V
  exact ⟨h1, h2, h3, fun φ hφ ↦ obj_eq_minimalResolvingMap hφ⟩

/-- For any nonempty finite quiver `V` of constant out-degree `k`, its minimal right-resolving
factor `MinimalResolvingFactor V` is quiver-isomorphic to `SingleObj (Fin k)`. -/
theorem minimalResolvingFactor_singleObj_of_constantOutDegree {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hne : Nonempty V)
    (hdeg : HasConstantOutDegree V k) :
    Nonempty (Quiver.Equiv (MinimalResolvingFactor V) (SingleObj (Fin k))) :=
  MinimalResolvingFactor.equivSingleObjOfConstantOutDegree hne hdeg

/-- A quiver morphism `φ : V ⥤q SingleObj (Fin k)` is a road colouring iff it is
right-resolving. -/
theorem isRoadColouring_iff_rightResolver {V : Type u} [Quiver.{v} V] {k : ℕ}
    (φ : V ⥤q SingleObj (Fin k)) :
    Prefunctor.IsRoadColouring φ ↔ PaperIsRightResolver φ :=
  Prefunctor.isRoadColouring_iff φ

end ResolversAndMinimalFactor

section PathLiftingAndStability

/-- Terminal vertex `I ·_φ w` of the unique lifted path starting at `I` covering `w`. -/
noncomputable abbrev paperLiftEnd {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (I : V) {y : W}
    (w : Path (φ.obj I) y) : V :=
  Prefunctor.liftEnd hφ I w

/-- Pullback fiber `u ·_φ I` of vertices lifting to `I` along `u`. -/
abbrev paperPreimageFiber {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) {x y : W} (u : Path x y) (I : V) : Set V :=
  Prefunctor.preimageFiber hφ u I

/-- Unfolding of `paperLiftEnd` as the terminal vertex of the unique `φ`-lift of `w` from `I`. -/
theorem paperLiftEnd_spec {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (I J : V) {y : W}
    (w : Path (φ.obj I) y) (p : Path I J) (hJ : φ.obj J = y)
    (hp : (φ.mapPath p).cast rfl hJ = w) :
    paperLiftEnd hφ I w = J :=
  Prefunctor.liftEnd_eq_of_mapPath hφ hJ hp

/-- Membership characterization for `paperPreimageFiber`. -/
theorem mem_paperPreimageFiber_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) {x y : W} (u : Path x y) (I J : V) :
    J ∈ paperPreimageFiber hφ u I ↔
      ∃ hJ : φ.obj J = x, paperLiftEnd hφ J (u.cast hJ.symm rfl) = I :=
  Prefunctor.mem_preimageFiber_iff hφ u I J

/-- Stability equivalence relation `I₁ ~_φ I₂` of a right resolver `φ : V ⥤q W`. -/
abbrev PaperStabilityRel {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (I₁ I₂ : V) : Prop :=
  Prefunctor.StabilityRel hφ I₁ I₂

/-- A right resolver `φ : V ⥤q W` is *synchronizing* if every fiber of `φ.obj` is a single
`StabilityRel`-class. -/
abbrev PaperIsSynchronizing {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) : Prop :=
  Prefunctor.IsSynchronizing hφ

/-- Unfolded fiber-wise characterization of `PaperStabilityRel`. -/
theorem paperStabilityRel_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (I₁ I₂ : V) :
    PaperStabilityRel hφ I₁ I₂ ↔
      ∃ h : φ.obj I₁ = φ.obj I₂, ∀ {y : W} (u : Path (φ.obj I₁) y),
        ∃ (z : W) (v : Path y z),
          paperLiftEnd hφ I₁ (u.comp v) = paperLiftEnd hφ I₂ ((u.cast h rfl).comp v) :=
  Prefunctor.stabilityRel_iff hφ I₁ I₂

/-- A right resolver `φ` is synchronizing iff the `PaperStabilityRel`-classes coincide with
the vertex fibers of `φ.obj`. -/
theorem paperIsSynchronizing_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) :
    PaperIsSynchronizing hφ ↔
      ∀ I₁ I₂ : V, φ.obj I₁ = φ.obj I₂ ↔ PaperStabilityRel hφ I₁ I₂ :=
  ⟨fun hs _ _ ↦ ⟨fun h ↦ (Prefunctor.isSynchronizing_iff hφ).mp hs _ _ h, StabilityRel.obj_eq⟩,
    fun h ↦ (Prefunctor.isSynchronizing_iff hφ).mpr fun I₁ I₂ hobj ↦ (h I₁ I₂).mp hobj⟩

/-- Right-lifting congruence of `PaperStabilityRel`: if `I₁ ~_φ I₂`, then `I₁ ·_φ e ~_φ I₂ ·_φ e`
for any outgoing arrow `e` at `φ.obj I₁`. -/
theorem paperStabilityRel_liftEnd_edge {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} {hφ : PaperIsRightResolver φ} {I₁ I₂ : V}
    (h : PaperStabilityRel hφ I₁ I₂) {y : W} (e : φ.obj I₁ ⟶ y) :
    PaperStabilityRel hφ (paperLiftEnd hφ I₁ e.toPath)
      (paperLiftEnd hφ I₂ (e.toPath.cast h.obj_eq rfl)) :=
  h.liftEnd e.toPath

/-- Extension of the stability relation to total edges `Quiver.Total V`: `e₁ ~_φ e₂` iff
`e₁.left ~_φ e₂.left` and `φ.mapTotal e₁ = φ.mapTotal e₂`. -/
def PaperStabilityEdgeRel {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (e₁ e₂ : Total V) : Prop :=
  PaperStabilityRel hφ e₁.left e₂.left ∧ φ.mapTotal e₁ = φ.mapTotal e₂

lemma paperStabilityEdgeRel_def {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) (e₁ e₂ : Total V) :
    PaperStabilityEdgeRel hφ e₁ e₂ =
      (PaperStabilityRel hφ e₁.left e₂.left ∧ φ.mapTotal e₁ = φ.mapTotal e₂) := by
  rfl

@[simp, grind =] theorem paperStabilityEdgeRel_iff {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : PaperIsRightResolver φ)
    (e₁ e₂ : Total V) :
    PaperStabilityEdgeRel hφ e₁ e₂ ↔
      PaperStabilityRel hφ e₁.left e₂.left ∧ φ.mapTotal e₁ = φ.mapTotal e₂ :=
  Iff.rfl

private lemma toPath_heq_of_hom_heq {W : Type u₁} [Quiver.{v₁} W] {x₁ x₂ y₁ y₂ : W}
    (hx : x₁ = x₂) (hy : y₁ = y₂) {g₁ : x₁ ⟶ y₁} {g₂ : x₂ ⟶ y₂} (hg : HEq g₁ g₂) :
    HEq g₁.toPath g₂.toPath := by
  subst hx hy; cases eq_of_heq hg; rfl

/-- Edge stability implies stability of the terminal vertices of the two edges. -/
theorem paperStabilityRel_target_of_edgeRel {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} {hφ : PaperIsRightResolver φ}
    {e₁ e₂ : Total V} (h : PaperStabilityEdgeRel hφ e₁ e₂) :
    PaperStabilityRel hφ e₁.right e₂.right := by
  rcases e₁ with ⟨I₁, J₁, f₁⟩
  rcases e₂ with ⟨I₂, J₂, f₂⟩
  obtain ⟨hrel, htot⟩ := (paperStabilityEdgeRel_iff hφ _ _).mp h
  rw [Prefunctor.mapTotal_mk, Prefunctor.mapTotal_mk] at htot
  injection htot with hI hJ hf_heq
  have h1 : paperLiftEnd hφ I₁ (φ.map f₁).toPath = J₁ :=
    Prefunctor.liftEnd_eq_of_mapPath hφ (p := f₁.toPath) rfl rfl
  have h2 : paperLiftEnd hφ I₂ ((φ.map f₁).toPath.cast hI rfl) = J₂ := by
    refine Prefunctor.liftEnd_eq_of_mapPath hφ (p := f₂.toPath) hJ.symm ?_
    rw [Prefunctor.mapPath_toPath, Path.cast_eq_iff_heq]
    exact (toPath_heq_of_hom_heq hI hJ hf_heq).symm.trans
      (Path.cast_heq hI rfl (φ.map f₁).toPath).symm
  change PaperStabilityRel hφ J₁ J₂
  rw [← h1, ← h2]
  exact paperStabilityRel_liftEnd_edge hrel (φ.map f₁)

/-- A right resolver `φ : V ⥤q W` on a finite quiver `V` is synchronizing iff for every `I : W`
there exists a path `u` from `I` collapsing the fiber `φ.obj ⁻¹' {I}` to a singleton image. -/
theorem paperIsSynchronizing_iff_exists_singleton_fiber {V : Type u} [Quiver.{v} V] [Finite V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) :
    PaperIsSynchronizing hφ ↔
      ∀ I : W, ∃ (y : W) (u : Path I y),
        (Prefunctor.imageSet hφ u (φ.obj ⁻¹' {I})).ncard = 1 := by
  change Prefunctor.IsSynchronizing hφ ↔ _
  rw [Prefunctor.isSynchronizing_iff_forall_exists_singleton_imageSet hφ]
  constructor
  · intro h I
    obtain ⟨y, u, hsub⟩ := h I
    obtain ⟨a, ha⟩ := Prefunctor.imageSet_preimage_nonempty hφ u
    refine ⟨y, u, ?_⟩
    have heq : Prefunctor.imageSet hφ u (φ.obj ⁻¹' {I}) = {a} := by
      ext v
      exact ⟨fun hv ↦ hsub hv ha, fun hv ↦ hv ▸ ha⟩
    rw [heq, Set.ncard_singleton]
  · intro h I
    obtain ⟨y, u, hcard⟩ := h I
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hcard
    exact ⟨y, u, by rw [ha]; exact Set.subsingleton_singleton⟩

/-- Stability quotient quiver `V / ~_φ` of a right resolver `φ : V ⥤q W`. -/
abbrev PaperStabilityQuotient {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) : Type u :=
  StabilityQuotient hφ

/-- **MacDonald's stability-quotient theorem**: for any right resolver `φ : V ⥤q W`, the
quotient map `stabilityQuotientMap hφ` is a synchronizing right resolver, `stabilityQuotientFactor
hφ` is a right resolver factoring `φ`, and any right resolver `Δ` factoring `φ` through
`stabilityQuotientMap hφ` has trivial stability relation. -/
theorem macdonald_stability_quotient {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) :
    (∃ hπ : PaperIsRightResolver (stabilityQuotientMap hφ), PaperIsSynchronizing hπ) ∧
      PaperIsRightResolver (stabilityQuotientFactor hφ) ∧
      stabilityQuotientMap hφ ⋙q stabilityQuotientFactor hφ = φ ∧
      (∀ {Δ : PaperStabilityQuotient hφ ⥤q W} (hΔ : PaperIsRightResolver Δ),
        stabilityQuotientMap hφ ⋙q Δ = φ →
          ∀ x₁ x₂ : PaperStabilityQuotient hφ, PaperStabilityRel hΔ x₁ x₂ ↔ x₁ = x₂) :=
  ⟨⟨stabilityQuotientMap_isRightResolver hφ, stabilityQuotientMap_isSynchronizing hφ⟩,
    stabilityQuotientFactor_isRightResolver hφ, stabilityQuotientFactor_comp hφ,
    fun hΔ hcomp x₁ x₂ ↦ stabilityQuotient_eq_stabilityRel_trivial hφ hΔ hcomp x₁ x₂⟩

/-- **MacDonald's `degMult` theorem**: a composition `φ ⋙q ψ` of right resolvers is synchronizing
iff both `φ` and `ψ` are synchronizing. -/
theorem macdonald_degMult {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W] {φ : U ⥤q V} {ψ : V ⥤q W}
    (hφ : PaperIsRightResolver φ) (hψ : PaperIsRightResolver ψ) :
    PaperIsSynchronizing (hφ.comp hψ) ↔ PaperIsSynchronizing hφ ∧ PaperIsSynchronizing hψ :=
  Prefunctor.isSynchronizing_comp_iff hφ hψ

/-- Reflexivity of `≤_S`. -/
theorem leS_refl (V : Type u) [Quiver.{v} V] : PaperIsSynchronizingFactor V V :=
  IsSynchronizingFactor.refl V

/-- Transitivity of `≤_S`. -/
theorem leS_trans {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
    {W : Type u₂} [Quiver.{v₂} W]
    (hUV : PaperIsSynchronizingFactor U V) (hVW : PaperIsSynchronizingFactor V W) :
    PaperIsSynchronizingFactor U W :=
  hUV.trans hVW

/-- Antisymmetry of `≤_S` on finite quivers up to quiver isomorphism. -/
theorem leS_antisymm {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    [Finite V] [Finite W]
    (hWV : PaperIsSynchronizingFactor W V) (hVW : PaperIsSynchronizingFactor V W) :
    Nonempty (Quiver.Equiv V W) :=
  hWV.antisymm hVW

/-- Partial-order properties (`refl`, `trans`, `antisymm`) of `≤_S` on finite quivers. -/
theorem leS_partial_order :
    (∀ (V : Type u) [Quiver.{v} V], PaperIsSynchronizingFactor V V) ∧
      (∀ {U : Type u} [Quiver.{v} U] {V : Type u₁} [Quiver.{v₁} V]
          {W : Type u₂} [Quiver.{v₂} W],
        PaperIsSynchronizingFactor U V → PaperIsSynchronizingFactor V W →
          PaperIsSynchronizingFactor U W) ∧
      (∀ {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W] [Finite V] [Finite W],
        PaperIsSynchronizingFactor W V → PaperIsSynchronizingFactor V W →
          Nonempty (Quiver.Equiv V W)) :=
  ⟨fun V ↦ leS_refl V, fun hUV hVW ↦ leS_trans hUV hVW,
    fun hWV hVW ↦ leS_antisymm hWV hVW⟩

end PathLiftingAndStability

section OGAndBunchyConjectures

private lemma singleObjFinHomFinite (k : ℕ) (a b : SingleObj (Fin k)) : Finite (a ⟶ b) := by
  obtain rfl : a = SingleObj.star (Fin k) := SingleObj.ext
  obtain rfl : b = SingleObj.star (Fin k) := SingleObj.ext
  exact Finite.of_equiv (Fin k) SingleObj.toHom.symm

/-- **O'Brien–Gormley (`O(G)`) conjecture**: every finite strongly connected quiver admits a
unique `≤_S`-minimal synchronizing factor up to quiver isomorphism. -/
abbrev PaperOGConjecture : Prop := Quiver.OGConjecture.{u, v}

/-- **Adler–Goodwyn–Weiss common synchronizing extension theorem**: every finite strongly
connected aperiodic quiver `V` of constant out-degree `k` admits a finite strongly connected
common synchronizing extension `K` of `V` and `SingleObj (Fin k)`. -/
theorem agw_common_synchronizing_extension {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V)
    (haper : IsAperiodic V) (hdeg : HasConstantOutDegree V k) :
    ∃ (K : Type u) (_ : Quiver.{v} K) (_ : Finite K) (_ : ∀ a b : K, Finite (a ⟶ b)),
      IsStronglyConnected K ∧ PaperIsSynchronizingFactor V K ∧
        PaperIsSynchronizingFactor (SingleObj (Fin k)) K :=
  Quiver.exists_common_synchronizing_extension hV haper hdeg

/-- Non-circular deduction of Trahtman's road colouring theorem from the `O(G)` conjecture via
the Adler–Goodwyn–Weiss common synchronizing extension theorem. -/
theorem road_colouring_of_ogConjecture :
    PaperOGConjecture.{u, v} →
      ∀ {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {k : ℕ},
        IsStronglyConnected V → IsAperiodic V → HasConstantOutDegree V k →
        PaperIsSynchronizingFactor (SingleObj (Fin k)) V := by
  intro hOG V _ _ _ k hV haper hdeg
  obtain ⟨K, _, _, _, hKsc, hVK, hMkK⟩ :=
    agw_common_synchronizing_extension hV haper hdeg
  obtain ⟨O, _, _, _, _, hOleast⟩ :=
    (ogConjecture_iff_exists_least.{u, v, u, v}).mp hOG K hKsc
  have hOV : IsSynchronizingFactor O V := hOleast V hVK
  let _ : Finite (SingleObj (Fin k)) :=
    Finite.of_equiv Unit ⟨fun _ ↦ SingleObj.star (Fin k), fun _ ↦ (),
      fun _ ↦ rfl, fun _ ↦ SingleObj.ext⟩
  let _ := singleObjFinHomFinite k
  obtain ⟨Mk', _, _, _, ⟨eMk⟩⟩ := exists_equiv_of_lift.{u, v} (SingleObj (Fin k))
  have hOMk' : IsSynchronizingFactor O Mk' :=
    hOleast Mk' ((IsSynchronizingFactor.congr_left eMk).mp hMkK)
  have hOMk : IsSynchronizingFactor O (SingleObj (Fin k)) :=
    (IsSynchronizingFactor.congr_right eMk).mpr hOMk'
  exact isSynchronizingFactor_singleObj_of_common_factor hOV hOMk

/-- A finite quiver `V` is *bunchy* if `minimalResolvingMap V` maps the follower set of every
vertex bijectively onto the follower set of its image in `MinimalResolvingFactor V`. -/
abbrev PaperIsBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  IsBunchy V

/-- A finite quiver `V` is *almost bunchy* if for every pair `(I, J)` of states in
`MinimalResolvingFactor V`, at most one preimage `I'` of `I` has at least two followers
projecting to `J`. -/
abbrev PaperIsAlmostBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  IsAlmostBunchy V

/-- A finite quiver `V` is *weakly almost bunchy* if for every pair `(I, J)` of states in
`MinimalResolvingFactor V` with at least two parallel arrows `I ⟶ J`, at most one preimage `I'`
of `I` has `Nat.card (I ⟶ J)` distinct followers projecting to `J`. -/
abbrev PaperIsWeaklyAlmostBunchy (V : Type u) [Quiver.{v} V] : Prop :=
  IsWeaklyAlmostBunchy V

/-- Every bunchy finite quiver is almost bunchy. -/
theorem paperIsBunchy_imp_almostBunchy {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : PaperIsBunchy V) : PaperIsAlmostBunchy V :=
  hV.isAlmostBunchy

/-- Every almost bunchy quiver is weakly almost bunchy. -/
theorem paperIsAlmostBunchy_imp_weaklyAlmostBunchy {V : Type u} [Quiver.{v} V]
    (hV : PaperIsAlmostBunchy V) : PaperIsWeaklyAlmostBunchy V :=
  hV.isWeaklyAlmostBunchy

/-- Every bunchy finite quiver is weakly almost bunchy. -/
theorem paperIsBunchy_imp_weaklyAlmostBunchy {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : PaperIsBunchy V) : PaperIsWeaklyAlmostBunchy V :=
  hV.isWeaklyAlmostBunchy

/-- **MacDonald's bunchy factor theorem, part 1**: `BunchyFactor V` is the unique `≤_R`-maximal
bunchy right-resolving factor of `V`. -/
theorem macdonald_bunchy_1 (V : Type u) [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] :
    PaperIsBunchy (BunchyFactor V) ∧
      PaperIsRightResolvingFactor (BunchyFactor V) V ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsBunchy W → PaperIsRightResolvingFactor W V →
          PaperIsRightResolvingFactor W (BunchyFactor V)) ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsBunchy W → PaperIsRightResolvingFactor W V →
          (∀ {U : Type 0} [Quiver.{0} U] [Finite U] [∀ a b : U, Finite (a ⟶ b)],
            PaperIsBunchy U → PaperIsRightResolvingFactor U V →
              PaperIsRightResolvingFactor U W) →
          Nonempty (Quiver.Equiv W (BunchyFactor V))) :=
  exists_unique_bunchyFactor V

/-- **MacDonald's bunchy factor theorem, part 2**: any right resolver `φ : V ⥤q W` onto a
finite bunchy quiver `W` factors through `BunchyFactor V` via right resolvers `ψ` and `δ`. -/
theorem macdonald_bunchy_2 {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (hW : PaperIsBunchy W) {φ : V ⥤q W} (hφ : PaperIsRightResolver φ) :
    ∃ (ψ : V ⥤q BunchyFactor V) (δ : BunchyFactor V ⥤q W),
      PaperIsRightResolver ψ ∧ PaperIsRightResolver δ ∧ ψ ⋙q δ = φ :=
  hW.factor_through_bunchyFactor hφ

/-- **MacDonald's bunchy factor theorem, part 3**: any finite quiver `V` admits at most one
`≤_S`-minimal synchronizing bunchy factor up to quiver isomorphism. -/
theorem macdonald_bunchy_3 {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {H₁ : Type u₁} [Quiver.{v₁} H₁] [Finite H₁] [∀ a b : H₁, Finite (a ⟶ b)]
    {H₂ : Type u₂} [Quiver.{v₂} H₂] [Finite H₂] [∀ a b : H₂, Finite (a ⟶ b)]
    (hS₁ : PaperIsSynchronizingFactor H₁ V) (hB₁ : PaperIsBunchy H₁)
    (hmin₁ : ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      PaperIsBunchy W → PaperIsSynchronizingFactor W V →
        PaperIsSynchronizingFactor W H₁ → Nonempty (Quiver.Equiv W H₁))
    (hS₂ : PaperIsSynchronizingFactor H₂ V) (hB₂ : PaperIsBunchy H₂)
    (hmin₂ : ∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      PaperIsBunchy W → PaperIsSynchronizingFactor W V →
        PaperIsSynchronizingFactor W H₂ → Nonempty (Quiver.Equiv W H₂)) :
    Nonempty (Quiver.Equiv H₁ H₂) :=
  unique_minimal_sync_bunchy_factor hS₁ hB₁ hmin₁ hS₂ hB₂ hmin₂

/-- **MacDonald's bunchy factor theorem** (combined): `≤_R`-maximal bunchy factor `B(V)`,
universal factorization of bunchy right resolvers through `B(V)`, and uniqueness of `≤_S`-minimal
synchronizing bunchy factors. -/
theorem macdonald_bunchy_theorem (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] :
    (PaperIsBunchy (BunchyFactor V) ∧
      PaperIsRightResolvingFactor (BunchyFactor V) V ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsBunchy W → PaperIsRightResolvingFactor W V →
          PaperIsRightResolvingFactor W (BunchyFactor V)) ∧
      (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
        PaperIsBunchy W → PaperIsRightResolvingFactor W V →
          (∀ {U : Type 0} [Quiver.{0} U] [Finite U] [∀ a b : U, Finite (a ⟶ b)],
            PaperIsBunchy U → PaperIsRightResolvingFactor U V →
              PaperIsRightResolvingFactor U W) →
          Nonempty (Quiver.Equiv W (BunchyFactor V)))) ∧
    (∀ {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
      PaperIsBunchy W → ∀ {φ : V ⥤q W}, PaperIsRightResolver φ →
        ∃ (ψ : V ⥤q BunchyFactor V) (δ : BunchyFactor V ⥤q W),
          PaperIsRightResolver ψ ∧ PaperIsRightResolver δ ∧ ψ ⋙q δ = φ) ∧
    (∀ {H₁ : Type u₁} [Quiver.{v₁} H₁] [Finite H₁] [∀ a b : H₁, Finite (a ⟶ b)]
       {H₂ : Type u₂} [Quiver.{v₂} H₂] [Finite H₂] [∀ a b : H₂, Finite (a ⟶ b)],
      PaperIsSynchronizingFactor H₁ V → PaperIsBunchy H₁ →
        (∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
          PaperIsBunchy W → PaperIsSynchronizingFactor W V →
            PaperIsSynchronizingFactor W H₁ → Nonempty (Quiver.Equiv W H₁)) →
        PaperIsSynchronizingFactor H₂ V → PaperIsBunchy H₂ →
        (∀ (W : Type 0) [Quiver.{0} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)],
          PaperIsBunchy W → PaperIsSynchronizingFactor W V →
            PaperIsSynchronizingFactor W H₂ → Nonempty (Quiver.Equiv W H₂)) →
        Nonempty (Quiver.Equiv H₁ H₂)) :=
  ⟨macdonald_bunchy_1.{u, v, u₁, v₁} V,
    fun hW _ hφ ↦ macdonald_bunchy_2 hW hφ,
    fun hS₁ hB₁ hmin₁ hS₂ hB₂ hmin₂ ↦ macdonald_bunchy_3 hS₁ hB₁ hmin₁ hS₂ hB₂ hmin₂⟩

/-- **Bunchy factor conjecture, version 1**: every finite strongly connected quiver admits a
bunchy synchronizing factor. -/
abbrev PaperBFC0 : Prop := Quiver.BunchyFactorConjecture₀.{u, v}

/-- **Bunchy factor conjecture, version 2**: for every finite strongly connected quiver `V`,
`BunchyFactor V` is a synchronizing factor of `V`. -/
abbrev PaperBFC : Prop := Quiver.BunchyFactorConjecture.{u, v}

/-- Equivalence between the existential and canonical `B(V)` formulations of the bunchy factor
conjecture. -/
theorem bfc0_iff_bfc : PaperBFC0.{u, v} ↔ PaperBFC.{u, v} :=
  bunchyFactorConjecture₀_iff_bunchyFactorConjecture.{u, v}

/-- The existential bunchy factor conjecture implies the `O(G)` conjecture. -/
theorem bfc0_imp_ogConjecture : PaperBFC0.{u, v} → PaperOGConjecture.{u, v} :=
  fun h ↦ bunchyFactorConjecture_imp_ogConjecture.{u, v} (bfc0_iff_bfc.mp h)

/-- The canonical bunchy factor conjecture implies the `O(G)` conjecture. -/
theorem bfc_imp_ogConjecture : PaperBFC.{u, v} → PaperOGConjecture.{u, v} :=
  bunchyFactorConjecture_imp_ogConjecture.{u, v}

/-- For a finite strongly connected aperiodic quiver `V` of constant out-degree `k`, any bunchy
right-resolving factor `H` of `V` is quiver-isomorphic to `SingleObj (Fin k)`. -/
theorem equiv_singleObj_of_isBunchy_factor {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V)
    (haper : IsAperiodic V) (hdeg : HasConstantOutDegree V k)
    {H : Type u₁} [Quiver.{v₁} H] (hBH : PaperIsBunchy H)
    (hHV : PaperIsRightResolvingFactor H V) :
    Nonempty (Quiver.Equiv H (SingleObj (Fin k))) := by
  obtain ⟨φ, hφ⟩ := (isRightResolvingFactor_iff H V).mp hHV
  let _ : Finite H := Finite.of_surjective φ.obj hφ.obj_surjective
  let _ : ∀ a b : H, Finite (a ⟶ b) := fun a b ↦ by
    obtain ⟨x, rfl⟩ := hφ.obj_surjective a
    let _ : Finite (Star (φ.obj x)) :=
      Finite.of_surjective (φ.star x) (hφ.star_bijective x).surjective
    exact Finite.of_injective (fun f : φ.obj x ⟶ b ↦ (⟨b, f⟩ : Star (φ.obj x)))
      fun _ _ h ↦ by cases h; rfl
  obtain ⟨e₁⟩ := bunchyFactor_equiv_singleObj_of_isAperiodic
    (hφ.isStronglyConnected hV) (Prefunctor.isAperiodic_codomain φ haper)
    ((hφ.hasConstantOutDegree_iff k).mp hdeg)
  exact ⟨(BunchyFactor.equivSelfOfIsBunchy hBH).symm.trans e₁⟩

/-- For a finite strongly connected aperiodic quiver `V` of constant out-degree `k`,
`BunchyFactor V` is quiver-isomorphic to `SingleObj (Fin k)`. -/
theorem bunchyFactor_equiv_singleObj {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {k : ℕ} (hV : IsStronglyConnected V)
    (haper : IsAperiodic V) (hdeg : HasConstantOutDegree V k) :
    Nonempty (Quiver.Equiv (BunchyFactor V) (SingleObj (Fin k))) :=
  bunchyFactor_equiv_singleObj_of_isAperiodic hV haper hdeg

/-- Non-circular deduction of Trahtman's road colouring theorem from the bunchy factor
conjecture via `bunchyFactor_equiv_singleObj_of_isAperiodic`. -/
theorem bfc_imp_road_colouring :
    PaperBFC.{u, v} →
      ∀ {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)] {k : ℕ},
        IsStronglyConnected V → IsAperiodic V → HasConstantOutDegree V k →
        PaperIsSynchronizingFactor (SingleObj (Fin k)) V := by
  intro hBFC V _ _ _ k hV haper hdeg
  rw [PaperBFC, Quiver.bunchyFactorConjecture_def] at hBFC
  obtain ⟨e⟩ := bunchyFactor_equiv_singleObj_of_isAperiodic hV haper hdeg
  exact (IsSynchronizingFactor.congr_left e).mp (hBFC V hV)

end OGAndBunchyConjectures

section ConcreteExamples

private lemma twoResetHomFinite (a b : TwoResetVertex) : Finite (a ⟶ b) :=
  let _ := singleObjFinHomFinite 2
  Finite.of_injective _ twoResetPrefunctor_isRightResolver.map_injective

private lemma twoCycleHomFinite (a b : TwoCycleVertex) : Finite (a ⟶ b) :=
  let _ := singleObjFinHomFinite 1
  Finite.of_injective _ twoCyclePrefunctor_isBiResolver.isRightResolver.map_injective

/-- `TwoResetVertex` is strongly connected, aperiodic, has constant out-degree `2`, and has
`MinimalResolvingFactor TwoResetVertex` isomorphic to `SingleObj (Fin 2)`. -/
theorem twoReset_minimalResolvingFactor_equiv :
    IsStronglyConnected TwoResetVertex ∧ IsAperiodic TwoResetVertex ∧
      HasConstantOutDegree TwoResetVertex 2 ∧
      Nonempty (Quiver.Equiv (MinimalResolvingFactor TwoResetVertex) (SingleObj (Fin 2))) := by
  let _ := twoResetHomFinite
  exact ⟨isStronglyConnected_twoResetVertex, isAperiodic_twoResetVertex,
    hasConstantOutDegree_twoResetVertex, minimalResolvingFactor_twoResetVertex_equiv⟩

/-- `TwoResetVertex` is not bunchy, not almost bunchy, and not weakly almost bunchy. -/
theorem twoReset_not_bunchy_hierarchy :
    ¬ PaperIsBunchy TwoResetVertex ∧ ¬ PaperIsAlmostBunchy TwoResetVertex ∧
      ¬ PaperIsWeaklyAlmostBunchy TwoResetVertex := by
  let _ := twoResetHomFinite
  exact ⟨not_isBunchy_twoResetVertex, not_isAlmostBunchy_twoResetVertex,
    not_isWeaklyAlmostBunchy_twoResetVertex⟩

/-- `SingleObj (Fin 2)` and `BunchyFactor TwoResetVertex` are synchronizing factors of
`TwoResetVertex`. -/
theorem twoReset_synchronizing_factors :
    PaperIsSynchronizingFactor (SingleObj (Fin 2)) TwoResetVertex ∧
      PaperIsSynchronizingFactor (BunchyFactor TwoResetVertex) TwoResetVertex := by
  let _ := twoResetHomFinite
  have hS : PaperIsSynchronizingFactor (SingleObj (Fin 2)) TwoResetVertex :=
    (isSynchronizingFactor_iff _ _).mpr
      ⟨twoResetPrefunctor, twoResetPrefunctor_isRightResolver,
        twoResetPrefunctor_isSynchronizing⟩
  obtain ⟨e⟩ := bunchyFactor_equiv_singleObj_of_isAperiodic
    isStronglyConnected_twoResetVertex isAperiodic_twoResetVertex
    hasConstantOutDegree_twoResetVertex
  exact ⟨hS, (IsSynchronizingFactor.congr_left e).mpr hS⟩

/-- `TwoCycleVertex` is strongly connected with period `2`, constant out-degree `1`, minimal
resolving factor isomorphic to `SingleObj (Fin 1)`, and is bunchy. -/
theorem twoCycle_structure_and_isBunchy :
    IsStronglyConnected TwoCycleVertex ∧ period TwoCycleVertex = 2 ∧
      HasConstantOutDegree TwoCycleVertex 1 ∧
      Nonempty (Quiver.Equiv (MinimalResolvingFactor TwoCycleVertex) (SingleObj (Fin 1))) ∧
      PaperIsBunchy TwoCycleVertex := by
  let _ := twoCycleHomFinite
  exact ⟨isStronglyConnected_twoCycleVertex, period_twoCycleVertex,
    hasConstantOutDegree_twoCycleVertex, minimalResolvingFactor_twoCycleVertex_equiv,
    isBunchy_twoCycleVertex⟩

/-- `twoCyclePrefunctor` is bi-resolving and not synchronizing, while `BunchyFactor TwoCycleVertex`
is a synchronizing factor of `TwoCycleVertex` via self-equivalence. -/
theorem twoCycle_synchronizing_properties :
    PaperIsBiResolver twoCyclePrefunctor ∧
      ¬ PaperIsSynchronizing twoCyclePrefunctor_isBiResolver.isRightResolver ∧
      PaperIsSynchronizingFactor (BunchyFactor TwoCycleVertex) TwoCycleVertex := by
  let _ := twoCycleHomFinite
  have e : Quiver.Equiv (BunchyFactor TwoCycleVertex) TwoCycleVertex :=
    BunchyFactor.equivSelfOfIsBunchy isBunchy_twoCycleVertex
  exact ⟨twoCyclePrefunctor_isBiResolver, twoCyclePrefunctor_not_isSynchronizing,
    (IsSynchronizingFactor.congr_left e).mpr (leS_refl TwoCycleVertex)⟩

/-- `TwoAsymVertex` is strongly connected, aperiodic, has non-constant out-degree, and has
minimal resolving factor of cardinality `2`. -/
theorem twoAsym_structure :
    IsStronglyConnected TwoAsymVertex ∧ IsAperiodic TwoAsymVertex ∧
      ¬ IsConstantOutDegree TwoAsymVertex ∧
      Nat.card (MinimalResolvingFactor TwoAsymVertex) = 2 :=
  ⟨isStronglyConnected_twoAsymVertex,
    isAperiodic_of_one_mem_cycleLengths
      ((mem_cycleLengths_iff TwoAsymVertex 1).mpr ⟨Nat.one_pos, TwoAsymVertex.zero,
        Quiver.Hom.toPath (V := TwoAsymVertex) (a := .zero) (b := .zero) (), rfl⟩),
    not_isConstantOutDegree_twoAsymVertex, card_minimalResolvingFactor_twoAsymVertex⟩

/-- `TwoAsymVertex` is bunchy (hence almost bunchy and weakly almost bunchy), and
`BunchyFactor TwoAsymVertex` is a synchronizing factor of `TwoAsymVertex`. -/
theorem twoAsym_isBunchy_and_synchronizing :
    PaperIsBunchy TwoAsymVertex ∧
      PaperIsSynchronizingFactor (BunchyFactor TwoAsymVertex) TwoAsymVertex := by
  have hinj : Function.Injective (minimalResolvingMap TwoAsymVertex) := by
    have hobj : Function.Injective (minimalResolvingPrefunctor TwoAsymVertex).obj :=
      ((Prefunctor.isIso_iff _).mp minimalResolvingPrefunctor_twoAsymVertex_isIso).1.1
    intro a b hab
    apply hobj
    rwa [minimalResolvingPrefunctor_obj, minimalResolvingPrefunctor_obj]
  have hB : PaperIsBunchy TwoAsymVertex :=
    (isBunchy_iff_injOn_followerSet TwoAsymVertex).mpr fun _ _ _ _ _ h ↦ hinj h
  exact ⟨hB, (IsSynchronizingFactor.congr_left (BunchyFactor.equivSelfOfIsBunchy hB)).mpr
    (leS_refl TwoAsymVertex)⟩

end ConcreteExamples

end Papers.arxiv_2209_06304
