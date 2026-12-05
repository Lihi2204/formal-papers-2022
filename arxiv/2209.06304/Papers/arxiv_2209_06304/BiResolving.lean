module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Theo Morrison, "A note on conjectures
   generalizing the road colouring theorem", arXiv:2209.06304, https://arxiv.org/abs/2209.06304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Quiver.ResolvingMorphism
public import PaperLib.Combinatorics.Quiver.MinimalResolvingFactor
public import PaperLib.Combinatorics.Quiver.BunchyFactor

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Section 5: The Bunchy Factor Conjecture for Bi-Resolving Graphs

This module formalizes Section 5 of Theo Morrison's paper *A note on conjectures generalizing
the road colouring theorem* (`arXiv:2209.06304`), proving under standard Lean axioms that
every finite strongly connected bi-resolving quiver `V` satisfies
`IsSynchronizingFactor (BunchyFactor V) V`:

1. **Bi-resolving quivers** (`IsBiResolving`,
   `isBiResolving_of_biResolver_minimalResolvingFactor`): existence of a bi-resolving morphism
   onto `BunchyFactor V`, implied (under strong connectivity) by admitting a bi-resolving
   morphism onto `MinimalResolvingFactor V`.
2. **Surjective costars imply bi-resolving** (`injIfSurj`): on a finite strongly connected
   quiver, a right resolver with surjective costars is injective on costars and hence
   bi-resolving.
3. **Synchronized and maximal synchronized sets** (`IsSynchronizedSet`,
   `IsMaximalSynchronizedSet`, `exists_maximalSynchronizedSet`): pullback fibers `u ·_φ I'`
   maximizing cardinality over paths ending at the target fiber.
4. **Invariance and partition into maximal synchronized sets** (`brMSS`, `exists_partition_mss`):
   pullbacks preserve maximality and cardinality under any right resolver sharing the vertex map
   of a bi-resolver onto `BunchyFactor V`, yielding a path partitioning any fiber into MSSs.
5. **Non-bunchy edge swap and stability** (`brStab`) and **induction** (`biResolving_bf`):
   swapping two parallel-projected outgoing edges yields a nontrivial stability congruence whose
   quotient remains bi-resolving onto `BunchyFactor V`, establishing `B(V) ≤_S V`.
6. **Non-bunchy bi-resolving witness** (`BiResolvingWitnessVertex`): concrete 3-vertex Eulerian
   non-bunchy bi-resolving quiver witnessing `biResolving_bf`.
-/

public section

namespace Papers.arxiv_2209_06304

open Quiver Prefunctor

universe u v u₁ v₁

section BiResolvingDef

/-- A quiver `V` is *bi-resolving* if there is a bi-resolving morphism `V ⥤q BunchyFactor V`. -/
def IsBiResolving (V : Type u) [Quiver.{v} V] : Prop :=
  ∃ φ : V ⥤q BunchyFactor V, φ.IsBiResolver

lemma isBiResolving_def (V : Type u) [Quiver.{v} V] :
    IsBiResolving V = ∃ φ : V ⥤q BunchyFactor V, φ.IsBiResolver := by
  rfl

@[simp, grind =] theorem isBiResolving_iff (V : Type u) [Quiver.{v} V] :
    IsBiResolving V ↔ ∃ φ : V ⥤q BunchyFactor V, φ.IsBiResolver :=
  Iff.rfl

end BiResolvingDef

section InjIfSurj

private lemma toPath_heq_of_hom_heq {W : Type u₁} [Quiver.{v₁} W] {a₁ a₂ b₁ b₂ : W}
    (ha : a₁ = a₂) (hb : b₁ = b₂) {e₁ : a₁ ⟶ b₁} {e₂ : a₂ ⟶ b₂} (he : HEq e₁ e₂) :
    HEq e₁.toPath e₂.toPath := by
  subst ha hb; cases eq_of_heq he; rfl

private lemma cons_cast_left {W : Type u₁} [Quiver.{v₁} W] {x x' b c : W}
    (hx : x = x') (q : Path x b) (e : b ⟶ c) :
    (q.cons e).cast hx rfl = (q.cast hx rfl).cons e := by
  subst hx; rfl

private lemma liftEnd_cast_nil {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I : V) {x : W} (hI : φ.obj I = x) :
    liftEnd hφ I ((Path.nil : Path x x).cast hI.symm rfl) = I := by
  subst hI; exact liftEnd_nil hφ I

private lemma liftEnd_congr_heq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u₁ u₂ : V} (hu : u₁ = u₂) {y₁ y₂ : W}
    (hy : y₁ = y₂) {w₁ : Path (φ.obj u₁) y₁} {w₂ : Path (φ.obj u₂) y₂} (hw : HEq w₁ w₂) :
    liftEnd hφ u₁ w₁ = liftEnd hφ u₂ w₂ := by
  subst hu hy; cases eq_of_heq hw; rfl

private noncomputable def edgeLift {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (e : x ⟶ y) :
    {I : V // φ.obj I = x} → {J : V // φ.obj J = y} :=
  fun I ↦ ⟨liftEnd hφ I.1 (e.toPath.cast I.2.symm rfl), obj_liftEnd hφ I.1 _⟩

private noncomputable def pathLift {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y : W} (p : Path x y) :
    {I : V // φ.obj I = x} → {J : V // φ.obj J = y} :=
  fun I ↦ ⟨liftEnd hφ I.1 (p.cast I.2.symm rfl), obj_liftEnd hφ I.1 _⟩

private lemma edgeLift_surjective_of_costar {V : Type u} [Quiver.{v} V] {W : Type u₁}
    [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hsurj : ∀ I : V, Function.Surjective (φ.costar I)) {x y : W} (e : x ⟶ y) :
    Function.Surjective (edgeLift hφ e) := by
  rintro ⟨J, hJ⟩
  obtain ⟨⟨I, f⟩, hstar⟩ := hsurj J ⟨x, e.cast rfl hJ.symm⟩
  rw [costar_apply, Sigma.mk.inj_iff] at hstar
  obtain ⟨hIx, hfe⟩ := hstar
  refine ⟨⟨I, hIx⟩, Subtype.ext ?_⟩
  change liftEnd hφ I (e.toPath.cast hIx.symm rfl) = J
  refine liftEnd_eq_of_mapPath hφ (p := f.toPath) hJ ?_
  rw [mapPath_toPath, Path.cast_eq_iff_heq]
  have hmap : HEq (φ.map f) e := hfe.trans (Hom.cast_heq rfl hJ.symm e)
  exact (toPath_heq_of_hom_heq hIx hJ hmap).trans
    (Path.cast_heq hIx.symm rfl e.toPath).symm

private lemma pathLift_surjective_of_costar {V : Type u} [Quiver.{v} V] {W : Type u₁}
    [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hsurj : ∀ I : V, Function.Surjective (φ.costar I)) {x y : W} (p : Path x y) :
    Function.Surjective (pathLift hφ p) := by
  induction p with
  | nil =>
      intro I
      exact ⟨I, Subtype.ext (liftEnd_cast_nil hφ I.1 I.2)⟩
  | @cons b c q e ih =>
      intro K
      obtain ⟨J, hJ⟩ := edgeLift_surjective_of_costar hφ hsurj e K
      obtain ⟨I, hI⟩ := ih J
      refine ⟨I, Subtype.ext ?_⟩
      have hJ' : liftEnd hφ J.1 (e.toPath.cast J.2.symm rfl) = K.1 := congrArg Subtype.val hJ
      have hI' : liftEnd hφ I.1 (q.cast I.2.symm rfl) = J.1 := congrArg Subtype.val hI
      change liftEnd hφ I.1 ((q.cons e).cast I.2.symm rfl) = K.1
      rw [cons_cast_left I.2.symm q e, liftEnd_cons]
      refine (liftEnd_congr_heq hφ hI' rfl ?_).trans hJ'
      exact (toPath_heq_of_hom_heq (obj_liftEnd hφ I.1 _) rfl
        (Hom.cast_heq (obj_liftEnd hφ I.1 _).symm rfl e)).trans
        (Path.cast_heq J.2.symm rfl e.toPath).symm

/-- **Proposition (`injIfSurj`, Morrison §5)**: If `V` is finite and strongly connected and
`φ : V ⥤q W` is a right resolver such that `φ.costar I` is surjective for every `I : V`, then
`φ.costar I` is injective for every `I : V`, and hence `φ` is bi-resolving. -/
theorem injIfSurj {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W] [Finite V]
    (hV : IsStronglyConnected V) {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    (hsurj : ∀ I : V, Function.Surjective (φ.costar I)) :
    (∀ I : V, Function.Injective (φ.costar I)) ∧ φ.IsBiResolver := by
  have hinj : ∀ I : V, Function.Injective (φ.costar I) := by
    intro I ⟨J₁, f₁⟩ ⟨J₂, f₂⟩ hcostar
    simp only [costar_apply, Sigma.mk.inj_iff] at hcostar
    obtain ⟨hJ, hfe⟩ := hcostar
    let x := φ.obj J₁
    let y := φ.obj I
    let e₀ : x ⟶ y := φ.map f₁
    have hW : IsStronglyConnected W := hφ.isStronglyConnected hV
    obtain ⟨p⟩ := hW y x
    let compMap := pathLift hφ p ∘ edgeLift hφ e₀
    have hcomp_surj : Function.Surjective compMap :=
      (pathLift_surjective_of_costar hφ hsurj p).comp
        (edgeLift_surjective_of_costar hφ hsurj e₀)
    have hcomp_inj : Function.Injective compMap :=
      hcomp_surj.bijective_of_finite.injective
    have he0_inj : Function.Injective (edgeLift hφ e₀) :=
      Function.Injective.of_comp hcomp_inj
    have hl1 : edgeLift hφ e₀ ⟨J₁, rfl⟩ = ⟨I, rfl⟩ := by
      apply Subtype.ext
      exact liftEnd_eq_of_mapPath hφ (p := f₁.toPath) rfl rfl
    have hl2 : edgeLift hφ e₀ ⟨J₂, hJ.symm⟩ = ⟨I, rfl⟩ := by
      apply Subtype.ext
      refine liftEnd_eq_of_mapPath hφ (p := f₂.toPath) rfl ?_
      rw [mapPath_toPath, Path.cast_eq_iff_heq]
      exact (toPath_heq_of_hom_heq hJ.symm rfl hfe.symm).trans
        (Path.cast_heq hJ rfl e₀.toPath).symm
    have hJe : (⟨J₁, rfl⟩ : {K : V // φ.obj K = x}) = ⟨J₂, hJ.symm⟩ :=
      he0_inj (hl1.trans hl2.symm)
    obtain rfl : J₁ = J₂ := congrArg Subtype.val hJe
    congr 1
    exact hφ.map_injective (eq_of_heq hfe)
  exact ⟨hinj, (isBiResolver_iff φ).mpr
    ⟨hφ, (isLeftResolver_iff φ).mpr ⟨hφ.obj_surjective, fun I ↦ ⟨hinj I, hsurj I⟩⟩⟩⟩

private lemma isBunchy_minimalResolvingFactor (V : Type u) [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] : IsBunchy (MinimalResolvingFactor V) := by
  rw [isBunchy_iff_injOn_followerSet]
  intro _ x _ y _ hm
  have hbot : maxRightResolvingSetoid (MinimalResolvingFactor V) = ⊥ :=
    MinimalResolvingFactor.eq_bot_of_isRightResolvingCongruence
      (maxRightResolvingSetoid_isRightResolvingCongruence (MinimalResolvingFactor V))
  have hrel : (maxRightResolvingSetoid (MinimalResolvingFactor V)).r x y :=
    (minimalResolvingMap_eq_iff (MinimalResolvingFactor V) x y).mp hm
  rwa [hbot] at hrel

private lemma costar_bijective_of_prefunctor_eq {U : Type u} [Quiver.{v} U]
    {W : Type u₁} [Quiver.{v₁} W] {φ₁ φ₂ : U ⥤q W} (h : φ₁ = φ₂) (u : U)
    (hbij : Function.Bijective (φ₂.costar u)) : Function.Bijective (φ₁.costar u) := by
  subst h; exact hbij

/-- **Remark (Morrison §5)**: For a finite strongly connected quiver `V`, admitting a
bi-resolving morphism onto `MinimalResolvingFactor V` implies `IsBiResolving V`, and any right
factorization `φ = ψ ⋙q δ` through `BunchyFactor V` yields bi-resolvers `ψ` and `δ`. -/
theorem isBiResolving_of_biResolver_minimalResolvingFactor {V : Type u} [Quiver.{v} V]
    [Finite V] [∀ a b : V, Finite (a ⟶ b)] (hV : IsStronglyConnected V)
    (hM : ∃ φ : V ⥤q MinimalResolvingFactor V, φ.IsBiResolver) : IsBiResolving V := by
  obtain ⟨φ, hφ⟩ := hM
  obtain ⟨ψ, δ, hψ, hδ, hcomp⟩ :=
    (isBunchy_minimalResolvingFactor V).factor_through_bunchyFactor hφ.isRightResolver
  have hδ_surj : ∀ b : BunchyFactor V, Function.Surjective (δ.costar b) := by
    intro b s
    obtain ⟨u, rfl⟩ := hψ.obj_surjective b
    have hbij : Function.Bijective ((ψ ⋙q δ).costar u) :=
      costar_bijective_of_prefunctor_eq hcomp u (hφ.isLeftResolver.costar_bijective u)
    obtain ⟨a, ha⟩ := hbij.2 s
    refine ⟨ψ.costar u a, ?_⟩
    rw [← Function.comp_apply (f := δ.costar (ψ.obj u)) (g := ψ.costar u), ← costar_comp]
    exact ha
  have hδ_bi : δ.IsBiResolver :=
    (injIfSurj (BunchyFactor.isStronglyConnected hV) hδ hδ_surj).2
  have hψ_costar : ∀ u : V, Function.Bijective (ψ.costar u) := fun u ↦ by
    have hbij : Function.Bijective ((ψ ⋙q δ).costar u) :=
      costar_bijective_of_prefunctor_eq hcomp u (hφ.isLeftResolver.costar_bijective u)
    have hcomp_costar : δ.costar (ψ.obj u) ∘ ψ.costar u = (ψ ⋙q δ).costar u :=
      (costar_comp ψ δ u).symm
    exact (Function.Bijective.of_comp_iff' (hδ_bi.isLeftResolver.costar_bijective (ψ.obj u))
      (ψ.costar u)).mp (hcomp_costar ▸ hbij)
  exact ⟨ψ, (isBiResolver_iff ψ).mpr
    ⟨hψ, (isLeftResolver_iff ψ).mpr ⟨hψ.obj_surjective, hψ_costar⟩⟩⟩

end InjIfSurj

section SynchronizedSets

/-- A nonempty subset `S : Set V` is *synchronized* under a right resolver `φ : V ⥤q W` if
`S = u ·_φ I'` for some `I' : V`, `x : W`, and `u : Path x (φ.obj I')`. -/
def IsSynchronizedSet {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) : Prop :=
  S.Nonempty ∧ ∃ (I' : V) (x : W) (u : Path x (φ.obj I')), S = preimageFiber hφ u I'

lemma isSynchronizedSet_def {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) :
    IsSynchronizedSet hφ S =
      (S.Nonempty ∧ ∃ (I' : V) (x : W) (u : Path x (φ.obj I')), S = preimageFiber hφ u I') := by
  rfl

@[simp, grind =] theorem isSynchronizedSet_iff {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) :
    IsSynchronizedSet hφ S ↔
      S.Nonempty ∧ ∃ (I' : V) (x : W) (u : Path x (φ.obj I')), S = preimageFiber hφ u I' :=
  Iff.rfl

/-- A synchronized set `S` is a *maximal synchronized set (MSS)* if `|v ·_φ S| ≤ |S|` for every
path `v` ending in the fiber vertex `x` containing `S`. -/
def IsMaximalSynchronizedSet {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) : Prop :=
  IsSynchronizedSet hφ S ∧
    ∀ x : W, S ⊆ φ.obj ⁻¹' {x} → ∀ (y : W) (v : Path y x), (preimageSet hφ v S).ncard ≤ S.ncard

lemma isMaximalSynchronizedSet_def {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) :
    IsMaximalSynchronizedSet hφ S =
      (IsSynchronizedSet hφ S ∧
        ∀ x : W, S ⊆ φ.obj ⁻¹' {x} →
          ∀ (y : W) (v : Path y x), (preimageSet hφ v S).ncard ≤ S.ncard) := by
  rfl

theorem isMaximalSynchronizedSet_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (S : Set V) :
    IsMaximalSynchronizedSet hφ S ↔
      IsSynchronizedSet hφ S ∧
        ∀ x : W, S ⊆ φ.obj ⁻¹' {x} →
          ∀ (y : W) (v : Path y x), (preimageSet hφ v S).ncard ≤ S.ncard :=
  Iff.rfl

private lemma preimageSet_preimageFiber {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y z : W} (v : Path x y) (u : Path y z) (I' : V) :
    preimageSet hφ v (preimageFiber hφ u I') = preimageFiber hφ (v.comp u) I' := by
  rw [← preimageSet_singleton, ← preimageSet_singleton, preimageSet_comp]

private lemma preimageFiber_nil {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (I' : V) :
    preimageFiber hφ (Path.nil : Path (φ.obj I') (φ.obj I')) I' = {I'} := by
  ext v
  simp only [mem_preimageFiber_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv, h⟩ ↦ ?_, fun hv ↦ ?_⟩
  · exact (liftEnd_cast_nil hφ v hv).symm.trans h
  · subst hv; exact ⟨rfl, liftEnd_nil hφ v⟩

private lemma preimageSet_cast {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x x' y y' : W} (hx : x = x') (hy : y = y')
    (v : Path x y) (S : Set V) :
    preimageSet hφ (v.cast hx hy) S = preimageSet hφ v S := by
  cases hx; cases hy; rfl

private lemma preimageFiber_cast {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x x' y y' : W} (hx : x = x') (hy : y = y')
    (v : Path x y) (I' : V) :
    preimageFiber hφ (v.cast hx hy) I' = preimageFiber hφ v I' := by
  cases hx; cases hy; rfl

private lemma eq_of_nonempty_subset_fibers {V : Type u} {W : Type u₁} {f : V → W} {S : Set V}
    (hne : S.Nonempty) {x₁ x₂ : W} (h₁ : S ⊆ f ⁻¹' {x₁}) (h₂ : S ⊆ f ⁻¹' {x₂}) : x₁ = x₂ := by
  obtain ⟨v, hv⟩ := hne
  exact (Set.mem_singleton_iff.mp (h₁ hv)).symm.trans (Set.mem_singleton_iff.mp (h₂ hv))

private lemma ncard_le_card_univ {V : Type u} [Finite V] (S : Set V) : S.ncard ≤ Nat.card V := by
  let _ := Fintype.ofFinite V
  rw [← Set.ncard_univ V]
  exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

private lemma path_cast_comp_left {W : Type u₁} [Quiver.{v₁} W] {x x' y z : W}
    (hx : x = x') (w₁ : Path x y) (w₂ : Path y z) :
    (w₁.comp w₂).cast hx rfl = (w₁.cast hx rfl).comp w₂ := by
  subst hx; rfl

private lemma liftEnd_comp_eq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {x y z : W} (w₁ : Path x y) (w₂ : Path y z)
    {a b c : V} (ha : φ.obj a = x) (h₁ : liftEnd hφ a (w₁.cast ha.symm rfl) = b)
    (hb : φ.obj b = y) (h₂ : liftEnd hφ b (w₂.cast hb.symm rfl) = c) :
    liftEnd hφ a ((w₁.comp w₂).cast ha.symm rfl) = c := by
  rw [path_cast_comp_left ha.symm w₁ w₂, liftEnd_comp]
  exact (liftEnd_congr_heq hφ h₁ rfl
    ((Path.cast_heq (obj_liftEnd hφ a _).symm rfl w₂).trans
      (Path.cast_heq hb.symm rfl w₂).symm)).trans h₂

/-- **Remark (Morrison §5)**: Any right resolver on a finite nonempty quiver admits a
maximal synchronized set. -/
theorem exists_maximalSynchronizedSet {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    [Finite V] [Nonempty V] {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    ∃ S : Set V, IsMaximalSynchronizedSet hφ S := by
  classical
  obtain ⟨I₀⟩ := ‹Nonempty V›
  let N : Set ℕ :=
    {n : ℕ | ∃ (y : W) (u : Path y (φ.obj I₀)),
      (preimageFiber hφ u I₀).Nonempty ∧ (preimageFiber hφ u I₀).ncard = n}
  have hN_ne : N.Nonempty :=
    ⟨1, φ.obj I₀, Path.nil, ⟨I₀, (preimageFiber_nil hφ I₀).symm ▸ Set.mem_singleton I₀⟩, by
      rw [preimageFiber_nil, Set.ncard_singleton]⟩
  have hN_bdd : BddAbove N :=
    ⟨Nat.card V, by rintro n ⟨_, _, _, rfl⟩; exact ncard_le_card_univ _⟩
  obtain ⟨y, u, hne, hm⟩ := Nat.sSup_mem hN_ne hN_bdd
  refine ⟨preimageFiber hφ u I₀, ⟨hne, I₀, y, u, rfl⟩, fun x hsub z v ↦ ?_⟩
  obtain rfl : x = y :=
    eq_of_nonempty_subset_fibers hne hsub (preimageFiber_subset_fiber hφ u I₀)
  rw [preimageSet_preimageFiber]
  by_cases hne' : (preimageFiber hφ (v.comp u) I₀).Nonempty
  · exact hm ▸ le_csSup hN_bdd ⟨z, v.comp u, hne', rfl⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne', Set.ncard_empty]
    exact Nat.zero_le _

end SynchronizedSets

section BRMSS

private lemma ncard_biUnion_finset {α β : Type*} (s : Finset α)
    (f : α → Set β) (hfin : ∀ a ∈ s, (f a).Finite)
    (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hsub : ∀ b ∈ s, (f b).Finite := fun b hb ↦ hfin b (Finset.mem_insert_of_mem hb)
      have hdisj' : (s : Set α).PairwiseDisjoint f :=
        hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s))
      have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) :=
        Set.disjoint_iUnion₂_right.mpr fun b hb ↦
          hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb)) (fun h ↦ ha (h ▸ hb))
      have hfin_u : (⋃ b ∈ s, f b).Finite := Set.Finite.biUnion (Finset.finite_toSet s) hsub
      rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_u, ih hsub hdisj']

private lemma liftEnd_cast_hom {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (K' : V) {x I : W} (hKx : φ.obj K' = x) (g : x ⟶ I) :
    liftEnd hφ K' (g.toPath.cast hKx.symm rfl) =
      ((_root_.Equiv.ofBijective (φ.star K') (hφ.star_bijective K')).symm
        ⟨I, g.cast hKx.symm rfl⟩).1 := by
  have hcast : g.toPath.cast hKx.symm rfl = (g.cast hKx.symm rfl).toPath := by
    subst hKx; rfl
  rw [hcast, liftEnd_hom]

private lemma map_cast_right_heq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) {a b b' : V} (hb : b = b') (f : a ⟶ b) :
    HEq (φ.map (f.cast rfl hb)) (φ.map f) := by
  subst hb; rfl

private noncomputable def costarCastEquiv {W : Type u₁} [Quiver.{v₁} W] {I J : W} (h : I = J) :
    Costar I ≃ Costar J where
  toFun s := ⟨s.1, s.2.cast rfl h⟩
  invFun s := ⟨s.1, s.2.cast rfl h.symm⟩
  left_inv _ := by subst h; rfl
  right_inv _ := by subst h; rfl

private noncomputable def preimageFiber_hom_equiv {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I' : V} {x I : W} (hI' : φ.obj I' = I) (g : x ⟶ I) :
    {K' : V // K' ∈ preimageFiber hφ g.toPath I'} ≃
      {s : Costar I' // φ.costar I' s = ⟨x, g.cast rfl hI'.symm⟩} := by
  let toF : {K' : V // K' ∈ preimageFiber hφ g.toPath I'} →
      {s : Costar I' // φ.costar I' s = ⟨x, g.cast rfl hI'.symm⟩} := fun ⟨K', hK'⟩ ↦
    let eStar := (_root_.Equiv.ofBijective (φ.star K') (hφ.star_bijective K')).symm
    let s := eStar ⟨I, g.cast (by
      obtain ⟨h, _⟩ := (mem_preimageFiber_iff hφ g.toPath I' K').mp hK'; exact h.symm) rfl⟩
    have hKx : φ.obj K' = x := by
      obtain ⟨h, _⟩ := (mem_preimageFiber_iff hφ g.toPath I' K').mp hK'; exact h
    have hlift : liftEnd hφ K' (g.toPath.cast hKx.symm rfl) = I' := by
      obtain ⟨_, h⟩ := (mem_preimageFiber_iff hφ g.toPath I' K').mp hK'; exact h
    have hs1 : s.1 = I' := (liftEnd_cast_hom hφ K' hKx g).symm.trans hlift
    let f : K' ⟶ I' := s.2.cast rfl hs1
    ⟨⟨K', f⟩, by
      have hstar : φ.star K' s = ⟨I, g.cast hKx.symm rfl⟩ :=
        (_root_.Equiv.ofBijective (φ.star K') (hφ.star_bijective K')).apply_symm_apply _
      rw [star_apply, Sigma.mk.inj_iff] at hstar
      simp only [costar_apply, Sigma.mk.inj_iff]
      exact ⟨hKx, (map_cast_right_heq φ hs1 s.2).trans
        (hstar.2.trans ((Hom.cast_heq hKx.symm rfl g).trans
          (Hom.cast_heq rfl hI'.symm g).symm))⟩⟩
  let invF : {s : Costar I' // φ.costar I' s = ⟨x, g.cast rfl hI'.symm⟩} →
      {K' : V // K' ∈ preimageFiber hφ g.toPath I'} := fun ⟨⟨K', f⟩, hf⟩ ↦
    ⟨K', (mem_preimageFiber_iff hφ g.toPath I' K').mpr (by
      simp only [costar_apply, Sigma.mk.inj_iff] at hf
      refine ⟨hf.1, liftEnd_eq_of_mapPath hφ (p := f.toPath) hI' ?_⟩
      rw [mapPath_toPath, Path.cast_eq_iff_heq]
      have hmap : HEq (φ.map f) g := hf.2.trans (Hom.cast_heq rfl hI'.symm g)
      exact (toPath_heq_of_hom_heq hf.1 hI' hmap).trans
        (Path.cast_heq hf.1.symm rfl g.toPath).symm)⟩
  refine ⟨toF, invF, fun ⟨K', hK'⟩ ↦ rfl, fun ⟨⟨K', f⟩, hf⟩ ↦ ?_⟩
  apply Subtype.ext
  have hcostar :
      (⟨φ.obj K', φ.map ((toF (invF ⟨⟨K', f⟩, hf⟩)).1).2⟩ : Costar (φ.obj I')) =
        ⟨φ.obj K', φ.map f⟩ :=
    (toF (invF ⟨⟨K', f⟩, hf⟩)).2.trans hf.symm
  rw [Sigma.mk.inj_iff] at hcostar
  change (⟨K', ((toF (invF ⟨⟨K', f⟩, hf⟩)).1).2⟩ : Costar I') = ⟨K', f⟩
  congr 1
  exact hφ.map_injective (eq_of_heq hcostar.2)

private lemma preimageFiber_ncard_eq_one_of_bijective {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] [Finite V] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I' : V} {x I : W} (hI' : φ.obj I' = I) (g : x ⟶ I)
    (hbij : Function.Bijective (φ.costar I')) :
    (preimageFiber hφ g.toPath I').ncard = 1 := by
  let _ := Fintype.ofFinite V
  have hsub : Subsingleton {K' : V // K' ∈ preimageFiber hφ g.toPath I'} := by
    refine ⟨fun a b ↦ (preimageFiber_hom_equiv hφ hI' g).injective ?_⟩
    apply Subtype.ext
    exact hbij.1 ((preimageFiber_hom_equiv hφ hI' g a).2.trans
      (preimageFiber_hom_equiv hφ hI' g b).2.symm)
  obtain ⟨s, hs⟩ := hbij.2 ⟨x, g.cast rfl hI'.symm⟩
  have hne : (preimageFiber hφ g.toPath I').Nonempty := by
    let k := (preimageFiber_hom_equiv hφ hI' g).symm ⟨s, hs⟩
    exact ⟨k.1, k.2⟩
  obtain ⟨v, hv⟩ := hne
  have hsing : preimageFiber hφ g.toPath I' = {v} := by
    ext w
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hv⟩
    exact Set.mem_singleton_iff.mpr
      (congrArg Subtype.val (Subsingleton.elim (⟨w, hw⟩ : _) ⟨v, hv⟩))
  rw [hsing, Set.ncard_singleton]

private lemma sum_ncard_preimageFiber_costar {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] [Finite V] [Finite W] [∀ a b : V, Finite (a ⟶ b)]
    [∀ a b : W, Finite (a ⟶ b)] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I' : V} {I : W} [Fintype (Costar I)] (hI' : φ.obj I' = I) :
    (∑ e : Costar I, (preimageFiber hφ e.2.toPath I').ncard) = Nat.card (Costar I') := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  let _ := fun a : W ↦ Fintype.ofFinite (a ⟶ φ.obj I')
  let _ := fun a : V ↦ Fintype.ofFinite (a ⟶ I')
  have : ∀ a : Costar (φ.obj I'), Finite {s : Costar I' // φ.costar I' s = a} :=
    fun _ ↦ Subtype.finite
  have hterm : ∀ e : Costar I, (preimageFiber hφ e.2.toPath I').ncard =
      Nat.card {s : Costar I' // φ.costar I' s = ⟨e.1, e.2.cast rfl hI'.symm⟩} := fun e ↦ by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr (preimageFiber_hom_equiv hφ hI' e.2)
  simp_rw [hterm]
  have hsum : (∑ e : Costar I, Nat.card {s : Costar I' // φ.costar I' s =
        (costarCastEquiv hI'.symm e)}) =
      ∑ e' : Costar (φ.obj I'), Nat.card {s : Costar I' // φ.costar I' s = e'} :=
    Fintype.sum_equiv (costarCastEquiv hI'.symm) _ _ fun _ ↦ rfl
  change (∑ e : Costar I, Nat.card {s : Costar I' // φ.costar I' s =
        (costarCastEquiv hI'.symm e)}) = _ at hsum ⊢
  rw [hsum, ← Nat.card_sigma, Nat.card_congr (_root_.Equiv.sigmaFiberEquiv (φ.costar I'))]

private lemma brMSS_edge {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {φ : V ⥤q BunchyFactor V} (hφ : φ.IsBiResolver)
    {φ' : V ⥤q BunchyFactor V} (hφ' : φ'.IsRightResolver) (hobj : φ'.obj = φ.obj)
    {I : BunchyFactor V} {S : Set V} (hsub : S ⊆ φ'.obj ⁻¹' {I})
    (hS : IsMaximalSynchronizedSet hφ' S) {y : BunchyFactor V} (e : y ⟶ I) :
    IsMaximalSynchronizedSet hφ' (preimageSet hφ' e.toPath S) ∧
      (preimageSet hφ' e.toPath S).ncard = S.ncard := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (BunchyFactor V)
  let _ := fun a : BunchyFactor V ↦ Fintype.ofFinite (a ⟶ I)
  let sS : Finset V := (Set.toFinite S).toFinset
  have hsS_mem : ∀ J' : V, J' ∈ sS ↔ J' ∈ S := fun J' ↦ Set.Finite.mem_toFinset _
  have hS_card : sS.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
  have hunion : ∀ f : Costar I,
      preimageSet hφ' f.2.toPath S = ⋃ J' ∈ sS, preimageFiber hφ' f.2.toPath J' := fun f ↦ by
    ext v
    simp only [mem_preimageSet_iff, Set.mem_iUnion, mem_preimageFiber_iff, hsS_mem]
    exact ⟨fun ⟨hv, hl⟩ ↦ ⟨_, hl, hv, rfl⟩, fun ⟨J', hJ', hv, hl⟩ ↦ ⟨hv, hl ▸ hJ'⟩⟩
  have hcard_f : ∀ f : Costar I,
      (preimageSet hφ' f.2.toPath S).ncard =
        ∑ J' ∈ sS, (preimageFiber hφ' f.2.toPath J').ncard := fun f ↦ by
    rw [hunion f]
    exact ncard_biUnion_finset sS _ (fun _ _ ↦ Set.toFinite _)
      (fun J₁ _ J₂ _ hne ↦ preimageFiber_disjoint hφ' f.2.toPath hne)
  have hsum_all :
      (∑ f : Costar I, (preimageSet hφ' f.2.toPath S).ncard) =
        Fintype.card (Costar I) * S.ncard := by
    simp_rw [hcard_f]
    rw [Finset.sum_comm]
    have hinner : ∀ J' ∈ sS,
        (∑ f : Costar I, (preimageFiber hφ' f.2.toPath J').ncard) = Fintype.card (Costar I) := by
      intro J' hJ'
      have hJ'_obj : φ'.obj J' = I := Set.mem_singleton_iff.mp (hsub ((hsS_mem J').mp hJ'))
      rw [sum_ncard_preimageFiber_costar hφ' hJ'_obj]
      have hφ_obj : φ.obj J' = I := (congrFun hobj.symm J').trans hJ'_obj
      have hbij : Function.Bijective (φ.costar J') := hφ.isLeftResolver.costar_bijective J'
      have heq1 := Nat.card_congr (_root_.Equiv.ofBijective (φ.costar J') hbij)
      have heq2 := Nat.card_congr (costarCastEquiv hφ_obj)
      rw [heq1, heq2, Nat.card_eq_fintype_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      hS_card, mul_comm]
  have hle : ∀ f : Costar I, (preimageSet hφ' f.2.toPath S).ncard ≤ S.ncard := fun f ↦
    hS.2 I hsub f.1 f.2.toPath
  have hsum_le : (∑ f : Costar I, (preimageSet hφ' f.2.toPath S).ncard) =
      ∑ _f : Costar I, S.ncard := by
    rw [hsum_all, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hcard_eq : (preimageSet hφ' e.toPath S).ncard = S.ncard :=
    (Finset.sum_eq_sum_iff_of_le (fun f _ ↦ hle f)).mp hsum_le ⟨y, e⟩ (Finset.mem_univ _)
  have hne_pre : (preimageSet hφ' e.toPath S).Nonempty := by
    refine (Set.ncard_pos (Set.toFinite _)).mp ?_
    rw [hcard_eq]
    exact (Set.ncard_pos (Set.toFinite _)).mpr hS.1.1
  obtain ⟨_, I', x, u, rfl⟩ := hS.1
  have hxI : x = I :=
    eq_of_nonempty_subset_fibers hS.1.1 (preimageFiber_subset_fiber hφ' u I') hsub
  subst x
  refine ⟨⟨⟨hne_pre, I', y, e.toPath.comp u, preimageSet_preimageFiber hφ' e.toPath u I'⟩, ?_⟩,
    hcard_eq⟩
  intro x' hx' z v
  obtain rfl : x' = y :=
    eq_of_nonempty_subset_fibers hne_pre hx' (preimageSet_subset_fiber hφ' e.toPath _)
  rw [← preimageSet_comp, hcard_eq]
  exact hS.2 I hsub z (v.comp e.toPath)

private lemma brMSS_aux {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {φ : V ⥤q BunchyFactor V} (hφ : φ.IsBiResolver)
    {φ' : V ⥤q BunchyFactor V} (hφ' : φ'.IsRightResolver) (hobj : φ'.obj = φ.obj)
    (y : BunchyFactor V) :
    ∀ {z : BunchyFactor V} (u : Path y z) {S : Set V},
      S ⊆ φ'.obj ⁻¹' {z} → IsMaximalSynchronizedSet hφ' S →
      IsMaximalSynchronizedSet hφ' (preimageSet hφ' u S) ∧ (preimageSet hφ' u S).ncard = S.ncard
  | _, .nil, S, hsub, hS => by
      have hinter : preimageSet hφ' (Path.nil : Path y y) S = S := by
        rw [preimageSet_nil, Set.inter_eq_left.mpr hsub]
      rw [hinter]
      exact ⟨hS, rfl⟩
  | _, .cons q e, S, hsub, hS => by
      rw [← Path.comp_toPath_eq_cons, preimageSet_comp]
      obtain ⟨hS₁, hcard₁⟩ := brMSS_edge hφ hφ' hobj hsub hS e
      obtain ⟨hS₂, hcard₂⟩ :=
        brMSS_aux hφ hφ' hobj y q (preimageSet_subset_fiber hφ' e.toPath S) hS₁
      exact ⟨hS₂, hcard₂.trans hcard₁⟩

/-- **Proposition (`BRMSS`, Morrison §5)**: Under any right resolver `φ' : V ⥤q B(V)` sharing the
vertex map of a bi-resolver `φ : V ⥤q B(V)`, pullbacks along paths preserve maximal synchronized
sets and their cardinalities, and every fiber of `φ'` contains an MSS. -/
theorem brMSS {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) {φ : V ⥤q BunchyFactor V} (hφ : φ.IsBiResolver)
    {φ' : V ⥤q BunchyFactor V} (hφ' : φ'.IsRightResolver) (hobj : φ'.obj = φ.obj)
    {I : BunchyFactor V} {S : Set V} (hsub : S ⊆ φ'.obj ⁻¹' {I})
    (hS : IsMaximalSynchronizedSet hφ' S) :
    (∀ (y : BunchyFactor V) (u : Path y I),
      IsMaximalSynchronizedSet hφ' (preimageSet hφ' u S) ∧
        (preimageSet hφ' u S).ncard = S.ncard) ∧
    (∀ J : BunchyFactor V, ∃ T : Set V, T ⊆ φ'.obj ⁻¹' {J} ∧ IsMaximalSynchronizedSet hφ' T) := by
  refine ⟨fun y u ↦ brMSS_aux hφ hφ' hobj y u hsub hS, fun J ↦ ?_⟩
  obtain ⟨u⟩ := BunchyFactor.isStronglyConnected hV J I
  exact ⟨preimageSet hφ' u S, preimageSet_subset_fiber hφ' u S,
    (brMSS_aux hφ hφ' hobj J u hsub hS).1⟩

end BRMSS

section PartitionMSS

private lemma exists_partition_mss_aux {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsStronglyConnected V) {φ : V ⥤q BunchyFactor V}
    (hφ : φ.IsBiResolver) {φ' : V ⥤q BunchyFactor V} (hφ' : φ'.IsRightResolver)
    (hobj : φ'.obj = φ.obj) {I z : BunchyFactor V} (w : Path I z)
    (hne : ({J' : V | IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w J')}).Nonempty) :
    ∃ w' : Path I z, ∀ J' ∈ imageSet hφ' w' (φ'.obj ⁻¹' {I}),
      IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w' J') := by
  classical
  let G : Path I z → Set V := fun p ↦
    {J' : V | IsMaximalSynchronizedSet hφ' (preimageFiber hφ' p J')}
  by_cases hcov : ∀ K' ∈ imageSet hφ' w (φ'.obj ⁻¹' {I}), K' ∈ G w
  · exact ⟨w, hcov⟩
  · push Not at hcov
    obtain ⟨K', hKimg, hKn⟩ := hcov
    obtain ⟨I', _, hI'obj, hI'lift⟩ := (mem_imageSet_iff hφ' w (φ'.obj ⁻¹' {I}) K').mp hKimg
    have hK'obj : φ'.obj K' = z := hI'lift ▸ obj_liftEnd hφ' I' _
    obtain ⟨J₁', hJ₁'⟩ := hne
    have hJ₁'_mss : IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w J₁') := hJ₁'
    obtain ⟨v₁, hv₁⟩ := hJ₁'_mss.1.1
    obtain ⟨hv₁obj, hv₁lift⟩ := (mem_preimageFiber_iff hφ' w J₁' v₁).mp hv₁
    have hJ₁'_obj : φ'.obj J₁' = z := hv₁lift ▸ obj_liftEnd hφ' v₁ _
    obtain ⟨pV⟩ := hV J₁' I'
    let u : Path z I := (φ'.mapPath pV).cast hJ₁'_obj hI'obj
    have hJ₁'_lift : liftEnd hφ' J₁' (u.cast hJ₁'_obj.symm rfl) = I' := by
      refine liftEnd_eq_of_mapPath hφ' (p := pV) hI'obj ?_
      rw [Path.cast_eq_iff_heq]
      exact (Path.cast_heq hJ₁'_obj hI'obj (φ'.mapPath pV)).symm.trans
        (Path.cast_heq hJ₁'_obj.symm rfl u).symm
    let w₁ : Path I z := w.comp (u.comp w)
    let A : Set V := preimageFiber hφ' w₁ K'
    have hv₁A : v₁ ∈ A := by
      refine (mem_preimageFiber_iff hφ' w₁ K' v₁).mpr ⟨hv₁obj, ?_⟩
      exact liftEnd_comp_eq hφ' w (u.comp w) hv₁obj hv₁lift hJ₁'_obj
        (liftEnd_comp_eq hφ' u w hJ₁'_obj hJ₁'_lift hI'obj hI'lift)
    let N : Set ℕ :=
      {n : ℕ | ∃ (y : BunchyFactor V) (p : Path y I),
        (preimageSet hφ' p A).Nonempty ∧ (preimageSet hφ' p A).ncard = n}
    have hA_nil : preimageSet hφ' (Path.nil : Path I I) A = A := by
      rw [preimageSet_nil, Set.inter_eq_left.mpr (preimageFiber_subset_fiber hφ' w₁ K')]
    have hN_ne : N.Nonempty :=
      ⟨A.ncard, I, Path.nil, hA_nil.symm ▸ ⟨v₁, hv₁A⟩, by rw [hA_nil]⟩
    have hN_bdd : BddAbove N :=
      ⟨Nat.card V, by rintro n ⟨_, _, _, rfl⟩; exact ncard_le_card_univ _⟩
    obtain ⟨y, p, hp_ne, hp_max⟩ := Nat.sSup_mem hN_ne hN_bdd
    let T : Set V := preimageSet hφ' p A
    have hT_mss : IsMaximalSynchronizedSet hφ' T := by
      refine ⟨⟨hp_ne, K', y, (p.comp w₁).cast rfl hK'obj.symm, ?_⟩, fun x hsub z' q ↦ ?_⟩
      · dsimp [T, A]; rw [preimageFiber_cast, preimageSet_preimageFiber]
      · obtain rfl : x = y :=
          eq_of_nonempty_subset_fibers hp_ne hsub (preimageSet_subset_fiber hφ' p A)
        rw [← preimageSet_comp]
        by_cases hq_ne : (preimageSet hφ' (q.comp p) A).Nonempty
        · exact hp_max ▸ le_csSup hN_bdd ⟨z', q.comp p, hq_ne, rfl⟩
        · rw [Set.not_nonempty_iff_eq_empty.mp hq_ne, Set.ncard_empty]
          exact Nat.zero_le _
    obtain ⟨r⟩ := BunchyFactor.isStronglyConnected hV I y
    let w_next : Path I z := r.comp (p.comp w₁)
    have hK'_next : K' ∈ G w_next := by
      change IsMaximalSynchronizedSet hφ' (preimageFiber hφ' (r.comp (p.comp w₁)) K')
      rw [← preimageSet_preimageFiber hφ' r (p.comp w₁) K',
        ← preimageSet_preimageFiber hφ' p w₁ K']
      exact (brMSS hV hφ hφ' hobj (preimageSet_subset_fiber hφ' p A) hT_mss).1 I r |>.1
    have hsub_G : G w ⊆ G w_next := fun J' hJ' ↦ by
      have hassoc :
          r.comp (p.comp (w.comp (u.comp w))) = (r.comp (p.comp (w.comp u))).comp w := by
        simp only [Path.comp_assoc]
      change IsMaximalSynchronizedSet hφ'
        (preimageFiber hφ' (r.comp (p.comp (w.comp (u.comp w)))) J')
      rw [hassoc, ← preimageSet_preimageFiber]
      exact (brMSS hV hφ hφ' hobj (preimageFiber_subset_fiber hφ' w J') hJ').1
        I (r.comp (p.comp (w.comp u))) |>.1
    have hcard_lt : (G w).ncard < (G w_next).ncard := by
      have hdiff : G w ⊆ G w_next \ {K'} := Set.subset_sdiff_singleton hsub_G hKn
      exact (Set.ncard_le_ncard hdiff (Set.toFinite _)).trans_lt
        (Set.ncard_sdiff_singleton_lt_of_mem hK'_next (Set.toFinite _))
    have hle_univ : (G w_next).ncard ≤ Nat.card V := ncard_le_card_univ _
    dsimp [G, w_next] at hcard_lt hle_univ
    exact exists_partition_mss_aux hV hφ hφ' hobj w_next ⟨K', hK'_next⟩
termination_by
  Nat.card V - ({J' : V | IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w J')}).ncard
decreasing_by
  change Nat.card V - (G w_next).ncard < Nat.card V - (G w).ncard
  omega

/-- **Proposition (Morrison §5)**: Under any right resolver `φ' : V ⥤q B(V)` sharing the
vertex map of a bi-resolver `φ : V ⥤q B(V)`, every fiber `φ'.obj ⁻¹' {I}` admits a path
`w : Path I z` partitioning `φ'.obj ⁻¹' {I}` into maximal synchronized sets. -/
theorem exists_partition_mss {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) {φ : V ⥤q BunchyFactor V} (hφ : φ.IsBiResolver)
    {φ' : V ⥤q BunchyFactor V} (hφ' : φ'.IsRightResolver) (hobj : φ'.obj = φ.obj)
    (I : BunchyFactor V) :
    ∃ (z : BunchyFactor V) (w : Path I z),
      ∀ J' ∈ imageSet hφ' w (φ'.obj ⁻¹' {I}),
        IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w J') := by
  obtain ⟨v₀, _⟩ := hφ'.obj_surjective I
  have hneV : Nonempty V := ⟨v₀⟩
  obtain ⟨S₀, hS₀⟩ := exists_maximalSynchronizedSet hφ'
  obtain ⟨_, I₀, _, u₀, rfl⟩ := hS₀.1
  obtain ⟨T, hTsub, hTmss⟩ :=
    (brMSS hV hφ hφ' hobj (preimageFiber_subset_fiber hφ' u₀ I₀) hS₀).2 I
  obtain ⟨hTne, J₀', x, w₀, rfl⟩ := hTmss.1
  obtain rfl : x = I :=
    eq_of_nonempty_subset_fibers hTne (preimageFiber_subset_fiber hφ' w₀ J₀') hTsub
  exact ⟨φ'.obj J₀', exists_partition_mss_aux hV hφ hφ' hobj w₀ ⟨J₀', hTmss⟩⟩

end PartitionMSS

section BRStab

private lemma swapStar_apply_fst {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} {I₀' I₁' I₂' : V} (e₁ : I₀' ⟶ I₁') (e₂ : I₀' ⟶ I₂')
    (hI₁₂ : φ.obj I₁' = φ.obj I₂') [DecidableEq (Star I₀')] (s : Star I₀') :
    φ.obj (_root_.Equiv.swap (⟨I₁', e₁⟩ : Star I₀') ⟨I₂', e₂⟩ s).1 = φ.obj s.1 := by
  rw [_root_.Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1]; exact hI₁₂.symm
  · rw [h2]; exact hI₁₂
  · rfl

private lemma map_snd_cast_eq {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    (φ : V ⥤q W) {I₀' : V} (s : Star I₀') {J J' : V} (f' : I₀' ⟶ J')
    (hs : s = ⟨J', f'⟩) (h1 : φ.obj s.1 = φ.obj J) (h2 : φ.obj J' = φ.obj J) :
    (φ.map s.2).cast rfl h1 = (φ.map f').cast rfl h2 := by
  subst hs; rfl

private lemma preimageFiber_ncard_eq_two_swap {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsBiResolver)
    (map' : ∀ {a b : V}, (a ⟶ b) → (φ.obj a ⟶ φ.obj b))
    (hφ' : ({ obj := φ.obj, map := @map' } : V ⥤q W).IsRightResolver)
    {I₀' J₁' J₂' : V} (hne : J₁' ≠ J₂') (f₁ : I₀' ⟶ J₁') (f₂ : I₀' ⟶ J₂')
    (hJ₁₂ : φ.obj J₂' = φ.obj J₁')
    (hmap₁ : map' f₁ = (φ.map f₂).cast rfl hJ₁₂)
    (hcostar_eq : ∀ s : Costar J₁', s ≠ ⟨I₀', f₁⟩ →
      ({ obj := φ.obj, map := @map' } : V ⥤q W).costar J₁' s = φ.costar J₁' s) :
    (preimageFiber hφ' (map' f₁).toPath J₁').ncard = 2 := by
  classical
  let g₁ : φ.obj I₀' ⟶ φ.obj J₁' := map' f₁
  have hstar_ne : φ.map f₁ ≠ (φ.map f₂).cast rfl hJ₁₂ := by
    intro h
    have heq : φ.star I₀' ⟨J₁', f₁⟩ = φ.star I₀' ⟨J₂', f₂⟩ := by
      simp only [star_apply, Sigma.mk.inj_iff]
      exact ⟨hJ₁₂.symm, (heq_of_eq h).trans (Hom.cast_heq rfl hJ₁₂ (φ.map f₂))⟩
    exact hne (congrArg Sigma.fst ((hφ.isRightResolver.star_bijective I₀').1 heq))
  obtain ⟨⟨N₁, k₁⟩, hk₁⟩ := (hφ.isLeftResolver.costar_bijective J₁').2 ⟨φ.obj I₀', g₁⟩
  rw [costar_apply, Sigma.mk.inj_iff] at hk₁
  obtain ⟨hN₁obj, hN₁map⟩ := hk₁
  have hk₁_ne : (⟨N₁, k₁⟩ : Costar J₁') ≠ ⟨I₀', f₁⟩ := by
    intro heq
    have h₁ : N₁ = I₀' := congrArg Sigma.fst heq
    subst h₁
    have hk₁f : k₁ = f₁ := eq_of_heq (Sigma.mk.inj heq).2
    subst hk₁f
    exact hstar_ne (eq_of_heq (hN₁map.trans (heq_of_eq hmap₁)))
  have hN₁_ne_I₀ : I₀' ≠ N₁ := by
    intro h
    subst h
    have hmap_k₁ : map' k₁ = g₁ := by
      have hc := hcostar_eq ⟨I₀', k₁⟩ hk₁_ne
      simp only [costar_apply, Sigma.mk.inj_iff] at hc
      exact eq_of_heq (hc.2.trans hN₁map)
    exact hk₁_ne (by
      have hf₁k₁ : f₁ = k₁ := hφ'.map_injective hmap_k₁.symm
      subst hf₁k₁; rfl)
  have hpair : preimageFiber hφ' g₁.toPath J₁' = {I₀', N₁} := by
    ext K'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hK'
      let s := (preimageFiber_hom_equiv hφ' rfl g₁ ⟨K', hK'⟩).1
      have hs := (preimageFiber_hom_equiv hφ' rfl g₁ ⟨K', hK'⟩).2
      have hKs : s.1 = K' := rfl
      by_cases hs_eq : s = ⟨I₀', f₁⟩
      · left; exact hKs.symm.trans (congrArg Sigma.fst hs_eq)
      · right
        have hcostar_s : φ.costar J₁' s = φ.costar J₁' ⟨N₁, k₁⟩ := by
          rw [← hcostar_eq s hs_eq, hs, costar_apply, Sigma.mk.inj_iff]
          exact ⟨hN₁obj.symm, (Hom.cast_heq rfl rfl g₁).trans hN₁map.symm⟩
        exact hKs.symm.trans (congrArg Sigma.fst ((hφ.isLeftResolver.costar_bijective J₁').1
          hcostar_s))
    · rintro (hK | hK)
      · rw [hK]
        refine (mem_preimageFiber_iff hφ' g₁.toPath J₁' I₀').mpr ⟨rfl, ?_⟩
        exact liftEnd_eq_of_mapPath hφ' (p := f₁.toPath) rfl rfl
      · rw [hK]
        refine (mem_preimageFiber_iff hφ' g₁.toPath J₁' N₁).mpr ⟨hN₁obj, ?_⟩
        refine liftEnd_eq_of_mapPath hφ' (p := k₁.toPath) rfl ?_
        rw [mapPath_toPath, Path.cast_eq_iff_heq]
        have hc := hcostar_eq ⟨N₁, k₁⟩ hk₁_ne
        simp only [costar_apply, Sigma.mk.inj_iff] at hc
        exact (toPath_heq_of_hom_heq hN₁obj rfl (hc.2.trans hN₁map)).trans
          (Path.cast_heq hN₁obj.symm rfl g₁.toPath).symm
  rw [hpair, Set.ncard_pair hN₁_ne_I₀]

private lemma not_mss_of_split_swap {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    [Finite V] {φ' : V ⥤q W} (hφ' : φ'.IsRightResolver) {I₀' J₁' J₂' : V}
    {I : W} (g : φ'.obj I₀' ⟶ I)
    (h1 : (preimageFiber hφ' g.toPath J₁').ncard = 2)
    (hother : ∀ J' : V, φ'.obj J' = I → J' ≠ J₁' → J' ≠ J₂' →
      (preimageFiber hφ' g.toPath J').ncard = 1)
    {S : Set V} (hsub : S ⊆ φ'.obj ⁻¹' {I}) (hmem₁ : J₁' ∈ S) (hnem₂ : J₂' ∉ S) :
    ¬ IsMaximalSynchronizedSet hφ' S := by
  classical
  intro hS
  let _ := Fintype.ofFinite V
  let sS : Finset V := (Set.toFinite S).toFinset
  have hsS_mem : ∀ J' : V, J' ∈ sS ↔ J' ∈ S := fun J' ↦ Set.Finite.mem_toFinset _
  have hS_card : sS.card = S.ncard := (Set.ncard_eq_toFinset_card S (Set.toFinite S)).symm
  have hunion : preimageSet hφ' g.toPath S = ⋃ J' ∈ sS, preimageFiber hφ' g.toPath J' := by
    ext v
    simp only [mem_preimageSet_iff, Set.mem_iUnion, mem_preimageFiber_iff, hsS_mem]
    exact ⟨fun ⟨hv, hl⟩ ↦ ⟨_, hl, hv, rfl⟩, fun ⟨J', hJ', hv, hl⟩ ↦ ⟨hv, hl ▸ hJ'⟩⟩
  have hcard_pre : (preimageSet hφ' g.toPath S).ncard = S.ncard + 1 := by
    rw [hunion, ncard_biUnion_finset sS _ (fun _ _ ↦ Set.toFinite _)
      (fun a _ b _ hab ↦ preimageFiber_disjoint hφ' g.toPath hab)]
    rw [← Finset.add_sum_erase sS _ ((hsS_mem J₁').mpr hmem₁), h1]
    have hsum_er :
        (∑ J' ∈ sS.erase J₁', (preimageFiber hφ' g.toPath J').ncard) = (sS.erase J₁').card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun J' hJ' ↦ ?_
      rw [Finset.mem_erase] at hJ'
      have hJS : J' ∈ S := (hsS_mem J').mp hJ'.2
      exact hother J' (Set.mem_singleton_iff.mp (hsub hJS)) hJ'.1 (fun h ↦ hnem₂ (h ▸ hJS))
    rw [hsum_er, Finset.card_erase_of_mem ((hsS_mem J₁').mpr hmem₁)]
    have hpos : 1 ≤ sS.card := Finset.card_pos.mpr ⟨J₁', (hsS_mem J₁').mpr hmem₁⟩
    rw [← hS_card]; omega
  have hle := hS.2 I hsub (φ'.obj I₀') g.toPath
  omega

private lemma path_comp_heq_of_heq_left {W : Type u₁} [Quiver.{v₁} W] {x₁ x₂ y z : W}
    (hx : x₁ = x₂) {p₁ : Path x₁ y} {p₂ : Path x₂ y} (hp : HEq p₁ p₂) (q : Path y z) :
    HEq (p₁.comp q) (p₂.comp q) := by
  subst hx; cases eq_of_heq hp; rfl

private lemma stabilityRel_of_prefunctor_eq {V : Type u} [Quiver.{v} V] {W : Type u₁}
    [Quiver.{v₁} W] {φ ψ : V ⥤q W} (heq : φ = ψ) (hφ : φ.IsRightResolver)
    (hψ : ψ.IsRightResolver) {I₁ I₂ : V} (h : StabilityRel hφ I₁ I₂) :
    StabilityRel hψ I₁ I₂ := by
  subst heq; exact h

private lemma stabilityQuotientMap_obj_eq_of_stabilityRel {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver) {I₁ I₂ : V}
    (hrel : StabilityRel hφ I₁ I₂) :
    (stabilityQuotientMap hφ).obj I₁ = (stabilityQuotientMap hφ).obj I₂ := by
  let hπ := stabilityQuotientMap_isRightResolver hφ
  let hΔ := stabilityQuotientFactor_isRightResolver hφ
  have hcomp := stabilityQuotientFactor_comp hφ
  refine (stabilityQuotient_eq_stabilityRel_trivial hφ hΔ hcomp _ _).mp ?_
  obtain ⟨hobj, hpath⟩ := (stabilityRel_iff (hπ.comp hΔ) I₁ I₂).mp
    (stabilityRel_of_prefunctor_eq hcomp.symm hφ (hπ.comp hΔ) hrel)
  have hobj' : (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₁) =
      (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₂) := hobj
  refine (stabilityRel_iff hΔ _ _).mpr ⟨hobj', fun {y} u ↦ ?_⟩
  obtain ⟨z, v, hv⟩ := hpath u
  refine ⟨z, v, ?_⟩
  have h1 := map_obj_liftEnd_comp hπ hΔ I₁ (u.comp v)
  have h2 := map_obj_liftEnd_comp hπ hΔ I₂ ((Path.cast hobj' rfl u).comp v)
  rw [← h1, ← h2]
  exact congrArg (stabilityQuotientMap hφ).obj hv

private lemma stabilityQuotientFactor_map_eq {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ' : V ⥤q W} (hφ' : φ'.IsRightResolver)
    {a b : V} {x : StabilityQuotient hφ'} (f : a ⟶ b)
    (hx : (stabilityQuotientMap hφ').obj b = x) :
    HEq ((stabilityQuotientFactor hφ').map (((stabilityQuotientMap hφ').map f).cast rfl hx))
      (φ'.map f) := by
  subst hx
  change HEq ((stabilityQuotientMap hφ' ⋙q stabilityQuotientFactor hφ').map f) (φ'.map f)
  rw [stabilityQuotientFactor_comp hφ']

/-- **Proposition (`BRStab`, Morrison §5)**: If `V` is finite, strongly connected, non-bunchy, and
admits a bi-resolver `φ : V ⥤q B(V)`, then swapping two parallel-projected outgoing edges yields a
right resolver `φ' : V ⥤q B(V)` with nontrivial stability congruence whose quotient still maps
bi-resolvingly onto `B(V)`. -/
theorem brStab {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (hnb : ¬ IsBunchy V)
    {φ : V ⥤q BunchyFactor V} (hφ : φ.IsBiResolver) :
    ∃ (φ' : V ⥤q BunchyFactor V) (hφ' : φ'.IsRightResolver),
      (∃ I₁' I₂' : V, I₁' ≠ I₂' ∧ StabilityRel hφ' I₁' I₂') ∧
      ∃ (ψ : StabilityQuotient hφ' ⥤q BunchyFactor V),
        ψ.IsBiResolver ∧ stabilityQuotientMap hφ' ⋙q ψ = φ' := by
  classical
  have hnot_inj : ¬ ∀ I₀' : V, Set.InjOn (minimalResolvingMap V) (followerSet I₀') :=
    fun h ↦ hnb ((isBunchy_iff_injOn_followerSet V).mpr h)
  push Not at hnot_inj
  obtain ⟨I₀', hnot_inj⟩ := hnot_inj
  simp only [Set.InjOn, mem_followerSet_iff, not_forall] at hnot_inj
  obtain ⟨I₁', ⟨e₁⟩, I₂', ⟨e₂⟩, hm_eq, hI₁₂_ne⟩ := hnot_inj
  have hφ_I₁₂ : φ.obj I₁' = φ.obj I₂' := by
    have hmB : minimalResolvingMap (BunchyFactor V) (φ.obj I₁') =
        minimalResolvingMap (BunchyFactor V) (φ.obj I₂') := by
      rw [← MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap
        hφ.isRightResolver I₁',
        ← MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap
        hφ.isRightResolver I₂', hm_eq]
    exact (isBunchy_iff_injOn_followerSet (BunchyFactor V)).mp (BunchyFactor.isBunchy V)
      (φ.obj I₀') ((mem_followerSet_iff _ _).mpr ⟨φ.map e₁⟩)
      ((mem_followerSet_iff _ _).mpr ⟨φ.map e₂⟩) hmB
  let I : BunchyFactor V := φ.obj I₁'
  have hI₁ : φ.obj I₁' = I := rfl
  let swapStar : Star I₀' ≃ Star I₀' := _root_.Equiv.swap ⟨I₁', e₁⟩ ⟨I₂', e₂⟩
  have hswap_obj : ∀ s : Star I₀', φ.obj (swapStar s).1 = φ.obj s.1 :=
    swapStar_apply_fst e₁ e₂ hφ_I₁₂
  let map' : ∀ {a b : V}, (a ⟶ b) → (φ.obj a ⟶ φ.obj b) := fun {a b} e ↦
    if ha : a = I₀' then
      (φ.map (swapStar ⟨b, e.cast ha rfl⟩).2).cast (congrArg φ.obj ha.symm)
        (hswap_obj ⟨b, e.cast ha rfl⟩)
    else φ.map e
  let φ' : V ⥤q BunchyFactor V := { obj := φ.obj, map := @map' }
  have hobj : φ'.obj = φ.obj := rfl
  have hφ' : φ'.IsRightResolver := by
    rw [isRightResolver_iff]
    refine ⟨hφ.isRightResolver.obj_surjective, fun a ↦ ?_⟩
    by_cases ha : a = I₀'
    · subst a
      have hstar_comp : φ'.star I₀' = φ.star I₀' ∘ swapStar := by
        funext ⟨b, e⟩
        simp only [Function.comp_apply, star_apply]
        refine Sigma.ext (hswap_obj ⟨b, e⟩).symm ?_
        change HEq (map' e) (φ.map (swapStar ⟨b, e⟩).2)
        dsimp [map']; rw [dite_eq_left rfl]
        exact Hom.cast_heq rfl (hswap_obj ⟨b, e⟩) _
      rw [hstar_comp]
      exact (hφ.isRightResolver.star_bijective I₀').comp swapStar.bijective
    · have hstar_eq : φ'.star a = φ.star a := by
        funext ⟨b, e⟩
        simp only [star_apply]
        change (⟨φ.obj b, dite (a = I₀') _ _⟩ : Star (φ.obj a)) = ⟨φ.obj b, φ.map e⟩
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h ha]
      rw [hstar_eq]
      exact hφ.isRightResolver.star_bijective a
  have hφ'_e₁ : map' e₁ = (φ.map e₂).cast rfl hφ_I₁₂.symm := by
    change dite (I₀' = I₀') _ _ = _
    rw [dite_eq_left rfl]
    exact map_snd_cast_eq φ (swapStar ⟨I₁', e₁⟩) e₂ (_root_.Equiv.swap_apply_left _ _) _ _
  have hφ'_e₂ : map' e₂ = (φ.map e₁).cast rfl hφ_I₁₂ := by
    change dite (I₀' = I₀') _ _ = _
    rw [dite_eq_left rfl]
    exact map_snd_cast_eq φ (swapStar ⟨I₂', e₂⟩) e₁ (_root_.Equiv.swap_apply_right _ _) _ _
  have hmap_eq_ne : ∀ (a b : V) (f : a ⟶ b),
      (∀ ha : a = I₀', (⟨b, f.cast ha rfl⟩ : Star I₀') ≠ ⟨I₁', e₁⟩ ∧
        (⟨b, f.cast ha rfl⟩ : Star I₀') ≠ ⟨I₂', e₂⟩) →
      map' f = φ.map f := by
    intro a b f hne
    by_cases ha : a = I₀'
    · subst a
      have hne' := hne rfl
      change dite (I₀' = I₀') _ _ = _
      rw [dite_eq_left rfl]
      exact map_snd_cast_eq φ (swapStar ⟨b, f⟩) f
        (_root_.Equiv.swap_apply_of_ne_of_ne hne'.1 hne'.2) _ rfl
    · change dite (a = I₀') _ _ = _
      exact dite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hcostar₁ : ∀ s : Costar I₁', s ≠ ⟨I₀', e₁⟩ → φ'.costar I₁' s = φ.costar I₁' s := by
    intro ⟨a, f⟩ hs₁
    simp only [costar_apply]
    congr 1
    refine hmap_eq_ne a I₁' f fun ha ↦ ?_
    subst a
    refine ⟨fun h ↦ hs₁ ?_, fun h ↦ hI₁₂_ne (congrArg Sigma.fst h)⟩
    have hfe : f = e₁ := eq_of_heq (Sigma.mk.inj h).2
    rw [hfe]
  have hcostar_other : ∀ J' : V, J' ≠ I₁' → J' ≠ I₂' → Function.Bijective (φ'.costar J') := by
    intro J' h1 h2
    have hce : φ'.costar J' = φ.costar J' := funext fun ⟨a, f⟩ ↦ by
      simp only [costar_apply]
      congr 1
      refine hmap_eq_ne a J' f fun _ ↦
        ⟨fun h ↦ h1 (congrArg Sigma.fst h), fun h ↦ h2 (congrArg Sigma.fst h)⟩
    rw [hce]
    exact hφ.isLeftResolver.costar_bijective J'
  let g₁ : φ'.obj I₀' ⟶ I := map' e₁
  have hg₁_two : (preimageFiber hφ' g₁.toPath I₁').ncard = 2 :=
    preimageFiber_ncard_eq_two_swap hφ map' hφ' hI₁₂_ne e₁ e₂ hφ_I₁₂.symm hφ'_e₁ hcostar₁
  have hnot_mss₁ : ∀ S : Set V, S ⊆ φ'.obj ⁻¹' {I} → I₁' ∈ S → I₂' ∉ S →
      ¬ IsMaximalSynchronizedSet hφ' S := fun S hsub hmem₁ hnem₂ ↦
    not_mss_of_split_swap hφ' g₁ hg₁_two
      (fun J' hJ' h1 h2 ↦
        preimageFiber_ncard_eq_one_of_bijective hφ' hJ' g₁ (hcostar_other J' h1 h2))
      hsub hmem₁ hnem₂
  have hstab : StabilityRel hφ' I₁' I₂' := by
    refine (stabilityRel_iff hφ' I₁' I₂').mpr ⟨hφ_I₁₂, fun {y} v ↦ ?_⟩
    obtain ⟨r⟩ := BunchyFactor.isStronglyConnected hV y I
    obtain ⟨z, w, hw⟩ := exists_partition_mss hV hφ hφ' hobj I
    let v' : Path I I := (v.cast hI₁ rfl).comp r
    let J₁' := liftEnd hφ' I₁' (v'.cast hI₁.symm rfl)
    have hJ₁'_obj : φ'.obj J₁' = I := obj_liftEnd hφ' I₁' _
    let K' := liftEnd hφ' J₁' (w.cast hJ₁'_obj.symm rfl)
    have hK'_img : K' ∈ imageSet hφ' w (φ'.obj ⁻¹' {I}) :=
      (mem_imageSet_iff hφ' w (φ'.obj ⁻¹' {I}) K').mpr ⟨J₁', hJ₁'_obj, hJ₁'_obj, rfl⟩
    have hT_mss : IsMaximalSynchronizedSet hφ' (preimageFiber hφ' w K') := hw K' hK'_img
    let S : Set V := preimageSet hφ' v' (preimageFiber hφ' w K')
    have hS_mss : IsMaximalSynchronizedSet hφ' S :=
      (brMSS hV hφ hφ' hobj (preimageFiber_subset_fiber hφ' w K') hT_mss).1 I v' |>.1
    have hS_eq : S = preimageFiber hφ' (v'.comp w) K' :=
      preimageSet_preimageFiber hφ' v' w K'
    have hI₁S : I₁' ∈ S := by
      rw [hS_eq]
      exact (mem_preimageFiber_iff hφ' (v'.comp w) K' I₁').mpr
        ⟨hI₁, liftEnd_comp_eq hφ' v' w hI₁ rfl hJ₁'_obj rfl⟩
    have hI₂S : I₂' ∈ S := by
      by_contra hnot
      exact hnot_mss₁ S (preimageSet_subset_fiber hφ' v' _) hI₁S hnot hS_mss
    rw [hS_eq] at hI₂S
    obtain ⟨hI₂obj, hl2⟩ := (mem_preimageFiber_iff hφ' (v'.comp w) K' I₂').mp hI₂S
    refine ⟨z, r.comp w, ?_⟩
    have hl1 : liftEnd hφ' I₁' ((v'.comp w).cast hI₁.symm rfl) = K' :=
      liftEnd_comp_eq hφ' v' w hI₁ rfl hJ₁'_obj rfl
    have he1 : liftEnd hφ' I₁' (v.comp (r.comp w)) =
        liftEnd hφ' I₁' ((v'.comp w).cast hI₁.symm rfl) := by
      refine liftEnd_congr_heq hφ' rfl rfl ?_
      dsimp [v']
      rw [← Path.comp_assoc]
    have he2 : liftEnd hφ' I₂' ((v.cast hφ_I₁₂ rfl).comp (r.comp w)) =
        liftEnd hφ' I₂' ((v'.comp w).cast hI₂obj.symm rfl) := by
      refine liftEnd_congr_heq hφ' rfl rfl ?_
      dsimp [v']
      rw [Path.comp_assoc]
      exact (path_comp_heq_of_heq_left hI₂obj
        ((Path.cast_heq hφ_I₁₂ rfl v).trans (Path.cast_heq hI₁ rfl v).symm) (r.comp w)).trans
        (Path.cast_heq hI₂obj.symm rfl _).symm
    exact (he1.trans hl1).trans (hl2.symm.trans he2.symm)
  let π : V ⥤q StabilityQuotient hφ' := stabilityQuotientMap hφ'
  let ψ : StabilityQuotient hφ' ⥤q BunchyFactor V := stabilityQuotientFactor hφ'
  have hπ_right : π.IsRightResolver := stabilityQuotientMap_isRightResolver hφ'
  have hψ_right : ψ.IsRightResolver := stabilityQuotientFactor_isRightResolver hφ'
  have hQ_conn : IsStronglyConnected (StabilityQuotient hφ') :=
    hπ_right.isStronglyConnected hV
  have hQ_fin : Finite (StabilityQuotient hφ') :=
    Finite.of_surjective π.obj hπ_right.obj_surjective
  have hQ_hom_fin : ∀ a b : StabilityQuotient hφ', Finite (a ⟶ b) := fun _ _ ↦ Subtype.finite
  have hcomp_obj : ∀ v : V, ψ.obj (π.obj v) = φ'.obj v := fun v ↦
    congrArg (fun p : V ⥤q BunchyFactor V ↦ p.obj v) (stabilityQuotientFactor_comp hφ')
  have hψ_surj : ∀ x : StabilityQuotient hφ', Function.Surjective (ψ.costar x) := by
    intro x ⟨y, g⟩
    by_cases hex : ∃ J' : V, π.obj J' = x ∧ J' ≠ I₁' ∧ J' ≠ I₂'
    · obtain ⟨J', hJx, h1, h2⟩ := hex
      have hJobj : φ'.obj J' = ψ.obj x := (hcomp_obj J').symm.trans (congrArg ψ.obj hJx)
      obtain ⟨⟨K', f⟩, hf⟩ := (hcostar_other J' h1 h2).2 ⟨y, g.cast rfl hJobj.symm⟩
      rw [costar_apply, Sigma.mk.inj_iff] at hf
      let eQ : π.obj K' ⟶ x := (π.map f).cast rfl hJx
      refine ⟨⟨π.obj K', eQ⟩, ?_⟩
      simp only [costar_apply, Sigma.mk.inj_iff]
      refine ⟨(hcomp_obj K').trans hf.1, ?_⟩
      exact (stabilityQuotientFactor_map_eq hφ' f hJx).trans
        (hf.2.trans (Hom.cast_heq rfl hJobj.symm g))
    · obtain ⟨J₀', hJ₀x⟩ := hπ_right.obj_surjective x
      have hJ₀_cases : J₀' = I₁' ∨ J₀' = I₂' := by
        by_contra hnot
        exact hex ⟨J₀', hJ₀x, fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
      have hI₁₂_q : π.obj I₁' = π.obj I₂' :=
        stabilityQuotientMap_obj_eq_of_stabilityRel hφ' hstab
      have hI₁x : π.obj I₁' = x := by
        rcases hJ₀_cases with rfl | rfl
        · exact hJ₀x
        · exact hI₁₂_q.trans hJ₀x
      have hI₂x : π.obj I₂' = x := hI₁₂_q.symm.trans hI₁x
      have hI₁obj : φ.obj I₁' = ψ.obj x := (hcomp_obj I₁').symm.trans (congrArg ψ.obj hI₁x)
      obtain ⟨⟨K', f⟩, hf⟩ :=
        (hφ.isLeftResolver.costar_bijective I₁').2 ⟨y, g.cast rfl hI₁obj.symm⟩
      rw [costar_apply, Sigma.mk.inj_iff] at hf
      by_cases hkf : (⟨K', f⟩ : Costar I₁') = ⟨I₀', e₁⟩
      · have hKI : K' = I₀' := congrArg Sigma.fst hkf
        subst K'
        have hfe₁ : f = e₁ := eq_of_heq (Sigma.mk.inj hkf).2
        subst f
        let eQ : π.obj I₀' ⟶ x := (π.map e₂).cast rfl hI₂x
        refine ⟨⟨π.obj I₀', eQ⟩, ?_⟩
        simp only [costar_apply, Sigma.mk.inj_iff]
        refine ⟨(hcomp_obj I₀').trans hf.1, ?_⟩
        exact (stabilityQuotientFactor_map_eq hφ' e₂ hI₂x).trans
          ((heq_of_eq hφ'_e₂).trans ((Hom.cast_heq rfl hφ_I₁₂ (φ.map e₁)).trans
            (hf.2.trans (Hom.cast_heq rfl hI₁obj.symm g))))
      · let eQ : π.obj K' ⟶ x := (π.map f).cast rfl hI₁x
        refine ⟨⟨π.obj K', eQ⟩, ?_⟩
        simp only [costar_apply, Sigma.mk.inj_iff]
        refine ⟨(hcomp_obj K').trans hf.1, ?_⟩
        have hc1 := hcostar₁ ⟨K', f⟩ hkf
        simp only [costar_apply, Sigma.mk.inj_iff] at hc1
        exact (stabilityQuotientFactor_map_eq hφ' f hI₁x).trans
          (hc1.2.trans (hf.2.trans (Hom.cast_heq rfl hI₁obj.symm g)))
  have hψ_bi : ψ.IsBiResolver := (injIfSurj hQ_conn hψ_right hψ_surj).2
  exact ⟨φ', hφ', ⟨I₁', I₂', hI₁₂_ne, hstab⟩, ψ, hψ_bi, stabilityQuotientFactor_comp hφ'⟩

end BRStab

section BiResolvingTheorem

private lemma nat_card_lt_of_surjective_of_not_injective {α β : Type*} [Finite α]
    {f : α → β} (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card β < Nat.card α := by
  by_contra hle
  exact hninj (hsurj.bijective_of_nat_card_le (not_lt.mp hle)).1

private lemma biResolving_bf_typeZero :
    ∀ (n : ℕ) (V : Type) [Quiver.{0} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)],
      Nat.card V = n → IsStronglyConnected V → IsBiResolving V →
      IsSynchronizingFactor (BunchyFactor V) V := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro V _ _ _ hcard hV hbi
      by_cases hb : IsBunchy V
      · exact (BunchyFactor.equivSelfOfIsBunchy hb).symm.isSynchronizingFactor
      · obtain ⟨φ, hφ⟩ := hbi
        obtain ⟨φ', hφ', ⟨I₁', I₂', hne, hstab⟩, ψ, hψ, _⟩ := brStab hV hb hφ
        let _ : Finite (StabilityQuotient hφ') :=
          Finite.of_surjective (stabilityQuotientMap hφ').obj
            (stabilityQuotientMap_isRightResolver hφ').obj_surjective
        let _ : ∀ a b : StabilityQuotient hφ', Finite (a ⟶ b) :=
          fun _ _ ↦ Subtype.finite
        have hlt : Nat.card (StabilityQuotient hφ') < Nat.card V := by
          apply nat_card_lt_of_surjective_of_not_injective
            (stabilityQuotientMap_isRightResolver hφ').obj_surjective
          intro hinj
          exact hne (hinj (stabilityQuotientMap_obj_eq_of_stabilityRel hφ' hstab))
        have hQ_conn : IsStronglyConnected (StabilityQuotient hφ') :=
          (stabilityQuotientMap_isRightResolver hφ').isStronglyConnected hV
        have hBW : IsRightResolvingFactor (BunchyFactor V) (StabilityQuotient hφ') :=
          (isRightResolvingFactor_iff _ _).mpr ⟨ψ, hψ.isRightResolver⟩
        let eB : Quiver.Equiv (BunchyFactor V) (BunchyFactor (StabilityQuotient hφ')) :=
          BunchyFactor.equivOfFactor (stabilityQuotientMap_isRightResolver hφ') hBW
        have hQ_bi : IsBiResolving (StabilityQuotient hφ') :=
          ⟨ψ ⋙q eB.toPrefunctor, hψ.comp eB.toPrefunctor_isIso.isBiResolver⟩
        have hsync_Q : IsSynchronizingFactor (BunchyFactor (StabilityQuotient hφ'))
            (StabilityQuotient hφ') :=
          ih (Nat.card (StabilityQuotient hφ')) (hcard ▸ hlt) (StabilityQuotient hφ') rfl
            hQ_conn hQ_bi
        have hsync_BQ : IsSynchronizingFactor (BunchyFactor V) (StabilityQuotient hφ') :=
          (IsSynchronizingFactor.congr_left eB).mpr hsync_Q
        have hsync_map : IsSynchronizingFactor (StabilityQuotient hφ') V :=
          (isSynchronizingFactor_iff _ _).mpr
            ⟨stabilityQuotientMap hφ', stabilityQuotientMap_isRightResolver hφ',
              stabilityQuotientMap_isSynchronizing hφ'⟩
        exact hsync_BQ.trans hsync_map

/-- **Theorem (`biResolving_bf`, Morrison §5)**: Every finite strongly connected
bi-resolving quiver `V` satisfies `IsSynchronizingFactor (BunchyFactor V) V` (`B(V) ≤_S V`). -/
theorem biResolving_bf {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (hbi : IsBiResolving V) :
    IsSynchronizingFactor (BunchyFactor V) V := by
  obtain ⟨V₀, _, _, _, ⟨e⟩⟩ := Quiver.exists_equiv_typeZero V
  have hV₀ : IsStronglyConnected V₀ := (e.isStronglyConnected_iff).mp hV
  obtain ⟨φ, hφ⟩ := hbi
  let eB : Quiver.Equiv (BunchyFactor V) (BunchyFactor V₀) := BunchyFactor.equivOfEquiv e
  have hbi₀ : IsBiResolving V₀ :=
    ⟨(e.symm.toPrefunctor ⋙q φ) ⋙q eB.toPrefunctor,
      (e.symm.toPrefunctor_isIso.isBiResolver.comp hφ).comp eB.toPrefunctor_isIso.isBiResolver⟩
  have hsync₀ : IsSynchronizingFactor (BunchyFactor V₀) V₀ :=
    biResolving_bf_typeZero (Nat.card V₀) V₀ rfl hV₀ hbi₀
  exact (IsSynchronizingFactor.congr_left eB.symm).mp
    ((IsSynchronizingFactor.congr_right e.symm).mp hsync₀)

end BiResolvingTheorem

section BiResolvingWitness

/-- Concrete 3-vertex Eulerian non-bunchy bi-resolving quiver (`0 → {0, 1}`, `1 → {1, 2}`,
`2 → {2, 0}`). -/
inductive BiResolvingWitnessVertex : Type
  | zero | one | two
  deriving DecidableEq

/-- Arrow type of `BiResolvingWitnessVertex`. -/
@[expose] def BiResolvingWitnessHom :
    BiResolvingWitnessVertex → BiResolvingWitnessVertex → Type
  | .zero, .zero => Unit
  | .zero, .one => Unit
  | .one, .one => Unit
  | .one, .two => Unit
  | .two, .two => Unit
  | .two, .zero => Unit
  | _, _ => Empty

instance instQuiverBiResolvingWitnessVertex : Quiver.{0} BiResolvingWitnessVertex where
  Hom := BiResolvingWitnessHom

instance instFiniteBiResolvingWitnessVertex : Finite BiResolvingWitnessVertex :=
  Finite.of_equiv (Fin 3)
    ⟨fun i ↦ match i with | 0 => .zero | 1 => .one | 2 => .two,
     fun | .zero => 0 | .one => 1 | .two => 2,
     fun i ↦ by rcases i with ⟨_ | _ | _ | k, hk⟩ <;> [rfl; rfl; rfl; omega],
     fun v ↦ by cases v <;> rfl⟩

instance instFiniteHomBiResolvingWitnessVertex (a b : BiResolvingWitnessVertex) :
    Finite (a ⟶ b) := by
  change Finite (BiResolvingWitnessHom a b)
  cases a <;> cases b <;> dsimp [BiResolvingWitnessHom] <;> infer_instance

private lemma biResolvingWitness_step (a b : BiResolvingWitnessVertex) :
    Nonempty (Path a b) := by
  cases a <;> cases b
  · exact ⟨Path.nil⟩
  · exact ⟨Hom.toPath ()⟩
  · exact ⟨(Hom.toPath (a := BiResolvingWitnessVertex.zero) (b := .one) ()).cons ()⟩
  · exact ⟨(Hom.toPath (a := BiResolvingWitnessVertex.one) (b := .two) ()).cons ()⟩
  · exact ⟨Path.nil⟩
  · exact ⟨Hom.toPath ()⟩
  · exact ⟨Hom.toPath ()⟩
  · exact ⟨(Hom.toPath (a := BiResolvingWitnessVertex.two) (b := .zero) ()).cons ()⟩
  · exact ⟨Path.nil⟩

theorem isStronglyConnected_biResolvingWitness :
    IsStronglyConnected BiResolvingWitnessVertex :=
  biResolvingWitness_step

/-- Bi-resolving morphism `BiResolvingWitnessVertex ⥤q SingleObj (Fin 2)` sending self-loops to
`0` and cycle steps to `1`. -/
def biResolvingWitnessPrefunctor : BiResolvingWitnessVertex ⥤q SingleObj (Fin 2) where
  obj _ := SingleObj.star (Fin 2)
  map {a b} _ := SingleObj.toHom (if a = b then 0 else 1)

theorem biResolvingWitnessPrefunctor_isBiResolver :
    biResolvingWitnessPrefunctor.IsBiResolver := by
  rw [isBiResolver_iff, isRightResolver_iff, isLeftResolver_iff]
  have hobj : Function.Surjective biResolvingWitnessPrefunctor.obj :=
    fun _ ↦ ⟨.zero, SingleObj.ext⟩
  refine ⟨⟨hobj, fun u ↦ ⟨?_, ?_⟩⟩, ⟨hobj, fun u ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨y₁, f₁⟩ ⟨y₂, f₂⟩ hstar
    simp only [star_apply, Sigma.mk.inj_iff] at hstar
    have h2 : biResolvingWitnessPrefunctor.map f₁ = biResolvingWitnessPrefunctor.map f₂ :=
      eq_of_heq hstar.2
    cases u <;> cases y₁ <;> cases y₂ <;> cases f₁ <;> cases f₂ <;> first
      | rfl
      | (exfalso; dsimp [biResolvingWitnessPrefunctor] at h2
         first
         | exact absurd (h2 : (0 : Fin 2) = 1) (by decide : (0 : Fin 2) ≠ 1)
         | exact absurd (h2 : (1 : Fin 2) = 0) (by decide : (1 : Fin 2) ≠ 0))
  · rintro ⟨x, ⟨n, hn⟩⟩
    obtain rfl : x = SingleObj.star (Fin 2) := SingleObj.ext
    rcases n with _ | m
    · exact ⟨⟨u, by cases u <;> exact ()⟩, by cases u <;> rfl⟩
    · have hm : m = 0 := by omega
      subst hm
      cases u
      · exact ⟨⟨.one, ()⟩, rfl⟩
      · exact ⟨⟨.two, ()⟩, rfl⟩
      · exact ⟨⟨.zero, ()⟩, rfl⟩
  · rintro ⟨x₁, f₁⟩ ⟨x₂, f₂⟩ hcostar
    simp only [costar_apply, Sigma.mk.inj_iff] at hcostar
    have h2 : biResolvingWitnessPrefunctor.map f₁ = biResolvingWitnessPrefunctor.map f₂ :=
      eq_of_heq hcostar.2
    cases u <;> cases x₁ <;> cases x₂ <;> cases f₁ <;> cases f₂ <;> first
      | rfl
      | (exfalso; dsimp [biResolvingWitnessPrefunctor] at h2
         first
         | exact absurd (h2 : (0 : Fin 2) = 1) (by decide : (0 : Fin 2) ≠ 1)
         | exact absurd (h2 : (1 : Fin 2) = 0) (by decide : (1 : Fin 2) ≠ 0))
  · rintro ⟨x, ⟨n, hn⟩⟩
    obtain rfl : x = SingleObj.star (Fin 2) := SingleObj.ext
    rcases n with _ | m
    · exact ⟨⟨u, by cases u <;> exact ()⟩, by cases u <;> rfl⟩
    · have hm : m = 0 := by omega
      subst hm
      cases u
      · exact ⟨⟨.two, ()⟩, rfl⟩
      · exact ⟨⟨.zero, ()⟩, rfl⟩
      · exact ⟨⟨.one, ()⟩, rfl⟩

private lemma hasConstantOutDegree_biResolvingWitness :
    HasConstantOutDegree BiResolvingWitnessVertex 2 := by
  rw [hasConstantOutDegree_iff]
  intro u
  have heq : Star u ≃ Fin 2 := by
    let e := _root_.Equiv.ofBijective (biResolvingWitnessPrefunctor.star u)
      (biResolvingWitnessPrefunctor_isBiResolver.isRightResolver.star_bijective u)
    exact e.trans (SingleObj.starEquiv (Fin 2) (biResolvingWitnessPrefunctor.obj u))
  rw [Nat.card_congr heq, Nat.card_fin]

theorem not_isBunchy_biResolvingWitness : ¬ IsBunchy BiResolvingWitnessVertex := by
  intro hb
  obtain ⟨eM⟩ := MinimalResolvingFactor.equivSingleObjOfConstantOutDegree
    ⟨BiResolvingWitnessVertex.zero⟩ hasConstantOutDegree_biResolvingWitness
  have heq : minimalResolvingMap BiResolvingWitnessVertex .zero =
      minimalResolvingMap BiResolvingWitnessVertex .one :=
    eM.objEquiv.injective SingleObj.ext
  have e0 : BiResolvingWitnessVertex.zero ⟶ .zero := ()
  have e1 : BiResolvingWitnessVertex.zero ⟶ .one := ()
  have hinj := (isBunchy_iff_injOn_followerSet BiResolvingWitnessVertex).mp hb .zero
    ((mem_followerSet_iff _ _).mpr ⟨e0⟩) ((mem_followerSet_iff _ _).mpr ⟨e1⟩) heq
  exact absurd hinj (by decide)

theorem isBiResolving_biResolvingWitness : IsBiResolving BiResolvingWitnessVertex := by
  have haper : IsAperiodic BiResolvingWitnessVertex :=
    isAperiodic_of_one_mem_cycleLengths
      ((mem_cycleLengths_iff BiResolvingWitnessVertex 1).mpr
        ⟨Nat.one_pos, .zero, Hom.toPath (a := BiResolvingWitnessVertex.zero) (b := .zero) (),
          rfl⟩)
  obtain ⟨eB⟩ := bunchyFactor_equiv_singleObj_of_isAperiodic
    isStronglyConnected_biResolvingWitness haper hasConstantOutDegree_biResolvingWitness
  exact ⟨biResolvingWitnessPrefunctor ⋙q eB.symm.toPrefunctor,
    biResolvingWitnessPrefunctor_isBiResolver.comp eB.symm.toPrefunctor_isIso.isBiResolver⟩

theorem isSynchronizingFactor_bunchyFactor_biResolvingWitness :
    IsSynchronizingFactor (BunchyFactor BiResolvingWitnessVertex)
      BiResolvingWitnessVertex :=
  biResolving_bf isStronglyConnected_biResolvingWitness isBiResolving_biResolvingWitness

end BiResolvingWitness

end Papers.arxiv_2209_06304
