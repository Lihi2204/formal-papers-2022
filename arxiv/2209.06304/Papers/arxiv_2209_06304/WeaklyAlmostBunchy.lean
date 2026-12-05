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

public import PaperLib.Combinatorics.Quiver.BunchyFactor
public import PaperLib.Combinatorics.Quiver.MinimalImage
public import PaperLib.Combinatorics.Quiver.MinimalResolvingFactor
public import PaperLib.Combinatorics.Quiver.ResolvingMorphism

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Logic.Equiv.Set

/-!
# Section 4: The O(G) and Bunchy Factor Conjectures for Weakly Almost Bunchy Quivers

This module formalizes Section 4 of Theo Morrison, *"A note on conjectures generalizing the road
colouring theorem"* (`arXiv:2209.06304`), proving both the Bunchy Factor Conjecture and the
O'Brien–Gormley (`O(G)`) conjecture for all finite strongly connected weakly almost bunchy
quivers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2209_06304.WabIsMinimalImage`: minimal image predicate (noting that the base
  fiber vertex lies in the codomain quiver `W`).
* `Papers.arxiv_2209_06304.wab_minImg`: equal cardinality of minimal images and vertex covering.
* `Papers.arxiv_2209_06304.wab_minImgStab`: stability relation from symmetric difference
  `{J₁, J₂}`.
* `Papers.arxiv_2209_06304.wabStab`: non-trivial stability congruence on non-bunchy weakly
  almost bunchy quivers.
* `Papers.arxiv_2209_06304.wabRRClose`: closure of weakly almost bunchy quivers under right
  resolvers.
* `Papers.arxiv_2209_06304.wabBF`: `IsSynchronizingFactor (BunchyFactor V) V` for strongly
  connected weakly almost bunchy quivers.
* `Papers.arxiv_2209_06304.wab_unique_minimal_sync_factor`: unique `≤_S`-minimal synchronizing
  factor for strongly connected weakly almost bunchy quivers.
* `Papers.arxiv_2209_06304.WabWitnessVertex`: explicit 5-vertex strongly connected quiver that
  is weakly almost bunchy, not almost bunchy, and not bunchy, together with verified applications
  of `wabBF` and `wab_unique_minimal_sync_factor`.
-/

public section

namespace Papers.arxiv_2209_06304

open Quiver Prefunctor

universe u v u₁ v₁

section MinimalImages

/-- Minimal image of a right-resolving morphism `φ : V ⥤q W`.
Note that the base vertex `I` of the fiber `φ.obj ⁻¹' {I}` and initial vertex of `u` lies in the
codomain quiver `W` (written `V(G)` by a minor typographical slip in the source definition). -/
abbrev WabIsMinimalImage {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (U : Set V) : Prop :=
  Prefunctor.IsMinimalImage hφ U

/-- Unfolded characterization of `WabIsMinimalImage`. -/
theorem wabIsMinimalImage_iff {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) (U : Set V) :
    WabIsMinimalImage hφ U ↔
      ∃ (I y : W) (u : Path I y),
        U = imageSet hφ u (φ.obj ⁻¹' {I}) ∧
          ∀ (z : W) (v : Path y z), (imageSet hφ v U).ncard = U.ncard :=
  isMinimalImage_iff hφ U

/-- Every minimal image of a right resolver on a finite strongly connected quiver has the same
cardinality, and every vertex lies in some minimal image. -/
theorem wab_minImg {V : Type u} [Quiver.{v} V] [Finite V] {W : Type u₁} [Quiver.{v₁} W]
    (hV : IsStronglyConnected V) {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    (∀ U₁ U₂ : Set V, WabIsMinimalImage hφ U₁ → WabIsMinimalImage hφ U₂ →
      U₁.ncard = U₂.ncard) ∧
    (∀ I' : V, ∃ U : Set V, WabIsMinimalImage hφ U ∧ I' ∈ U) :=
  ⟨fun _ _ hU₁ hU₂ ↦ isMinimalImage_ncard_eq hV hU₁ hU₂,
    fun I' ↦ exists_isMinimalImage_mem hφ hV I'⟩

/-- If two minimal images in the same `φ`-fiber on a finite strongly connected quiver have
symmetric difference `{J₁, J₂}`, then `J₁` and `J₂` are stably equivalent w.r.t. `φ`. -/
theorem wab_minImgStab {V : Type u} [Quiver.{v} V] [Finite V] {W : Type u₁} [Quiver.{v₁} W]
    (hV : IsStronglyConnected V) {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I : W} {U₁ U₂ : Set V}
    (hsub₁ : U₁ ⊆ φ.obj ⁻¹' {I}) (hsub₂ : U₂ ⊆ φ.obj ⁻¹' {I})
    (hU₁ : WabIsMinimalImage hφ U₁) (hU₂ : WabIsMinimalImage hφ U₂)
    {J₁ J₂ : V} (hsym : symmDiff U₁ U₂ = ({J₁, J₂} : Set V)) :
    StabilityRel hφ J₁ J₂ :=
  stabilityRel_of_symmDiff_isMinimalImage hV hsub₁ hsub₂ hU₁ hU₂ hsym

end MinimalImages

section WabStability

private def homCastEquiv {W : Type*} [Quiver W] {a a' b b' : W}
    (ha : a = a') (hb : b = b') : (a ⟶ b) ≃ (a' ⟶ b') where
  toFun f := f.cast ha hb
  invFun g := g.cast ha.symm hb.symm
  left_inv _ := by subst ha hb; rfl
  right_inv _ := by subst ha hb; rfl

private lemma homCastEquiv_apply {W : Type*} [Quiver W] {a a' b b' : W}
    (ha : a = a') (hb : b = b') (f : a ⟶ b) :
    homCastEquiv ha hb f = f.cast ha hb := rfl

private lemma homCastEquiv_symm_apply {W : Type*} [Quiver W] {a a' b b' : W}
    (ha : a = a') (hb : b = b') (g : a' ⟶ b') :
    (homCastEquiv ha hb).symm g = g.cast ha.symm hb.symm := rfl

private noncomputable def starMinimalFiberEquiv {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {I J : MinimalResolvingFactor V}
    {I' : V} (hI' : minimalResolvingMap V I' = I) :
    {e : Star I' // minimalResolvingMap V e.1 = J} ≃ (I ⟶ J) := by
  let π := minimalResolvingPrefunctor V
  have hπ := minimalResolvingPrefunctor_isRightResolver V
  have hπI' : π.obj I' = I := (minimalResolvingPrefunctor_obj V I').trans hI'
  let eStar : Star I' ≃ Star (π.obj I') :=
    _root_.Equiv.ofBijective (π.star I') (hπ.star_bijective I')
  have e1 : {e : Star I' // minimalResolvingMap V e.1 = J} ≃
      {s : Star (π.obj I') // s.1 = J} :=
    _root_.Equiv.subtypeEquiv eStar fun e ↦ by
      have hfst : (eStar e).1 = minimalResolvingMap V e.1 :=
        minimalResolvingPrefunctor_obj V e.1
      change minimalResolvingMap V e.1 = J ↔ (eStar e).1 = J
      rw [hfst]
  have e2 : {s : Star (π.obj I') // s.1 = J} ≃ (π.obj I' ⟶ J) :=
    { toFun := fun s ↦ s.1.2.cast rfl s.2
      invFun := fun g ↦ ⟨⟨J, g⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (e1.trans e2).trans (homCastEquiv hπI' rfl)

private lemma ncard_preimage_inter_followerSet_le {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {I J : MinimalResolvingFactor V}
    {I' : V} (hI' : minimalResolvingMap V I' = I) :
    (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I').ncard ≤ Nat.card (I ⟶ J) := by
  let S : Set V := minimalResolvingMap V ⁻¹' {J} ∩ followerSet I'
  let E := {e : Star I' // minimalResolvingMap V e.1 = J}
  have hfinStar : Finite (Star I') := inferInstance
  have hfinE : Finite E := inferInstance
  let tgt : E → S := fun ⟨⟨K, f⟩, hK⟩ ↦ ⟨K, hK, (mem_followerSet_iff I' K).mpr ⟨f⟩⟩
  have hsurj : Function.Surjective tgt := by
    rintro ⟨K, hK, hfol⟩
    obtain ⟨f⟩ := (mem_followerSet_iff I' K).mp hfol
    exact ⟨⟨⟨K, f⟩, hK⟩, rfl⟩
  rw [← Nat.card_coe_set_eq S, ← Nat.card_congr (starMinimalFiberEquiv hI')]
  exact Nat.card_le_card_of_surjective tgt hsurj

private lemma exists_parallel_hom_of_ncard_lt {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {I J : MinimalResolvingFactor V}
    {I' : V} (hI' : minimalResolvingMap V I' = I)
    (hlt : (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I').ncard < Nat.card (I ⟶ J)) :
    ∃ (K : V) (_ : minimalResolvingMap V K = J) (f₁ f₂ : I' ⟶ K), f₁ ≠ f₂ := by
  let S : Set V := minimalResolvingMap V ⁻¹' {J} ∩ followerSet I'
  let E := {e : Star I' // minimalResolvingMap V e.1 = J}
  have hfinStar : Finite (Star I') := inferInstance
  have hfinE : Finite E := inferInstance
  have hfinS : Finite S := Set.toFinite S
  let tgt : E → S := fun ⟨⟨K, f⟩, hK⟩ ↦ ⟨K, hK, (mem_followerSet_iff I' K).mpr ⟨f⟩⟩
  have hcard : Nat.card S < Nat.card E := by
    rw [Nat.card_coe_set_eq S, Nat.card_congr (starMinimalFiberEquiv hI')]
    exact hlt
  have hnot_inj : ¬ Function.Injective tgt := fun hinj ↦
    (Nat.card_le_card_of_injective tgt hinj).not_gt hcard
  have hpair : ∃ e₁ e₂ : E, tgt e₁ = tgt e₂ ∧ e₁ ≠ e₂ := by
    simpa only [Function.Injective, not_forall, exists_prop, Classical.not_imp] using hnot_inj
  rcases hpair with ⟨⟨⟨K₁, f₁⟩, hK₁⟩, ⟨⟨K₂, f₂⟩, hK₂⟩, heq, hne⟩
  have hKeq : K₁ = K₂ := congrArg (fun x : S ↦ x.1) heq
  subst hKeq
  refine ⟨K₁, hK₁, f₁, f₂, fun hf ↦ hne ?_⟩
  subst hf
  rfl

private noncomputable def swapTwoEquiv {α : Type*} [DecidableEq α]
    (h₁ h₂ g₁ g₂ : α) : α ≃ α :=
  (Equiv.swap h₁ g₁).trans (Equiv.swap (Equiv.swap h₁ g₁ h₂) g₂)

private lemma swapTwoEquiv_apply_fst {α : Type*} [DecidableEq α]
    {h₁ h₂ g₁ g₂ : α} (hh : h₁ ≠ h₂) (hg : g₁ ≠ g₂) :
    swapTwoEquiv h₁ h₂ g₁ g₂ h₁ = g₁ := by
  dsimp [swapTwoEquiv]
  rw [Equiv.swap_apply_left]
  refine Equiv.swap_apply_of_ne_of_ne ?_ hg
  intro heq
  exact hh ((Equiv.swap h₁ g₁).injective (heq.symm.trans (Equiv.swap_apply_left h₁ g₁).symm)).symm

private lemma swapTwoEquiv_apply_snd {α : Type*} [DecidableEq α]
    (h₁ h₂ g₁ g₂ : α) :
    swapTwoEquiv h₁ h₂ g₁ g₂ h₂ = g₂ := by
  dsimp [swapTwoEquiv]
  exact Equiv.swap_apply_left _ _

private lemma liftEnd_toPath_of_map {V : Type u} [Quiver.{v} V] {W : Type u₁} [Quiver.{v₁} W]
    {φ : V ⥤q W} (hφ : φ.IsRightResolver) {u v : V} (e : u ⟶ v) {x y : W}
    (hx : φ.obj u = x) (hy : φ.obj v = y) (g : x ⟶ y) (hg : (φ.map e).cast hx hy = g) :
    liftEnd hφ u (g.toPath.cast hx.symm rfl) = v := by
  subst hx hy hg
  exact liftEnd_eq_of_mapPath hφ (p := e.toPath) rfl rfl

/-- If a finite strongly connected weakly almost bunchy quiver `V` is not bunchy, then there is
a right resolver `φ : V ⥤q MinimalResolvingFactor V` admitting two distinct stably equivalent
vertices `I₁ ≠ I₂`. -/
theorem wabStab {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (hWAB : IsWeaklyAlmostBunchy V) (hnB : ¬ IsBunchy V) :
    ∃ (φ : V ⥤q MinimalResolvingFactor V) (hφ : φ.IsRightResolver),
      ∃ I₁ I₂ : V, I₁ ≠ I₂ ∧ StabilityRel hφ I₁ I₂ := by
  classical
  have hnot_inj : ∃ I₀'' : V, ¬ Set.InjOn (minimalResolvingMap V) (followerSet I₀'') := by
    simpa only [isBunchy_iff_injOn_followerSet, not_forall] using hnB
  rcases hnot_inj with ⟨I₀'', hI₀''⟩
  have hpair0 : ∃ J₁'' ∈ followerSet I₀'', ∃ J₂'' ∈ followerSet I₀'',
      minimalResolvingMap V J₁'' = minimalResolvingMap V J₂'' ∧ J₁'' ≠ J₂'' := by
    simpa only [Set.InjOn, not_forall, exists_prop, not_imp] using hI₀''
  rcases hpair0 with ⟨J₁'', hJ₁''fol, J₂'', hJ₂''fol, hJ''eq, hJ''ne⟩
  let I : MinimalResolvingFactor V := minimalResolvingMap V I₀''
  let J : MinimalResolvingFactor V := minimalResolvingMap V J₁''
  have hle_two0 : 2 ≤ (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₀'').ncard := by
    have hsub : ({J₁'', J₂''} : Set V) ⊆ minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₀'' := by
      intro x hx
      rcases hx with rfl | rfl
      · exact ⟨rfl, hJ₁''fol⟩
      · exact ⟨hJ''eq.symm, hJ₂''fol⟩
    have hcard_pair : ({J₁'', J₂''} : Set V).ncard = 2 := Set.ncard_pair hJ''ne
    rw [← hcard_pair]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcard_ge_two : 2 ≤ Nat.card (I ⟶ J) :=
    hle_two0.trans (ncard_preimage_inter_followerSet_le (I' := I₀'') rfl)
  have hex0 : ∃ (I₀' : V) (hI₀' : minimalResolvingMap V I₀' = I),
      (∀ I' : V, minimalResolvingMap V I' = I → I' ≠ I₀' →
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I').ncard < Nat.card (I ⟶ J)) ∧
      ∃ (J₁' J₂' : V) (hJ₁' : minimalResolvingMap V J₁' = J)
        (hJ₂' : minimalResolvingMap V J₂' = J),
        J₁' ≠ J₂' ∧ Nonempty (I₀' ⟶ J₁') ∧ Nonempty (I₀' ⟶ J₂') := by
    by_cases hfull : ∃ I₁' : V, minimalResolvingMap V I₁' = I ∧
        (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').ncard = Nat.card (I ⟶ J)
    · rcases hfull with ⟨I₁', hI₁', hnc⟩
      have hnt : (minimalResolvingMap V ⁻¹' {J} ∩ followerSet I₁').Nontrivial :=
        (Set.one_lt_ncard (Set.toFinite _)).mp (by omega)
      rcases hnt with ⟨J₁', h1, J₂', h2, hJne⟩
      refine ⟨I₁', hI₁', fun I' hI' hne ↦ ?_, J₁', J₂', h1.1, h2.1, hJne,
        (mem_followerSet_iff I₁' J₁').mp h1.2, (mem_followerSet_iff I₁' J₂').mp h2.2⟩
      have hle := ncard_preimage_inter_followerSet_le (J := J) hI'
      refine lt_of_le_of_ne hle fun heq ↦ hne ?_
      exact ((isWeaklyAlmostBunchy_iff V).mp hWAB) I J hcard_ge_two I' I₁' hI' hI₁' heq hnc
    · refine ⟨I₀'', rfl, fun I' hI' _ ↦ ?_, J₁'', J₂'', rfl, hJ''eq.symm, hJ''ne,
        (mem_followerSet_iff I₀'' J₁'').mp hJ₁''fol, (mem_followerSet_iff I₀'' J₂'').mp hJ₂''fol⟩
      have hle := ncard_preimage_inter_followerSet_le (J := J) hI'
      exact lt_of_le_of_ne hle fun heq ↦ hfull ⟨I', hI', heq⟩
  rcases hex0 with ⟨I₀', hI₀', hlt_other, J₁', J₂', hJ₁', hJ₂', hJne, ⟨e₁⟩, ⟨e₂⟩⟩
  let π := minimalResolvingPrefunctor V
  have hπ := minimalResolvingPrefunctor_isRightResolver V
  have hπI₀' : π.obj I₀' = I := (minimalResolvingPrefunctor_obj V I₀').trans hI₀'
  have hπJ₁' : π.obj J₁' = J := (minimalResolvingPrefunctor_obj V J₁').trans hJ₁'
  have hπJ₂' : π.obj J₂' = J := (minimalResolvingPrefunctor_obj V J₂').trans hJ₂'
  let g₁ : I ⟶ J := (π.map e₁).cast hπI₀' hπJ₁'
  let g₂ : I ⟶ J := (π.map e₂).cast hπI₀' hπJ₂'
  have hg_ne : g₁ ≠ g₂ := by
    intro hgeq
    have hstar : π.star I₀' ⟨J₁', e₁⟩ = π.star I₀' ⟨J₂', e₂⟩ := by
      simp only [Prefunctor.star_apply]
      refine Sigma.ext (hπJ₁'.trans hπJ₂'.symm) ?_
      exact (Quiver.Hom.cast_heq hπI₀' hπJ₁' (π.map e₁)).symm.trans
        ((heq_of_eq hgeq).trans (Quiver.Hom.cast_heq hπI₀' hπJ₂' (π.map e₂)))
    have hinj := (hπ.star_bijective I₀').1 hstar
    exact hJne (congrArg Sigma.fst hinj)
  have hpar : ∀ a : V, π.obj a = I ∧ a ≠ I₀' →
      ∃ (K : V) (_ : π.obj K = J) (f₁ f₂ : a ⟶ K), f₁ ≠ f₂ := fun a ⟨haI, hane⟩ ↦ by
    have haI' : minimalResolvingMap V a = I := (minimalResolvingPrefunctor_obj V a).symm.trans haI
    obtain ⟨K, hK, f₁, f₂, hf⟩ := exists_parallel_hom_of_ncard_lt haI' (hlt_other a haI' hane)
    exact ⟨K, (minimalResolvingPrefunctor_obj V K).trans hK, f₁, f₂, hf⟩
  let permHom (a : V) (y : MinimalResolvingFactor V) : (π.obj a ⟶ y) ≃ (π.obj a ⟶ y) :=
    if h : (π.obj a = I ∧ a ≠ I₀') ∧ y = J then
      let s := hpar a h.1
      let K := Classical.choose s
      let s1 := Classical.choose_spec s
      let hK : π.obj K = J := Classical.choose s1
      let s2 := Classical.choose_spec s1
      let f₁ := Classical.choose s2
      let s3 := Classical.choose_spec s2
      let f₂ := Classical.choose s3
      let h₁ : I ⟶ J := (π.map f₁).cast h.1.1 hK
      let h₂ : I ⟶ J := (π.map f₂).cast h.1.1 hK
      let eCast : (π.obj a ⟶ y) ≃ (I ⟶ J) := homCastEquiv h.1.1 h.2
      (eCast.trans (swapTwoEquiv h₁ h₂ g₁ g₂)).trans eCast.symm
    else
      _root_.Equiv.refl (π.obj a ⟶ y)
  let φ : V ⥤q MinimalResolvingFactor V :=
    { obj := π.obj
      map := fun {a b} f ↦ permHom a (π.obj b) (π.map f) }
  have hφ : φ.IsRightResolver := by
    let starPerm (a : V) : Star (π.obj a) ≃ Star (φ.obj a) :=
      { toFun := fun s ↦ ⟨s.1, permHom a s.1 s.2⟩
        invFun := fun s ↦ ⟨s.1, (permHom a s.1).symm s.2⟩
        left_inv := fun ⟨y, g⟩ ↦ by dsimp; rw [(permHom a y).symm_apply_apply]
        right_inv := fun ⟨y, g⟩ ↦ by dsimp; rw [(permHom a y).apply_symm_apply] }
    have hcomp_star : ∀ a : V, φ.star a = starPerm a ∘ π.star a := fun a ↦ by
      funext ⟨b, f⟩
      rfl
    exact (isRightResolver_iff φ).mpr ⟨hπ.obj_surjective,
      fun a ↦ hcomp_star a ▸ (starPerm a).bijective.comp (hπ.star_bijective a)⟩
  have hφ_I₀'_e₁ : φ.map e₁ = π.map e₁ := by
    change permHom I₀' (π.obj J₁') (π.map e₁) = π.map e₁
    dsimp only [permHom]
    split_ifs with h
    · exact absurd rfl h.1.2
    · rfl
  have hφ_I₀'_e₂ : φ.map e₂ = π.map e₂ := by
    change permHom I₀' (π.obj J₂') (π.map e₂) = π.map e₂
    dsimp only [permHom]
    split_ifs with h
    · exact absurd rfl h.1.2
    · rfl
  have hlift_I₀'_1 : liftFiber hφ g₁.toPath I₀' = J₁' := by
    rw [liftFiber_of_obj hφ g₁.toPath hπI₀']
    exact liftEnd_toPath_of_map hφ e₁ hπI₀' hπJ₁' g₁ (by rw [hφ_I₀'_e₁])
  have hlift_I₀'_2 : liftFiber hφ g₂.toPath I₀' = J₂' := by
    rw [liftFiber_of_obj hφ g₂.toPath hπI₀']
    exact liftEnd_toPath_of_map hφ e₂ hπI₀' hπJ₂' g₂ (by rw [hφ_I₀'_e₂])
  have hlift_other : ∀ a : V, φ.obj a = I → a ≠ I₀' →
      liftFiber hφ g₁.toPath a = liftFiber hφ g₂.toPath a := by
    intro a haI hane
    have ha_cond : (π.obj a = I ∧ a ≠ I₀') := ⟨haI, hane⟩
    let s := hpar a ha_cond
    let K := Classical.choose s
    let s1 := Classical.choose_spec s
    let hK : π.obj K = J := Classical.choose s1
    let s2 := Classical.choose_spec s1
    let f₁ := Classical.choose s2
    let s3 := Classical.choose_spec s2
    let f₂ := Classical.choose s3
    let hf : f₁ ≠ f₂ := Classical.choose_spec s3
    have hh_ne : (π.map f₁).cast haI hK ≠ (π.map f₂).cast haI hK := fun heq ↦
      hf (hπ.map_injective (eq_of_heq ((Quiver.Hom.cast_heq haI hK (π.map f₁)).symm.trans
        ((heq_of_eq heq).trans (Quiver.Hom.cast_heq haI hK (π.map f₂))))))
    have hcond : (π.obj a = I ∧ a ≠ I₀') ∧ π.obj K = J := ⟨ha_cond, hK⟩
    have hmap₁ : (φ.map f₁).cast haI hK = g₁ := by
      change ((permHom a (π.obj K) (π.map f₁)).cast haI hK) = g₁
      rw [← homCastEquiv_apply haI hK]
      dsimp only [permHom]
      split_ifs
      simp only [_root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply]
      exact swapTwoEquiv_apply_fst hh_ne hg_ne
    have hmap₂ : (φ.map f₂).cast haI hK = g₂ := by
      change ((permHom a (π.obj K) (π.map f₂)).cast haI hK) = g₂
      rw [← homCastEquiv_apply haI hK]
      dsimp only [permHom]
      split_ifs
      simp only [_root_.Equiv.trans_apply, _root_.Equiv.apply_symm_apply]
      exact swapTwoEquiv_apply_snd _ _ g₁ g₂
    have hl1 : liftFiber hφ g₁.toPath a = K := by
      rw [liftFiber_of_obj hφ g₁.toPath haI]
      exact liftEnd_toPath_of_map hφ f₁ haI hK g₁ hmap₁
    have hl2 : liftFiber hφ g₂.toPath a = K := by
      rw [liftFiber_of_obj hφ g₂.toPath haI]
      exact liftEnd_toPath_of_map hφ f₂ haI hK g₂ hmap₂
    exact hl1.trans hl2.symm
  obtain ⟨U, hU, hI₀'_mem⟩ := (wab_minImg hV hφ).2 I₀'
  have hU_sub : U ⊆ φ.obj ⁻¹' {I} := by
    have hsub := hU.subset_fiber_of_mem hI₀'_mem
    rwa [show φ.obj I₀' = I from hπI₀'] at hsub
  let U₁ : Set V := imageSet hφ g₁.toPath U
  let U₂ : Set V := imageSet hφ g₂.toPath U
  let U₀ : Set V := U \ {I₀'}
  let S : Set V := liftFiber hφ g₁.toPath '' U₀
  have hU₁ : WabIsMinimalImage hφ U₁ := hU.imageSet hU_sub g₁.toPath
  have hU₂ : WabIsMinimalImage hφ U₂ := hU.imageSet hU_sub g₂.toPath
  have hU₁_sub : U₁ ⊆ φ.obj ⁻¹' {J} := imageSet_subset_fiber hφ g₁.toPath U
  have hU₂_sub : U₂ ⊆ φ.obj ⁻¹' {J} := imageSet_subset_fiber hφ g₂.toPath U
  have hU_ins : U = insert I₀' U₀ := by
    ext x
    simp only [U₀, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_cases hxeq : x = I₀'
      · exact Or.inl hxeq
      · exact Or.inr ⟨hx, hxeq⟩
    · rintro (rfl | ⟨hx, _⟩)
      · exact hI₀'_mem
      · exact hx
  have hS_eq2 : liftFiber hφ g₂.toPath '' U₀ = S := by
    ext y
    simp only [S, Set.mem_image, U₀, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨a, ⟨haU, hane⟩, rfl⟩
      exact ⟨a, ⟨haU, hane⟩, hlift_other a (hU_sub haU) hane⟩
    · rintro ⟨a, ⟨haU, hane⟩, rfl⟩
      exact ⟨a, ⟨haU, hane⟩, (hlift_other a (hU_sub haU) hane).symm⟩
  have hU₁_eq : U₁ = insert J₁' S := by
    dsimp only [U₁, S]
    rw [imageSet_eq_liftFiber_image_of_subset hφ g₁.toPath hU_sub, hU_ins, Set.image_insert_eq,
      hlift_I₀'_1]
  have hU₂_eq : U₂ = insert J₂' S := by
    dsimp only [U₂]
    rw [imageSet_eq_liftFiber_image_of_subset hφ g₂.toPath hU_sub, hU_ins, Set.image_insert_eq,
      hlift_I₀'_2, hS_eq2]
  have hJ₁'_not : J₁' ∉ S := by
    rintro ⟨a, ⟨haU, hane⟩, ha_eq⟩
    have hinj := hU.injOn_liftEnd hU_sub g₁.toPath haU hI₀'_mem (ha_eq.trans hlift_I₀'_1.symm)
    exact hane hinj
  have hJ₂'_not : J₂' ∉ S := by
    rintro ⟨a, ⟨haU, hane⟩, ha_eq⟩
    rw [hlift_other a (hU_sub haU) hane] at ha_eq
    have hinj := hU.injOn_liftEnd hU_sub g₂.toPath haU hI₀'_mem (ha_eq.trans hlift_I₀'_2.symm)
    exact hane hinj
  have hsym : symmDiff U₁ U₂ = ({J₁', J₂'} : Set V) := by
    rw [hU₁_eq, hU₂_eq]
    ext x
    simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (⟨rfl | hxS, hx2⟩ | ⟨rfl | hxS, hx1⟩)
      · exact Or.inl rfl
      · exfalso; exact hx2 (Or.inr hxS)
      · exact Or.inr rfl
      · exfalso; exact hx1 (Or.inr hxS)
    · rintro (rfl | rfl)
      · exact Or.inl ⟨Or.inl rfl, fun h ↦ h.elim hJne hJ₁'_not⟩
      · exact Or.inr ⟨Or.inl rfl, fun h ↦ h.elim hJne.symm hJ₂'_not⟩
  exact ⟨φ, hφ, J₁', J₂', hJne, wab_minImgStab hV hφ hU₁_sub hU₂_sub hU₁ hU₂ hsym⟩

end WabStability

section WabClosureAndConjectures

/-- Weakly almost bunchy quivers are closed under right-resolving morphisms. -/
theorem wabRRClose {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    {W : Type u₁} [Quiver.{v₁} W] [Finite W] [∀ a b : W, Finite (a ⟶ b)]
    (hV : IsWeaklyAlmostBunchy V) {φ : V ⥤q W} (hφ : φ.IsRightResolver) :
    IsWeaklyAlmostBunchy W := by
  let eM := MinimalResolvingFactor.equivOfFactor hφ
  have hmap : ∀ u : V, eM.objEquiv (minimalResolvingMap V u) = minimalResolvingMap W (φ.obj u) :=
    MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap hφ
  rw [isWeaklyAlmostBunchy_iff]
  intro IW JW hcard_W I₁' I₂' hI₁' hI₂' hc₁ hc₂
  let IV := eM.objEquiv.symm IW
  let JV := eM.objEquiv.symm JW
  have hIV : eM.objEquiv IV = IW := eM.objEquiv.apply_symm_apply IW
  have hJV : eM.objEquiv JV = JW := eM.objEquiv.apply_symm_apply JW
  have hhom_card : Nat.card (IV ⟶ JV) = Nat.card (IW ⟶ JW) :=
    (Nat.card_congr (eM.homEquiv (a := IV) (b := JV))).trans
      (Nat.card_congr (homCastEquiv hIV hJV))
  have hcard_V : 2 ≤ Nat.card (IV ⟶ JV) := hhom_card ▸ hcard_W
  have hstep : ∀ I' : W, minimalResolvingMap W I' = IW →
      (minimalResolvingMap W ⁻¹' {JW} ∩ followerSet I').ncard = Nat.card (IW ⟶ JW) →
      ∃ I'' : V, φ.obj I'' = I' ∧ minimalResolvingMap V I'' = IV ∧
        (minimalResolvingMap V ⁻¹' {JV} ∩ followerSet I'').ncard = Nat.card (IV ⟶ JV) := by
    intro I' hI' hc
    obtain ⟨I'', rfl⟩ := hφ.obj_surjective I'
    have hI'' : minimalResolvingMap V I'' = IV :=
      eM.objEquiv.injective ((hmap I'').trans (hI'.trans hIV.symm))
    have hsub : minimalResolvingMap W ⁻¹' {JW} ∩ followerSet (φ.obj I'') ⊆
        φ.obj '' (minimalResolvingMap V ⁻¹' {JV} ∩ followerSet I'') := by
      rintro J' ⟨hJ', hfol⟩
      obtain ⟨e⟩ := (mem_followerSet_iff (φ.obj I'') J').mp hfol
      obtain ⟨⟨J'', a⟩, hstar⟩ := (hφ.star_bijective I'').2 ⟨J', e⟩
      rw [Prefunctor.star_apply, Sigma.mk.inj_iff] at hstar
      refine ⟨J'', ⟨?_, (mem_followerSet_iff I'' J'').mpr ⟨a⟩⟩, hstar.1⟩
      exact eM.objEquiv.injective ((hmap J'').trans ((congrArg (minimalResolvingMap W)
        hstar.1).trans (hJ'.trans hJV.symm)))
    have hle1 : (minimalResolvingMap W ⁻¹' {JW} ∩ followerSet (φ.obj I'')).ncard ≤
        (minimalResolvingMap V ⁻¹' {JV} ∩ followerSet I'').ncard :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))
    have hle2 : (minimalResolvingMap V ⁻¹' {JV} ∩ followerSet I'').ncard ≤ Nat.card (IV ⟶ JV) :=
      ncard_preimage_inter_followerSet_le hI''
    refine ⟨I'', rfl, hI'', le_antisymm hle2 ?_⟩
    rw [hhom_card, ← hc]
    exact hle1
  obtain ⟨I₁'', hφ₁, hI₁'', hc₁''⟩ := hstep I₁' hI₁' hc₁
  obtain ⟨I₂'', hφ₂, hI₂'', hc₂''⟩ := hstep I₂' hI₂' hc₂
  have heq'' := ((isWeaklyAlmostBunchy_iff V).mp hV) IV JV hcard_V
    I₁'' I₂'' hI₁'' hI₂'' hc₁'' hc₂''
  exact hφ₁.symm.trans ((congrArg φ.obj heq'').trans hφ₂)

private lemma stabilityRel_of_prefunctor_eq {V : Type u} [Quiver.{v} V] {W : Type u₁}
    [Quiver.{v₁} W] {φ ψ : V ⥤q W} (heq : φ = ψ) (hφ : φ.IsRightResolver)
    (hψ : ψ.IsRightResolver) {I₁ I₂ : V} (h : StabilityRel hφ I₁ I₂) :
    StabilityRel hψ I₁ I₂ := by
  subst heq
  exact h

private lemma stabilityQuotientMap_obj_eq_of_stabilityRel {V : Type u} [Quiver.{v} V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver) {I₁ I₂ : V}
    (hrel : StabilityRel hφ I₁ I₂) :
    (stabilityQuotientMap hφ).obj I₁ = (stabilityQuotientMap hφ).obj I₂ := by
  let hπ := stabilityQuotientMap_isRightResolver hφ
  let hΔ := stabilityQuotientFactor_isRightResolver hφ
  have hcomp : stabilityQuotientMap hφ ⋙q stabilityQuotientFactor hφ = φ :=
    stabilityQuotientFactor_comp hφ
  refine (stabilityQuotient_eq_stabilityRel_trivial hφ hΔ hcomp _ _).mp ?_
  have h' : StabilityRel (hπ.comp hΔ) I₁ I₂ :=
    stabilityRel_of_prefunctor_eq hcomp.symm hφ (hπ.comp hΔ) hrel
  obtain ⟨hobj, hpath⟩ := (stabilityRel_iff (hπ.comp hΔ) I₁ I₂).mp h'
  have hobj' : (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₁) =
      (stabilityQuotientFactor hφ).obj ((stabilityQuotientMap hφ).obj I₂) := hobj
  refine (stabilityRel_iff hΔ _ _).mpr ⟨hobj', fun {y} u ↦ ?_⟩
  obtain ⟨z, v, hv⟩ := hpath u
  refine ⟨z, v, ?_⟩
  have h1 := map_obj_liftEnd_comp hπ hΔ I₁ (u.comp v)
  have h2 := map_obj_liftEnd_comp hπ hΔ I₂ ((Path.cast hobj' rfl u).comp v)
  rw [← h1, ← h2]
  exact congrArg (stabilityQuotientMap hφ).obj hv

private lemma wab_stabilityQuotient_card_lt {V : Type u} [Quiver.{v} V] [Finite V]
    {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W} (hφ : φ.IsRightResolver)
    {I₁ I₂ : V} (hne : I₁ ≠ I₂) (hrel : StabilityRel hφ I₁ I₂) :
    Nat.card (StabilityQuotient hφ) < Nat.card V := by
  let π := stabilityQuotientMap hφ
  have hπ := stabilityQuotientMap_isRightResolver hφ
  have hfinQ : Finite (StabilityQuotient hφ) := Finite.of_surjective π.obj hπ.obj_surjective
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (StabilityQuotient hφ)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle := Fintype.card_le_of_surjective π.obj hπ.obj_surjective
  by_contra hge
  have hcard : Fintype.card V = Fintype.card (StabilityQuotient hφ) := by omega
  have hinj := ((Fintype.bijective_iff_surjective_and_card π.obj).mpr
    ⟨hπ.obj_surjective, hcard⟩).1
  exact hne (hinj (stabilityQuotientMap_obj_eq_of_stabilityRel hφ hrel))

private lemma wab_stabilityQuotient_finiteHom {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] {W : Type u₁} [Quiver.{v₁} W] {φ : V ⥤q W}
    (hφ : φ.IsRightResolver) (a b : StabilityQuotient hφ) : Finite (a ⟶ b) := by
  let π := stabilityQuotientMap hφ
  have hπ := stabilityQuotientMap_isRightResolver hφ
  obtain ⟨I, rfl⟩ := hπ.obj_surjective a
  have hfinStar : Finite (Star I) := inferInstance
  have hstarQ : Finite (Star (π.obj I)) :=
    Finite.of_equiv (Star I) (_root_.Equiv.ofBijective (π.star I) (hπ.star_bijective I))
  exact Finite.of_injective (fun f : π.obj I ⟶ b ↦ (⟨b, f⟩ : Star (π.obj I)))
    (fun _ _ h ↦ by cases h; rfl)

private lemma wabBF_step {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (hWAB : IsWeaklyAlmostBunchy V)
    (ih : ∀ (Q : Type u) [Quiver.{0} Q] [Finite Q] [∀ a b : Q, Finite (a ⟶ b)],
      Nat.card Q < Nat.card V → IsStronglyConnected Q → IsWeaklyAlmostBunchy Q →
      IsSynchronizingFactor (BunchyFactor Q) Q) :
    IsSynchronizingFactor (BunchyFactor V) V := by
  by_cases hB : IsBunchy V
  · exact (BunchyFactor.equivSelfOfIsBunchy hB).symm.isSynchronizingFactor
  · obtain ⟨φ, hφ, I₁, I₂, hne, hrel⟩ := wabStab hV hWAB hB
    let Q := StabilityQuotient hφ
    let π := stabilityQuotientMap hφ
    have hπ := stabilityQuotientMap_isRightResolver hφ
    have hfinQ : Finite Q := Finite.of_surjective π.obj hπ.obj_surjective
    have hhomQ : ∀ a b : Q, Finite (a ⟶ b) := wab_stabilityQuotient_finiteHom hφ
    have hcardQ : Nat.card Q < Nat.card V := wab_stabilityQuotient_card_lt hφ hne hrel
    have hSCQ : IsStronglyConnected Q := hπ.isStronglyConnected hV
    have hWABQ : IsWeaklyAlmostBunchy Q := wabRRClose hWAB hπ
    have hBQ : IsSynchronizingFactor (BunchyFactor Q) Q := ih Q hcardQ hSCQ hWABQ
    have hQV : IsSynchronizingFactor Q V :=
      (isSynchronizingFactor_iff Q V).mpr ⟨π, hπ, stabilityQuotientMap_isSynchronizing hφ⟩
    obtain ⟨ψ, hψ, hsψ⟩ := (isSynchronizingFactor_iff (BunchyFactor Q) V).mp (hBQ.trans hQV)
    obtain ⟨Δ, Θ, hΔ, hΘ, hcomp⟩ := (BunchyFactor.isBunchy Q).factor_through_bunchyFactor hψ
    have hsΔ := ((isSynchronizing_comp_iff hΔ hΘ).mp (hcomp ▸ hsψ)).1
    exact (isSynchronizingFactor_iff (BunchyFactor V) V).mpr ⟨Δ, hΔ, hsΔ⟩

private lemma wabBF_quiverZero (n : ℕ) :
    ∀ (V : Type u) [Quiver.{0} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)],
      Nat.card V = n → IsStronglyConnected V → IsWeaklyAlmostBunchy V →
      IsSynchronizingFactor (BunchyFactor V) V := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ _ hm hV hWAB
    subst hm
    exact wabBF_step hV hWAB fun Q _ _ _ hcardQ ↦ ih (Nat.card Q) hcardQ Q rfl

/-- **Bunchy Factor Conjecture for weakly almost bunchy quivers (`wabBF`)**: for every finite
strongly connected weakly almost bunchy quiver `V`, `BunchyFactor V` is a synchronizing factor
of `V`. -/
theorem wabBF {V : Type u} [Quiver.{v} V] [Finite V] [∀ a b : V, Finite (a ⟶ b)]
    (hV : IsStronglyConnected V) (hWAB : IsWeaklyAlmostBunchy V) :
    IsSynchronizingFactor (BunchyFactor V) V :=
  wabBF_step hV hWAB fun Q _ _ _ _ ↦ wabBF_quiverZero (Nat.card Q) Q rfl

/-- **O'Brien–Gormley (`O(G)`) conjecture for weakly almost bunchy quivers**: every finite
strongly connected weakly almost bunchy quiver `V` admits a unique `≤_S`-minimal synchronizing
factor up to quiver isomorphism. -/
theorem wab_unique_minimal_sync_factor {V : Type u} [Quiver.{v} V] [Finite V]
    [∀ a b : V, Finite (a ⟶ b)] (hV : IsStronglyConnected V) (hWAB : IsWeaklyAlmostBunchy V) :
    ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
      IsMinimalSyncFactor O V ∧
        ∀ (O' : Type 0) [Quiver.{0} O'] [Finite O'] [∀ a b : O', Finite (a ⟶ b)],
          IsMinimalSyncFactor O' V → Nonempty (Quiver.Equiv O' O) := by
  obtain ⟨O, instQO, instFO, instFHO, hOmin, _⟩ :=
    exists_minimalSyncFactor_le (wabBF hV hWAB)
  have hBunchy_of_min :
      ∀ (H : Type 0) [Quiver.{0} H] [Finite H] [∀ a b : H, Finite (a ⟶ b)],
        IsMinimalSyncFactor H V → IsBunchy H := by
    intro H _ _ _ hHmin
    obtain ⟨hHV, hH_min⟩ := (isMinimalSyncFactor_iff H V).mp hHmin
    obtain ⟨φ, hφ, _⟩ := (isSynchronizingFactor_iff H V).mp hHV
    have hHSC : IsStronglyConnected H := hφ.isStronglyConnected hV
    have hHWAB : IsWeaklyAlmostBunchy H := wabRRClose hWAB hφ
    by_contra hnB
    obtain ⟨ψ, hψ, I₁, I₂, hne, hrel⟩ := wabStab hHSC hHWAB hnB
    let Q := StabilityQuotient hψ
    let π := stabilityQuotientMap hψ
    have hπ := stabilityQuotientMap_isRightResolver hψ
    have hfinQ : Finite Q := Finite.of_surjective π.obj hπ.obj_surjective
    have hhomQ : ∀ a b : Q, Finite (a ⟶ b) := wab_stabilityQuotient_finiteHom hψ
    have hSQH : IsSynchronizingFactor Q H :=
      (isSynchronizingFactor_iff Q H).mpr ⟨π, hπ, stabilityQuotientMap_isSynchronizing hψ⟩
    obtain ⟨e⟩ := hH_min Q (hSQH.trans hHV) hSQH
    have hcard_eq : Nat.card Q = Nat.card H := Nat.card_congr e.objEquiv
    have hcard_lt : Nat.card Q < Nat.card H := wab_stabilityQuotient_card_lt hψ hne hrel
    omega
  refine ⟨O, instQO, instFO, instFHO, hOmin, fun O' _ _ _ hO'min ↦ ?_⟩
  obtain ⟨hOV, hO_min⟩ := (isMinimalSyncFactor_iff O V).mp hOmin
  obtain ⟨hO'V, hO'_min⟩ := (isMinimalSyncFactor_iff O' V).mp hO'min
  exact unique_minimal_sync_bunchy_factor hO'V (hBunchy_of_min O' hO'min)
    (fun W _ _ _ _ hWV hWO' ↦ hO'_min W hWV hWO') hOV (hBunchy_of_min O hOmin)
    (fun W _ _ _ _ hWV hWO ↦ hO_min W hWV hWO)

end WabClosureAndConjectures

section ConcreteWitness

/-- Five-vertex strongly connected quiver separating weak almost bunchiness from almost
bunchiness and bunchiness: `a₁ → b₁, b₂, b₃`, `a₂ → b₁, b₁, b₂`, `b₁ → a₁`, `b₂ → a₂`,
`b₃ → a₁`. -/
inductive WabWitnessVertex : Type
  | a₁
  | a₂
  | b₁
  | b₂
  | b₃
  deriving DecidableEq

/-- Arrow family of `WabWitnessVertex`. -/
@[expose] def WabWitnessHom : WabWitnessVertex → WabWitnessVertex → Type
  | .a₁, .b₁ => Unit
  | .a₁, .b₂ => Unit
  | .a₁, .b₃ => Unit
  | .a₂, .b₁ => Bool
  | .a₂, .b₂ => Unit
  | .b₁, .a₁ => Unit
  | .b₂, .a₂ => Unit
  | .b₃, .a₁ => Unit
  | _, _ => _root_.Empty

instance instQuiverWabWitnessVertex : Quiver.{0} WabWitnessVertex where
  Hom := WabWitnessHom

private def wabWitnessEquivFin : WabWitnessVertex ≃ Fin 5 where
  toFun
    | .a₁ => 0
    | .a₂ => 1
    | .b₁ => 2
    | .b₂ => 3
    | .b₃ => 4
  invFun
    | 0 => .a₁
    | 1 => .a₂
    | 2 => .b₁
    | 3 => .b₂
    | 4 => .b₃
  left_inv v := by cases v <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega

instance instFiniteWabWitnessVertex : Finite WabWitnessVertex :=
  Finite.of_equiv (Fin 5) wabWitnessEquivFin.symm

instance instFiniteHomWabWitnessVertex (a b : WabWitnessVertex) : Finite (a ⟶ b) := by
  change Finite (WabWitnessHom a b)
  cases a <;> cases b <;> dsimp [WabWitnessHom] <;> exact Finite.of_fintype _

/-- `WabWitnessVertex` is strongly connected. -/
theorem isStronglyConnected_wabWitnessVertex : IsStronglyConnected WabWitnessVertex := by
  have to_a₁ : ∀ u : WabWitnessVertex, Nonempty (Path u .a₁) := fun u ↦ by
    cases u with
    | a₁ => exact ⟨Path.nil⟩
    | a₂ => exact ⟨(Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₂) (b := .b₁) false).cons
        (() : WabWitnessVertex.b₁ ⟶ .a₁)⟩
    | b₁ => exact ⟨Quiver.Hom.toPath (V := WabWitnessVertex) (a := .b₁) (b := .a₁) ()⟩
    | b₂ => exact ⟨((Quiver.Hom.toPath (V := WabWitnessVertex) (a := .b₂) (b := .a₂) ()).comp
        (Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₂) (b := .b₁) false)).comp
        (Quiver.Hom.toPath (V := WabWitnessVertex) (a := .b₁) (b := .a₁) ())⟩
    | b₃ => exact ⟨Quiver.Hom.toPath (V := WabWitnessVertex) (a := .b₃) (b := .a₁) ()⟩
  have from_a₁ : ∀ v : WabWitnessVertex, Nonempty (Path .a₁ v) := fun v ↦ by
    cases v with
    | a₁ => exact ⟨Path.nil⟩
    | a₂ => exact ⟨(Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₁) (b := .b₂) ()).cons
        (() : WabWitnessVertex.b₂ ⟶ .a₂)⟩
    | b₁ => exact ⟨Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₁) (b := .b₁) ()⟩
    | b₂ => exact ⟨Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₁) (b := .b₂) ()⟩
    | b₃ => exact ⟨Quiver.Hom.toPath (V := WabWitnessVertex) (a := .a₁) (b := .b₃) ()⟩
  intro u v
  obtain ⟨p₁⟩ := to_a₁ u
  obtain ⟨p₂⟩ := from_a₁ v
  exact ⟨p₁.comp p₂⟩

private inductive WabBaseVertex : Type
  | A
  | B
  deriving DecidableEq

private inductive WabBaseHom : WabBaseVertex → WabBaseVertex → Type
  | ab₀ : WabBaseHom .A .B
  | ab₁ : WabBaseHom .A .B
  | ab₂ : WabBaseHom .A .B
  | ba : WabBaseHom .B .A
  deriving DecidableEq

private instance instQuiverWabBaseVertex : Quiver.{0} WabBaseVertex where
  Hom := WabBaseHom

private instance instFiniteWabBaseVertex : Finite WabBaseVertex :=
  Finite.of_equiv Bool
    ⟨fun b ↦ if b then .B else .A,
     fun | .A => false | .B => true,
     fun b ↦ by cases b <;> rfl,
     fun v ↦ by cases v <;> rfl⟩

private noncomputable def wabBaseHomABEquivFin :
    (WabBaseVertex.A ⟶ WabBaseVertex.B) ≃ Fin 3 where
  toFun
    | .ab₀ => 0
    | .ab₁ => 1
    | .ab₂ => 2
  invFun
    | 0 => .ab₀
    | 1 => .ab₁
    | 2 => .ab₂
  left_inv f := by cases f <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega

private noncomputable def wabBaseAAEquivEmpty :
    (WabBaseVertex.A ⟶ WabBaseVertex.A) ≃ _root_.Empty where
  toFun f := by cases f
  invFun e := e.elim
  left_inv f := by cases f
  right_inv e := e.elim

private noncomputable def wabBaseBBEquivEmpty :
    (WabBaseVertex.B ⟶ WabBaseVertex.B) ≃ _root_.Empty where
  toFun f := by cases f
  invFun e := e.elim
  left_inv f := by cases f
  right_inv e := e.elim

private instance instFiniteHomWabBaseVertex (a b : WabBaseVertex) : Finite (a ⟶ b) := by
  cases a <;> cases b
  · exact Finite.of_equiv _root_.Empty wabBaseAAEquivEmpty.symm
  · exact Finite.of_equiv (Fin 3) wabBaseHomABEquivFin.symm
  · have : Subsingleton (WabBaseVertex.B ⟶ .A) := ⟨fun f g ↦ by cases f; cases g; rfl⟩
    exact Finite.of_subsingleton
  · exact Finite.of_equiv _root_.Empty wabBaseBBEquivEmpty.symm

private noncomputable def wabWitnessProj : WabWitnessVertex ⥤q WabBaseVertex where
  obj
    | .a₁ => .A
    | .a₂ => .A
    | .b₁ => .B
    | .b₂ => .B
    | .b₃ => .B
  map {u v} e := match u, v, e with
    | .a₁, .b₁, () => WabBaseHom.ab₀
    | .a₁, .b₂, () => WabBaseHom.ab₁
    | .a₁, .b₃, () => WabBaseHom.ab₂
    | .a₂, .b₁, false => WabBaseHom.ab₀
    | .a₂, .b₁, true => WabBaseHom.ab₁
    | .a₂, .b₂, () => WabBaseHom.ab₂
    | .b₁, .a₁, () => WabBaseHom.ba
    | .b₂, .a₂, () => WabBaseHom.ba
    | .b₃, .a₁, () => WabBaseHom.ba

private lemma wabWitnessProj_isRightResolver : wabWitnessProj.IsRightResolver := by
  rw [Prefunctor.isRightResolver_iff]
  refine ⟨fun | .A => ⟨.a₁, rfl⟩ | .B => ⟨.b₁, rfl⟩, fun u ↦ ?_⟩
  cases u with
  | a₁ =>
    let inv : Star WabBaseVertex.A → Star WabWitnessVertex.a₁ := fun s ↦ match s.1, s.2 with
      | .B, .ab₀ => ⟨.b₁, ()⟩
      | .B, .ab₁ => ⟨.b₂, ()⟩
      | .B, .ab₂ => ⟨.b₃, ()⟩
      | .A, f => nomatch f
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨v, f⟩
      cases v <;> first | exact f.elim | rfl
    · rintro ⟨x, g⟩
      cases x with
      | A => cases g
      | B => cases g <;> rfl
  | a₂ =>
    let inv : Star WabBaseVertex.A → Star WabWitnessVertex.a₂ := fun s ↦ match s.1, s.2 with
      | .B, .ab₀ => ⟨.b₁, false⟩
      | .B, .ab₁ => ⟨.b₁, true⟩
      | .B, .ab₂ => ⟨.b₂, ()⟩
      | .A, f => nomatch f
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨v, f⟩
      cases v with
      | b₁ => cases f <;> rfl
      | b₂ => rfl
      | _ => exact f.elim
    · rintro ⟨x, g⟩
      cases x with
      | A => cases g
      | B => cases g <;> rfl
  | b₁ =>
    let inv : Star WabBaseVertex.B → Star WabWitnessVertex.b₁ := fun s ↦ match s.1, s.2 with
      | .A, .ba => ⟨.a₁, ()⟩
      | .B, f => nomatch f
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨v, f⟩; cases v <;> first | exact f.elim | rfl
    · rintro ⟨x, g⟩; cases x with | A => cases g; rfl | B => cases g
  | b₂ =>
    let inv : Star WabBaseVertex.B → Star WabWitnessVertex.b₂ := fun s ↦ match s.1, s.2 with
      | .A, .ba => ⟨.a₂, ()⟩
      | .B, f => nomatch f
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨v, f⟩; cases v <;> first | exact f.elim | rfl
    · rintro ⟨x, g⟩; cases x with | A => cases g; rfl | B => cases g
  | b₃ =>
    let inv : Star WabBaseVertex.B → Star WabWitnessVertex.b₃ := fun s ↦ match s.1, s.2 with
      | .A, .ba => ⟨.a₁, ()⟩
      | .B, f => nomatch f
    refine Function.bijective_iff_has_inverse.mpr ⟨inv, ?_, ?_⟩
    · rintro ⟨v, f⟩; cases v <;> first | exact f.elim | rfl
    · rintro ⟨x, g⟩; cases x with | A => cases g; rfl | B => cases g

private lemma minimalResolvingPrefunctor_wabBase_isIso :
    (minimalResolvingPrefunctor WabBaseVertex).IsIso := by
  have hres := minimalResolvingPrefunctor_isRightResolver WabBaseVertex
  refine hres.isIso_of_obj_bijective ⟨?_, hres.obj_surjective⟩
  have hA : Star WabBaseVertex.A ≃ Fin 3 :=
    { toFun := fun s ↦ match s.1, s.2 with
        | .B, .ab₀ => 0
        | .B, .ab₁ => 1
        | .B, .ab₂ => 2
        | .A, f => nomatch f
      invFun := fun k ↦ ⟨.B, wabBaseHomABEquivFin.symm k⟩
      left_inv := fun ⟨x, f⟩ ↦ by cases x with | A => cases f | B => cases f <;> rfl
      right_inv := fun k ↦ by rcases k with ⟨_ | _ | _ | n, hn⟩ <;> first | rfl | omega }
  have hB : Star WabBaseVertex.B ≃ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨.A, .ba⟩
      left_inv := fun ⟨x, f⟩ ↦ by cases x with | A => cases f; rfl | B => cases f
      right_inv := fun _ ↦ rfl }
  have cA : Nat.card (Star WabBaseVertex.A) = 3 := by
    rw [Nat.card_congr hA, Nat.card_fin]
  have cB : Nat.card (Star WabBaseVertex.B) = 1 := by
    rw [Nat.card_congr hB, Nat.card_eq_fintype_card, Fintype.card_unit]
  intro x y hxy
  let π := minimalResolvingPrefunctor WabBaseVertex
  have hstar : Nat.card (Star x) = Nat.card (Star y) := by
    have h1 := Nat.card_congr (_root_.Equiv.ofBijective (π.star x) (hres.star_bijective x))
    have h2 := Nat.card_congr (_root_.Equiv.ofBijective (π.star y) (hres.star_bijective y))
    have hπeq : π.obj x = π.obj y := hxy
    rw [h1, h2, hπeq]
  cases x <;> cases y <;> first | rfl | omega

private noncomputable def wabWitnessFactorEquiv :
    Quiver.Equiv (MinimalResolvingFactor WabWitnessVertex) WabBaseVertex :=
  (MinimalResolvingFactor.equivOfFactor wabWitnessProj_isRightResolver).trans
    minimalResolvingPrefunctor_wabBase_isIso.equiv.symm

private lemma wabWitnessFactorEquiv_obj (u : WabWitnessVertex) :
    wabWitnessFactorEquiv.objEquiv (minimalResolvingMap WabWitnessVertex u) =
      wabWitnessProj.obj u := by
  dsimp [wabWitnessFactorEquiv]
  rw [MinimalResolvingFactor.equivOfFactor_objEquiv_minimalResolvingMap
    wabWitnessProj_isRightResolver u]
  have hmap : minimalResolvingPrefunctor_wabBase_isIso.equiv.objEquiv (wabWitnessProj.obj u) =
      minimalResolvingMap WabBaseVertex (wabWitnessProj.obj u) :=
    (congrArg (fun f : WabBaseVertex ⥤q _ ↦ f.obj (wabWitnessProj.obj u))
      minimalResolvingPrefunctor_wabBase_isIso.equiv_toPrefunctor).trans
      (minimalResolvingPrefunctor_obj WabBaseVertex (wabWitnessProj.obj u))
  rw [← hmap]
  exact minimalResolvingPrefunctor_wabBase_isIso.equiv.objEquiv.symm_apply_apply _

private lemma wabWitness_minimalResolvingMap_b₁_b₂ :
    minimalResolvingMap WabWitnessVertex .b₁ = minimalResolvingMap WabWitnessVertex .b₂ :=
  wabWitnessFactorEquiv.objEquiv.injective
    ((wabWitnessFactorEquiv_obj .b₁).trans (wabWitnessFactorEquiv_obj .b₂).symm)

private lemma wabWitness_fiber_a₁_b₁ :
    minimalResolvingMap WabWitnessVertex ⁻¹' {minimalResolvingMap WabWitnessVertex .b₁} ∩
      followerSet WabWitnessVertex.a₁ = {.b₁, .b₂, .b₃} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_followerSet_iff,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨_, ⟨f⟩⟩
    cases x <;> first | exact f.elim | simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨rfl, ⟨()⟩⟩
    · exact ⟨wabWitnessFactorEquiv.objEquiv.injective
        ((wabWitnessFactorEquiv_obj .b₂).trans (wabWitnessFactorEquiv_obj .b₁).symm), ⟨()⟩⟩
    · exact ⟨wabWitnessFactorEquiv.objEquiv.injective
        ((wabWitnessFactorEquiv_obj .b₃).trans (wabWitnessFactorEquiv_obj .b₁).symm), ⟨()⟩⟩

private lemma wabWitness_fiber_a₂_b₁ :
    minimalResolvingMap WabWitnessVertex ⁻¹' {minimalResolvingMap WabWitnessVertex .b₁} ∩
      followerSet WabWitnessVertex.a₂ = {.b₁, .b₂} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_followerSet_iff,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨_, ⟨f⟩⟩
    cases x <;> first | exact f.elim | simp
  · rintro (rfl | rfl)
    · exact ⟨rfl, ⟨false⟩⟩
    · exact ⟨wabWitnessFactorEquiv.objEquiv.injective
        ((wabWitnessFactorEquiv_obj .b₂).trans (wabWitnessFactorEquiv_obj .b₁).symm), ⟨()⟩⟩

/-- `WabWitnessVertex` is not bunchy: `a₁` has distinct followers `b₁ ≠ b₂` projecting to the
same vertex of `MinimalResolvingFactor WabWitnessVertex`. -/
theorem not_isBunchy_wabWitnessVertex : ¬ IsBunchy WabWitnessVertex := by
  intro hB
  have hinj := (isBunchy_iff_injOn_followerSet WabWitnessVertex).mp hB .a₁
  have h1 : WabWitnessVertex.b₁ ∈ followerSet WabWitnessVertex.a₁ :=
    (mem_followerSet_iff _ _).mpr ⟨()⟩
  have h2 : WabWitnessVertex.b₂ ∈ followerSet WabWitnessVertex.a₁ :=
    (mem_followerSet_iff _ _).mpr ⟨()⟩
  have heq : WabWitnessVertex.b₁ = WabWitnessVertex.b₂ :=
    hinj h1 h2 wabWitness_minimalResolvingMap_b₁_b₂
  cases heq

/-- `WabWitnessVertex` is not almost bunchy: both `a₁` and `a₂` lie in the `A`-fiber and have at
least `2` distinct followers in the `B`-fiber. -/
theorem not_isAlmostBunchy_wabWitnessVertex : ¬ IsAlmostBunchy WabWitnessVertex := by
  intro hAB
  let I := minimalResolvingMap WabWitnessVertex .a₁
  let J := minimalResolvingMap WabWitnessVertex .b₁
  have ha₂ : minimalResolvingMap WabWitnessVertex .a₂ = I :=
    wabWitnessFactorEquiv.objEquiv.injective
      ((wabWitnessFactorEquiv_obj .a₂).trans (wabWitnessFactorEquiv_obj .a₁).symm)
  have hc₁ : (minimalResolvingMap WabWitnessVertex ⁻¹' {J} ∩
      followerSet WabWitnessVertex.a₁).ncard = 3 := by
    rw [wabWitness_fiber_a₁_b₁]
    have hdisj : WabWitnessVertex.b₁ ∉ ({.b₂, .b₃} : Set WabWitnessVertex) := by simp
    have hne : WabWitnessVertex.b₂ ≠ .b₃ := by decide
    rw [Set.ncard_insert_of_notMem hdisj (Set.toFinite _), Set.ncard_pair hne]
  have hc₂ : (minimalResolvingMap WabWitnessVertex ⁻¹' {J} ∩
      followerSet WabWitnessVertex.a₂).ncard = 2 := by
    rw [wabWitness_fiber_a₂_b₁]
    exact Set.ncard_pair (by decide)
  have heq : WabWitnessVertex.a₁ = .a₂ :=
    (isAlmostBunchy_iff WabWitnessVertex).mp hAB I J .a₁ .a₂ rfl ha₂ (by omega) (by omega)
  cases heq

/-- `WabWitnessVertex` is weakly almost bunchy: `(A, B)` is the unique pair in
`MinimalResolvingFactor WabWitnessVertex` with arrow multiplicity `≥ 2` (namely `3`), and `a₁`
is the unique vertex in its preimage attaining `3` distinct followers in the `B`-fiber. -/
theorem isWeaklyAlmostBunchy_wabWitnessVertex : IsWeaklyAlmostBunchy WabWitnessVertex := by
  rw [isWeaklyAlmostBunchy_iff]
  intro I J hcard I₁' I₂' hI₁' hI₂' hc₁ hc₂
  obtain ⟨x, rfl⟩ := minimalResolvingMap_surjective WabWitnessVertex I
  obtain ⟨y, rfl⟩ := minimalResolvingMap_surjective WabWitnessVertex J
  have hhom : Nat.card (minimalResolvingMap WabWitnessVertex x ⟶
      minimalResolvingMap WabWitnessVertex y) =
      Nat.card (wabWitnessProj.obj x ⟶ wabWitnessProj.obj y) := by
    rw [← wabWitnessFactorEquiv_obj x, ← wabWitnessFactorEquiv_obj y]
    exact Nat.card_congr wabWitnessFactorEquiv.homEquiv
  rw [hhom] at hcard hc₁ hc₂
  have hbase : wabWitnessProj.obj x = .A ∧ wabWitnessProj.obj y = .B := by
    cases hx : wabWitnessProj.obj x <;> cases hy : wabWitnessProj.obj y <;>
      rw [hx, hy] at hcard
    · have h0 : Nat.card (WabBaseVertex.A ⟶ .A) = 0 := by
        rw [Nat.card_congr wabBaseAAEquivEmpty, Nat.card_eq_fintype_card, Fintype.card_empty]
      omega
    · exact ⟨rfl, rfl⟩
    · have : Nonempty (WabBaseVertex.B ⟶ .A) := ⟨.ba⟩
      have : Subsingleton (WabBaseVertex.B ⟶ .A) := ⟨fun f g ↦ by cases f; cases g; rfl⟩
      have := Nat.card_unique (α := WabBaseVertex.B ⟶ .A)
      omega
    · have h0 : Nat.card (WabBaseVertex.B ⟶ .B) = 0 := by
        rw [Nat.card_congr wabBaseBBEquivEmpty, Nat.card_eq_fintype_card, Fintype.card_empty]
      omega
  have hcard3 : Nat.card (wabWitnessProj.obj x ⟶ wabWitnessProj.obj y) = 3 := by
    rw [hbase.1, hbase.2, Nat.card_congr wabBaseHomABEquivFin, Nat.card_fin]
  rw [hcard3] at hc₁ hc₂
  have hJ_eq : minimalResolvingMap WabWitnessVertex y =
      minimalResolvingMap WabWitnessVertex .b₁ :=
    wabWitnessFactorEquiv.objEquiv.injective
      ((wabWitnessFactorEquiv_obj y).trans (hbase.2.trans (wabWitnessFactorEquiv_obj .b₁).symm))
  have hI₁_A : wabWitnessProj.obj I₁' = .A := by
    rw [← wabWitnessFactorEquiv_obj I₁', hI₁', wabWitnessFactorEquiv_obj x, hbase.1]
  have hI₂_A : wabWitnessProj.obj I₂' = .A := by
    rw [← wabWitnessFactorEquiv_obj I₂', hI₂', wabWitnessFactorEquiv_obj x, hbase.1]
  have hcard_a₂ : (minimalResolvingMap WabWitnessVertex ⁻¹'
      {minimalResolvingMap WabWitnessVertex .b₁} ∩
        followerSet WabWitnessVertex.a₂).ncard = 2 := by
    rw [wabWitness_fiber_a₂_b₁]
    exact Set.ncard_pair (by decide)
  have hI₁_eq : I₁' = .a₁ := by
    cases I₁' <;> simp only [wabWitnessProj] at hI₁_A
    · rfl
    · rw [hJ_eq, hcard_a₂] at hc₁; omega
    all_goals cases hI₁_A
  have hI₂_eq : I₂' = .a₁ := by
    cases I₂' <;> simp only [wabWitnessProj] at hI₂_A
    · rfl
    · rw [hJ_eq, hcard_a₂] at hc₂; omega
    all_goals cases hI₂_A
  exact hI₁_eq.trans hI₂_eq.symm

/-- Application of `wabBF`: `BunchyFactor WabWitnessVertex` is a synchronizing factor of
`WabWitnessVertex`. -/
theorem isSynchronizingFactor_bunchyFactor_wabWitnessVertex :
    IsSynchronizingFactor (BunchyFactor WabWitnessVertex) WabWitnessVertex :=
  wabBF isStronglyConnected_wabWitnessVertex isWeaklyAlmostBunchy_wabWitnessVertex

/-- Application of `wab_unique_minimal_sync_factor`: `WabWitnessVertex` admits a unique
`≤_S`-minimal synchronizing factor up to quiver isomorphism. -/
theorem wabWitness_unique_minimal_sync :
    ∃ (O : Type 0) (_ : Quiver.{0} O) (_ : Finite O) (_ : ∀ a b : O, Finite (a ⟶ b)),
      IsMinimalSyncFactor O WabWitnessVertex ∧
        ∀ (O' : Type 0) [Quiver.{0} O'] [Finite O'] [∀ a b : O', Finite (a ⟶ b)],
          IsMinimalSyncFactor O' WabWitnessVertex → Nonempty (Quiver.Equiv O' O) :=
  wab_unique_minimal_sync_factor isStronglyConnected_wabWitnessVertex
    isWeaklyAlmostBunchy_wabWitnessVertex

end ConcreteWitness

end Papers.arxiv_2209_06304
