module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Ó Conghaile, "Cohomology in Constraint
   Satisfaction and Structure Isomorphism", lipics-mfcs-2022-75, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.75. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_75.Defs
public import Papers.lipics_mfcs_2022_75.PresheafGames
import Mathlib.Data.Fintype.Card

/-!
# Cohomological Algorithms for CSP and Structure Isomorphism (Section 4)

Formalization of Section 4 of Adam Ó Conghaile,
*Cohomology in Constraint Satisfaction and Structure Isomorphism*
(LIPIcs MFCS 2022, Article 75, `doi:10.4230/LIPIcs.MFCS.2022.75`).

## Main results

* `Papers.«lipics-mfcs-2022-75».zGlobalSection_iff_inter_eq`: Čech `0`-cocycle pairwise
  intersection compatibility characterization of `ℤ`-linear global sections (Section 4.2).
* `Papers.«lipics-mfcs-2022-75».ZGlobalSection.sum_eq_one_of_single` and
  `Papers.«lipics-mfcs-2022-75».ZGlobalSection.sum_eval_restrict`: unit-sum and linear-averaging
  compatibility lemmas for `ℤ`-linear global sections.
* `Papers.«lipics-mfcs-2022-75».cohomConsistencyFixpoint_hasGlobalSection_iff` and
  `Papers.«lipics-mfcs-2022-75».cohomWLFixpoint_hasGlobalSection_iff`: preservation of global
  sections by `overline{𝒮}^ℤ` and `overline{overline{𝒮}}^ℤ` (Sections 4.3.1–4.3.2).
* `Papers.«lipics-mfcs-2022-75».CohomKConsistent.trans` (Proposition 5): transitivity of
  cohomological `k`-consistency (`A →_k^ℤ B → B →_k^ℤ C → A →_k^ℤ C`).
* `Papers.«lipics-mfcs-2022-75».CohomKWLEquiv.refl`, `CohomKWLEquiv.symm`:
  reflexivity and symmetry of `≡_k^ℤ` (refining `≡_k`).
* `Papers.«lipics-mfcs-2022-75».CohomKWLEquiv.to_cohomKConsistent` (Observation 7):
  `A ≡_k^ℤ B → A →_k^ℤ B ∧ B →_k^ℤ A`.
-/

public section

universe u v w w' w''

open CategoryTheory FirstOrder Language Opposite

namespace Papers.lipics_mfcs_2022_75

private theorem bijective_of_injective_of_natCard_eq' {A : Type w} {B : Type w'}
    [Finite A] [Finite B] (hcard : Nat.card A = Nat.card B) {f : A → B}
    (hinj : Function.Injective f) : Function.Bijective f := by
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  have hfc : Fintype.card A = Fintype.card B := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  exact (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hfc⟩

/-! ### `ℤ`-linear global sections and Čech `0`-cocycle properties (Section 4.2) -/

section ZGlobalSections

variable {A : Type u} {k : ℕ} {F : (SubsetsLE A k)ᵒᵖ ⥤ Type w} {S : Subpresheaf F}

/-- Pairwise intersection compatibility holds for every `ℤ`-linear global section. -/
theorem ZGlobalSection.inter_eq (r : ZGlobalSection S) (U V : SubsetsLE A k) :
    (r.val U).mapDomain (S.restrictMap (U.inter_le_left V)) =
      (r.val V).mapDomain (S.restrictMap (U.inter_le_right V)) := by
  rw [r.compat (U.inter_le_left V), r.compat (U.inter_le_right V)]

/-- Čech `0`-cocycle characterization (Section 4.2): a family `val` of `ℤ`-linear combinations over
`A^{\le k}` is a `ℤ`-linear global section iff it agrees on all pairwise intersections `U ∩ V`. -/
theorem zGlobalSection_iff_inter_eq (val : ∀ U : SubsetsLE A k, S.sections U →₀ ℤ) :
    (∀ {U' U : SubsetsLE A k} (h : U' ≤ U), (val U).mapDomain (S.restrictMap h) = val U') ↔
      ∀ U V : SubsetsLE A k,
        (val U).mapDomain (S.restrictMap (U.inter_le_left V)) =
          (val V).mapDomain (S.restrictMap (U.inter_le_right V)) := by
  constructor
  · intro hcompat U V
    rw [hcompat (U.inter_le_left V), hcompat (U.inter_le_right V)]
  · intro hinter U' U h
    have hUV : U.inter U' = U' := SubsetsLE.ext (by
      rw [SubsetsLE.carrier_inter]
      exact Set.inter_eq_right.2 (SubsetsLE.le_iff.1 h))
    have heq := hinter U U'
    have hright : (val U').mapDomain (S.restrictMap (U.inter_le_right U')) =
        (val U').mapDomain (S.restrictMap (le_of_eq hUV)) := rfl
    rw [hright] at heq
    have hinv : S.restrictMap (le_of_eq hUV.symm) ∘ S.restrictMap (le_of_eq hUV) = _root_.id := by
      funext x
      apply Subtype.ext
      rw [Function.comp_apply, Subpresheaf.restrictMap_coe, Subpresheaf.restrictMap_coe]
      have hcomp := types_congr_hom
        (F.map_comp (homOfLE (le_of_eq hUV)).op (homOfLE (le_of_eq hUV.symm)).op).symm x.1
      rw [types_comp_apply] at hcomp
      rw [hcomp]
      change F.map (𝟙 (op U')) x.1 = x.1
      simp
    have hleft : S.restrictMap (le_of_eq hUV.symm) ∘ S.restrictMap (U.inter_le_left U') =
        S.restrictMap h := by
      funext x
      apply Subtype.ext
      rw [Function.comp_apply, Subpresheaf.restrictMap_coe, Subpresheaf.restrictMap_coe,
        Subpresheaf.restrictMap_coe]
      have hcomp := types_congr_hom
        (F.map_comp (homOfLE (U.inter_le_left U')).op (homOfLE (le_of_eq hUV.symm)).op).symm x.1
      rw [types_comp_apply] at hcomp
      exact hcomp
    calc
      (val U).mapDomain (S.restrictMap h)
          = (val U).mapDomain (S.restrictMap (le_of_eq hUV.symm) ∘
              S.restrictMap (U.inter_le_left U')) := by rw [hleft]
      _ = ((val U).mapDomain (S.restrictMap (U.inter_le_left U'))).mapDomain
            (S.restrictMap (le_of_eq hUV.symm)) := Finsupp.mapDomain_comp
      _ = ((val U').mapDomain (S.restrictMap (le_of_eq hUV))).mapDomain
            (S.restrictMap (le_of_eq hUV.symm)) := by rw [heq]
      _ = (val U').mapDomain (S.restrictMap (le_of_eq hUV.symm) ∘
            S.restrictMap (le_of_eq hUV)) := (Finsupp.mapDomain_comp).symm
      _ = val U' := by rw [hinv, Finsupp.mapDomain_id]

/-- Linear averaging over `r.val U'` agrees with pulling back to `r.val U` along `U' ≤ U`. -/
theorem ZGlobalSection.sum_eval_restrict {P : Type u} [Preorder P] {G : Pᵒᵖ ⥤ Type w}
    {T : Subpresheaf G} (r : ZGlobalSection T) {U' U : P} (h : U' ≤ U)
    {M : Type*} [AddCommGroup M] (g : T.sections U' → M) :
    ((r.val U').sum fun s α ↦ α • g s) =
      (r.val U).sum fun s α ↦ α • g (T.restrictMap h s) := by
  rw [← r.compat h]
  let f : T.sections U' → ℤ →+ M := fun s ↦
    { toFun := fun α ↦ α • g s
      map_zero' := zero_zsmul _
      map_add' := fun a b ↦ add_zsmul (g s) a b }
  exact Finsupp.sum_mapDomain_index_addMonoidHom f

/-- If a `ℤ`-linear global section `r` extends a single local section `s₀` at `C` (`r_C = 1 · s₀`),
then the sum of coefficients of `r_U` equals `1` for every context `U ∈ A^{\le k}`. -/
theorem ZGlobalSection.sum_eq_one_of_single (r : ZGlobalSection S) {C : SubsetsLE A k}
    {s₀ : S.sections C} (hC : r.val C = Finsupp.single s₀ 1) (U : SubsetsLE A k) :
    (r.val U).sum (fun _ α ↦ α) = 1 := by
  have hleC : SubsetsLE.empty ≤ C := SubsetsLE.bot_eq_empty ▸ bot_le
  have hleU : SubsetsLE.empty ≤ U := SubsetsLE.bot_eq_empty ▸ bot_le
  have hbot : r.val SubsetsLE.empty = Finsupp.single (S.restrictMap hleC s₀) 1 := by
    rw [← r.compat hleC, hC, Finsupp.mapDomain_single]
  have h1 : ((r.val SubsetsLE.empty).sum fun _ α ↦ α) =
      (r.val U).sum fun _ α ↦ α := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using
      r.sum_eval_restrict hleU (fun _ ↦ (1 : ℤ))
  rw [← h1, hbot, Finsupp.sum_single_index]
  rfl

end ZGlobalSections

/-! ### Cohomological `k`-consistency: fixpoint properties and Proposition 5 (Section 4.3.1) -/

section CohomConsistency

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
  [L.Structure A] [L.Structure B] [L.Structure C] {k : ℕ}

/-- Witness characterization of `A →_k^ℤ B`: existence of a non-empty subpresheaf of `ℋ_k(A, B)`
whose sections satisfy both `Forth` and `ZExt`. -/
theorem cohomKConsistent_iff_exists_subpresheaf :
    CohomKConsistent L k A B ↔
      ∃ S : Subpresheaf (localHomPresheaf L A B k),
        S.Nonempty ∧ ∀ U s, s ∈ S.sections U → Forth S s ∧ ZExt S s := by
  rw [cohomKConsistent_iff]
  constructor
  · intro h
    exact ⟨cohomConsistencyFixpoint ⊤, h, cohomConsistencyFixpoint_props ⊤⟩
  · rintro ⟨S, hne, hS⟩
    exact Subpresheaf.nonempty_of_le (le_cohomConsistencyFixpoint le_top hS) hne

/-- Section 4.3.1: `overline{𝒮}^ℤ` has a global section if and only if `𝒮` has a global section. -/
theorem cohomConsistencyFixpoint_hasGlobalSection_iff
    (S : Subpresheaf (localHomPresheaf L A B k)) :
    (cohomConsistencyFixpoint S).HasGlobalSection ↔ S.HasGlobalSection := by
  rw [Subpresheaf.hasGlobalSection_iff, Subpresheaf.hasGlobalSection_iff]
  constructor
  · rintro ⟨η⟩
    let s := globalSectionEquiv _ η
    have hle := Subpresheaf.le_iff.1 (cohomConsistencyFixpoint_le S)
    refine ⟨S.mkGlobalSection (fun U ↦ ⟨(s.1 U).1, hle U (s.1 U).2⟩) fun {U' U} h ↦ ?_⟩
    have hcompat := congrArg Subtype.val (s.2 h)
    rwa [(cohomConsistencyFixpoint S).toFunctor_map_val h] at hcompat
  · rintro ⟨η⟩
    let s := globalSectionEquiv _ η
    have hres_s : ∀ {U' U : SubsetsLE A k} (h : U' ≤ U),
        (localHomPresheaf L A B k).map (homOfLE h).op (s.1 U).1 = (s.1 U').1 := fun h ↦ by
      have hcompat := congrArg Subtype.val (s.2 h)
      rwa [S.toFunctor_map_val h] at hcompat
    let T : Subpresheaf (localHomPresheaf L A B k) :=
      { sections := fun U ↦ {(s.1 U).1}
        down_closed := fun {U' U} h {t} ht ↦ by
          rcases Set.mem_singleton_iff.1 ht with rfl
          exact Set.mem_singleton_iff.2 (hres_s h) }
    have hTS : T ≤ S := Subpresheaf.le_iff.2 fun U t ht ↦ by
      rcases Set.mem_singleton_iff.1 ht with rfl
      exact (s.1 U).2
    have hT : ∀ U t, t ∈ T.sections U → Forth T t ∧ ZExt T t := by
      intro U t ht
      rcases Set.mem_singleton_iff.1 ht with rfl
      refine ⟨forth_iff.2 fun hU a ↦ ⟨(s.1 (U.insert a hU)).1, Set.mem_singleton _,
          hres_s (U.le_insert a hU)⟩,
        zExt_iff.2 ⟨Set.mem_singleton _,
        { val := fun V ↦ Finsupp.single ⟨(s.1 V).1, Set.mem_singleton _⟩ 1
          compat := fun {U' V} h ↦ by
            rw [Finsupp.mapDomain_single]
            congr 1
            apply Subtype.ext
            rw [Subpresheaf.restrictMap_coe]
            exact hres_s h }, rfl⟩⟩
    have hle := Subpresheaf.le_iff.1 (le_cohomConsistencyFixpoint hTS hT)
    exact ⟨(cohomConsistencyFixpoint S).mkGlobalSection
      (fun U ↦ ⟨(s.1 U).1, hle U (Set.mem_singleton _)⟩) fun {U' U} h ↦ hres_s h⟩

/-- Soundness of cohomological `k`-consistency: `A → B` implies `A →_k^ℤ B`. -/
theorem cohomKConsistent_of_hom (h : Nonempty (A →[L] B)) : CohomKConsistent L k A B := by
  rcases h with ⟨f⟩
  have hgs : (⊤ : Subpresheaf (localHomPresheaf L A B k)).HasGlobalSection :=
    Subpresheaf.hasGlobalSection_iff.2
      ⟨(⊤ : Subpresheaf (localHomPresheaf L A B k)).mkGlobalSection
        (fun U ↦ ⟨PartialHom.ofHom f U.carrier, trivial⟩)
        fun {U' U} h ↦ by
          rw [localHomPresheaf_map]
          exact PartialHom.restrict_ofHom f _⟩
  rcases Subpresheaf.hasGlobalSection_iff.1
      ((cohomConsistencyFixpoint_hasGlobalSection_iff ⊤).2 hgs) with ⟨η⟩
  exact cohomKConsistent_iff.2 (Subpresheaf.nonempty_iff.2
    ⟨SubsetsLE.empty, (η.app (op SubsetsLE.empty) PUnit.unit).1,
      (η.app (op SubsetsLE.empty) PUnit.unit).2⟩)

/-- Cohomological `k`-consistency refines `k`-consistency (`A →_k^ℤ B → A →_k B`). -/
theorem CohomKConsistent.to_kConsistent (h : CohomKConsistent L k A B) : KConsistent L k A B := by
  rcases cohomKConsistent_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  exact kConsistent_iff.2 ⟨S, hne, fun U s hs ↦ (hS U s hs).1⟩

/-- Monotonicity of cohomological `k`-consistency: if `k' ≤ k` and `A →_k^ℤ B`, then
`A →_{k'}^ℤ B`. -/
theorem cohomKConsistent_mono {k' : ℕ} (hkk : k' ≤ k) (h : CohomKConsistent L k A B) :
    CohomKConsistent L k' A B := by
  rcases cohomKConsistent_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let S' : Subpresheaf (localHomPresheaf L A B k') :=
    { sections := fun U ↦ S.sections (U.castLE hkk)
      down_closed := fun {U' U} h _ hs ↦ by
        have hle : U'.castLE hkk ≤ U.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 h)
        exact S.down_closed hle hs }
  have hbot : (SubsetsLE.empty : SubsetsLE A k').castLE hkk ≤ U₀ := by
    rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE, SubsetsLE.carrier_empty]
    exact Set.empty_subset _
  refine cohomKConsistent_iff_exists_subpresheaf.2
    ⟨S', Subpresheaf.nonempty_iff.2
      ⟨SubsetsLE.empty, (localHomPresheaf L A B k).map (homOfLE hbot).op s₀,
        S.down_closed hbot hs₀⟩,
      fun U s hs ↦ ?_⟩
  rcases hS (U.castLE hkk) s hs with ⟨hforth, hZ⟩
  rcases zExt_iff.1 hZ with ⟨_, r, hr⟩
  let castSec (V : SubsetsLE A k') (x : S.sections (V.castLE hkk)) :
      S'.sections V := ⟨x.1, x.2⟩
  refine ⟨forth_iff.2 fun hU a ↦ ?_, zExt_iff.2 ⟨hs,
    { val := fun V ↦ (r.val (V.castLE hkk)).mapDomain (castSec V)
      compat := fun {V' V} hle ↦ by
        have hle' : V'.castLE hkk ≤ V.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 hle)
        rw [← Finsupp.mapDomain_comp]
        have hcomp : S'.restrictMap hle ∘ castSec V = castSec V' ∘ S.restrictMap hle' := by
          funext x
          apply Subtype.ext
          rw [Function.comp_apply, Function.comp_apply, Subpresheaf.restrictMap_coe,
            Subpresheaf.restrictMap_coe]
          rfl
        rw [hcomp, Finsupp.mapDomain_comp, r.compat hle'] }, by
      dsimp only
      rw [hr, Finsupp.mapDomain_single]⟩⟩
  have hU' : (U.castLE hkk).carrier.ncard < k := lt_of_lt_of_le hU hkk
  rcases forth_iff.1 hforth hU' a with ⟨s', hs', hres⟩
  have hdom : (U.insert a hU).castLE hkk = (U.castLE hkk).insert a hU' := by
    ext x
    simp
  have hle : (U.insert a hU).castLE hkk ≤ (U.castLE hkk).insert a hU' := hdom.le
  have hsub : (U.insert a hU).carrier ⊆ ((U.castLE hkk).insert a hU').carrier :=
    SubsetsLE.le_iff.1 hle
  have hmem : s'.restrict hsub ∈ S.sections ((U.insert a hU).castLE hkk) := S.down_closed hle hs'
  refine ⟨s'.restrict hsub, hmem, ?_⟩
  rw [PartialHom.restrict_comp]
  exact hres

/-- Composition of subpresheaves `𝒯 ⊆ ℋ_k(B, C)` and `𝒮 ⊆ ℋ_k(A, B)`. -/
def compLocalHomSubpresheaf (T : Subpresheaf (localHomPresheaf L B C k))
    (S : Subpresheaf (localHomPresheaf L A B k)) :
    Subpresheaf (localHomPresheaf L A C k) where
  sections U :=
    { u | ∃ (s : PartialHom L A B U.carrier) (_ : s ∈ S.sections U)
            (t : PartialHom L B C s.imageSubsetsLE.carrier) (_ : t ∈ T.sections s.imageSubsetsLE),
            t.comp s (by rw [PartialHom.carrier_imageSubsetsLE]) = u }
  down_closed {U' U} h {u} hu := by
    rcases hu with ⟨s, hs, t, ht, rfl⟩
    let hIm := s.imageSubsetsLE_restrict_le h
    refine ⟨s.restrict (SubsetsLE.le_iff.1 h), S.down_closed h hs,
      t.restrict (SubsetsLE.le_iff.1 hIm), T.down_closed hIm ht, ?_⟩
    exact (PartialHom.restrict_comp_eq (SubsetsLE.le_iff.1 h) (SubsetsLE.le_iff.1 hIm) t s _ _).symm

/-- Proposition 5: Cohomological `k`-consistency is transitive:
`A →_k^ℤ B` and `B →_k^ℤ C` imply `A →_k^ℤ C`. -/
theorem CohomKConsistent.trans (hAB : CohomKConsistent L k A B) (hBC : CohomKConsistent L k B C) :
    CohomKConsistent L k A C := by
  classical
  rcases cohomKConsistent_iff_exists_subpresheaf.1 hAB with ⟨S, hneS, hS⟩
  rcases cohomKConsistent_iff_exists_subpresheaf.1 hBC with ⟨T, hneT, hT⟩
  rcases Subpresheaf.nonempty_iff.1 hneS with ⟨U₀, s₀, hs₀⟩
  rcases Subpresheaf.nonempty_iff.1 hneT with ⟨V₀, t₀, ht₀⟩
  let TS := compLocalHomSubpresheaf T S
  refine cohomKConsistent_iff_exists_subpresheaf.2 ⟨TS, ?_, ?_⟩
  · -- Non-emptiness at `∅`
    have hbotS : SubsetsLE.empty ≤ U₀ := SubsetsLE.bot_eq_empty ▸ bot_le
    let sε : PartialHom L A B SubsetsLE.empty.carrier :=
      (s₀ : PartialHom L A B U₀.carrier).restrict (SubsetsLE.le_iff.1 hbotS)
    have hs_bot : sε ∈ S.sections SubsetsLE.empty := S.down_closed hbotS hs₀
    have him_bot : sε.imageSubsetsLE = SubsetsLE.empty := by
      ext b
      simp only [PartialHom.carrier_imageSubsetsLE, SubsetsLE.carrier_empty, Set.mem_range,
        Set.mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact (SubsetsLE.not_mem_empty x.2).elim
    have hbotT : sε.imageSubsetsLE ≤ V₀ := by
      rw [him_bot]
      exact SubsetsLE.bot_eq_empty ▸ bot_le
    let tε : PartialHom L B C sε.imageSubsetsLE.carrier :=
      (t₀ : PartialHom L B C V₀.carrier).restrict (SubsetsLE.le_iff.1 hbotT)
    have ht_bot : tε ∈ T.sections sε.imageSubsetsLE := T.down_closed hbotT ht₀
    exact Subpresheaf.nonempty_iff.2 ⟨SubsetsLE.empty, _, ⟨sε, hs_bot, tε, ht_bot, rfl⟩⟩
  · intro U u hu
    rcases hu with ⟨s, hs, t, ht, rfl⟩
    constructor
    · -- Forth property for `t ∘ s`
      rw [forth_iff]
      intro hU a
      rcases forth_iff.1 (hS U s hs).1 hU a with ⟨s', hs', hres_s⟩
      let b : B := s' ⟨a, U.mem_insert_self a hU⟩
      by_cases hb : b ∈ s.imageSubsetsLE.carrier
      · have him_eq : s'.imageSubsetsLE = s.imageSubsetsLE := by
          apply le_antisymm
          · rw [SubsetsLE.le_iff, PartialHom.carrier_imageSubsetsLE]
            rintro y ⟨x, rfl⟩
            rcases (U.mem_insert_iff a hU).1 x.2 with hx | hxU
            · have hxb : s' x = b := congrArg s' (Subtype.ext hx)
              exact hxb.symm ▸ hb
            · have heq := congrFun (congrArg DFunLike.coe hres_s) ⟨x.1, hxU⟩
              rw [PartialHom.restrict_apply] at heq
              rw [PartialHom.carrier_imageSubsetsLE]
              exact ⟨⟨x.1, hxU⟩, heq.symm⟩
          · have hsub := s'.imageSubsetsLE_restrict_le (U.le_insert a hU)
            rwa [hres_s] at hsub
        have hle_im : s'.imageSubsetsLE ≤ s.imageSubsetsLE := le_of_eq him_eq
        have ht' : t.restrict (SubsetsLE.le_iff.1 hle_im) ∈ T.sections s'.imageSubsetsLE :=
          T.down_closed hle_im ht
        refine ⟨(t.restrict (SubsetsLE.le_iff.1 hle_im)).comp s'
            (by rw [PartialHom.carrier_imageSubsetsLE]),
          ⟨s', hs', t.restrict (SubsetsLE.le_iff.1 hle_im), ht', rfl⟩, ?_⟩
        apply DFunLike.ext
        intro x
        rw [PartialHom.restrict_apply, PartialHom.comp_apply, PartialHom.restrict_apply,
          PartialHom.comp_apply]
        have heq := congrFun (congrArg DFunLike.coe hres_s) x
        rw [PartialHom.restrict_apply] at heq
        congr 1
        exact Subtype.ext heq
      · have him_lt : s.imageSubsetsLE.carrier.ncard < k := by
          have : Finite U.carrier := U.finite.to_subtype
          rw [PartialHom.carrier_imageSubsetsLE]
          calc
            (Set.range s).ncard = (s '' Set.univ).ncard := by rw [Set.image_univ]
            _ ≤ (Set.univ : Set U.carrier).ncard := Set.ncard_image_le Set.finite_univ
            _ = Nat.card U.carrier := Set.ncard_univ U.carrier
            _ = U.carrier.ncard := (Set.ncard_def U.carrier).symm
            _ < k := hU
        rcases forth_iff.1 (hT s.imageSubsetsLE t ht).1 him_lt b with ⟨t', ht', hres_t⟩
        have him_eq : s'.imageSubsetsLE = s.imageSubsetsLE.insert b him_lt := by
          ext y
          simp only [PartialHom.carrier_imageSubsetsLE, SubsetsLE.carrier_insert, Set.mem_range]
          constructor
          · rintro ⟨x, rfl⟩
            rcases (U.mem_insert_iff a hU).1 x.2 with hx | hxU
            · exact Or.inl (congrArg s' (Subtype.ext hx))
            · have heq := congrFun (congrArg DFunLike.coe hres_s) ⟨x.1, hxU⟩
              rw [PartialHom.restrict_apply] at heq
              exact Or.inr ⟨⟨x.1, hxU⟩, heq.symm⟩
          · intro hy
            rcases hy with hy | ⟨x, rfl⟩
            · exact ⟨⟨a, U.mem_insert_self a hU⟩, hy.symm⟩
            · have heq := congrFun (congrArg DFunLike.coe hres_s) x
              rw [PartialHom.restrict_apply] at heq
              exact ⟨⟨x.1, U.mem_insert_of_mem a hU x.2⟩, heq⟩
        have hle_im : s'.imageSubsetsLE ≤ s.imageSubsetsLE.insert b him_lt := le_of_eq him_eq
        have ht'' : t'.restrict (SubsetsLE.le_iff.1 hle_im) ∈ T.sections s'.imageSubsetsLE :=
          T.down_closed hle_im ht'
        refine ⟨(t'.restrict (SubsetsLE.le_iff.1 hle_im)).comp s'
            (by rw [PartialHom.carrier_imageSubsetsLE]),
          ⟨s', hs', t'.restrict (SubsetsLE.le_iff.1 hle_im), ht'', rfl⟩, ?_⟩
        apply DFunLike.ext
        intro x
        rw [PartialHom.restrict_apply, PartialHom.comp_apply, PartialHom.restrict_apply,
          PartialHom.comp_apply]
        have heq := congrFun (congrArg DFunLike.coe hres_s) x
        rw [PartialHom.restrict_apply] at heq
        have hteq := congrFun (congrArg DFunLike.coe hres_t)
          ⟨s x, by rw [PartialHom.carrier_imageSubsetsLE]; exact ⟨x, rfl⟩⟩
        rw [PartialHom.restrict_apply] at hteq
        have harg : (⟨s' ⟨x.1, U.le_insert a hU x.2⟩,
            SubsetsLE.le_iff.1 hle_im (by rw [PartialHom.carrier_imageSubsetsLE]; exact ⟨_, rfl⟩)⟩ :
              (s.imageSubsetsLE.insert b him_lt).carrier) =
            ⟨s x, s.imageSubsetsLE.le_insert b him_lt
              (by rw [PartialHom.carrier_imageSubsetsLE]; exact ⟨x, rfl⟩)⟩ := Subtype.ext heq
        rw [harg]
        exact hteq
    · -- `ℤ`-extendability for `t ∘ s` via bilinear `Finsupp.sum`
      rcases zExt_iff.1 (hS U s hs).2 with ⟨_, r, hr⟩
      rcases zExt_iff.1 (hT s.imageSubsetsLE t ht).2 with ⟨_, p, hp⟩
      let mkComp (V : SubsetsLE A k) (s₁ : S.sections V)
          (t₁ : T.sections (S.homVal s₁).imageSubsetsLE) : TS.sections V :=
        ⟨(T.homVal t₁).comp (S.homVal s₁) (by rw [PartialHom.carrier_imageSubsetsLE]),
          ⟨S.homVal s₁, s₁.2, T.homVal t₁, t₁.2, rfl⟩⟩
      let qVal (V : SubsetsLE A k) : TS.sections V →₀ ℤ :=
        (r.val V).sum fun s₁ α ↦
          (p.val (S.homVal s₁).imageSubsetsLE).sum fun t₁ β ↦
            Finsupp.single (mkComp V s₁ t₁) (α * β)
      have hcompat : ∀ {U' V : SubsetsLE A k} (h : U' ≤ V),
          (qVal V).mapDomain (TS.restrictMap h) = qVal U' := by
        intro U' V h
        dsimp only [qVal]
        change (Finsupp.mapDomain.addMonoidHom (TS.restrictMap h))
          ((r.val V).sum fun s₁ α ↦
            (p.val (S.homVal s₁).imageSubsetsLE).sum fun t₁ β ↦
              Finsupp.single (mkComp V s₁ t₁) (α * β)) = _
        rw [map_finsuppSum]
        have hstep1 :
            ((r.val V).sum fun s₁ α ↦
              Finsupp.mapDomain.addMonoidHom (TS.restrictMap h)
                ((p.val (S.homVal s₁).imageSubsetsLE).sum fun t₁ β ↦
                  Finsupp.single (mkComp V s₁ t₁) (α * β))) =
            (r.val V).sum fun s₁ α ↦
              (p.val (S.homVal (S.restrictMap h s₁)).imageSubsetsLE).sum
                fun t' β ↦ Finsupp.single (mkComp U' (S.restrictMap h s₁) t') (α * β) := by
          refine Finsupp.sum_congr fun s₁ _ ↦ ?_
          rw [map_finsuppSum]
          have hIm : (S.homVal (S.restrictMap h s₁)).imageSubsetsLE ≤
              (S.homVal s₁).imageSubsetsLE := by
            rw [S.homVal_restrictMap h s₁]
            exact (S.homVal s₁).imageSubsetsLE_restrict_le h
          rw [← p.compat hIm]
          let innerHom :
              T.sections (S.homVal (S.restrictMap h s₁)).imageSubsetsLE →
              ℤ →+ (TS.sections U' →₀ ℤ) := fun t' ↦
            { toFun := fun β ↦ Finsupp.single (mkComp U' (S.restrictMap h s₁) t') (r.val V s₁ * β)
              map_zero' := by rw [mul_zero, Finsupp.single_zero]
              map_add' := fun β₁ β₂ ↦ by rw [mul_add, Finsupp.single_add] }
          have hinner := Finsupp.sum_mapDomain_index_addMonoidHom
            (f := T.restrictMap hIm) (s := p.val (S.homVal s₁).imageSubsetsLE) innerHom
          change _ = (Finsupp.mapDomain (T.restrictMap hIm)
            (p.val (S.homVal s₁).imageSubsetsLE)).sum fun t' β ↦ innerHom t' β
          rw [hinner]
          refine Finsupp.sum_congr fun t₁ _ ↦ ?_
          rw [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
          congr 1
          apply Subtype.ext
          rw [Subpresheaf.restrictMap_coe, localHomPresheaf_map]
          exact DFunLike.ext (F := PartialHom L A C U'.carrier) _ _ fun x ↦ by
            simp only [mkComp, PartialHom.restrict_apply, PartialHom.comp_apply,
              S.homVal_restrictMap, T.homVal_restrictMap]
        rw [hstep1, ← r.compat h]
        let outerHom : S.sections U' → ℤ →+ (TS.sections U' →₀ ℤ) := fun s' ↦
          { toFun := fun α ↦
              (p.val (S.homVal s').imageSubsetsLE).sum fun t' β ↦
                Finsupp.single (mkComp U' s' t') (α * β)
            map_zero' := by
              rw [Finsupp.sum]
              simp_rw [zero_mul, Finsupp.single_zero]
              exact Finset.sum_const_zero
            map_add' := fun α₁ α₂ ↦ by
              simp_rw [add_mul, Finsupp.single_add]
              exact Finsupp.sum_add }
        exact (Finsupp.sum_mapDomain_index_addMonoidHom outerHom).symm
      refine zExt_iff.2 ⟨⟨s, hs, t, ht, rfl⟩, ⟨qVal, hcompat⟩, ?_⟩
      dsimp only [qVal]
      rw [hr, Finsupp.sum_single_index (by
        rw [Finsupp.sum]
        simp_rw [zero_mul, Finsupp.single_zero]
        exact Finset.sum_const_zero)]
      change ((p.val s.imageSubsetsLE).sum fun t₁ β ↦
        Finsupp.single (mkComp U ⟨s, _⟩ t₁) (1 * β)) = _
      rw [hp, Finsupp.sum_single_index (by rw [mul_zero, Finsupp.single_zero]), one_mul]
      rfl

end CohomConsistency

/-! ### Cohomological `k`-Weisfeiler–Leman and Observation 7 (Section 4.3.2) -/

section CohomWL

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
  [L.Structure A] [L.Structure B] [L.Structure C] {k : ℕ}

/-- Witness characterization of `A ≡_k^ℤ B`: existence of a non-empty subpresheaf of `ℐ_k(A, B)`
whose sections satisfy both `BijForth` and `ZBext`. -/
theorem cohomKWLEquiv_iff_exists_subpresheaf :
    CohomKWLEquiv L k A B ↔
      ∃ S : Subpresheaf (localIsoPresheaf L A B k),
        S.Nonempty ∧ ∀ U s, s ∈ S.sections U → BijForth S s ∧ ZBext S s := by
  rw [cohomKWLEquiv_iff]
  constructor
  · intro h
    exact ⟨cohomWLFixpoint ⊤, h, cohomWLFixpoint_props ⊤⟩
  · rintro ⟨S, hne, hS⟩
    exact Subpresheaf.nonempty_of_le (le_cohomWLFixpoint le_top hS) hne

/-- Section 4.3.2: when `2 ≤ k` and `A, B` are finite with `|A| = |B|`, `overline{overline{𝒮}}^ℤ`
has a global section if and only if `𝒮` has a global section. -/
theorem cohomWLFixpoint_hasGlobalSection_iff [Finite A] [Finite B]
    (hcard : Nat.card A = Nat.card B) (hk : 2 ≤ k)
    (S : Subpresheaf (localIsoPresheaf L A B k)) :
    (cohomWLFixpoint S).HasGlobalSection ↔ S.HasGlobalSection := by
  rw [Subpresheaf.hasGlobalSection_iff, Subpresheaf.hasGlobalSection_iff]
  constructor
  · rintro ⟨η⟩
    let s := globalSectionEquiv _ η
    have hle := Subpresheaf.le_iff.1 (cohomWLFixpoint_le S)
    refine ⟨S.mkGlobalSection (fun U ↦ ⟨(s.1 U).1, hle U (s.1 U).2⟩) fun {U' U} h ↦ ?_⟩
    have hcompat := congrArg Subtype.val (s.2 h)
    rwa [(cohomWLFixpoint S).toFunctor_map_val h] at hcompat
  · rintro ⟨η⟩
    have hk1 : 1 ≤ k := le_trans (by decide) hk
    let s := globalSectionEquiv _ η
    let sec (U : SubsetsLE A k) : PartialIso L A B U.carrier := (s.1 U).1
    have hres_s : ∀ {U' U : SubsetsLE A k} (h : U' ≤ U),
        (sec U).restrict (SubsetsLE.le_iff.1 h) = sec U' := fun h ↦ by
      have hcompat := congrArg Subtype.val (s.2 h)
      rwa [S.toFunctor_map_val h] at hcompat
    let f : A → B := fun a ↦ sec (SubsetsLE.singleton a hk1) ⟨a, SubsetsLE.mem_singleton a hk1⟩
    have hcompat : ∀ (U : SubsetsLE A k) (x : U.carrier), sec U x = f x.1 := by
      intro U x
      have hle : SubsetsLE.singleton x.1 hk1 ≤ U := SubsetsLE.singleton_le_of_mem x.2 hk1
      have hval := congrFun (congrArg DFunLike.coe (hres_s hle))
        ⟨x.1, SubsetsLE.mem_singleton x.1 hk1⟩
      simpa only [PartialIso.restrict_apply] using hval
    have hinj : Function.Injective f := by
      intro a₁ a₂ hfa
      let U := SubsetsLE.pair a₁ a₂ hk
      have h1 := hcompat U ⟨a₁, SubsetsLE.mem_pair_left a₁ a₂ hk⟩
      have h2 := hcompat U ⟨a₂, SubsetsLE.mem_pair_right a₁ a₂ hk⟩
      exact congrArg (Subtype.val : U.carrier → A)
        ((sec U).injective (h1.trans (hfa.trans h2.symm)))
    let e : A ≃ B := Equiv.ofBijective f (bijective_of_injective_of_natCard_eq' hcard hinj)
    let T : Subpresheaf (localIsoPresheaf L A B k) :=
      { sections := fun U ↦ {sec U}
        down_closed := fun {U' U} h {t} ht ↦ by
          rcases Set.mem_singleton_iff.1 ht with rfl
          exact Set.mem_singleton_iff.2 (hres_s h) }
    have hTS : T ≤ S := Subpresheaf.le_iff.2 fun U t ht ↦ by
      rcases Set.mem_singleton_iff.1 ht with rfl
      exact (s.1 U).2
    let preimageSub (V : SubsetsLE B k) : SubsetsLE A k :=
      { carrier := e.symm '' V.carrier
        finite := V.finite.image e.symm
        ncard_le := (Set.ncard_image_le V.finite).trans V.ncard_le }
    have him_preimage : ∀ V : SubsetsLE B k, (sec (preimageSub V)).imageSubsetsLE = V := by
      intro V
      ext b
      simp only [PartialIso.carrier_imageSubsetsLE, Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        rw [hcompat]
        rcases x.2 with ⟨y, hyV, hxy⟩
        have he : f (e.symm y) = y := e.apply_symm_apply y
        simpa only [← hxy, he] using hyV
      · intro hbV
        refine ⟨⟨e.symm b, ⟨b, hbV, rfl⟩⟩, ?_⟩
        rw [hcompat]
        exact e.apply_symm_apply b
    let invSec (V : SubsetsLE B k) : PartialIso L B A V.carrier :=
      (sec (preimageSub V)).symmOnImage.castDom (congrArg SubsetsLE.carrier (him_preimage V))
    have hinv_apply : ∀ (V : SubsetsLE B k) (y : V.carrier), invSec V y = e.symm y.1 := by
      intro V y
      have hmem : e.symm y.1 ∈ (preimageSub V).carrier := ⟨y.1, y.2, rfl⟩
      have hfa : sec (preimageSub V) ⟨e.symm y.1, hmem⟩ = y.1 :=
        (hcompat (preimageSub V) ⟨e.symm y.1, hmem⟩).trans (e.apply_symm_apply y.1)
      have hy' : y.1 ∈ (sec (preimageSub V)).imageSubsetsLE.carrier := (him_preimage V).symm ▸ y.2
      have harg : (⟨y.1, (sec (preimageSub V)).carrier_imageSubsetsLE ▸ hy'⟩ :
          Set.range (sec (preimageSub V))) =
          ⟨sec (preimageSub V) ⟨e.symm y.1, hmem⟩, ⟨⟨e.symm y.1, hmem⟩, rfl⟩⟩ :=
        Subtype.ext hfa.symm
      dsimp only [invSec]
      rw [PartialIso.castDom_apply, PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply]
    have hinv_mem : ∀ V : SubsetsLE B k, invSec V ∈ T.inv.sections V := by
      intro V
      rw [Subpresheaf.mem_inv_iff]
      have hdom : (invSec V).imageSubsetsLE = preimageSub V := by
        ext a
        simp only [PartialIso.carrier_imageSubsetsLE, Set.mem_range]
        constructor
        · rintro ⟨y, rfl⟩
          rw [hinv_apply]
          exact ⟨y.1, y.2, rfl⟩
        · rintro ⟨b, hbV, rfl⟩
          exact ⟨⟨b, hbV⟩, hinv_apply V ⟨b, hbV⟩⟩
      have hsub : (invSec V).imageSubsetsLE ≤ preimageSub V := hdom.le
      have heq : (invSec V).symmOnImage =
          (sec (preimageSub V)).restrict (SubsetsLE.le_iff.1 hsub) := by
        apply DFunLike.ext
        intro x
        have hx : x.1 ∈ (preimageSub V).carrier := SubsetsLE.le_iff.1 hsub x.2
        have hfe : f x.1 ∈ V.carrier := by
          rcases hx with ⟨b, hbV, hbx⟩
          have h1 : f (e.symm b) = b := e.apply_symm_apply b
          simpa only [← hbx, h1] using hbV
        have h1 : invSec V ⟨f x.1, hfe⟩ = x.1 := by
          rw [hinv_apply]
          exact e.symm_apply_apply x.1
        have harg' : (⟨x.1, (invSec V).carrier_imageSubsetsLE ▸ x.2⟩ : Set.range (invSec V)) =
            ⟨invSec V ⟨f x.1, hfe⟩, ⟨⟨f x.1, hfe⟩, rfl⟩⟩ := Subtype.ext h1.symm
        rw [PartialIso.symmOnImage_apply, harg', PartialIso.symm_apply_apply,
          PartialIso.restrict_apply, hcompat]
      have hmem : (sec (preimageSub V)).restrict (SubsetsLE.le_iff.1 hsub) ∈
          T.sections (invSec V).imageSubsetsLE := T.down_closed hsub (Set.mem_singleton _)
      exact heq.symm ▸ hmem
    have hinv_compat : ∀ {V' V : SubsetsLE B k} (h : V' ≤ V),
        (invSec V).restrict (SubsetsLE.le_iff.1 h) = invSec V' := by
      intro V' V h
      apply DFunLike.ext
      intro y
      rw [PartialIso.restrict_apply, hinv_apply, hinv_apply]
    have hT : ∀ U t, t ∈ T.sections U → BijForth T t ∧ ZBext T t := by
      intro U t ht
      rcases Set.mem_singleton_iff.1 ht with rfl
      refine ⟨bijForth_iff.2 fun hU ↦ ⟨e, fun a ↦
          ⟨sec (U.insert a hU), Set.mem_singleton _, hres_s (U.le_insert a hU),
            hcompat (U.insert a hU) ⟨a, U.mem_insert_self a hU⟩⟩⟩,
        zBext_iff.2 ⟨zExt_iff.2 ⟨Set.mem_singleton _,
          { val := fun V ↦ Finsupp.single ⟨sec V, Set.mem_singleton _⟩ 1
            compat := fun {U' V} h ↦ by
              rw [Finsupp.mapDomain_single]
              congr 1
              apply Subtype.ext
              rw [Subpresheaf.restrictMap_coe]
              exact hres_s h },
          rfl⟩,
        zExt_iff.2 ⟨Subpresheaf.symmOnImage_mem_inv (S := T) (Set.mem_singleton _),
          { val := fun V ↦ Finsupp.single ⟨invSec V, hinv_mem V⟩ 1
            compat := fun {V' V} h ↦ by
              rw [Finsupp.mapDomain_single]
              congr 1
              apply Subtype.ext
              rw [Subpresheaf.restrictMap_coe]
              exact hinv_compat h }, ?_⟩⟩⟩
      dsimp only
      congr 1
      apply Subtype.ext
      change invSec (sec U).imageSubsetsLE = (sec U).symmOnImage
      apply DFunLike.ext
      intro y
      rw [hinv_apply]
      have hy_range : y.1 ∈ Set.range (sec U) := by
        rw [← (sec U).carrier_imageSubsetsLE]
        exact y.2
      rcases hy_range with ⟨x, hx⟩
      have harg : (⟨y.1, (sec U).carrier_imageSubsetsLE ▸ y.2⟩ : Set.range (sec U)) =
          ⟨sec U x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
      rw [PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply]
      have hfx : e x.1 = y.1 := (hcompat U x).symm.trans hx
      exact e.symm_apply_eq.2 hfx.symm
    have hle := Subpresheaf.le_iff.1 (le_cohomWLFixpoint hTS hT)
    exact ⟨(cohomWLFixpoint S).mkGlobalSection
      (fun U ↦ ⟨sec U, hle U (Set.mem_singleton _)⟩) fun {U' U} h ↦ hres_s h⟩

/-- Soundness of cohomological `k`-Weisfeiler–Leman: `A ≃[L] B` implies `A ≡_k^ℤ B`. -/
theorem cohomKWLEquiv_of_equiv (h : Nonempty (A ≃[L] B)) : CohomKWLEquiv L k A B := by
  rcases h with ⟨e⟩
  let T : Subpresheaf (localIsoPresheaf L A B k) :=
    { sections := fun U ↦ {PartialIso.ofEquiv e U.carrier}
      down_closed := fun h _ hs ↦ by
        rcases Set.mem_singleton_iff.1 hs with rfl
        rw [localIsoPresheaf_map, PartialIso.restrict_ofEquiv]
        exact Set.mem_singleton _ }
  have hinv_eq : ∀ (V : SubsetsLE B k),
      PartialIso.ofEquiv e.symm V.carrier ∈ T.inv.sections V := by
    intro V
    rw [Subpresheaf.mem_inv_iff]
    apply Set.mem_singleton_iff.2
    apply DFunLike.ext
    intro x
    have hx : x.1 ∈ Set.range (PartialIso.ofEquiv e.symm V.carrier) :=
      (PartialIso.ofEquiv e.symm V.carrier).carrier_imageSubsetsLE ▸ x.2
    rcases hx with ⟨y, hy⟩
    have harg : (⟨x.1, (PartialIso.ofEquiv e.symm V.carrier).carrier_imageSubsetsLE ▸ x.2⟩ :
        Set.range (PartialIso.ofEquiv e.symm V.carrier)) =
        ⟨PartialIso.ofEquiv e.symm V.carrier y, ⟨y, rfl⟩⟩ := Subtype.ext hy.symm
    rw [PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply, PartialIso.ofEquiv_apply]
    rw [PartialIso.ofEquiv_apply] at hy
    calc
      y.1 = e (e.symm y.1) := (e.apply_symm_apply y.1).symm
      _ = e x.1 := congrArg e hy
  refine cohomKWLEquiv_iff_exists_subpresheaf.2
    ⟨T, Subpresheaf.nonempty_iff.2
      ⟨SubsetsLE.empty, PartialIso.ofEquiv e SubsetsLE.empty.carrier, Set.mem_singleton _⟩,
      fun U s hs ↦ ?_⟩
  rcases Set.mem_singleton_iff.1 hs with rfl
  refine ⟨bijForth_iff.2 fun hU ↦ ⟨e.toEquiv, fun a ↦
      ⟨PartialIso.ofEquiv e (U.insert a hU).carrier, Set.mem_singleton _,
        PartialIso.restrict_ofEquiv e _, PartialIso.ofEquiv_apply e _ _⟩⟩,
    zBext_iff.2 ⟨zExt_iff.2 ⟨Set.mem_singleton _,
      { val := fun V ↦ Finsupp.single ⟨PartialIso.ofEquiv e V.carrier, Set.mem_singleton _⟩ 1
        compat := fun _ ↦ by
          rw [Finsupp.mapDomain_single]
          congr 1
          apply Subtype.ext
          rw [Subpresheaf.restrictMap_coe]
          exact PartialIso.restrict_ofEquiv e _ }, rfl⟩,
    zExt_iff.2 ⟨Subpresheaf.symmOnImage_mem_inv (S := T) (Set.mem_singleton _),
      { val := fun V ↦ Finsupp.single ⟨PartialIso.ofEquiv e.symm V.carrier, hinv_eq V⟩ 1
        compat := fun _ ↦ by
          rw [Finsupp.mapDomain_single]
          congr 1
          apply Subtype.ext
          rw [Subpresheaf.restrictMap_coe]
          exact PartialIso.restrict_ofEquiv e.symm _ }, ?_⟩⟩⟩
  dsimp only
  congr 1
  apply Subtype.ext
  change PartialIso.ofEquiv e.symm (PartialIso.ofEquiv e U.carrier).imageSubsetsLE.carrier =
    (PartialIso.ofEquiv e U.carrier).symmOnImage
  apply DFunLike.ext
  intro y
  have hy_range : y.1 ∈ Set.range (PartialIso.ofEquiv e U.carrier) := by
    rw [← (PartialIso.ofEquiv e U.carrier).carrier_imageSubsetsLE]
    exact y.2
  rcases hy_range with ⟨x, hx⟩
  have harg : (⟨y.1, (PartialIso.ofEquiv e U.carrier).carrier_imageSubsetsLE ▸ y.2⟩ :
      Set.range (PartialIso.ofEquiv e U.carrier)) =
      ⟨PartialIso.ofEquiv e U.carrier x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply, PartialIso.ofEquiv_apply]
  rw [PartialIso.ofEquiv_apply] at hx
  calc
    e.symm y.1 = e.symm (e x.1) := congrArg e.symm hx.symm
    _ = x.1 := e.symm_apply_apply x.1

end CohomWL

/-- Reflexivity of `≡_k^ℤ`. -/
theorem CohomKWLEquiv.refl (L : Language.{u, v}) (k : ℕ) (A : Type w) [L.Structure A] :
    CohomKWLEquiv L k A A :=
  cohomKWLEquiv_of_equiv ⟨FirstOrder.Language.Equiv.refl L A⟩

section CohomWL

variable {L : Language.{u, v}} {A : Type w} {B : Type w'} {C : Type w''}
  [L.Structure A] [L.Structure B] [L.Structure C] {k : ℕ}

/-- Cohomological `k`-Weisfeiler–Leman refines `k`-Weisfeiler–Leman (`A ≡_k^ℤ B → A ≡_k B`). -/
theorem CohomKWLEquiv.to_kWLEquiv (h : CohomKWLEquiv L k A B) : KWLEquiv L k A B := by
  rcases cohomKWLEquiv_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  exact kWLEquiv_iff.2 ⟨S, hne, fun U s hs ↦ (hS U s hs).1⟩

/-- Monotonicity of cohomological `k`-Weisfeiler–Leman: `k' ≤ k` and `A ≡_k^ℤ B` imply
`A ≡_{k'}^ℤ B`. -/
theorem cohomKWLEquiv_mono {k' : ℕ} (hkk : k' ≤ k) (h : CohomKWLEquiv L k A B) :
    CohomKWLEquiv L k' A B := by
  rcases cohomKWLEquiv_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let S' : Subpresheaf (localIsoPresheaf L A B k') :=
    { sections := fun U ↦ S.sections (U.castLE hkk)
      down_closed := fun {U' U} h _ hs ↦ by
        have hle : U'.castLE hkk ≤ U.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 h)
        exact S.down_closed hle hs }
  have hbot : (SubsetsLE.empty : SubsetsLE A k').castLE hkk ≤ U₀ := by
    rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE, SubsetsLE.carrier_empty]
    exact Set.empty_subset _
  refine cohomKWLEquiv_iff_exists_subpresheaf.2
    ⟨S', Subpresheaf.nonempty_iff.2
      ⟨SubsetsLE.empty, (localIsoPresheaf L A B k).map (homOfLE hbot).op s₀,
        S.down_closed hbot hs₀⟩,
      fun U s hs ↦ ?_⟩
  rcases hS (U.castLE hkk) s hs with ⟨hbij, hZB⟩
  rcases zBext_iff.1 hZB with ⟨hZ1, hZ2⟩
  rcases zExt_iff.1 hZ1 with ⟨_, r, hr⟩
  rcases zExt_iff.1 hZ2 with ⟨_, rinv, hrinv⟩
  have hinv_eq : ∀ (V : SubsetsLE B k') (t' : PartialIso L B A V.carrier),
      t' ∈ S'.inv.sections V ↔ t' ∈ S.inv.sections (V.castLE hkk) := by
    intro V t'
    let t'' : PartialIso L B A (V.castLE hkk).carrier := t'
    have h1 := Subpresheaf.mem_inv_iff S' (V := V) t'
    have h2 := Subpresheaf.mem_inv_iff S (V := V.castLE hkk) t''
    have h12 : t'.imageSubsetsLE.castLE hkk ≤ t''.imageSubsetsLE := by
      rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE,
        PartialIso.carrier_imageSubsetsLE, PartialIso.carrier_imageSubsetsLE]
      exact Set.Subset.rfl
    have h21 : t''.imageSubsetsLE ≤ t'.imageSubsetsLE.castLE hkk := by
      rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE,
        PartialIso.carrier_imageSubsetsLE, PartialIso.carrier_imageSubsetsLE]
      exact Set.Subset.rfl
    refine h1.trans (Iff.trans ?_ h2.symm)
    constructor
    · intro ht
      have hres := S.down_closed h21 ht
      let u : PartialIso L A B (t'.imageSubsetsLE.castLE hkk).carrier := t'.symmOnImage
      have heq : u.restrict (SubsetsLE.le_iff.1 h21) = t''.symmOnImage := by
        apply DFunLike.ext
        intro x
        rw [PartialIso.restrict_apply]
        exact (PartialIso.symmOnImage_apply t' ⟨x.1, SubsetsLE.le_iff.1 h21 x.2⟩).trans
          (PartialIso.symmOnImage_apply t'' x).symm
      exact heq ▸ hres
    · intro ht
      have hres := S.down_closed h12 ht
      have heq : t''.symmOnImage.restrict (SubsetsLE.le_iff.1 h12) = t'.symmOnImage := by
        apply DFunLike.ext
        intro x
        rw [PartialIso.restrict_apply, PartialIso.symmOnImage_apply]
        exact (PartialIso.symmOnImage_apply t' ⟨x.1, x.2⟩).symm
      exact heq ▸ hres
  let castSec (V : SubsetsLE A k') (x : S.sections (V.castLE hkk)) :
      S'.sections V := ⟨x.1, x.2⟩
  refine ⟨bijForth_iff.2 fun hU ↦ ?_, zBext_iff.2 ⟨zExt_iff.2 ⟨hs,
      { val := fun V ↦ (r.val (V.castLE hkk)).mapDomain (castSec V)
        compat := fun {V' V} hle ↦ by
          have hle' : V'.castLE hkk ≤ V.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 hle)
          rw [← Finsupp.mapDomain_comp]
          have hcomp : S'.restrictMap hle ∘ castSec V = castSec V' ∘ S.restrictMap hle' := by
            funext x
            apply Subtype.ext
            rw [Function.comp_apply, Function.comp_apply, Subpresheaf.restrictMap_coe,
              Subpresheaf.restrictMap_coe]
            rfl
          rw [hcomp, Finsupp.mapDomain_comp, r.compat hle'] }, by
        dsimp only
        rw [hr, Finsupp.mapDomain_single]⟩,
    zExt_iff.2 ⟨Subpresheaf.symmOnImage_mem_inv (S := S') hs,
      { val := fun V ↦ (rinv.val (V.castLE hkk)).mapDomain fun x ↦ ⟨x.1, (hinv_eq V x.1).2 x.2⟩
        compat := fun {V' V} hle ↦ by
          have hle' : V'.castLE hkk ≤ V.castLE hkk := SubsetsLE.le_iff.2 (SubsetsLE.le_iff.1 hle)
          rw [← Finsupp.mapDomain_comp]
          have hcomp :
              (S'.inv.restrictMap hle ∘ fun x : S.inv.sections (V.castLE hkk) ↦
                  (⟨x.1, (hinv_eq V x.1).2 x.2⟩ : S'.inv.sections V)) =
                (fun x : S.inv.sections (V'.castLE hkk) ↦
                  (⟨x.1, (hinv_eq V' x.1).2 x.2⟩ : S'.inv.sections V')) ∘
                  S.inv.restrictMap hle' := by
            funext x
            apply Subtype.ext
            rw [Function.comp_apply, Function.comp_apply, Subpresheaf.restrictMap_coe,
              Subpresheaf.restrictMap_coe]
            rfl
          rw [hcomp, Finsupp.mapDomain_comp, rinv.compat hle'] }, ?_⟩⟩⟩
  · have hU' : (U.castLE hkk).carrier.ncard < k := lt_of_lt_of_le hU hkk
    rcases bijForth_iff.1 hbij hU' with ⟨b, hb⟩
    refine ⟨b, fun a ↦ ?_⟩
    rcases hb a with ⟨s', hs', hres, ha⟩
    have hdom : (U.insert a hU).castLE hkk = (U.castLE hkk).insert a hU' := by
      ext x
      simp
    have hle : (U.insert a hU).castLE hkk ≤ (U.castLE hkk).insert a hU' := hdom.le
    have hsub : (U.insert a hU).carrier ⊆ ((U.castLE hkk).insert a hU').carrier :=
      SubsetsLE.le_iff.1 hle
    have hmem : s'.restrict hsub ∈ S.sections ((U.insert a hU).castLE hkk) := S.down_closed hle hs'
    refine ⟨s'.restrict hsub, hmem, ?_, ?_⟩
    · rw [PartialIso.restrict_comp]
      exact hres
    · rw [PartialIso.restrict_apply]
      exact ha
  · dsimp only
    let s' : PartialIso L A B U.carrier := s
    let s'' : PartialIso L A B (U.castLE hkk).carrier := s
    have hle : s'.imageSubsetsLE.castLE hkk ≤ s''.imageSubsetsLE := by
      rw [SubsetsLE.le_iff, SubsetsLE.carrier_castLE,
        PartialIso.carrier_imageSubsetsLE, PartialIso.carrier_imageSubsetsLE]
      exact Set.Subset.rfl
    rw [← rinv.compat hle, hrinv, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 1
    apply Subtype.ext
    rw [Subpresheaf.restrictMap_coe, localIsoPresheaf_map]
    have heq : s''.symmOnImage.restrict (SubsetsLE.le_iff.1 hle) = s'.symmOnImage := by
      apply DFunLike.ext
      intro y
      rw [PartialIso.restrict_apply, PartialIso.symmOnImage_apply]
      exact (PartialIso.symmOnImage_apply s' ⟨y.1, y.2⟩).symm
    exact heq

/-- Involution property `(𝒮⁻¹)⁻¹ = 𝒮` for subpresheaves of `ℐ_k(A, B)`. -/
theorem Subpresheaf.inv_inv (S : Subpresheaf (localIsoPresheaf L A B k)) :
    S.inv.inv = S := by
  ext U s
  let s' : PartialIso L A B U.carrier := s
  change s' ∈ S.inv.inv.sections U ↔ s' ∈ S.sections U
  rw [Subpresheaf.mem_inv_iff, Subpresheaf.mem_inv_iff]
  have hdom : s'.symmOnImage.imageSubsetsLE = U := s'.symmOnImage_imageSubsetsLE
  have hsub : s'.symmOnImage.imageSubsetsLE ≤ U := hdom.le
  have heq : s'.symmOnImage.symmOnImage = s'.restrict (SubsetsLE.le_iff.1 hsub) := by
    apply DFunLike.ext
    intro x
    have hxU : x.1 ∈ U.carrier := SubsetsLE.le_iff.1 hsub x.2
    have hmem' : s' ⟨x.1, hxU⟩ ∈ Set.range s' := ⟨⟨x.1, hxU⟩, rfl⟩
    have hy : s'.symmOnImage ⟨s' ⟨x.1, hxU⟩, s'.carrier_imageSubsetsLE.symm ▸ hmem'⟩ = x.1 := by
      rw [PartialIso.symmOnImage_apply]
      exact s'.symm_apply_apply ⟨x.1, hxU⟩
    have harg : (⟨x.1, s'.symmOnImage.carrier_imageSubsetsLE ▸ x.2⟩ : Set.range s'.symmOnImage) =
        ⟨s'.symmOnImage ⟨s' ⟨x.1, hxU⟩, s'.carrier_imageSubsetsLE.symm ▸ hmem'⟩,
          ⟨⟨s' ⟨x.1, hxU⟩, s'.carrier_imageSubsetsLE.symm ▸ hmem'⟩, rfl⟩⟩ :=
      Subtype.ext hy.symm
    rw [PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply, PartialIso.restrict_apply]
  constructor
  · intro h
    have hsub' : U ≤ s'.symmOnImage.imageSubsetsLE := hdom.symm.le
    have hres : s'.symmOnImage.symmOnImage.restrict (SubsetsLE.le_iff.1 hsub') ∈ S.sections U :=
      S.down_closed hsub' h
    have heq' : s'.symmOnImage.symmOnImage.restrict (SubsetsLE.le_iff.1 hsub') = s' := by
      rw [heq, PartialIso.restrict_comp, PartialIso.restrict_id]
    exact heq' ▸ hres
  · intro h
    have hres : s'.restrict (SubsetsLE.le_iff.1 hsub) ∈ S.sections s'.symmOnImage.imageSubsetsLE :=
      S.down_closed hsub h
    exact heq.symm ▸ hres

/-- Symmetry of `≡_k^ℤ` (`A ≡_k^ℤ B → B ≡_k^ℤ A`). -/
theorem CohomKWLEquiv.symm (h : CohomKWLEquiv L k A B) : CohomKWLEquiv L k B A := by
  rcases cohomKWLEquiv_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let s₀' : PartialIso L A B U₀.carrier := s₀
  refine cohomKWLEquiv_iff_exists_subpresheaf.2
    ⟨S.inv, Subpresheaf.nonempty_iff.2
      ⟨s₀'.imageSubsetsLE, s₀'.symmOnImage, Subpresheaf.symmOnImage_mem_inv hs₀⟩,
      fun V t ht ↦ ?_⟩
  let t' : PartialIso L B A V.carrier := t
  have hts : t'.symmOnImage ∈ S.sections t'.imageSubsetsLE :=
    (Subpresheaf.mem_inv_iff S t').1 ht
  rcases hS t'.imageSubsetsLE t'.symmOnImage hts with ⟨hbij, hZB⟩
  rcases zBext_iff.1 hZB with ⟨hZ1, hZ2⟩
  change BijForth S.inv t' ∧ ZBext S.inv t'
  constructor
  · -- `BijForth` for `t' ∈ S.inv`
    rw [bijForth_iff]
    intro hV
    have hlt : t'.imageSubsetsLE.carrier.ncard < k := by
      have : Finite V.carrier := V.finite.to_subtype
      rw [PartialIso.carrier_imageSubsetsLE]
      calc
        (Set.range t').ncard = (t' '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set V.carrier).ncard := Set.ncard_image_le Set.finite_univ
        _ = Nat.card V.carrier := Set.ncard_univ V.carrier
        _ = V.carrier.ncard := (Set.ncard_def V.carrier).symm
        _ < k := hV
    rcases bijForth_iff.1 hbij hlt with ⟨b, hb⟩
    refine ⟨b.symm, fun y ↦ ?_⟩
    rcases hb (b.symm y) with ⟨s', hs', hres, hby⟩
    have hy_val : s' ⟨b.symm y, t'.imageSubsetsLE.mem_insert_self _ hlt⟩ = y :=
      hby.trans (b.apply_symm_apply y)
    have him_eq : s'.imageSubsetsLE = V.insert y hV := by
      ext z
      simp only [PartialIso.carrier_imageSubsetsLE, SubsetsLE.carrier_insert, Set.mem_range]
      constructor
      · rintro ⟨x, rfl⟩
        rcases (t'.imageSubsetsLE.mem_insert_iff (b.symm y) hlt).1 x.2 with hx | hxU
        · exact Or.inl ((congrArg s' (Subtype.ext hx)).trans hy_val)
        · have h1 := congrFun (congrArg DFunLike.coe hres) ⟨x.1, hxU⟩
          rw [PartialIso.restrict_apply] at h1
          have h2 : t'.symmOnImage ⟨x.1, hxU⟩ ∈ V.carrier := by
            rw [PartialIso.symmOnImage_apply]
            exact t'.symm_mem _
          exact Or.inr (h1.symm ▸ h2)
      · intro hz
        rcases hz with hz | hzV
        · exact ⟨⟨b.symm y, t'.imageSubsetsLE.mem_insert_self _ hlt⟩, hy_val.trans hz.symm⟩
        · have hxU : t' ⟨z, hzV⟩ ∈ t'.imageSubsetsLE.carrier := by
            rw [PartialIso.carrier_imageSubsetsLE]
            exact ⟨⟨z, hzV⟩, rfl⟩
          refine ⟨⟨t' ⟨z, hzV⟩, t'.imageSubsetsLE.mem_insert_of_mem _ hlt hxU⟩, ?_⟩
          have h1 := congrFun (congrArg DFunLike.coe hres) ⟨t' ⟨z, hzV⟩, hxU⟩
          rw [PartialIso.restrict_apply] at h1
          rw [h1, PartialIso.symmOnImage_apply]
          exact t'.symm_apply_apply ⟨z, hzV⟩
    have hle_im : V.insert y hV ≤ s'.imageSubsetsLE := him_eq.symm.le
    let t₁ : PartialIso L B A (V.insert y hV).carrier :=
      s'.symmOnImage.restrict (SubsetsLE.le_iff.1 hle_im)
    refine ⟨t₁, S.inv.down_closed hle_im (Subpresheaf.symmOnImage_mem_inv hs'), ?_, ?_⟩
    · apply DFunLike.ext
      intro z
      have hxU : t' z ∈ t'.imageSubsetsLE.carrier := by
        rw [PartialIso.carrier_imageSubsetsLE]
        exact ⟨z, rfl⟩
      have h1 : s' ⟨t' z, t'.imageSubsetsLE.mem_insert_of_mem _ hlt hxU⟩ = z.1 := by
        have hres' := congrFun (congrArg DFunLike.coe hres) ⟨t' z, hxU⟩
        rw [PartialIso.restrict_apply] at hres'
        rw [hres', PartialIso.symmOnImage_apply]
        exact t'.symm_apply_apply z
      have harg : (⟨z.1, s'.carrier_imageSubsetsLE ▸
          SubsetsLE.le_iff.1 hle_im (V.mem_insert_of_mem y hV z.2)⟩ : Set.range s') =
          ⟨s' ⟨t' z, t'.imageSubsetsLE.mem_insert_of_mem _ hlt hxU⟩,
            ⟨⟨t' z, t'.imageSubsetsLE.mem_insert_of_mem _ hlt hxU⟩, rfl⟩⟩ :=
        Subtype.ext h1.symm
      rw [PartialIso.restrict_apply]
      dsimp only [t₁]
      rw [PartialIso.restrict_apply, PartialIso.symmOnImage_apply, harg,
        PartialIso.symm_apply_apply]
    · have harg : (⟨y, s'.carrier_imageSubsetsLE ▸
          SubsetsLE.le_iff.1 hle_im (V.mem_insert_self y hV)⟩ : Set.range s') =
          ⟨s' ⟨b.symm y, t'.imageSubsetsLE.mem_insert_self _ hlt⟩,
            ⟨⟨b.symm y, t'.imageSubsetsLE.mem_insert_self _ hlt⟩, rfl⟩⟩ :=
        Subtype.ext hy_val.symm
      dsimp only [t₁]
      rw [PartialIso.restrict_apply, PartialIso.symmOnImage_apply, harg,
        PartialIso.symm_apply_apply]
  · -- `ZBext` for `t' ∈ S.inv`
    rw [zBext_iff]
    constructor
    · have hdom : t'.symmOnImage.imageSubsetsLE = V := t'.symmOnImage_imageSubsetsLE
      have hsub : V ≤ t'.symmOnImage.imageSubsetsLE := hdom.symm.le
      rcases zExt_iff.1 hZ2 with ⟨ht2, r, hr⟩
      refine zExt_iff.2 ⟨ht, r, ?_⟩
      have hcomp := r.compat hsub
      rw [hr, Finsupp.mapDomain_single] at hcomp
      rw [← hcomp]
      congr 1
      apply Subtype.ext
      refine DFunLike.ext (F := PartialIso L B A V.carrier) _ _ fun y ↦ ?_
      have hy : y.1 ∈ t'.symmOnImage.imageSubsetsLE.carrier := SubsetsLE.le_iff.1 hsub y.2
      have hmem' : t' ⟨y.1, y.2⟩ ∈ Set.range t' := ⟨⟨y.1, y.2⟩, rfl⟩
      have h1 : t'.symmOnImage ⟨t' ⟨y.1, y.2⟩, t'.carrier_imageSubsetsLE.symm ▸ hmem'⟩ = y.1 := by
        rw [PartialIso.symmOnImage_apply]
        exact t'.symm_apply_apply ⟨y.1, y.2⟩
      have harg : (⟨y.1, t'.symmOnImage.carrier_imageSubsetsLE ▸ hy⟩ :
          Set.range t'.symmOnImage) =
          ⟨t'.symmOnImage ⟨t' ⟨y.1, y.2⟩, t'.carrier_imageSubsetsLE.symm ▸ hmem'⟩,
            ⟨⟨t' ⟨y.1, y.2⟩, t'.carrier_imageSubsetsLE.symm ▸ hmem'⟩, rfl⟩⟩ :=
        Subtype.ext h1.symm
      rw [Subpresheaf.restrictMap_coe, localIsoPresheaf_map, PartialIso.restrict_apply,
        PartialIso.symmOnImage_apply, harg, PartialIso.symm_apply_apply]
    · simpa only [Subpresheaf.inv_inv] using hZ1

private theorem CohomKWLEquiv.to_cohomKConsistent_left (h : CohomKWLEquiv L k A B) :
    CohomKConsistent L k A B := by
  rcases cohomKWLEquiv_iff_exists_subpresheaf.1 h with ⟨S, hne, hS⟩
  rcases Subpresheaf.nonempty_iff.1 hne with ⟨U₀, s₀, hs₀⟩
  let s₀' : PartialIso L A B U₀.carrier := s₀
  refine cohomKConsistent_iff_exists_subpresheaf.2
    ⟨S.toLocalHom, Subpresheaf.nonempty_iff.2
      ⟨U₀, s₀'.toPartialHom, (Subpresheaf.mem_toLocalHom_iff S).2 ⟨s₀', hs₀, rfl⟩⟩,
      fun U u hu ↦ ?_⟩
  rcases (Subpresheaf.mem_toLocalHom_iff S).1 hu with ⟨s, hs, rfl⟩
  rcases hS U s hs with ⟨hbij, hZB⟩
  rcases zExt_iff.1 (zBext_iff.1 hZB).1 with ⟨_, r, hr⟩
  constructor
  · rw [forth_iff]
    intro hU a
    rcases bijForth_iff.1 hbij hU with ⟨_, hb⟩
    rcases hb a with ⟨s', hs', hres, _⟩
    refine ⟨s'.toPartialHom, (Subpresheaf.mem_toLocalHom_iff S).2 ⟨s', hs', rfl⟩, ?_⟩
    rw [← PartialIso.toPartialHom_restrict]
    exact congrArg PartialIso.toPartialHom hres
  · let emb (V : SubsetsLE A k) (x : S.sections V) : S.toLocalHom.sections V :=
      ⟨(S.isoVal x).toPartialHom, (Subpresheaf.mem_toLocalHom_iff S).2 ⟨S.isoVal x, x.2, rfl⟩⟩
    refine zExt_iff.2 ⟨(Subpresheaf.mem_toLocalHom_iff S).2 ⟨s, hs, rfl⟩,
      { val := fun V ↦ (r.val V).mapDomain (emb V)
        compat := fun {V' V} hle ↦ by
          rw [← Finsupp.mapDomain_comp]
          have hcomp : S.toLocalHom.restrictMap hle ∘ emb V = emb V' ∘ S.restrictMap hle := by
            funext x
            apply Subtype.ext
            rw [Function.comp_apply, Function.comp_apply, Subpresheaf.restrictMap_coe]
            dsimp only [emb]
            rw [localHomPresheaf_map, S.isoVal_restrictMap hle x,
              PartialIso.toPartialHom_restrict]
          rw [hcomp, Finsupp.mapDomain_comp, r.compat hle] }, ?_⟩
    dsimp only
    rw [hr, Finsupp.mapDomain_single]
    rfl

/-- Observation 7: `A ≡_k^ℤ B` implies `A →_k^ℤ B` and `B →_k^ℤ A`. -/
theorem CohomKWLEquiv.to_cohomKConsistent (h : CohomKWLEquiv L k A B) :
    CohomKConsistent L k A B ∧ CohomKConsistent L k B A :=
  ⟨h.to_cohomKConsistent_left, h.symm.to_cohomKConsistent_left⟩

end CohomWL

attribute [nolint defsWithUnderscore] compLocalHomSubpresheaf

end Papers.lipics_mfcs_2022_75
