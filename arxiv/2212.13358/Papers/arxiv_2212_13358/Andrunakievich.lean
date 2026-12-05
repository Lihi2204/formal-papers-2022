module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v1), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13358.PanasenkoIdeals
public import Papers.arxiv_2212_13358.ShestakovZhang

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Zorn

/-!
# The Andrunakievich Radical of Novikov Algebras

This module formalizes Section 3 of Panasenko's paper on radicals of Novikov algebras:

1. **Kurosh–Amitsur theorem and Zhevlakov's criterion** (characteristic-free): the class `𝒜` of
   Novikov algebras admitting no surjective homomorphism onto an algebra in `ℬ` is a Kurosh–Amitsur
   radical class (`isRadicalClass_inAndrunakievichClass`), and a radical class is hereditary if and
   only if it satisfies the radical and semisimple ideal-closure conditions
   (`isHereditaryRadical_iff_of_isRadicalClass`).
2. **Propositions 1–4** (over a field of characteristic not `2`): lifting `ℬ`-ideals from an ideal
   to the ambient algebra (`prop1_exists_bIdeal_inf_eq`), ambient ideal invariance of `𝒜(I)`
   (`prop2_andrunakievichRadical_ideal`, `andrunakievichRadicalIdeal`), hereditariness of the
   Andrunakievich radical (`prop3_isHereditaryRadical_andrunakievich`), and persistence of class `ℬ`
   and the heart in nonzero ideals (`prop4_inClassB_ideal_and_heart_eq`).
3. **Theorems 2 and 3**: characterization of `𝒜(A)` as the intersection of all `ℬ`-ideals of `A`
   and subdirect-product representation of `A ⧸ 𝒜(A)`
   (`theorem2_andrunakievichRadical_eq_sInf_bIdeals`,
   `theorem2_subdirect_product_quotient_andrunakievichRadical`); class `ℬ` membership of prime
   finite-dimensional algebras (`inClassB_of_isPrime_finiteDimensional`), finite prime subdirect
   decomposition of semiprime finite-dimensional Novikov algebras
   (`exists_finset_prime_sInf_eq_bot_of_isSemiprime_finiteDimensional`), and coincidence of the
   Baer, solvable, and Andrunakievich radicals in finite dimension
   (`theorem3_baerRadical_eq_andrunakievichRadical`,
   `theorem3_baerRadical_eq_solvableRadical_eq_andrunakievichRadical`).

## Main declarations

- `inAndrunakievichClass_of_surjective`, `inAndrunakievichClass_congr`,
  `inAndrunakievichClass_radicalIdeal`, `isRadicalClass_inAndrunakievichClass`
- `isHereditaryRadical_iff_of_isRadicalClass`
- `prop1_exists_bIdeal_inf_eq`, `prop1_exists_bIdeal_ambient_inf_eq`,
  `prop2_andrunakievichRadical_ideal`, `andrunakievichRadicalIdeal`,
  `mem_andrunakievichRadicalIdeal`, `andrunakievichRadicalIdeal_le`,
  `restrict_andrunakievichRadicalIdeal`, `prop3_isHereditaryRadical_andrunakievich`,
  `heart_ideal_eq_restrict_of_inClassB`, `prop4_inClassB_ideal_and_heart_eq`
- `andrunakievichRadical_eq_bot_of_inClassB`, `andrunakievichRadical_le_of_isBIdeal`,
  `theorem2_andrunakievichRadical_eq_sInf_bIdeals`,
  `theorem2_subdirect_product_quotient_andrunakievichRadical`
- `inClassB_of_isPrime_finiteDimensional`,
  `exists_finset_prime_sInf_eq_bot_of_isSemiprime_finiteDimensional`,
  `theorem3_baerRadical_eq_andrunakievichRadical`,
  `theorem3_baerRadical_eq_solvableRadical_eq_andrunakievichRadical`

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`, Section 3, lines 137–266):
  Kurosh–Amitsur theorem (`\cite{Zhevl}`, lines 149–150), Proposition 1 (lines 157–161),
  Proposition 2 (lines 163–206), Proposition 3 and Zhevlakov Theorem 8.3 (lines 210–220),
  Proposition 4 (lines 222–224), Theorem 2 (lines 228–236), and Theorem 3 (lines 240, 250–256).

## Formalization Notes

None.
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2212_13358

open NonAssocAlgebra NonAssocRing

universe u v

/-! ### Helper equivalences, lattice tools, and Zorn lemmas -/

section Helpers

private theorem mem_sSup_of_isChain {F B : Type*} [CommRing F] [NonUnitalNonAssocRing B]
    [Module F B] {c : Set (AlgIdeal F B)} (hc : IsChain (· ≤ ·) c) (hcne : c.Nonempty) {x : B}
    (hx : x ∈ sSup c) : ∃ N ∈ c, x ∈ N := by
  let U : Submodule F B :=
    { carrier := {y : B | ∃ N ∈ c, y ∈ N}
      add_mem' := fun {y z} ⟨N₁, hN₁, hyN⟩ ⟨N₂, hN₂, hzN⟩ ↦ by
        rcases hc.total hN₁ hN₂ with h12 | h21
        · exact ⟨N₂, hN₂, N₂.add_mem (h12 hyN) hzN⟩
        · exact ⟨N₁, hN₁, N₁.add_mem hyN (h21 hzN)⟩
      zero_mem' := by rcases hcne with ⟨N₀, hN₀⟩; exact ⟨N₀, hN₀, N₀.zero_mem⟩
      smul_mem' := fun r {y} ⟨N, hN, hyN⟩ ↦ ⟨N, hN, N.smul_mem r hyN⟩ }
  have hle : (sSup c).toSubmodule ≤ U := by
    rw [AlgIdeal.toSubmodule_sSup]
    exact iSup₂_le fun N hN y hy ↦ ⟨N, hN, hy⟩
  exact hle hx

private noncomputable def algIdealQuotEquivOfEq {F B : Type*} [CommRing F]
    [NonUnitalNonAssocRing B] [Module F B] {J₁ J₂ : AlgIdeal F B} (h : J₁ = J₂) :
    (B ⧸ J₁) ≃ₙₐ[F] (B ⧸ J₂) := by
  subst h
  exact NonUnitalAlgEquiv.refl F (B ⧸ J₁)

private noncomputable def quotientBotEquiv {F B : Type*} [CommRing F]
    [NonUnitalNonAssocRing B] [Module F B] : (B ⧸ (⊥ : AlgIdeal F B)) ≃ₙₐ[F] B :=
  let hker : (⊥ : AlgIdeal F B) = AlgIdeal.ker (NonUnitalAlgHom.id F B) :=
    SetLike.ext fun x ↦ by rw [AlgIdeal.mem_bot, AlgIdeal.mem_ker]; rfl
  (algIdealQuotEquivOfEq hker).trans
    (AlgIdeal.quotientKerEquivOfSurjective (NonUnitalAlgHom.id F B) Function.surjective_id)

private def idealTopEquiv {F B : Type*} [CommRing F] [NonUnitalNonAssocRing B] [Module F B] :
    ↥(⊤ : AlgIdeal F B) ≃ₙₐ[F] B where
  toFun x := x.1
  invFun y := ⟨y, AlgIdeal.mem_top y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def restrictEquivOfLe {F B : Type*} [CommRing F] [NonUnitalNonAssocRing B] [Module F B]
    {I K : AlgIdeal F B} (hIK : I ≤ K) : ↥(AlgIdeal.restrict K I) ≃ₙₐ[F] ↥I where
  toFun x := ⟨x.1.1, AlgIdeal.mem_restrict.mp x.2⟩
  invFun y := ⟨⟨y.1, hIK y.2⟩, AlgIdeal.mem_restrict.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def restrictSymmEquiv {F B : Type*} [CommRing F] [NonUnitalNonAssocRing B] [Module F B]
    (I K : AlgIdeal F B) : ↥(AlgIdeal.restrict I K) ≃ₙₐ[F] ↥(AlgIdeal.restrict K I) where
  toFun x := ⟨⟨x.1.1, AlgIdeal.mem_restrict.mp x.2⟩, AlgIdeal.mem_restrict.mpr x.1.2⟩
  invFun y := ⟨⟨y.1.1, AlgIdeal.mem_restrict.mp y.2⟩, AlgIdeal.mem_restrict.mpr y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def idealMapHom {F B C : Type*} [CommRing F] [NonUnitalNonAssocRing B] [Module F B]
    [NonUnitalNonAssocRing C] [Module F C] (f : B →ₙₐ[F] C) (hf : Function.Surjective f)
    (I : AlgIdeal F B) : ↥I →ₙₐ[F] ↥(AlgIdeal.map f hf I) where
  toFun x := ⟨f x.1, AlgIdeal.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
  map_smul' r x := Subtype.ext (map_smul f r x.1)
  map_zero' := Subtype.ext (map_zero f)
  map_add' x y := Subtype.ext (map_add f x.1 y.1)
  map_mul' x y := Subtype.ext (map_mul f x.1 y.1)

private theorem idealMapHom_surjective {F B C : Type*} [CommRing F] [NonUnitalNonAssocRing B]
    [Module F B] [NonUnitalNonAssocRing C] [Module F C] (f : B →ₙₐ[F] C)
    (hf : Function.Surjective f) (I : AlgIdeal F B) :
    Function.Surjective (idealMapHom f hf I) := by
  intro y
  rcases AlgIdeal.mem_map.mp y.2 with ⟨x, hxI, hfx⟩
  exact ⟨⟨x, hxI⟩, Subtype.ext hfx⟩

private theorem isSimple_congr {F B C : Type*} [Field F] [NonUnitalNonAssocRing B] [Module F B]
    [NonUnitalNonAssocRing C] [Module F C] (e : B ≃ₙₐ[F] C) :
    IsSimple F B ↔ IsSimple F C := by
  rw [AlgIdeal.isSimple_iff_algIdeal, AlgIdeal.isSimple_iff_algIdeal]
  constructor
  · rintro ⟨⟨x, y, hxy⟩, hsimp⟩
    refine ⟨⟨e x, e y, fun h0 ↦ hxy (e.injective ?_)⟩, fun J ↦ ?_⟩
    · change e (x * y) = e 0; rw [map_mul, h0, map_zero]
    · rcases hsimp ((AlgIdeal.mapOrderIso e).symm J) with hbot | htop
      · left; have h1 := congrArg (AlgIdeal.mapOrderIso e) hbot
        rwa [OrderIso.apply_symm_apply, OrderIso.map_bot] at h1
      · right; have h1 := congrArg (AlgIdeal.mapOrderIso e) htop
        rwa [OrderIso.apply_symm_apply, OrderIso.map_top] at h1
  · rintro ⟨⟨x, y, hxy⟩, hsimp⟩
    refine ⟨⟨e.symm x, e.symm y, fun h0 ↦ hxy (e.symm.injective ?_)⟩, fun I ↦ ?_⟩
    · change e.symm (x * y) = e.symm 0; rw [map_mul, h0, map_zero]
    · rcases hsimp (AlgIdeal.mapOrderIso e I) with hbot | htop
      · left; have h1 := congrArg (AlgIdeal.mapOrderIso e).symm hbot
        rwa [OrderIso.symm_apply_apply, OrderIso.map_bot] at h1
      · right; have h1 := congrArg (AlgIdeal.mapOrderIso e).symm htop
        rwa [OrderIso.symm_apply_apply, OrderIso.map_top] at h1

private theorem exists_maximal_inf_eq_bot {F B : Type*} [CommRing F] [NonUnitalNonAssocRing B]
    [Module F B] (H : AlgIdeal F B) :
    ∃ K : AlgIdeal F B, K ⊓ H = ⊥ ∧ ∀ L : AlgIdeal F B, L ⊓ H = ⊥ → K ≤ L → L ≤ K := by
  let S : Set (AlgIdeal F B) := {K : AlgIdeal F B | K ⊓ H = ⊥}
  obtain ⟨K, _, hKmax⟩ := zorn_le_nonempty₀ S (fun c hcS hc y hy ↦ by
    refine ⟨sSup c, ?_, fun _ hKc ↦ le_sSup hKc⟩
    rw [Set.mem_ofPred_eq, AlgIdeal.eq_bot_iff]; intro x hx
    rcases AlgIdeal.mem_inf.mp hx with ⟨hxs, hxH⟩
    rcases mem_sSup_of_isChain hc ⟨y, hy⟩ hxs with ⟨K₀, hK₀c, hxK₀⟩
    have hinf : x ∈ K₀ ⊓ H := AlgIdeal.mem_inf.mpr ⟨hxK₀, hxH⟩
    rwa [hcS hK₀c, AlgIdeal.mem_bot] at hinf) ⊥ (by simp [S])
  exact ⟨K, hKmax.prop, fun L hLH hKL ↦ hKmax.2 hLH hKL⟩

private theorem restrict_heart_props_of_inClassB {F : Type u} [Field F] {B : Type v}
    [LeftNovikovRing B] [LeftNovikovAlgebra F B] (hB : InClassB F B) {N : AlgIdeal F B}
    (hN : N ≠ ⊥) :
    let H_N : AlgIdeal F ↥N := AlgIdeal.restrict N (heart F B)
    H_N ≠ ⊥ ∧ IsSimple F ↥H_N ∧ H_N * H_N = H_N := by
  have hB' := hasIdempotentHeart_iff.mp (inClassB_iff.mp hB)
  rw [isSubdirectlyIrreducible_iff] at hB'
  have hH_le_N : heart F B ≤ N := heart_le_of_ne_bot hN
  let H_N : AlgIdeal F ↥N := AlgIdeal.restrict N (heart F B)
  have hHN_ne : H_N ≠ ⊥ := by
    change AlgIdeal.restrict N (heart F B) ≠ ⊥
    rw [ne_eq, AlgIdeal.restrict_eq_bot_iff, inf_of_le_right hH_le_N]
    exact hB'.1
  have hH_simp : IsSimple F ↥(heart F B) := (isSimple_heart_of_inClassB hB).1
  have hHN_simp : IsSimple F ↥H_N :=
    (isSimple_congr (restrictEquivOfLe hH_le_N)).mpr hH_simp
  have hHN_idem : H_N * H_N = H_N := by
    rcases (AlgIdeal.isSimple_iff_algIdeal.mp hHN_simp).1 with ⟨u, v, huv⟩
    have hsq_ne : H_N * H_N ≠ ⊥ := fun h0 ↦ huv <| Subtype.ext <| by
      change (u.1 * v.1 : ↥N) = 0
      exact (AlgIdeal.mul_eq_bot_iff.mp h0) u.1 u.2 v.1 v.2
    have hres_ne : AlgIdeal.restrict H_N (H_N * H_N) ≠ ⊥ := by
      rw [ne_eq, AlgIdeal.restrict_eq_bot_iff, inf_of_le_right AlgIdeal.mul_le_left]
      exact hsq_ne
    have hres_top : AlgIdeal.restrict H_N (H_N * H_N) = ⊤ :=
      ((AlgIdeal.isSimple_iff_algIdeal.mp hHN_simp).2 _).resolve_left hres_ne
    exact le_antisymm AlgIdeal.mul_le_left (AlgIdeal.restrict_eq_top_iff.mp hres_top)
  exact ⟨hHN_ne, hHN_simp, hHN_idem⟩

/-- Every nonzero ideal of an algebra in `ℬ` maps surjectively onto an algebra in `ℬ`
(characteristic-free via Zorn's lemma and simplicity of the heart). -/
private theorem not_inAndrunakievichClass_of_ne_bot_inClassB {F : Type u} [Field F] {B : Type v}
    [LeftNovikovRing B] [LeftNovikovAlgebra F B] (hB : InClassB F B) {N : AlgIdeal F B}
    (hN : N ≠ ⊥) : ¬ InAndrunakievichClass F ↥N := by
  let H_N : AlgIdeal F ↥N := AlgIdeal.restrict N (heart F B)
  rcases restrict_heart_props_of_inClassB hB hN with ⟨hHN_ne, hHN_simp, hHN_idem⟩
  obtain ⟨K, hK_inf, hKmax⟩ := exists_maximal_inf_eq_bot H_N
  let Q := ↥N ⧸ K
  let π : ↥N →ₙₐ[F] Q := AlgIdeal.Quotient.mk K
  have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective K
  let H_Q : AlgIdeal F Q := AlgIdeal.map π hπ H_N
  have hHQ_ne : H_Q ≠ ⊥ := fun hbot ↦ by
    have hle : H_N ≤ K := fun x hx ↦ by
      have hmx : π x ∈ H_Q := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
      rw [hbot, AlgIdeal.mem_bot] at hmx
      exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmx
    exact hHN_ne (le_bot_iff.mp (hK_inf ▸ le_inf hle le_rfl))
  have hHQ_le_heart : H_Q ≤ heart F Q := by
    rw [le_heart_iff]; intro L hL
    let K' : AlgIdeal F ↥N := AlgIdeal.comap π L
    have hKK' : K ≤ K' := fun u hu ↦
      AlgIdeal.mem_comap.mpr (by rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hu]; exact L.zero_mem)
    have hK'_ne : K' ≠ K := fun heq ↦ hL (AlgIdeal.comapMkOrderIso_eq_bot_iff.mpr heq)
    have hK'_inf : K' ⊓ H_N ≠ ⊥ := fun hbot ↦
      hK'_ne (le_antisymm (hKmax K' hbot hKK') hKK')
    have hres_ne : AlgIdeal.restrict H_N K' ≠ ⊥ := by
      rw [ne_eq, AlgIdeal.restrict_eq_bot_iff, inf_comm]; exact hK'_inf
    have hres_top : AlgIdeal.restrict H_N K' = ⊤ :=
      ((AlgIdeal.isSimple_iff_algIdeal.mp hHN_simp).2 _).resolve_left hres_ne
    have hHN_le_K' : H_N ≤ K' := AlgIdeal.restrict_eq_top_iff.mp hres_top
    calc H_Q = AlgIdeal.map π hπ H_N := rfl
      _ ≤ AlgIdeal.map π hπ K' := AlgIdeal.map_mono hHN_le_K'
      _ = L := AlgIdeal.map_comap_surjective π hπ L
  have hHQ_idem : H_Q * H_Q = H_Q := by
    rw [← AlgIdeal.map_mul_surjective π hπ H_N H_N, hHN_idem]
  have hheart_ne : heart F Q ≠ ⊥ := fun hbot ↦
    hHQ_ne (le_bot_iff.mp (hbot ▸ hHQ_le_heart))
  have hheart_sq_ne : heart F Q * heart F Q ≠ ⊥ := fun hbot ↦
    hHQ_ne (le_bot_iff.mp (hbot ▸ hHQ_idem.symm.trans_le
      (AlgIdeal.mul_mono hHQ_le_heart hHQ_le_heart)))
  have hQ_B : InClassB F Q := by
    rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff]
    exact ⟨hheart_ne, le_antisymm AlgIdeal.mul_le_left (heart_le_of_ne_bot hheart_sq_ne)⟩
  intro hAnd
  exact (inAndrunakievichClass_iff.mp hAnd) Q π hπ hQ_B

end Helpers

/-! ### Kurosh–Amitsur theorem and Zhevlakov's hereditariness criterion -/

section KuroshAmitsurAndZhevlakov

/-- The Andrunakievich class `𝒜` is closed under surjective algebra homomorphisms. -/
theorem inAndrunakievichClass_of_surjective {F : Type u} [Field F] {A B : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] [LeftNovikovRing B] [LeftNovikovAlgebra F B]
    (f : A →ₙₐ[F] B) (hf : Function.Surjective f) (hA : InAndrunakievichClass F A) :
    InAndrunakievichClass F B := by
  rw [inAndrunakievichClass_iff] at hA ⊢
  intro C _ _ g hg hC
  exact hA C (g.comp f) (hg.comp hf) hC

/-- Membership in `𝒜` is invariant under non-unital `F`-algebra equivalences. -/
theorem inAndrunakievichClass_congr {F : Type u} [Field F] {A B : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] [LeftNovikovRing B] [LeftNovikovAlgebra F B] (e : A ≃ₙₐ[F] B) :
    InAndrunakievichClass F A ↔ InAndrunakievichClass F B :=
  ⟨inAndrunakievichClass_of_surjective (e : A →ₙₐ[F] B) e.surjective,
    inAndrunakievichClass_of_surjective (e.symm : B →ₙₐ[F] A) e.symm.surjective⟩

/-- The sum `andrunakievichRadical F A` of all `𝒜`-ideals of `A` lies in `𝒜`
(characteristic-free). -/
theorem inAndrunakievichClass_radicalIdeal {F : Type u} [Field F] (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : InAndrunakievichClass F ↥(andrunakievichRadical F A) := by
  rw [inAndrunakievichClass_iff]
  intro B _ _ f hf hB
  let R := andrunakievichRadical F A
  have hS : andrunakievichRadical F A = sSup {I : AlgIdeal F A | InAndrunakievichClass F ↥I} := by
    rw [andrunakievichRadical_def, radicalIdeal_def]
  have hnt : Nontrivial B := (hasIdempotentHeart_iff.mp (inClassB_iff.mp hB)).1.nontrivial
  obtain ⟨b, hb0⟩ := exists_ne (0 : B)
  obtain ⟨x, hfx⟩ := hf b
  have hex : ∃ I : AlgIdeal F A, InAndrunakievichClass F ↥I ∧
      ∃ y ∈ I, ∃ hyR : y ∈ R, f ⟨y, hyR⟩ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    let U : Submodule F A :=
      { carrier := {z : A | ∃ hz : z ∈ R, f ⟨z, hz⟩ = 0}
        add_mem' := fun {u v} ⟨hu, hfu⟩ ⟨hv, hfv⟩ ↦ ⟨R.add_mem hu hv, by
          change f (⟨u, hu⟩ + ⟨v, hv⟩) = 0; rw [map_add, hfu, hfv, add_zero]⟩
        zero_mem' := ⟨R.zero_mem, map_zero f⟩
        smul_mem' := fun r {u} ⟨hu, hfu⟩ ↦ ⟨R.smul_mem r hu, by
          change f (r • ⟨u, hu⟩) = 0; rw [map_smul, hfu, smul_zero]⟩ }
    have hle : R.toSubmodule ≤ U := by
      have hR : R.toSubmodule = ⨆ I ∈ {I : AlgIdeal F A | InAndrunakievichClass F ↥I},
          I.toSubmodule := by
        change (andrunakievichRadical F A).toSubmodule = _
        rw [hS, AlgIdeal.toSubmodule_sSup]
      rw [hR]
      refine iSup₂_le fun I hI y hy ↦ ?_
      have hyR : y ∈ R := by
        change y ∈ andrunakievichRadical F A
        rw [hS]; exact le_sSup hI hy
      exact ⟨hyR, hnone I hI y hy hyR⟩
    rcases hle x.2 with ⟨hxR, hfx0⟩
    exact hb0 (hfx.symm.trans hfx0)
  rcases hex with ⟨I, hI, y, hyI, hyR, hfy0⟩
  have hIR : I ≤ R := by
    change I ≤ andrunakievichRadical F A
    rw [hS]; exact le_sSup hI
  let I_R : AlgIdeal F ↥R := AlgIdeal.restrict R I
  let N : AlgIdeal F B := AlgIdeal.map f hf I_R
  have hN_ne : N ≠ ⊥ := by
    rw [AlgIdeal.ne_bot_iff]
    refine ⟨f ⟨y, hyR⟩, AlgIdeal.mem_map.mpr ⟨⟨y, hyR⟩, ?_, rfl⟩, hfy0⟩
    exact AlgIdeal.mem_restrict.mpr hyI
  let g : ↥I →ₙₐ[F] ↥N :=
    (idealMapHom f hf I_R).comp ((restrictEquivOfLe hIR).symm : ↥I →ₙₐ[F] ↥I_R)
  have hg : Function.Surjective g :=
    (idealMapHom_surjective f hf I_R).comp (restrictEquivOfLe hIR).symm.surjective
  have hN_And : InAndrunakievichClass F ↥N := inAndrunakievichClass_of_surjective g hg hI
  exact not_inAndrunakievichClass_of_ne_bot_inClassB hB hN_ne hN_And

/-- **Kurosh–Amitsur theorem**: the Andrunakievich class `𝒜` is a radical class in the variety of
Novikov `F`-algebras over any field `F` (characteristic-free). -/
theorem isRadicalClass_inAndrunakievichClass (F : Type u) [Field F] :
    IsRadicalClass (InAndrunakievichClass.{u, v} F) := by
  rw [isRadicalClass_iff]
  refine ⟨fun f hf hA ↦ inAndrunakievichClass_of_surjective f hf hA, fun A _ _ ↦ ?_,
    fun A _ _ K hK ↦ ?_⟩
  · refine ⟨andrunakievichRadical F A, inAndrunakievichClass_radicalIdeal A, fun J hJ ↦ ?_⟩
    rw [andrunakievichRadical_def]
    exact le_radicalIdeal hJ
  · let R : AlgIdeal F A := radicalIdeal (InAndrunakievichClass.{u, v} F) A
    let π := AlgIdeal.Quotient.mk R
    have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective R
    let M : AlgIdeal F A := AlgIdeal.comap π K
    have hRM : R ≤ M := fun x hx ↦
      AlgIdeal.mem_comap.mpr (by rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hx]; exact K.zero_mem)
    have hM_And : InAndrunakievichClass F ↥M := by
      rw [inAndrunakievichClass_iff]
      intro B _ _ g hg hB
      let R_M : AlgIdeal F ↥M := AlgIdeal.restrict M R
      let N : AlgIdeal F B := AlgIdeal.map g hg R_M
      by_cases hN : N = ⊥
      · have hker : ∀ x ∈ R_M, g x = 0 := fun x hx ↦ by
          have hxg : g x ∈ N := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
          rwa [hN, AlgIdeal.mem_bot] at hxg
        let liftG : (↥M ⧸ R_M) →ₙₐ[F] B := AlgIdeal.Quotient.lift R_M g hker
        have hliftG : Function.Surjective liftG := fun b ↦ by
          obtain ⟨x, rfl⟩ := hg b
          exact ⟨AlgIdeal.Quotient.mk R_M x, AlgIdeal.Quotient.lift_mk R_M g hker x⟩
        let e1 : (↥M ⧸ R_M) ≃ₙₐ[F] ↥(AlgIdeal.map π hπ M) :=
          AlgIdeal.quotientInfEquivSupQuotient M R
        let e2 : ↥(AlgIdeal.map π hπ M) ≃ₙₐ[F] ↥K :=
          { toFun := fun x ↦ ⟨x.1, (AlgIdeal.map_comap_surjective π hπ K) ▸ x.2⟩
            invFun := fun y ↦ ⟨y.1, (AlgIdeal.map_comap_surjective π hπ K).symm ▸ y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hK_And : InAndrunakievichClass F (↥M ⧸ R_M) :=
          (inAndrunakievichClass_congr (e1.trans e2)).mpr hK
        exact (inAndrunakievichClass_iff.mp hK_And) B liftG hliftG hB
      · let eR : ↥R ≃ₙₐ[F] ↥(andrunakievichRadical F A) :=
          { toFun := fun x ↦ ⟨x.1, by rw [andrunakievichRadical_def]; exact x.2⟩
            invFun := fun y ↦ ⟨y.1, by dsimp only [R]; rw [← andrunakievichRadical_def]; exact y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        have hR_And : InAndrunakievichClass F ↥R :=
          (inAndrunakievichClass_congr eR).mpr (inAndrunakievichClass_radicalIdeal A)
        let φ : ↥R →ₙₐ[F] ↥N :=
          (idealMapHom g hg R_M).comp ((restrictEquivOfLe hRM).symm : ↥R →ₙₐ[F] ↥R_M)
        have hφ : Function.Surjective φ :=
          (idealMapHom_surjective g hg R_M).comp (restrictEquivOfLe hRM).symm.surjective
        exact not_inAndrunakievichClass_of_ne_bot_inClassB hB hN
          (inAndrunakievichClass_of_surjective φ hφ hR_And)
    exact AlgIdeal.comapMkOrderIso_eq_bot_iff.mpr (le_antisymm (le_radicalIdeal hM_And) hRM)

private theorem isRadicalClass_congr {F : Type u} [Field F] {R : NovikovClass.{u, v} F}
    (hR : IsRadicalClass R) {A B : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A]
    [LeftNovikovRing B] [LeftNovikovAlgebra F B] (e : A ≃ₙₐ[F] B) : R A ↔ R B :=
  ⟨fun h ↦ (isRadicalClass_iff.mp hR).1 (e : A →ₙₐ[F] B) e.surjective h,
    fun h ↦ (isRadicalClass_iff.mp hR).1 (e.symm : B →ₙₐ[F] A) e.symm.surjective h⟩

private theorem radicalIdeal_quotient_eq_bot_of_isRadicalClass {F : Type u} [Field F]
    {R : NovikovClass.{u, v} F} (hR : IsRadicalClass R) (A : Type v) [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] : radicalIdeal R (A ⧸ radicalIdeal R A) = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [radicalIdeal_def R (A ⧸ radicalIdeal R A)]
  exact sSup_le fun K hK ↦ le_bot_iff.mpr ((isRadicalClass_iff.mp hR).2.2 A K hK)

/-- **Zhevlakov's hereditariness criterion**: a Kurosh–Amitsur radical class `R` of Novikov
`F`-algebras is hereditary if and only if (I) semisimple algebras have semisimple ideals and
(II) radical algebras have radical ideals (characteristic-free). -/
theorem isHereditaryRadical_iff_of_isRadicalClass {F : Type u} [Field F]
    {R : NovikovClass.{u, v} F} (hR : IsRadicalClass R) :
    IsHereditaryRadical R ↔
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
        radicalIdeal R A = ⊥ → ∀ I : AlgIdeal F A, radicalIdeal R ↥I = ⊥) ∧
      (∀ (A : Type v) [LeftNovikovRing A] [LeftNovikovAlgebra F A],
        radicalIdeal R A = ⊤ → ∀ I : AlgIdeal F A, radicalIdeal R ↥I = ⊤) := by
  rw [isHereditaryRadical_iff]
  constructor
  · rintro ⟨_, hHer⟩
    refine ⟨fun A _ _ hA I ↦ ?_, fun A _ _ hA I ↦ ?_⟩
    · rw [hHer A I, hA, AlgIdeal.restrict_bot]
    · rw [hHer A I, hA, AlgIdeal.restrict_eq_top_iff.mpr le_top]
  · rintro ⟨hI, hII⟩
    refine ⟨hR, fun A _ _ I ↦ le_antisymm ?_ ?_⟩
    · let J := radicalIdeal R A
      let Q := A ⧸ J
      let π := AlgIdeal.Quotient.mk J
      have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective J
      let Ibar : AlgIdeal F Q := AlgIdeal.map π hπ I
      have hIbar_bot : radicalIdeal R ↥Ibar = ⊥ :=
        hI Q (radicalIdeal_quotient_eq_bot_of_isRadicalClass hR A) Ibar
      let π_I : ↥I →ₙₐ[F] ↥Ibar := idealMapHom π hπ I
      have hπ_I : Function.Surjective π_I := idealMapHom_surjective π hπ I
      let M := radicalIdeal R ↥I
      let Mbar : AlgIdeal F ↥Ibar := AlgIdeal.map π_I hπ_I M
      let φ : ↥M →ₙₐ[F] ↥Mbar := idealMapHom π_I hπ_I M
      have hφ : Function.Surjective φ := idealMapHom_surjective π_I hπ_I M
      have hMbar_R : R ↥Mbar := (isRadicalClass_iff.mp hR).1 φ hφ (hR.radicalIdeal_mem ↥I)
      have hMbar_bot : Mbar = ⊥ := le_bot_iff.mp (hIbar_bot ▸ le_radicalIdeal hMbar_R)
      intro x hxM
      rw [AlgIdeal.mem_restrict, ← AlgIdeal.Quotient.eq_zero_iff_mem]
      have hx_mem : π_I x ∈ Mbar := AlgIdeal.mem_map.mpr ⟨x, hxM, rfl⟩
      rw [hMbar_bot, AlgIdeal.mem_bot] at hx_mem
      exact congrArg (Subtype.val : ↥Ibar → Q) hx_mem
    · let J := radicalIdeal R A
      have hJ_top : radicalIdeal R ↥J = ⊤ := by
        have htop_R : R ↥(⊤ : AlgIdeal F ↥J) :=
          (isRadicalClass_congr hR idealTopEquiv).mpr (hR.radicalIdeal_mem A)
        exact eq_top_iff.mpr (le_radicalIdeal htop_R)
      let K' : AlgIdeal F ↥J := AlgIdeal.restrict J I
      have hK'_top : radicalIdeal R ↥K' = ⊤ := hII ↥J hJ_top K'
      have htop_K'_R : R ↥(⊤ : AlgIdeal F ↥K') := hK'_top ▸ hR.radicalIdeal_mem ↥K'
      have hK'_R : R ↥K' := (isRadicalClass_congr hR idealTopEquiv).mp htop_K'_R
      have hK_R : R ↥(AlgIdeal.restrict I J) :=
        (isRadicalClass_congr hR (restrictSymmEquiv I J)).mpr hK'_R
      exact le_radicalIdeal hK_R

end KuroshAmitsurAndZhevlakov

/-! ### Lifting `ℬ`-ideals, ambient invariance, hereditariness, and heart persistence -/

section Propositions

/-- Over a field `F` of characteristic not `2`, every `ℬ`-ideal `J` of an ideal `I` of a Novikov
`F`-algebra `A` extends to a `ℬ`-ideal `K` of `A` satisfying `K ⊓ I = J` (in `AlgIdeal F ↥I`). -/
theorem prop1_exists_bIdeal_inf_eq {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A} {J : AlgIdeal F ↥I}
    (hJ : IsBIdeal J) : ∃ K : AlgIdeal F A, IsBIdeal K ∧ AlgIdeal.restrict I K = J := by
  have hJ_B : InClassB F (↥I ⧸ J) := isBIdeal_iff.mp hJ
  have hJ_sp : IsSemiprimeAlgebra F (↥I ⧸ J) :=
    (inClassB_iff.mp hJ_B).isPrimeAlgebra.isSemiprimeAlgebra
  let J_A : AlgIdeal F A := liftIdealOfSemiprimeQuotient hchar J hJ_sp
  have hJA_res : AlgIdeal.restrict I J_A = J := restrict_liftIdealOfSemiprimeQuotient hchar J hJ_sp
  let Abar := A ⧸ J_A
  let π₁ : A →ₙₐ[F] Abar := AlgIdeal.Quotient.mk J_A
  have hπ₁ : Function.Surjective π₁ := AlgIdeal.Quotient.mk_surjective J_A
  let Ibar : AlgIdeal F Abar := AlgIdeal.map π₁ hπ₁ I
  have hIbar_B : InClassB F ↥Ibar := by
    let e : (↥I ⧸ J) ≃ₙₐ[F] ↥Ibar :=
      (algIdealQuotEquivOfEq hJA_res.symm).trans (AlgIdeal.quotientInfEquivSupQuotient I J_A)
    exact (inClassB_congr e).mp hJ_B
  obtain ⟨Kbar, hKbar_inf, hKbar_max⟩ := exists_maximal_inf_eq_bot Ibar
  have hIKbar : Ibar ⊓ Kbar = ⊥ := by rw [inf_comm]; exact hKbar_inf
  let Q := Abar ⧸ Kbar
  let π₂ : Abar →ₙₐ[F] Q := AlgIdeal.Quotient.mk Kbar
  have hπ₂ : Function.Surjective π₂ := AlgIdeal.Quotient.mk_surjective Kbar
  let Ibar2 : AlgIdeal F Q := AlgIdeal.map π₂ hπ₂ Ibar
  have hIbar2_B : InClassB F ↥Ibar2 := by
    have hres_bot : AlgIdeal.restrict Ibar Kbar = ⊥ := AlgIdeal.restrict_eq_bot_iff.mpr hIKbar
    let e : ↥Ibar ≃ₙₐ[F] ↥Ibar2 :=
      (quotientBotEquiv.symm.trans (algIdealQuotEquivOfEq hres_bot.symm)).trans
        (AlgIdeal.quotientInfEquivSupQuotient Ibar Kbar)
    exact (inClassB_congr e).mp hIbar_B
  let H' : AlgIdeal F ↥Ibar2 := heart F ↥Ibar2
  rcases hasIdempotentHeart_iff.mp (inClassB_iff.mp hIbar2_B) with ⟨hH'_ne, hH'_idem⟩
  rw [isSubdirectlyIrreducible_iff] at hH'_ne
  have hH'_sub_heart : ∀ x ∈ H', (x : Q) ∈ heart F Q := by
    intro x hx
    rw [mem_heart_iff]; intro N hN
    let K' : AlgIdeal F Abar := AlgIdeal.comap π₂ N
    have hKK' : Kbar ≤ K' := fun u hu ↦
      AlgIdeal.mem_comap.mpr (by rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hu]; exact N.zero_mem)
    have hK'_ne : K' ≠ Kbar := fun heq ↦ hN (AlgIdeal.comapMkOrderIso_eq_bot_iff.mpr heq)
    have hIK'_ne : Ibar ⊓ K' ≠ ⊥ := fun hbot ↦
      hK'_ne (le_antisymm (hKbar_max K' (by rw [inf_comm]; exact hbot) hKK') hKK')
    rw [AlgIdeal.ne_bot_iff] at hIK'_ne
    rcases hIK'_ne with ⟨u, hu, hu0⟩
    rcases AlgIdeal.mem_inf.mp hu with ⟨huI, huK'⟩
    have hu_nKbar : u ∉ Kbar := fun hmem ↦ hu0 <| by
      have hbot : u ∈ Ibar ⊓ Kbar := AlgIdeal.mem_inf.mpr ⟨huI, hmem⟩
      rwa [hIKbar, AlgIdeal.mem_bot] at hbot
    let q : ↥Ibar2 := ⟨π₂ u, AlgIdeal.mem_map.mpr ⟨u, huI, rfl⟩⟩
    have hq_ne : q ≠ 0 := fun h0 ↦ hu_nKbar <|
      AlgIdeal.Quotient.eq_zero_iff_mem.mp (congrArg (Subtype.val : ↥Ibar2 → Q) h0)
    have hq_mem : q ∈ AlgIdeal.restrict Ibar2 N :=
      AlgIdeal.mem_restrict.mpr (AlgIdeal.mem_comap.mp huK')
    have hres_ne : AlgIdeal.restrict Ibar2 N ≠ ⊥ :=
      (AlgIdeal.ne_bot_iff _).mpr ⟨q, hq_mem, hq_ne⟩
    exact AlgIdeal.mem_restrict.mp ((heart_le_of_ne_bot hres_ne) hx)
  have hheartQ_ne : heart F Q ≠ ⊥ := by
    rcases (AlgIdeal.ne_bot_iff H').mp hH'_ne with ⟨x, hx, hx0⟩
    exact (AlgIdeal.ne_bot_iff (heart F Q)).mpr
      ⟨(x : Q), hH'_sub_heart x hx, fun h0 ↦ hx0 (Subtype.ext h0)⟩
  have hheartQ_sq_ne : heart F Q * heart F Q ≠ ⊥ := by
    have hsq_ne : H' * H' ≠ ⊥ := hH'_idem.symm ▸ hH'_ne
    by_contra hbot
    apply hsq_ne
    rw [AlgIdeal.mul_eq_bot_iff]; intro u hu v hv
    apply Subtype.ext
    change (u : Q) * (v : Q) = 0
    exact (AlgIdeal.mul_eq_bot_iff.mp hbot) (u : Q) (hH'_sub_heart u hu)
      (v : Q) (hH'_sub_heart v hv)
  have hQ_B : InClassB F Q := by
    rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff]
    exact ⟨hheartQ_ne, le_antisymm AlgIdeal.mul_le_left (heart_le_of_ne_bot hheartQ_sq_ne)⟩
  let K : AlgIdeal F A := AlgIdeal.comap π₁ Kbar
  refine ⟨K, ?_, ?_⟩
  · have hJK : J_A ≤ K := fun x hx ↦
      AlgIdeal.mem_comap.mpr (by rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hx]; exact Kbar.zero_mem)
    have hKbar_eq : AlgIdeal.map π₁ hπ₁ K = Kbar := AlgIdeal.map_comap_surjective π₁ hπ₁ Kbar
    let e : (A ⧸ K) ≃ₙₐ[F] Q :=
      (AlgIdeal.quotientQuotientEquivQuotient hJK).symm.trans (algIdealQuotEquivOfEq hKbar_eq)
    exact isBIdeal_iff.mpr ((inClassB_congr e).mpr hQ_B)
  · refine SetLike.ext fun x ↦ ?_
    rw [AlgIdeal.mem_restrict, ← hJA_res, AlgIdeal.mem_restrict, AlgIdeal.mem_comap]
    constructor
    · intro hxKbar
      have hinf : π₁ x.1 ∈ Ibar ⊓ Kbar :=
        AlgIdeal.mem_inf.mpr ⟨AlgIdeal.mem_map.mpr ⟨x.1, x.2, rfl⟩, hxKbar⟩
      rw [hIKbar, AlgIdeal.mem_bot] at hinf
      exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hinf
    · intro hxJA
      rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hxJA]
      exact Kbar.zero_mem

/-- Ambient-intersection form of `ℬ`-ideal extension: if `J ≤ I` are ideals of `A` and
`AlgIdeal.restrict I J` is a `ℬ`-ideal of `↥I`, then `K ⊓ I = J` for some `ℬ`-ideal `K` of `A`. -/
theorem prop1_exists_bIdeal_ambient_inf_eq {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) {I J : AlgIdeal F A} (hJI : J ≤ I)
    (hJ : IsBIdeal (AlgIdeal.restrict I J)) :
    ∃ K : AlgIdeal F A, IsBIdeal K ∧ K ⊓ I = J := by
  rcases prop1_exists_bIdeal_inf_eq hchar hJ with ⟨K, hK, hres⟩
  refine ⟨K, hK, SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases AlgIdeal.mem_inf.mp hx with ⟨hxK, hxI⟩
    have hmem : (⟨x, hxI⟩ : ↥I) ∈ AlgIdeal.restrict I K := AlgIdeal.mem_restrict.mpr hxK
    rw [hres, AlgIdeal.mem_restrict] at hmem
    exact hmem
  · have hxI : x ∈ I := hJI hx
    have hmem : (⟨x, hxI⟩ : ↥I) ∈ AlgIdeal.restrict I J := AlgIdeal.mem_restrict.mpr hx
    rw [← hres, AlgIdeal.mem_restrict] at hmem
    exact AlgIdeal.mem_inf.mpr ⟨hmem, hxI⟩

/-- Over a field `F` of characteristic not `2`, for any ideal `I` of a Novikov `F`-algebra `A`,
`andrunakievichRadical F ↥I` absorbs left and right multiplication by all elements of `A`. -/
theorem prop2_andrunakievichRadical_ideal {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    ∀ a : A, ∀ m ∈ andrunakievichRadical F ↥I,
      (⟨a * m.1, I.mul_mem_left a m.2⟩ : ↥I) ∈ andrunakievichRadical F ↥I ∧
      (⟨m.1 * a, I.mul_mem_right a m.2⟩ : ↥I) ∈ andrunakievichRadical F ↥I := by
  let M := andrunakievichRadical F ↥I
  have hM_And : InAndrunakievichClass F ↥M := inAndrunakievichClass_radicalIdeal ↥I
  have hQ_rad : ∀ K : AlgIdeal F (↥I ⧸ M), InAndrunakievichClass F ↥K → K = ⊥ := by
    have h := (isRadicalClass_iff.mp (isRadicalClass_inAndrunakievichClass F)).2.2 ↥I
    rwa [← andrunakievichRadical_def] at h
  let π := AlgIdeal.Quotient.mk M
  have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective M
  intro a
  have hL : ∀ m ∈ M, (⟨a * m.1, I.mul_mem_left a m.2⟩ : ↥I) ∈ M := by
    let L := supMulLeftIdeal M a
    let K := AlgIdeal.map π hπ L
    let ψ : ↥M →ₙₐ[F] ↥K :=
      { toFun := fun m ↦
          ⟨π ⟨a * m.1.1, I.mul_mem_left a m.1.2⟩,
            AlgIdeal.mem_map.mpr ⟨_, mul_left_mem_supMulLeftIdeal M a m.2, rfl⟩⟩
        map_smul' := fun r m ↦ Subtype.ext <| by
          change π ⟨a * (r • m.1).1, _⟩ = r • π ⟨a * m.1.1, _⟩
          rw [← AlgIdeal.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact mul_smul_comm r a m.1.1
        map_zero' := Subtype.ext <| by
          have h0 : (⟨a * (0 : ↥M).1.1, I.mul_mem_left a (0 : ↥M).1.2⟩ : ↥I) = 0 :=
            Subtype.ext (mul_zero a)
          change π ⟨a * (0 : ↥M).1.1, _⟩ = 0
          rw [h0, AlgIdeal.Quotient.mk_zero]
        map_add' := fun m₁ m₂ ↦ Subtype.ext <| by
          change π ⟨a * (m₁.1 + m₂.1).1, _⟩ = π ⟨a * m₁.1.1, _⟩ + π ⟨a * m₂.1.1, _⟩
          rw [← AlgIdeal.Quotient.mk_add]
          congr 1; apply Subtype.ext; exact mul_add a m₁.1.1 m₂.1.1
        map_mul' := fun m₁ m₂ ↦ Subtype.ext <| by
          change π ⟨a * (m₁.1 * m₂.1).1, _⟩ =
            π ⟨a * m₁.1.1, _⟩ * π ⟨a * m₂.1.1, _⟩
          rw [← AlgIdeal.Quotient.mk_mul]
          have hlhs : (⟨a * (m₁.1 * m₂.1).1, I.mul_mem_left a (m₁.1 * m₂.1).2⟩ : ↥I) ∈ M := by
            have hassoc := LeftPreLieRing.assoc_symm a m₁.1.1 m₂.1.1
            simp only [associator_apply] at hassoc
            let am₁ : ↥I := ⟨a * m₁.1.1, I.mul_mem_left a m₁.1.2⟩
            let m₁a : ↥I := ⟨m₁.1.1 * a, I.mul_mem_right a m₁.1.2⟩
            let am₂ : ↥I := ⟨a * m₂.1.1, I.mul_mem_left a m₂.1.2⟩
            have heq : (⟨a * (m₁.1 * m₂.1).1, I.mul_mem_left a (m₁.1 * m₂.1).2⟩ : ↥I) =
                am₁ * m₂.1 - m₁a * m₂.1 + m₁.1 * am₂ := by
              apply Subtype.ext
              change a * (m₁.1.1 * m₂.1.1) =
                (a * m₁.1.1) * m₂.1.1 - (m₁.1.1 * a) * m₂.1.1 + m₁.1.1 * (a * m₂.1.1)
              rw [← sub_zero ((a * m₁.1.1) * m₂.1.1 - (m₁.1.1 * a) * m₂.1.1 +
                  m₁.1.1 * (a * m₂.1.1)), ← sub_eq_zero.mpr hassoc]
              abel
            rw [heq]
            exact M.add_mem (M.sub_mem (M.mul_mem_left am₁ m₂.2) (M.mul_mem_left m₁a m₂.2))
              (M.mul_mem_right am₂ m₁.2)
          have hrhs : (⟨a * m₁.1.1, I.mul_mem_left a m₁.1.2⟩ : ↥I) *
              ⟨a * m₂.1.1, I.mul_mem_left a m₂.1.2⟩ ∈ M :=
            mul_left_mul_mul_left_mem M a m₁.2 m₂.1
          rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hlhs,
            AlgIdeal.Quotient.eq_zero_iff_mem.mpr hrhs] }
    have hψ : Function.Surjective ψ := fun y ↦ by
      rcases AlgIdeal.mem_map.mp y.2 with ⟨x, hxL, hπx⟩
      rcases mem_supMulLeftIdeal.mp hxL with ⟨m₁, hm₁, m₂, hm₂, hxeq⟩
      refine ⟨⟨m₂, hm₂⟩, Subtype.ext ?_⟩
      rw [← hπx]
      change π ⟨a * m₂.1, I.mul_mem_left a m₂.2⟩ = π x
      rw [AlgIdeal.Quotient.eq_iff]
      have hsub : (⟨a * m₂.1, I.mul_mem_left a m₂.2⟩ - x : ↥I) = -m₁ := by
        apply Subtype.ext
        change a * m₂.1 - x.1 = -m₁.1
        rw [hxeq]; abel
      rw [hsub]
      exact M.neg_mem hm₁
    have hK_bot : K = ⊥ := hQ_rad K (inAndrunakievichClass_of_surjective ψ hψ hM_And)
    intro m hm
    have hmem : π ⟨a * m.1, I.mul_mem_left a m.2⟩ ∈ K :=
      AlgIdeal.mem_map.mpr ⟨_, mul_left_mem_supMulLeftIdeal M a hm, rfl⟩
    rw [hK_bot, AlgIdeal.mem_bot] at hmem
    exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmem
  have hR : ∀ m ∈ M, (⟨m.1 * a, I.mul_mem_right a m.2⟩ : ↥I) ∈ M := by
    let R := supMulRightIdeal M a
    let K := AlgIdeal.map π hπ R
    let φ : ↥M →ₙₐ[F] ↥K :=
      { toFun := fun m ↦
          ⟨π ⟨m.1.1 * a, I.mul_mem_right a m.1.2⟩,
            AlgIdeal.mem_map.mpr ⟨_, mul_right_mem_supMulRightIdeal M a m.2, rfl⟩⟩
        map_smul' := fun r m ↦ Subtype.ext <| by
          change π ⟨(r • m.1).1 * a, _⟩ = r • π ⟨m.1.1 * a, _⟩
          rw [← AlgIdeal.Quotient.mk_smul]
          congr 1; apply Subtype.ext; exact smul_mul_assoc r m.1.1 a
        map_zero' := Subtype.ext <| by
          have h0 : (⟨(0 : ↥M).1.1 * a, I.mul_mem_right a (0 : ↥M).1.2⟩ : ↥I) = 0 :=
            Subtype.ext (zero_mul a)
          change π ⟨(0 : ↥M).1.1 * a, _⟩ = 0
          rw [h0, AlgIdeal.Quotient.mk_zero]
        map_add' := fun m₁ m₂ ↦ Subtype.ext <| by
          change π ⟨(m₁.1 + m₂.1).1 * a, _⟩ = π ⟨m₁.1.1 * a, _⟩ + π ⟨m₂.1.1 * a, _⟩
          rw [← AlgIdeal.Quotient.mk_add]
          congr 1; apply Subtype.ext; exact add_mul m₁.1.1 m₂.1.1 a
        map_mul' := fun m₁ m₂ ↦ Subtype.ext <| by
          change π ⟨(m₁.1 * m₂.1).1 * a, _⟩ =
            π ⟨m₁.1.1 * a, _⟩ * π ⟨m₂.1.1 * a, _⟩
          rw [← AlgIdeal.Quotient.mk_mul]
          have hlhs : (⟨(m₁.1 * m₂.1).1 * a, I.mul_mem_right a (m₁.1 * m₂.1).2⟩ : ↥I) ∈ M := by
            let m₁a : ↥I := ⟨m₁.1.1 * a, I.mul_mem_right a m₁.1.2⟩
            have heq : (⟨(m₁.1 * m₂.1).1 * a, I.mul_mem_right a (m₁.1 * m₂.1).2⟩ : ↥I) =
                m₁a * m₂.1 := by
              apply Subtype.ext
              change (m₁.1.1 * m₂.1.1) * a = (m₁.1.1 * a) * m₂.1.1
              exact LeftNovikovRing.mul_right_comm m₁.1.1 m₂.1.1 a
            rw [heq]
            exact M.mul_mem_left m₁a m₂.2
          have hrhs : (⟨m₁.1.1 * a, I.mul_mem_right a m₁.1.2⟩ : ↥I) *
              ⟨m₂.1.1 * a, I.mul_mem_right a m₂.1.2⟩ ∈ M :=
            mul_right_mul_mul_right_mem hchar M a m₁.2 m₂.2
          rw [AlgIdeal.Quotient.eq_zero_iff_mem.mpr hlhs,
            AlgIdeal.Quotient.eq_zero_iff_mem.mpr hrhs] }
    have hφ : Function.Surjective φ := fun y ↦ by
      rcases AlgIdeal.mem_map.mp y.2 with ⟨x, hxR, hπx⟩
      rcases mem_supMulRightIdeal.mp hxR with ⟨m₁, hm₁, m₂, hm₂, hxeq⟩
      refine ⟨⟨m₂, hm₂⟩, Subtype.ext ?_⟩
      rw [← hπx]
      change π ⟨m₂.1 * a, I.mul_mem_right a m₂.2⟩ = π x
      rw [AlgIdeal.Quotient.eq_iff]
      have hsub : (⟨m₂.1 * a, I.mul_mem_right a m₂.2⟩ - x : ↥I) = -m₁ := by
        apply Subtype.ext
        change m₂.1 * a - x.1 = -m₁.1
        rw [hxeq]; abel
      rw [hsub]
      exact M.neg_mem hm₁
    have hK_bot : K = ⊥ := hQ_rad K (inAndrunakievichClass_of_surjective φ hφ hM_And)
    intro m hm
    have hmem : π ⟨m.1 * a, I.mul_mem_right a m.2⟩ ∈ K :=
      AlgIdeal.mem_map.mpr ⟨_, mul_right_mem_supMulRightIdeal M a hm, rfl⟩
    rw [hK_bot, AlgIdeal.mem_bot] at hmem
    exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmem
  intro m hm
  exact ⟨hL m hm, hR m hm⟩

/-- The Andrunakievich radical `andrunakievichRadical F ↥I` of an ideal `I` of `A` viewed as a
two-sided ideal of the ambient Novikov algebra `A` (in characteristic not `2`). -/
def andrunakievichRadicalIdeal {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) : AlgIdeal F A :=
  AlgIdeal.ofSubIdeal (andrunakievichRadical F ↥I)
    (fun a x hx ↦ (prop2_andrunakievichRadical_ideal hchar I a x hx).1)
    (fun x hx a ↦ (prop2_andrunakievichRadical_ideal hchar I a x hx).2)

/-- Membership characterization for `andrunakievichRadicalIdeal hchar I`. -/
@[simp] theorem mem_andrunakievichRadicalIdeal {F : Type u} [Field F] {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) {I : AlgIdeal F A}
    {y : A} :
    y ∈ andrunakievichRadicalIdeal hchar I ↔
      ∃ hy : y ∈ I, (⟨y, hy⟩ : ↥I) ∈ andrunakievichRadical F ↥I :=
  AlgIdeal.mem_ofSubIdeal

/-- Ambient inclusion `andrunakievichRadicalIdeal hchar I ≤ I`. -/
theorem andrunakievichRadicalIdeal_le {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    andrunakievichRadicalIdeal hchar I ≤ I :=
  AlgIdeal.ofSubIdeal_le (andrunakievichRadical F ↥I) _ _

/-- Restricting `andrunakievichRadicalIdeal hchar I` back to `I` recovers
`andrunakievichRadical F ↥I`. -/
@[simp] theorem restrict_andrunakievichRadicalIdeal {F : Type u} [Field F] {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (I : AlgIdeal F A) :
    AlgIdeal.restrict I (andrunakievichRadicalIdeal hchar I) = andrunakievichRadical F ↥I :=
  AlgIdeal.restrict_ofSubIdeal (andrunakievichRadical F ↥I) _ _

/-- Over a field `F` of characteristic not `2`, the Andrunakievich radical is hereditary in the
variety of Novikov `F`-algebras. -/
theorem prop3_isHereditaryRadical_andrunakievich (F : Type u) [Field F] (hchar : (2 : F) ≠ 0) :
    IsHereditaryRadical (InAndrunakievichClass.{u, v} F) := by
  have hRad := isRadicalClass_inAndrunakievichClass.{u, v} F
  rw [isHereditaryRadical_iff_of_isRadicalClass hRad]
  refine ⟨fun A _ _ hA I ↦ ?_, fun A _ _ hA I ↦ ?_⟩
  · let M_A := andrunakievichRadicalIdeal hchar I
    have hMA_le : M_A ≤ I := andrunakievichRadicalIdeal_le hchar I
    have hMA_res : AlgIdeal.restrict I M_A = andrunakievichRadical F ↥I :=
      restrict_andrunakievichRadicalIdeal hchar I
    let e : ↥M_A ≃ₙₐ[F] ↥(andrunakievichRadical F ↥I) :=
      { toFun := fun x ↦
          ⟨⟨x.1, hMA_le x.2⟩, ((mem_andrunakievichRadicalIdeal hchar).mp x.2).2⟩
        invFun := fun y ↦ ⟨y.1.1, (mem_andrunakievichRadicalIdeal hchar).mpr ⟨y.1.2, y.2⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hMA_And : InAndrunakievichClass F ↥M_A :=
      (inAndrunakievichClass_congr e).mpr (inAndrunakievichClass_radicalIdeal ↥I)
    have hMA_bot : M_A = ⊥ := by
      have hle : M_A ≤ radicalIdeal (InAndrunakievichClass.{u, v} F) A := le_radicalIdeal hMA_And
      rw [hA] at hle
      exact le_bot_iff.mp hle
    rw [← andrunakievichRadical_def, ← hMA_res, hMA_bot, AlgIdeal.restrict_bot]
  · by_contra hne
    have hI_not_And : ¬ InAndrunakievichClass F ↥I := fun hI_And ↦ by
      have htop_And : InAndrunakievichClass F ↥(⊤ : AlgIdeal F ↥I) :=
        (inAndrunakievichClass_congr idealTopEquiv).mpr hI_And
      have htop_le : (⊤ : AlgIdeal F ↥I) ≤ radicalIdeal (InAndrunakievichClass.{u, v} F) ↥I :=
        le_radicalIdeal htop_And
      exact hne (top_le_iff.mp htop_le)
    rw [inAndrunakievichClass_iff_forall_not_isBIdeal] at hI_not_And
    push Not at hI_not_And
    rcases hI_not_And with ⟨J, hJ⟩
    rcases prop1_exists_bIdeal_inf_eq hchar hJ with ⟨K, hK, _⟩
    have hA_And : InAndrunakievichClass F A := by
      have htop_R : InAndrunakievichClass F ↥(⊤ : AlgIdeal F A) := by
        have htop : (⊤ : AlgIdeal F A) = andrunakievichRadical F A := by
          rw [andrunakievichRadical_def, hA]
        rw [htop]
        exact inAndrunakievichClass_radicalIdeal A
      exact (inAndrunakievichClass_congr idealTopEquiv).mp htop_R
    exact (inAndrunakievichClass_iff_forall_not_isBIdeal.mp hA_And) K hK

/-- Over a field `F` of characteristic not `2`, the heart of any nonzero ideal `I` of an algebra
`A` in class `ℬ` equals the restriction of `heart F A` to `I`. -/
theorem heart_ideal_eq_restrict_of_inClassB {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (hB : InClassB F A) {I : AlgIdeal F A}
    (hI : I ≠ ⊥) : heart F ↥I = AlgIdeal.restrict I (heart F A) := by
  let H := heart F A
  let H_I : AlgIdeal F ↥I := AlgIdeal.restrict I H
  rcases restrict_heart_props_of_inClassB hB hI with ⟨hHI_ne, hHI_simp, hHI_idem⟩
  obtain ⟨K, hK_inf, hKmax⟩ := exists_maximal_inf_eq_bot H_I
  have hK_sp : IsSemiprimeAlgebra F (↥I ⧸ K) := by
    rw [isSemiprimeAlgebra_quotient_iff]; intro L hLL
    by_contra hnot
    have hK_lt : K < K ⊔ L := lt_of_le_of_ne le_sup_left fun heq ↦
      hnot (le_sup_right.trans heq.symm.le)
    have hinf_ne : (K ⊔ L) ⊓ H_I ≠ ⊥ := fun hbot ↦
      hK_lt.ne' (le_antisymm (hKmax _ hbot le_sup_left) le_sup_left)
    have hres_ne : AlgIdeal.restrict H_I (K ⊔ L) ≠ ⊥ := by
      rw [ne_eq, AlgIdeal.restrict_eq_bot_iff, inf_comm]; exact hinf_ne
    have hres_top : AlgIdeal.restrict H_I (K ⊔ L) = ⊤ :=
      ((AlgIdeal.isSimple_iff_algIdeal.mp hHI_simp).2 _).resolve_left hres_ne
    have hHI_le : H_I ≤ K ⊔ L := AlgIdeal.restrict_eq_top_iff.mp hres_top
    have hKL_sq : (K ⊔ L) * (K ⊔ L) ≤ K := by
      rw [AlgIdeal.mul_le]; intro x hx y hy
      rcases AlgIdeal.mem_sup.mp hx with ⟨k₁, hk₁, l₁, hl₁, rfl⟩
      rcases AlgIdeal.mem_sup.mp hy with ⟨k₂, hk₂, l₂, hl₂, rfl⟩
      rw [add_mul, mul_add, mul_add]
      exact K.add_mem (K.add_mem (K.mul_mem_right k₂ hk₁) (K.mul_mem_right l₂ hk₁))
        (K.add_mem (K.mul_mem_left l₁ hk₂) (hLL (AlgIdeal.mul_mem_mul hl₁ hl₂)))
    have hHI_le_K : H_I ≤ K :=
      hHI_idem.symm.trans_le ((AlgIdeal.mul_mono hHI_le hHI_le).trans hKL_sq)
    exact hHI_ne (le_bot_iff.mp (hK_inf ▸ le_inf hHI_le_K le_rfl))
  let K_A : AlgIdeal F A := liftIdealOfSemiprimeQuotient hchar K hK_sp
  have hKA_res : AlgIdeal.restrict I K_A = K := restrict_liftIdealOfSemiprimeQuotient hchar K hK_sp
  have hKA_bot : K_A = ⊥ := by
    by_contra hKA_ne
    have hHI_le_K : H_I ≤ K := by
      rw [← hKA_res]
      exact AlgIdeal.restrict_mono (heart_le_of_ne_bot hKA_ne)
    exact hHI_ne (le_bot_iff.mp (hK_inf ▸ le_inf hHI_le_K le_rfl))
  have hK_bot : K = ⊥ := by rw [← hKA_res, hKA_bot, AlgIdeal.restrict_bot]
  refine le_antisymm (heart_le_of_ne_bot hHI_ne) (le_heart_iff.mpr fun J hJ ↦ ?_)
  have hJH_ne : J ⊓ H_I ≠ ⊥ := fun hbot ↦ by
    have hJK : J ≤ K := hKmax J hbot (hK_bot ▸ bot_le)
    rw [hK_bot, le_bot_iff] at hJK
    exact hJ hJK
  have hres_ne : AlgIdeal.restrict H_I J ≠ ⊥ := by
    rw [ne_eq, AlgIdeal.restrict_eq_bot_iff, inf_comm]; exact hJH_ne
  have hres_top : AlgIdeal.restrict H_I J = ⊤ :=
    ((AlgIdeal.isSimple_iff_algIdeal.mp hHI_simp).2 _).resolve_left hres_ne
  exact AlgIdeal.restrict_eq_top_iff.mp hres_top

/-- Over a field `F` of characteristic not `2`, every nonzero ideal `I` of an algebra `A` in `ℬ`
also lies in `ℬ`, and its heart maps identically onto the heart of `A`. -/
theorem prop4_inClassB_ideal_and_heart_eq {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) (hB : InClassB F A) {I : AlgIdeal F A}
    (hI : I ≠ ⊥) :
    InClassB F ↥I ∧
      (heart F ↥I).toSubmodule.map I.toSubmodule.subtype = (heart F A).toSubmodule := by
  have hheart_eq : heart F ↥I = AlgIdeal.restrict I (heart F A) :=
    heart_ideal_eq_restrict_of_inClassB hchar hB hI
  have hH_le : heart F A ≤ I := heart_le_of_ne_bot hI
  rcases restrict_heart_props_of_inClassB hB hI with ⟨hHI_ne, _, hHI_idem⟩
  refine ⟨?_, ?_⟩
  · rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff, hheart_eq]
    exact ⟨hHI_ne, hHI_idem⟩
  · rw [hheart_eq]
    ext y
    simp only [Submodule.mem_map, AlgIdeal.mem_toSubmodule, Submodule.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨x, _, hxH, hxy⟩ ↦ hxy ▸ AlgIdeal.mem_restrict.mp hxH,
      fun hyH ↦ ⟨y, hH_le hyH, AlgIdeal.mem_restrict.mpr hyH, rfl⟩⟩

end Propositions

/-! ### Characterization of the Andrunakievich radical (`ℬ`-ideal intersection) -/

section Theorem2

/-- Over a field `F` of characteristic not `2`, every algebra in `ℬ` is `𝒜`-semisimple. -/
theorem andrunakievichRadical_eq_bot_of_inClassB {F : Type u} [Field F] {C : Type v}
    [LeftNovikovRing C] [LeftNovikovAlgebra F C] (hchar : (2 : F) ≠ 0) (hC : InClassB F C) :
    andrunakievichRadical F C = ⊥ := by
  by_contra hne
  have hB : InClassB F ↥(andrunakievichRadical F C) :=
    (prop4_inClassB_ideal_and_heart_eq hchar hC hne).1
  have hAnd : InAndrunakievichClass F ↥(andrunakievichRadical F C) :=
    inAndrunakievichClass_radicalIdeal C
  exact (inAndrunakievichClass_iff.mp hAnd) ↥(andrunakievichRadical F C)
    (NonUnitalAlgHom.id F _) Function.surjective_id hB

/-- Over a field `F` of characteristic not `2`, `andrunakievichRadical F A` lies in every
`ℬ`-ideal of `A`. -/
theorem andrunakievichRadical_le_of_isBIdeal {F : Type u} [Field F] {A : Type v} [LeftNovikovRing A]
    [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) {J : AlgIdeal F A} (hJ : IsBIdeal J) :
    andrunakievichRadical F A ≤ J := by
  let π := AlgIdeal.Quotient.mk J
  have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective J
  let R := andrunakievichRadical F A
  let M : AlgIdeal F (A ⧸ J) := AlgIdeal.map π hπ R
  have hM_And : InAndrunakievichClass F ↥M :=
    inAndrunakievichClass_of_surjective (idealMapHom π hπ R) (idealMapHom_surjective π hπ R)
      (inAndrunakievichClass_radicalIdeal A)
  have hrad_bot : andrunakievichRadical F (A ⧸ J) = ⊥ :=
    andrunakievichRadical_eq_bot_of_inClassB hchar (isBIdeal_iff.mp hJ)
  have hM_bot : M = ⊥ := le_bot_iff.mp <| by
    rw [← hrad_bot, andrunakievichRadical_def]
    exact le_radicalIdeal hM_And
  intro x hx
  have hxM : π x ∈ M := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
  rw [hM_bot, AlgIdeal.mem_bot] at hxM
  exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hxM

/-- Over a field `F` of characteristic not `2`, the Andrunakievich radical of `A` equals the
intersection of all `ℬ`-ideals of `A`. -/
theorem theorem2_andrunakievichRadical_eq_sInf_bIdeals {F : Type u} [Field F] {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) :
    andrunakievichRadical F A = sInf {J : AlgIdeal F A | IsBIdeal J} := by
  let I : AlgIdeal F A := sInf {J : AlgIdeal F A | IsBIdeal J}
  refine le_antisymm (le_sInf fun J hJ ↦ andrunakievichRadical_le_of_isBIdeal hchar hJ) ?_
  have hHer := (isHereditaryRadical_iff.mp
    (prop3_isHereditaryRadical_andrunakievich.{u, v} F hchar)).2 A I
  rw [← andrunakievichRadical_def, ← andrunakievichRadical_def] at hHer
  by_contra hnot
  have hne_top : andrunakievichRadical F ↥I ≠ ⊤ := fun htop ↦ by
    rw [htop, Eq.comm, AlgIdeal.restrict_eq_top_iff] at hHer
    exact hnot hHer
  have hnot_And : ¬ InAndrunakievichClass F ↥I := fun hI_And ↦ by
    have htop_And : InAndrunakievichClass F ↥(⊤ : AlgIdeal F ↥I) :=
      (inAndrunakievichClass_congr idealTopEquiv).mpr hI_And
    have htop_le : (⊤ : AlgIdeal F ↥I) ≤ andrunakievichRadical F ↥I := by
      rw [andrunakievichRadical_def]; exact le_radicalIdeal htop_And
    exact hne_top (top_le_iff.mp htop_le)
  rw [inAndrunakievichClass_iff_forall_not_isBIdeal] at hnot_And
  push Not at hnot_And
  rcases hnot_And with ⟨J, hJ⟩
  rcases prop1_exists_bIdeal_inf_eq hchar hJ with ⟨K, hK, hres⟩
  have hIK : I ≤ K := sInf_le hK
  have hJ_top : J = ⊤ := hres ▸ AlgIdeal.restrict_eq_top_iff.mpr hIK
  exact hJ.ne_top hJ_top

/-- Over a field `F` of characteristic not `2`, the quotient `A ⧸ andrunakievichRadical F A`
embeds as a subdirect product of the family `{A ⧸ J | IsBIdeal J}` of subdirectly irreducible
Novikov algebras with idempotent heart. -/
theorem theorem2_subdirect_product_quotient_andrunakievichRadical {F : Type u} [Field F]
    {A : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) :
    ∃ (Φ : (A ⧸ andrunakievichRadical F A) →ₙₐ[F]
        ∀ J : {J : AlgIdeal F A // IsBIdeal J}, A ⧸ J.1),
      Function.Injective Φ ∧
      ∀ J : {J : AlgIdeal F A // IsBIdeal J}, Function.Surjective (fun q ↦ Φ q J) := by
  let R := andrunakievichRadical F A
  have hR : R = sInf {J : AlgIdeal F A | IsBIdeal J} :=
    theorem2_andrunakievichRadical_eq_sInf_bIdeals hchar
  let Φ₀ : A →ₙₐ[F] ∀ J : {J : AlgIdeal F A // IsBIdeal J}, A ⧸ J.1 :=
    { toFun := fun x J ↦ AlgIdeal.Quotient.mk J.1 x
      map_smul' := fun r x ↦ funext fun J ↦ AlgIdeal.Quotient.mk_smul J.1 r x
      map_zero' := funext fun J ↦ AlgIdeal.Quotient.mk_zero J.1
      map_add' := fun x y ↦ funext fun J ↦ AlgIdeal.Quotient.mk_add J.1 x y
      map_mul' := fun x y ↦ funext fun J ↦ AlgIdeal.Quotient.mk_mul J.1 x y }
  have hvanish : ∀ x ∈ R, Φ₀ x = 0 := fun x hx ↦ funext fun J ↦ by
    have hxs : x ∈ sInf {K : AlgIdeal F A | IsBIdeal K} := hR ▸ hx
    have hxJ : x ∈ J.1 := (AlgIdeal.mem_sInf.mp hxs) J.1 J.2
    exact AlgIdeal.Quotient.eq_zero_iff_mem.mpr hxJ
  let Φ := AlgIdeal.Quotient.lift R Φ₀ hvanish
  refine ⟨Φ, fun q₁ q₂ hq ↦ ?_, fun J y ↦ ?_⟩
  · rw [← sub_eq_zero] at hq ⊢
    rw [← map_sub] at hq
    obtain ⟨x, hx⟩ := AlgIdeal.Quotient.mk_surjective R (q₁ - q₂)
    rw [← hx, AlgIdeal.Quotient.lift_mk] at hq
    rw [← hx, AlgIdeal.Quotient.eq_zero_iff_mem, hR, AlgIdeal.mem_sInf]
    intro J hJ
    exact AlgIdeal.Quotient.eq_zero_iff_mem.mp (congrFun hq ⟨J, hJ⟩)
  · obtain ⟨x, rfl⟩ := AlgIdeal.Quotient.mk_surjective J.1 y
    exact ⟨AlgIdeal.Quotient.mk R x, congrFun (AlgIdeal.Quotient.lift_mk R Φ₀ hvanish x) J⟩

end Theorem2

/-! ### Finite-dimensional equivalence of Baer, solvable, and Andrunakievich radicals -/

section Theorem3

/-- Every finite-dimensional prime algebra belongs to the class `ℬ` of subdirectly irreducible
algebras with idempotent heart (characteristic-free). -/
theorem inClassB_of_isPrime_finiteDimensional {F : Type u} [Field F] {B : Type v}
    [NonUnitalNonAssocRing B] [Module F B] [FiniteDimensional F B] (hP : IsPrimeAlgebra F B) :
    InClassB F B := by
  have hnt : Nontrivial B := hP.nontrivial
  have htop_ne : (⊤ : AlgIdeal F B) ≠ ⊥ := by
    rw [AlgIdeal.ne_bot_iff]
    obtain ⟨b, hb0⟩ := exists_ne (0 : B)
    exact ⟨b, AlgIdeal.mem_top b, hb0⟩
  let D : Set ℕ := {n : ℕ | ∃ H : AlgIdeal F B, H ≠ ⊥ ∧ Module.finrank F H.toSubmodule = n}
  have hD_ne : D.Nonempty := ⟨Module.finrank F (⊤ : AlgIdeal F B).toSubmodule, ⊤, htop_ne, rfl⟩
  rcases Nat.sInf_mem hD_ne with ⟨H, hH_ne, hH_min⟩
  have hH_le_all : ∀ I : AlgIdeal F B, I ≠ ⊥ → H ≤ I := fun I hI ↦ by
    have hinf_ne : I ⊓ H ≠ ⊥ := fun hbot ↦
      (isPrimeAlgebra_iff.mp hP).2 I H hI hH_ne
        (le_bot_iff.mp (AlgIdeal.mul_le_inf.trans hbot.le))
    have hle_rank : Module.finrank F H.toSubmodule ≤ Module.finrank F (I ⊓ H).toSubmodule := by
      rw [hH_min]; exact Nat.sInf_le ⟨I ⊓ H, hinf_ne, rfl⟩
    have hrank_le : Module.finrank F (I ⊓ H).toSubmodule ≤ Module.finrank F H.toSubmodule :=
      Submodule.finrank_mono (AlgIdeal.toSubmodule_le_toSubmodule.mpr inf_le_right)
    have heq_sub : (I ⊓ H).toSubmodule = H.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq (AlgIdeal.toSubmodule_le_toSubmodule.mpr inf_le_right)
        (le_antisymm hrank_le hle_rank)
    exact inf_eq_right.mp (AlgIdeal.toSubmodule_injective heq_sub)
  have hheart_eq : heart F B = H :=
    le_antisymm (heart_le_of_ne_bot hH_ne) (le_heart_iff.mpr hH_le_all)
  rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff, hheart_eq]
  refine ⟨hH_ne, le_antisymm AlgIdeal.mul_le_left (hH_le_all (H * H) ?_)⟩
  exact (isPrimeAlgebra_iff.mp hP).2 H H hH_ne hH_ne

private theorem exists_finset_sInf_eq_sInf_of_finiteDimensional {F : Type u} [Field F] {C : Type v}
    [NonUnitalNonAssocRing C] [Module F C] [FiniteDimensional F C] {T : Set (AlgIdeal F C)}
    (hT : T.Nonempty) :
    ∃ S : Finset (AlgIdeal F C),
      (S : Set (AlgIdeal F C)) ⊆ T ∧ sInf (S : Set (AlgIdeal F C)) = sInf T := by
  classical
  let D : Set ℕ :=
    {n : ℕ | ∃ S : Finset (AlgIdeal F C),
      (S : Set (AlgIdeal F C)) ⊆ T ∧
        Module.finrank F (sInf (S : Set (AlgIdeal F C))).toSubmodule = n}
  obtain ⟨K₀, hK₀⟩ := hT
  have hD_ne : D.Nonempty :=
    ⟨Module.finrank F (sInf (({K₀} : Finset (AlgIdeal F C)) : Set (AlgIdeal F C))).toSubmodule,
      {K₀}, by simp [hK₀], rfl⟩
  rcases Nat.sInf_mem hD_ne with ⟨S, hST, hS_min⟩
  refine ⟨S, hST, le_antisymm (le_sInf fun K hKT ↦ ?_) (sInf_le_sInf hST)⟩
  let S' := insert K S
  have hS'T : (S' : Set (AlgIdeal F C)) ⊆ T := by
    intro L hL
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hL) with rfl | hLS
    · exact hKT
    · exact hST (Finset.mem_coe.mpr hLS)
  have hinf_le : sInf (S' : Set (AlgIdeal F C)) ≤ sInf (S : Set (AlgIdeal F C)) :=
    sInf_le_sInf fun L hL ↦ Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hL))
  have hle_rank : Module.finrank F (sInf (S : Set (AlgIdeal F C))).toSubmodule ≤
      Module.finrank F (sInf (S' : Set (AlgIdeal F C))).toSubmodule := by
    rw [hS_min]; exact Nat.sInf_le ⟨S', hS'T, rfl⟩
  have hrank_le : Module.finrank F (sInf (S' : Set (AlgIdeal F C))).toSubmodule ≤
      Module.finrank F (sInf (S : Set (AlgIdeal F C))).toSubmodule :=
    Submodule.finrank_mono (AlgIdeal.toSubmodule_le_toSubmodule.mpr hinf_le)
  have heq : sInf (S' : Set (AlgIdeal F C)) = sInf (S : Set (AlgIdeal F C)) :=
    AlgIdeal.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_eq (AlgIdeal.toSubmodule_le_toSubmodule.mpr hinf_le)
        (le_antisymm hrank_le hle_rank))
  rw [← heq]
  exact sInf_le (Finset.mem_coe.mpr (Finset.mem_insert_self K S))

/-- Over a field `F` of characteristic not `2`, every semiprime finite-dimensional Novikov
`F`-algebra `A` embeds as a finite subdirect product of prime quotient algebras `A ⧸ K`. -/
theorem exists_finset_prime_sInf_eq_bot_of_isSemiprime_finiteDimensional {F : Type u} [Field F]
    {A : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0)
    [FiniteDimensional F A] (hsp : IsSemiprimeAlgebra F A) :
    ∃ S : Finset (AlgIdeal F A),
      (∀ K ∈ S, IsPrimeAlgebra F (A ⧸ K)) ∧ sInf (S : Set (AlgIdeal F A)) = ⊥ := by
  by_cases hsub : Subsingleton A
  · refine ⟨∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Subsingleton.elim _ _⟩
  · have hnt : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    have havoid : ∀ I : AlgIdeal F A, I ≠ ⊥ → ∃ K : AlgIdeal F A, IsBIdeal K ∧ ¬ I ≤ K := by
      intro I hI
      let D : Set ℕ :=
        {n : ℕ | ∃ H : AlgIdeal F A, H ≤ I ∧ H ≠ ⊥ ∧ Module.finrank F H.toSubmodule = n}
      have hD_ne : D.Nonempty := ⟨Module.finrank F I.toSubmodule, I, le_rfl, hI, rfl⟩
      rcases Nat.sInf_mem hD_ne with ⟨H, hHI, hH_ne, hH_min⟩
      have hH_min' : ∀ K : AlgIdeal F A, K ≤ H → K = ⊥ ∨ K = H := fun K hKH ↦ by
        by_cases hK : K = ⊥
        · exact Or.inl hK
        · right
          have hle_rank : Module.finrank F H.toSubmodule ≤ Module.finrank F K.toSubmodule := by
            rw [hH_min]; exact Nat.sInf_le ⟨K, hKH.trans hHI, hK, rfl⟩
          have hrank_le : Module.finrank F K.toSubmodule ≤ Module.finrank F H.toSubmodule :=
            Submodule.finrank_mono (AlgIdeal.toSubmodule_le_toSubmodule.mpr hKH)
          exact AlgIdeal.toSubmodule_injective
            (Submodule.eq_of_le_of_finrank_eq (AlgIdeal.toSubmodule_le_toSubmodule.mpr hKH)
              (le_antisymm hrank_le hle_rank))
      have hH_sq : H * H ≠ ⊥ := fun hbot ↦ hH_ne ((isSemiprimeAlgebra_iff.mp hsp) H hbot)
      have hH_simp : IsSimple F ↥H :=
        ((isSimple_or_sq_eq_bot_of_minimal_ideal hH_ne hH_min').resolve_left hH_sq).1
      have hH_B : InClassB F ↥H := by
        rcases AlgIdeal.isSimple_iff_algIdeal.mp hH_simp with ⟨⟨x, y, hxy⟩, hsimp⟩
        have htop_ne : (⊤ : AlgIdeal F ↥H) ≠ ⊥ := by
          rw [AlgIdeal.ne_bot_iff]; exact ⟨x * y, AlgIdeal.mem_top _, hxy⟩
        have hheart_eq : heart F ↥H = ⊤ := by
          refine le_antisymm le_top (le_heart_iff.mpr fun L hL ↦ ?_)
          exact ((hsimp L).resolve_left hL).symm.le
        have htop_sq_ne : (⊤ : AlgIdeal F ↥H) * ⊤ ≠ ⊥ := by
          rw [ne_eq, AlgIdeal.mul_eq_bot_iff]; push Not
          exact ⟨x, AlgIdeal.mem_top x, y, AlgIdeal.mem_top y, hxy⟩
        rw [inClassB_iff, hasIdempotentHeart_iff, isSubdirectlyIrreducible_iff, hheart_eq]
        exact ⟨htop_ne, (hsimp (⊤ * ⊤)).resolve_left htop_sq_ne⟩
      have hbot_B : IsBIdeal (⊥ : AlgIdeal F ↥H) :=
        isBIdeal_iff.mpr ((inClassB_congr quotientBotEquiv).mpr hH_B)
      rcases prop1_exists_bIdeal_inf_eq hchar hbot_B with ⟨K, hK, hres⟩
      refine ⟨K, hK, fun hIK ↦ ?_⟩
      have hHK : AlgIdeal.restrict H K = ⊤ := AlgIdeal.restrict_eq_top_iff.mpr (hHI.trans hIK)
      have htop_bot : (⊤ : AlgIdeal F ↥H) = ⊥ := hHK.symm.trans hres
      rcases (AlgIdeal.ne_bot_iff H).mp hH_ne with ⟨x, hxH, hx0⟩
      have hx_bot : (⟨x, hxH⟩ : ↥H) ∈ (⊥ : AlgIdeal F ↥H) := htop_bot ▸ AlgIdeal.mem_top _
      exact hx0 (congrArg Subtype.val (AlgIdeal.mem_bot.mp hx_bot))
    have htop_ne : (⊤ : AlgIdeal F A) ≠ ⊥ := by
      rw [AlgIdeal.ne_bot_iff]
      obtain ⟨a, ha0⟩ := exists_ne (0 : A)
      exact ⟨a, AlgIdeal.mem_top a, ha0⟩
    obtain ⟨K₀, hK₀, _⟩ := havoid ⊤ htop_ne
    let T : Set (AlgIdeal F A) := {K : AlgIdeal F A | IsBIdeal K}
    have hsInf_bot : sInf T = ⊥ := by
      by_contra hne
      obtain ⟨K, hK, hnot⟩ := havoid (sInf T) hne
      exact hnot (sInf_le hK)
    rcases exists_finset_sInf_eq_sInf_of_finiteDimensional (T := T) ⟨K₀, hK₀⟩ with
      ⟨S, hST, hS_eq⟩
    refine ⟨S, fun K hKS ↦ ?_, hS_eq.trans hsInf_bot⟩
    exact (inClassB_iff.mp (isBIdeal_iff.mp (hST (Finset.mem_coe.mpr hKS)))).isPrimeAlgebra

/-- Over a field `F` of characteristic not `2`, in any finite-dimensional Novikov `F`-algebra `A`,
the Baer radical coincides with the Andrunakievich radical. -/
theorem theorem3_baerRadical_eq_andrunakievichRadical {F : Type u} [Field F] {A : Type v}
    [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0) [FiniteDimensional F A] :
    baerRadical F A = andrunakievichRadical F A := by
  refine le_antisymm ?_ ?_
  · refine baerRadical_le_of_isSemiprime ?_
    rw [isSemiprimeAlgebra_quotient_iff]; intro L hLL
    rw [theorem2_andrunakievichRadical_eq_sInf_bIdeals hchar] at hLL ⊢
    refine le_sInf fun J hJ ↦ ?_
    have hJ_sp : IsSemiprimeAlgebra F (A ⧸ J) :=
      (inClassB_iff.mp (isBIdeal_iff.mp hJ)).isPrimeAlgebra.isSemiprimeAlgebra
    exact (isSemiprimeAlgebra_quotient_iff.mp hJ_sp) L (hLL.trans (sInf_le hJ))
  · let B := baerRadical F A
    let C := A ⧸ B
    have hC_sp : IsSemiprimeAlgebra F C := isSemiprimeAlgebra_quotient_baerRadical F A
    have hAC_bot : andrunakievichRadical F C = ⊥ := by
      by_contra hAC_ne
      rcases exists_finset_prime_sInf_eq_bot_of_isSemiprime_finiteDimensional hchar hC_sp with
        ⟨S, hS_prime, hS_bot⟩
      have hex : ∃ K ∈ S, ¬ andrunakievichRadical F C ≤ K := by
        by_contra hle
        push Not at hle
        exact hAC_ne (le_bot_iff.mp (hS_bot ▸ le_sInf fun K hK ↦ hle K (Finset.mem_coe.mp hK)))
      rcases hex with ⟨K, hKS, hnot⟩
      let π_K := AlgIdeal.Quotient.mk K
      have hπ_K : Function.Surjective π_K := AlgIdeal.Quotient.mk_surjective K
      let Cbar := C ⧸ K
      have hCbar_B : InClassB F Cbar := inClassB_of_isPrime_finiteDimensional (hS_prime K hKS)
      let M : AlgIdeal F Cbar := AlgIdeal.map π_K hπ_K (andrunakievichRadical F C)
      have hM_ne : M ≠ ⊥ := fun hbot ↦ hnot fun x hx ↦ by
        have hmx : π_K x ∈ M := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hbot, AlgIdeal.mem_bot] at hmx
        exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmx
      have hM_B : InClassB F ↥M := (prop4_inClassB_ideal_and_heart_eq hchar hCbar_B hM_ne).1
      have hM_And : InAndrunakievichClass F ↥M :=
        inAndrunakievichClass_of_surjective (idealMapHom π_K hπ_K (andrunakievichRadical F C))
          (idealMapHom_surjective π_K hπ_K (andrunakievichRadical F C))
          (inAndrunakievichClass_radicalIdeal C)
      exact (inAndrunakievichClass_iff.mp hM_And) ↥M (NonUnitalAlgHom.id F _)
        Function.surjective_id hM_B
    let π := AlgIdeal.Quotient.mk B
    have hπ : Function.Surjective π := AlgIdeal.Quotient.mk_surjective B
    let R_bar : AlgIdeal F C := AlgIdeal.map π hπ (andrunakievichRadical F A)
    have hR_And : InAndrunakievichClass F ↥R_bar :=
      inAndrunakievichClass_of_surjective (idealMapHom π hπ (andrunakievichRadical F A))
        (idealMapHom_surjective π hπ (andrunakievichRadical F A))
        (inAndrunakievichClass_radicalIdeal A)
    have hR_bot : R_bar = ⊥ := le_bot_iff.mp <| by
      rw [← hAC_bot, andrunakievichRadical_def]; exact le_radicalIdeal hR_And
    intro x hx
    have hmx : π x ∈ R_bar := AlgIdeal.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hR_bot, AlgIdeal.mem_bot] at hmx
    exact AlgIdeal.Quotient.eq_zero_iff_mem.mp hmx

/-- Over a field `F` of characteristic not `2`, in any finite-dimensional Novikov `F`-algebra `A`,
the Baer radical, the Andrunakievich radical, and the solvable radical all coincide. -/
theorem theorem3_baerRadical_eq_solvableRadical_eq_andrunakievichRadical {F : Type u} [Field F]
    {A : Type v} [LeftNovikovRing A] [LeftNovikovAlgebra F A] (hchar : (2 : F) ≠ 0)
    [FiniteDimensional F A] :
    baerRadical F A = andrunakievichRadical F A ∧ baerRadical F A = solvableRadical F A :=
  ⟨theorem3_baerRadical_eq_andrunakievichRadical hchar,
    baerRadical_eq_solvableRadical_of_finiteDimensional F A⟩

end Theorem3

end Papers.arxiv_2212_13358
