module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chungan Ji, Dasheng Wei, "On the number of
   certain Galois extensions of local fields", arXiv:2207.06575,
   https://arxiv.org/abs/2207.06575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Papers.arxiv_2207_06575.Notation
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative

import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Relrank
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Papers.arxiv_2207_06575.GroupSubgroups
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.NumberTheory.LocalField.FiniteExtension.SquareClass
import TauCeti.NumberTheory.Multiquadratic.Degree
import TauCeti.NumberTheory.Multiquadratic.Galois.Group
import TauCeti.RingTheory.Norm.Units

/-!
# Cubic Subfield Characterization and Square-Class Galois Descent for `A₄` Extensions

This module develops the group-theoretic characterization of `A₄`-extensions and the Kummer /
square-class Galois descent infrastructure used in Proposition 4.2 of Chungan Ji and Dasheng Wei,
"On the number of certain Galois extensions of local fields" (`arXiv:2207.06575v1`).

Specifically, for a finite extension `F / ℚ_[2]`, every `A₄`-Galois extension `K / F` admits a
unique abelian cubic subfield `F' ≤ K`, and under `G' = Gal(F' / F) ≃ ℤ/3ℤ`, the fixed points of
`G'` on `F'ˣ / (F'ˣ)²` coincide with `Fˣ / (Fˣ)²`.

## Main declarations

* `Papers.«arxiv-2207.06575».not_index_eq_two_alternatingFour`,
  `Papers.«arxiv-2207.06575».nonempty_mulEquiv_alternatingFour_of_natCard_eq_twelve`:
  subgroup-index and `V₄ ⋊ C₃ ≃* A₄` characterizations of `alternatingGroup (Fin 4)`.
* `Papers.«arxiv-2207.06575».cubicSubfieldOfAlternatingFour`: the unique abelian cubic subextension
  contained in an `A₄`-Galois extension of `F`, with `cubicSubfieldOfAlternatingFour_eq_iff`.
* `Papers.«arxiv-2207.06575».quadKummerF'`, `Papers.«arxiv-2207.06575».kummerField`,
  `Papers.«arxiv-2207.06575».squareSubmodule`: Kummer correspondence between quadratic and
  biquadratic subextensions of `SeparableClosure F / F'` and `𝔽₂`-subspaces of
  `SquareClassGroup F'`.
* `Papers.«arxiv-2207.06575».normSquareClass`, `Papers.«arxiv-2207.06575».galActionSquareClass`:
  `𝔽₂`-linear norm and Galois action maps on `SquareClassGroup F'`.
* `Papers.«arxiv-2207.06575».card_ker_normSquareClass`: exact cardinality
  `|ker(N_{F'/F})| = 2^{2m}`.
* `Papers.«arxiv-2207.06575».fixedPoints_galAction_eq_range`: Galois descent identity
  `(F'ˣ / (F'ˣ)²)^{G'} = Fˣ / (Fˣ)²`.

## Source correspondence

* `main.tex`, Section 4, proof of Proposition 4.2 (preliminaries
  and part (1)): `cubicSubfieldOfAlternatingFour`, `card_ker_normSquareClass`,
  `fixedPoints_galAction_eq_range`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_06575

open ValuativeRel TauCeti IntermediateField

/-! ### 1. Group-theoretic characterization of `A₄` and cubic subfields -/

section AlternatingFourCharacterization

private lemma card_alternatingFour : Nat.card (alternatingGroup (Fin 4)) = 12 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- `alternatingGroup (Fin 4)` has no subgroup of index `2`. -/
theorem not_index_eq_two_alternatingFour (H : Subgroup (alternatingGroup (Fin 4))) :
    H.index ≠ 2 := by
  classical
  intro hidx
  have hmul := H.index_mul_card; rw [hidx, card_alternatingFour] at hmul
  have hcard : Nat.card H = 6 := by omega
  let sqSet : Finset (alternatingGroup (Fin 4)) :=
    Finset.univ.image (fun g : alternatingGroup (Fin 4) ↦ g ^ 2)
  have hsub : sqSet ⊆ Finset.univ.filter (fun g ↦ g ∈ H) := fun x hx ↦ by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.sq_mem_of_index_two hidx g⟩
  have hle := Finset.card_le_card hsub
  rw [show sqSet.card = 9 by decide] at hle
  have hfc : (Finset.univ.filter (fun g : alternatingGroup (Fin 4) ↦ g ∈ H)).card = 6 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hcard]
  omega

/-- Any non-abelian group of order `12` with a normal Klein four-subgroup is isomorphic to
`alternatingGroup (Fin 4)`. -/
theorem nonempty_mulEquiv_alternatingFour_of_natCard_eq_twelve
    {G : Type*} [Group G] (hcard : Nat.card G = 12) (hncomm : ¬ IsMulCommutative G)
    (H : Subgroup G) [H.Normal] (hH : IsKleinFour H) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype G := Fintype.ofFinite G
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨s, hs_ord⟩ := exists_prime_orderOf_dvd_card (G := G) 3
    (by rw [← Nat.card_eq_fintype_card, hcard]; decide)
  let P : Subgroup G := Subgroup.zpowers s
  have hP_card : Nat.card P = 3 := by rw [Nat.card_zpowers, hs_ord]
  have hP_idx : P.index = 4 := by have hm := P.index_mul_card; rw [hP_card, hcard] at hm; omega
  have hP_not_norm : ¬ P.Normal := by
    intro hPn
    have hinf_bot : H ⊓ P = ⊥ := Subgroup.eq_bot_of_card_eq _ <|
      Nat.eq_one_of_dvd_coprimes (by decide : Nat.Coprime 4 3)
        (hH.card_four ▸ Subgroup.card_dvd_of_le inf_le_left)
        (hP_card ▸ Subgroup.card_dvd_of_le inf_le_right)
    have hcomm_hp : ∀ h ∈ H, ∀ p ∈ P, h * p = p * h := fun h hh p hp ↦ by
      have he1 : h * p * h⁻¹ * p⁻¹ = 1 := Subgroup.mem_bot.mp <| hinf_bot ▸ Subgroup.mem_inf.mpr
        ⟨by simpa [mul_assoc] using H.mul_mem hh (‹H.Normal›.conj_mem h⁻¹ (H.inv_mem hh) p),
          P.mul_mem (hPn.conj_mem p hp h) (P.inv_mem hp)⟩
      calc h * p = (h * p * h⁻¹ * p⁻¹) * (p * h) := by group
        _ = p * h := by rw [he1, one_mul]
    have _ : IsMulCommutative H := IsMulCommutative.of_comm <|
      Commute.of_orderOf_dvd_two fun h ↦ orderOf_dvd_of_pow_eq_one
        (by have := Monoid.pow_exponent_eq_one h; rwa [hH.exponent_two] at this)
    let φ : H × P →* G :=
      { toFun := fun ⟨h, p⟩ ↦ (h : G) * (p : G)
        map_one' := by simp
        map_mul' := fun ⟨h₁, p₁⟩ ⟨h₂, p₂⟩ ↦ by
          change (h₁ : G) * h₂ * ((p₁ : G) * p₂) = ((h₁ : G) * p₁) * ((h₂ : G) * p₂)
          rw [mul_assoc (h₁ : G), ← mul_assoc (h₂ : G), hcomm_hp h₂ h₂.2 p₁ p₁.2,
            mul_assoc (p₁ : G), mul_assoc (h₁ : G)] }
    have hφ_inj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun ⟨h, p⟩ hp1 ↦ by
      change (h : G) * (p : G) = 1 at hp1
      have hhP : (h : G) ∈ H ⊓ P := ⟨h.2, (eq_inv_of_mul_eq_one_left hp1) ▸ P.inv_mem p.2⟩
      rw [hinf_bot, Subgroup.mem_bot] at hhP
      ext <;> simp [hhP, show (p : G) = 1 by simpa [hhP] using hp1]
    let e : H × P ≃* G := MulEquiv.ofBijective φ <|
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
          ← Nat.card_eq_fintype_card, hH.card_four, hP_card, hcard]⟩
    have _ : IsMulCommutative (H × P) := inferInstance
    exact hncomm ⟨⟨fun a b ↦ by
      simpa [map_mul] using congrArg e (IsMulCommutative.is_comm.comm (e.symm a) (e.symm b))⟩⟩
  have hcore_bot : P.normalCore = ⊥ := by
    have hne : P.normalCore ≠ P := fun heq ↦ hP_not_norm (heq ▸ Subgroup.normalCore_normal P)
    have hdvd := Subgroup.card_dvd_of_le (Subgroup.normalCore_le P)
    have hpos : 0 < Nat.card P.normalCore := Nat.card_pos
    rcases (Nat.dvd_prime Nat.prime_three).mp (hP_card ▸ hdvd) with h1 | h3
    · exact Subgroup.card_eq_one.mp h1
    · exact absurd (Subgroup.eq_of_le_of_card_ge (Subgroup.normalCore_le P)
        (by rw [h3, hP_card])) hne
  let e4 : (G ⧸ P) ≃ Fin 4 := Finite.equivFinOfCardEq (by rw [← Subgroup.index_eq_card, hP_idx])
  let ψ : G →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom e4).toMonoidHom.comp (MulAction.toPermHom G (G ⧸ P))
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
    have hg1 := (Equiv.permCongrHom e4).injective (by simpa [ψ] using hg)
    rw [← hcore_bot, Subgroup.normalCore_eq_ker]
    exact hg1
  have hrange_idx : ψ.range.index = 2 := by
    have hm := ψ.range.index_mul_card
    rw [Nat.card_congr (MonoidHom.ofInjective hψ_inj).toEquiv.symm, hcard,
      Nat.card_perm, Nat.card_fin] at hm
    simp only [Nat.factorial] at hm; omega
  exact ⟨(MonoidHom.ofInjective hψ_inj).trans
    (MulEquiv.subgroupCongr (Equiv.Perm.eq_alternatingGroup_of_index_eq_two hrange_idx))⟩

private lemma existsUnique_abelian_three_le_of_mem_alternatingFour
    (F : Type*) [Field F] {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) :
    ∃! F' ∈ abelianExtensionSet F 3, F' ≤ K := by
  have _ : FiniteDimensional F K := finiteDimensional_of_mem_galoisExtensionSet hK
  obtain ⟨_, ⟨e⟩⟩ := hK
  obtain ⟨N₀, hN₀idx, hN₀uniq⟩ := existsUnique_index_eq_three_alternatingFour
  let N : Subgroup Gal(K/F) := N₀.comap e.toMonoidHom
  have hN_map : N.map e.toMonoidHom = N₀ :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective N₀
  have hN_idx : N.index = 3 := by
    rw [← Subgroup.index_map_equiv e (H := N),
      show N.map (e : Gal(K/F) →* alternatingGroup (Fin 4)) = N₀ from hN_map, hN₀idx]
  have hN₀_eq : N₀ = alternatingGroup.kleinFour (Fin 4) :=
    eq_kleinFour_of_index_eq_three_alternatingFour hN₀idx
  have _ : N.Normal := by
    have _ : N₀.Normal := hN₀_eq ▸ normal_kleinFour_alternatingFour
    exact Subgroup.Normal.comap inferInstance e.toMonoidHom
  let F'_K : IntermediateField F K := IntermediateField.fixedField N
  let F' : IntermediateField F (SeparableClosure F) := IntermediateField.lift F'_K
  have hF'_deg : Module.finrank F F' = 3 := by
    rw [← (IntermediateField.liftAlgEquiv F'_K).toLinearEquiv.finrank_eq,
      IntermediateField.finrank_eq_fixingSubgroup_index,
      IntermediateField.fixingSubgroup_fixedField, hN_idx]
  have _ : IsGalois F F'_K := IsGalois.of_fixedField_normal_subgroup N
  have _ : IsGalois F F' := IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv F'_K)
  have heq_gal : Gal(F'/F) ≃* Multiplicative (ZMod 3) :=
    (AlgEquiv.autCongr (IntermediateField.liftAlgEquiv F'_K).symm).trans
      ((IsGalois.normalAutEquivQuotient N).symm.trans
        ((QuotientGroup.congr N (alternatingGroup.kleinFour (Fin 4)) e
          (hN_map.trans hN₀_eq)).trans alternatingFourQuotientKleinFourMulEquivZMod))
  have _ : IsMulCommutative Gal(F'/F) :=
    ⟨⟨fun a b ↦ heq_gal.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  refine ⟨F', ⟨⟨hF'_deg, ⟨⟩⟩, IntermediateField.lift_le F'_K⟩, fun F'' ⟨⟨hF''_deg, _⟩, hF''K⟩ ↦ ?_⟩
  let F''_K : IntermediateField F K := IntermediateField.restrict hF''K
  have hfix_idx : F''_K.fixingSubgroup.index = 3 := by
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index K F''_K,
      ← (IntermediateField.restrictAlgEquiv hF''K).toLinearEquiv.finrank_eq, hF''_deg]
  have hmap_eq : F''_K.fixingSubgroup.map e.toMonoidHom = N.map e.toMonoidHom :=
    (hN₀uniq _ (by
      have hm := Subgroup.index_map_equiv (H := F''_K.fixingSubgroup) e
      exact (show (F''_K.fixingSubgroup.map e.toMonoidHom).index =
        (F''_K.fixingSubgroup.map (e : Gal(K/F) →* alternatingGroup (Fin 4))).index from rfl).trans
        (hm.trans hfix_idx))).trans hN_map.symm
  have hF_eq : F''_K = F'_K := by
    rw [← IsGalois.fixedField_fixingSubgroup F''_K, Subgroup.map_injective e.injective hmap_eq]
  simpa only [F''_K, IntermediateField.lift_restrict] using
    congrArg (IntermediateField.lift (F := K)) hF_eq

/-- The unique abelian cubic subextension of an `A₄`-Galois extension `K / F` (and `⊥`
otherwise). -/
def cubicSubfieldOfAlternatingFour (F : Type*) [Field F]
    (K : IntermediateField F (SeparableClosure F)) :
    IntermediateField F (SeparableClosure F) := by
  classical
  exact if hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)) then
    (existsUnique_abelian_three_le_of_mem_alternatingFour F hK).choose
  else ⊥

/-- For any `A₄`-Galois extension `K / F`, `cubicSubfieldOfAlternatingFour F K` belongs to
`abelianExtensionSet F 3`. -/
theorem cubicSubfieldOfAlternatingFour_mem_abelianExtensionSet (F : Type*) [Field F]
    {K : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4))) :
    cubicSubfieldOfAlternatingFour F K ∈ abelianExtensionSet F 3 := by
  classical
  dsimp [cubicSubfieldOfAlternatingFour]
  split_ifs with h
  · exact (existsUnique_abelian_three_le_of_mem_alternatingFour F h).choose_spec.1.1
  · exact absurd hK h

/-- For an `A₄`-Galois extension `K / F` and an abelian cubic extension `F' / F`,
`cubicSubfieldOfAlternatingFour F K = F'` holds if and only if `F' ≤ K`. -/
theorem cubicSubfieldOfAlternatingFour_eq_iff (F : Type*) [Field F]
    {K F' : IntermediateField F (SeparableClosure F)}
    (hK : K ∈ galoisExtensionSet F (alternatingGroup (Fin 4)))
    (hF' : F' ∈ abelianExtensionSet F 3) :
    cubicSubfieldOfAlternatingFour F K = F' ↔ F' ≤ K := by
  classical
  dsimp [cubicSubfieldOfAlternatingFour]
  split_ifs with h
  · have hspec := (existsUnique_abelian_three_le_of_mem_alternatingFour F h).choose_spec
    exact ⟨fun eq ↦ eq ▸ hspec.1.2, fun hF'K ↦ (hspec.2 F' ⟨hF', hF'K⟩).symm⟩
  · exact absurd hK h

end AlternatingFourCharacterization

/-! ### 2. Square-class `𝔽₂`-linear algebra, Kummer fields, and `(F'ˣ/(F'ˣ)²)^{G'} = Fˣ/(Fˣ)²` -/

section SquareClassGaloisDescent

private lemma zmod_two_cases (t : ZMod 2) : t = 0 ∨ t = 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · exact Or.inl rfl
  · right
    have hlt : t.val < 2 := t.isLt
    have hne : t.val ≠ 0 := fun h ↦ ht (ZMod.val_injective 2 h)
    have h1 : (1 : ZMod 2).val = 1 := by decide
    exact ZMod.val_injective 2 (by omega)

private lemma zmod_two_add_self {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (x : V) :
    x + x = 0 := by
  simpa [two_smul] using show (2 : ZMod 2) • x = 0 by
    rw [show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- Elements of the `ZMod 2`-span of `{c, a}` are `0`, `c`, `a`, or `c + a`. -/
theorem mem_span_pair_zmod_two_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (c a x : V) :
    x ∈ Submodule.span (ZMod 2) ({c, a} : Set V) ↔ x = 0 ∨ x = c ∨ x = a ∨ x = c + a := by
  rw [Submodule.mem_span_pair]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, s, rfl⟩
    rcases zmod_two_cases r with rfl | rfl <;> rcases zmod_two_cases s with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, by simp⟩
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

/-- Two distinct nonzero vectors in a `ZMod 2`-module are `ZMod 2`-linearly independent. -/
theorem linearIndependent_pair_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    LinearIndependent (ZMod 2) ![x, y] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 • x + g 1 • y = 0 := by simpa [Fin.sum_univ_two] using hg
  rcases zmod_two_cases (g 0) with hg0 | hg0 <;>
    rcases zmod_two_cases (g 1) with hg1 | hg1
  · fin_cases i <;> [exact hg0; exact hg1]
  · rw [hg0, zero_smul, zero_add, hg1, one_smul] at h0; exact absurd h0 hy
  · rw [hg0, one_smul, hg1, zero_smul, add_zero] at h0; exact absurd h0 hx
  · rw [hg0, one_smul, hg1, one_smul] at h0
    exact absurd (by simpa [add_assoc, zmod_two_add_self] using congrArg (· + y) h0) hxy

/-- The `ZMod 2`-span of two distinct nonzero vectors has dimension `2`. -/
theorem finrank_span_pair_zmod_two {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {c a : V} (hc : c ≠ 0) (ha0 : a ≠ 0) (hac : a ≠ c) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({c, a} : Set V)) = 2 := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hli := linearIndependent_pair_zmod_two hc ha0 hac.symm
  have hsp : ({c, a} : Set V) = Set.range ![c, a] := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
  rw [hsp, finrank_span_eq_card hli, Fintype.card_fin]

/-- A representative of a nonzero square class is not a square in `K`. -/
theorem not_isSquare_of_squareClass_ne_zero {K : Type*} [Field K] {x : SquareClassGroup K}
    (hx0 : x ≠ 0) : ¬ IsSquare ((Additive.toMul (Quotient.out x) : Kˣ) : K) := fun ⟨c, hc⟩ ↦
  hx0 <| by
    have hc0 : c ≠ 0 := fun h0 ↦ (Additive.toMul (Quotient.out x)).ne_zero (by simp [hc, h0])
    rw [← squareClass_toMul_out x, squareClass_eq_zero_iff]
    exact ⟨Units.mk0 c hc0, Units.ext (by simpa [sq] using hc)⟩

/-- Every element of `F'` has a square root in `SeparableClosure F` when `(2 : F') ≠ 0`. -/
theorem exists_sq_eq_sep {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0) (a : F') :
    ∃ r : SeparableClosure F, r ^ 2 = algebraMap F' (SeparableClosure F) a := by
  have : NeZero (2 : F') := ⟨h2'⟩
  have : NeZero ((2 : ℕ) : SeparableClosure F) :=
    NeZero.nat_of_injective (algebraMap F' (SeparableClosure F)).injective
  exact IsSepClosed.exists_pow_nat_eq (algebraMap F' (SeparableClosure F) a) 2

/-- The quadratic Kummer subextension `F'(√z)` of `SeparableClosure F / F'` attached to a square
class `z : SquareClassGroup F'`. -/
@[expose] def quadKummerF' {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    (z : SquareClassGroup F') : IntermediateField F' (SeparableClosure F) :=
  let a : F'ˣ := Additive.toMul (Quotient.out z)
  IntermediateField.adjoin F' {(exists_sq_eq_sep F' h2' (a : F')).choose}

/-- `quadKummerF' F' h2' (squareClass u)` equals `F'⟮r⟯` for any square root `r` of `u`. -/
theorem quadKummerF'_squareClass_eq_adjoin {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    {u : F'ˣ} {r : SeparableClosure F}
    (hr : r ^ 2 = algebraMap F' (SeparableClosure F) (u : F')) :
    quadKummerF' F' h2' (squareClass u) = IntermediateField.adjoin F' {r} := by
  let b : F'ˣ := Additive.toMul (Quotient.out (squareClass u))
  have hb : squareClass b = squareClass u := squareClass_toMul_out (squareClass u)
  have hsq : IsSquare ((b : F') * (u : F')) := by
    obtain ⟨c, hc⟩ := (squareClass_eq_iff_isSquare_mul b u).mp hb
    exact ⟨c, by simpa [sq] using congrArg Units.val hc⟩
  exact TauCeti.IntermediateField.adjoin_simple_eq_of_isSquare_mul
    (exists_sq_eq_sep F' h2' (b : F')).choose_spec hr b.ne_zero u.ne_zero hsq

private lemma quadKummerF'_zero {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0) :
    quadKummerF' F' h2' 0 = ⊥ := by
  simpa using quadKummerF'_squareClass_eq_adjoin F' h2' (u := (1 : F'ˣ)) (r := 1) (by simp)

/-- The multiquadratic Kummer extension over `F'` generated by a submodule
`W ≤ SquareClassGroup F'`, viewed as an intermediate field over `F`. -/
@[expose] def kummerField {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    (W : Submodule (ZMod 2) (SquareClassGroup F')) :
    IntermediateField F (SeparableClosure F) :=
  (⨆ z ∈ W, quadKummerF' F' h2' z).restrictScalars F

/-- Definitional formula for `kummerField` as a restricted join over `W`. -/
theorem kummerField_eq_restrictScalars {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    (W : Submodule (ZMod 2) (SquareClassGroup F')) :
    kummerField F' h2' W = (⨆ z ∈ W, quadKummerF' F' h2' z).restrictScalars F := rfl

/-- The base field `F'` is contained in `kummerField F' h2' W`. -/
theorem le_kummerField {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    (W : Submodule (ZMod 2) (SquareClassGroup F')) :
    F' ≤ kummerField F' h2' W := fun x hx ↦ by
  rw [kummerField_eq_restrictScalars]
  change x ∈ ⨆ z ∈ W, quadKummerF' F' h2' z
  have hle : quadKummerF' F' h2' 0 ≤ ⨆ z ∈ W, quadKummerF' F' h2' z :=
    le_iSup₂ (f := fun z (_ : z ∈ W) ↦ quadKummerF' F' h2' z) 0 (Submodule.zero_mem W)
  exact hle ((quadKummerF' F' h2' 0).algebraMap_mem ⟨x, hx⟩)

/-- The `ZMod 2`-submodule of `SquareClassGroup F'` consisting of classes whose square roots lie
in `K`. -/
@[expose] def squareSubmodule {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    (K : IntermediateField F' (SeparableClosure F)) :
    Submodule (ZMod 2) (SquareClassGroup F') where
  carrier := {z | quadKummerF' F' h2' z ≤ K}
  zero_mem' := by
    have h0 : quadKummerF' F' h2' 0 = ⊥ := by
      simpa using quadKummerF'_squareClass_eq_adjoin F' h2' (u := (1 : F'ˣ)) (r := 1) (by simp)
    rw [Set.mem_ofPred_eq, h0]; exact bot_le
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq] at hx hy ⊢
    let a : F'ˣ := Additive.toMul (Quotient.out x)
    let b : F'ˣ := Additive.toMul (Quotient.out y)
    obtain ⟨ra, hra⟩ := exists_sq_eq_sep F' h2' (a : F')
    obtain ⟨rb, hrb⟩ := exists_sq_eq_sep F' h2' (b : F')
    have hraK : ra ∈ K := ((by rw [← squareClass_toMul_out x,
      quadKummerF'_squareClass_eq_adjoin F' h2' hra] : quadKummerF' F' h2' x = _) ▸ hx)
      (IntermediateField.mem_adjoin_simple_self F' ra)
    have hrbK : rb ∈ K := ((by rw [← squareClass_toMul_out y,
      quadKummerF'_squareClass_eq_adjoin F' h2' hrb] : quadKummerF' F' h2' y = _) ▸ hy)
      (IntermediateField.mem_adjoin_simple_self F' rb)
    rw [show x + y = squareClass (a * b) by
        rw [squareClass_mul, squareClass_toMul_out, squareClass_toMul_out],
      quadKummerF'_squareClass_eq_adjoin F' h2' (r := ra * rb)
        (by rw [mul_pow, hra, hrb, Units.val_mul, map_mul]),
      IntermediateField.adjoin_simple_le_iff]
    exact K.mul_mem hraK hrbK
  smul_mem' r x hx := by
    have hr : r = 0 ∨ r = 1 := by
      rcases eq_or_ne r 0 with rfl | ht
      · exact Or.inl rfl
      · right
        have hlt : r.val < 2 := r.isLt
        have hne : r.val ≠ 0 := fun h ↦ ht (ZMod.val_injective 2 h)
        have h1 : (1 : ZMod 2).val = 1 := by decide
        exact ZMod.val_injective 2 (by omega)
    rcases hr with rfl | rfl
    · have h0 : quadKummerF' F' h2' 0 = ⊥ := by
        simpa using quadKummerF'_squareClass_eq_adjoin F' h2' (u := (1 : F'ˣ)) (r := 1) (by simp)
      rw [zero_smul, Set.mem_ofPred_eq, h0]; exact bot_le
    · simpa using hx

@[simp]
theorem mem_squareSubmodule_iff {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} {h2' : (2 : F') ≠ 0}
    {K : IntermediateField F' (SeparableClosure F)} {z : SquareClassGroup F'} :
    z ∈ squareSubmodule F' h2' K ↔ quadKummerF' F' h2' z ≤ K := Iff.rfl

private lemma quadKummerF'_le_adjoin_pair {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    {u₀ u₁ : F'ˣ} {r₀ r₁ : SeparableClosure F}
    (hr₀ : r₀ ^ 2 = algebraMap F' (SeparableClosure F) (u₀ : F'))
    (hr₁ : r₁ ^ 2 = algebraMap F' (SeparableClosure F) (u₁ : F'))
    {z : SquareClassGroup F'}
    (hz : z ∈ Submodule.span (ZMod 2) ({squareClass u₀, squareClass u₁} : Set _)) :
    quadKummerF' F' h2' z ≤ IntermediateField.adjoin F' {r₀, r₁} := by
  rw [mem_span_pair_zmod_two_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · rw [quadKummerF'_zero]; exact bot_le
  · rw [quadKummerF'_squareClass_eq_adjoin F' h2' hr₀, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F' _ (by simp)
  · rw [quadKummerF'_squareClass_eq_adjoin F' h2' hr₁, IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.subset_adjoin F' _ (by simp)
  · rw [← squareClass_mul, quadKummerF'_squareClass_eq_adjoin F' h2' (r := r₀ * r₁) (by
      rw [mul_pow, hr₀, hr₁, Units.val_mul, map_mul]), IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mul_mem _ (IntermediateField.subset_adjoin F' _ (by simp))
      (IntermediateField.subset_adjoin F' _ (by simp))

/-- If `quadKummerF' F' h2' z ≤ K_F'` and `r ^ 2 = u` represents `z = squareClass u`, then
`r ∈ K_F'`. -/
theorem mem_of_quadKummerF'_le {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} {h2' : (2 : F') ≠ 0}
    {K_F' : IntermediateField F' (SeparableClosure F)} {z : SquareClassGroup F'}
    (hz : quadKummerF' F' h2' z ≤ K_F') {u : F'ˣ} (hu : squareClass u = z)
    {r : SeparableClosure F} (hr : r ^ 2 = algebraMap F' (SeparableClosure F) (u : F')) :
    r ∈ (K_F' : Set (SeparableClosure F)) := by
  have hq : quadKummerF' F' h2' z = IntermediateField.adjoin F' {r} := by
    rw [← hu, quadKummerF'_squareClass_eq_adjoin F' h2' hr]
  exact hz (hq ▸ IntermediateField.mem_adjoin_simple_self F' r)

/-- The join of `quadKummerF'` over the span of `{squareClass u₀, squareClass u₁}` equals
`F'⟮r₀, r₁⟯`. -/
theorem iSup_quadKummerF'_span_pair {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    {u₀ u₁ : F'ˣ} {r₀ r₁ : SeparableClosure F}
    (hr₀ : r₀ ^ 2 = algebraMap F' (SeparableClosure F) (u₀ : F'))
    (hr₁ : r₁ ^ 2 = algebraMap F' (SeparableClosure F) (u₁ : F')) :
    (⨆ z ∈ Submodule.span (ZMod 2) ({squareClass u₀, squareClass u₁} : Set _),
        quadKummerF' F' h2' z) =
      IntermediateField.adjoin F' {r₀, r₁} := by
  let W := Submodule.span (ZMod 2) ({squareClass u₀, squareClass u₁} : Set _)
  refine le_antisymm (iSup₂_le fun z hz ↦ quadKummerF'_le_adjoin_pair F' h2' hr₀ hr₁ hz) ?_
  rw [IntermediateField.adjoin_le_iff]
  rintro y (hy | hy) <;> rw [hy]
  · have hle : quadKummerF' F' h2' (squareClass u₀) ≤ ⨆ z ∈ W, quadKummerF' F' h2' z :=
      le_iSup₂ (f := fun z (_ : z ∈ W) ↦ quadKummerF' F' h2' z) (squareClass u₀)
        (Submodule.subset_span (Set.mem_insert _ _))
    have hmem : r₀ ∈ quadKummerF' F' h2' (squareClass u₀) := by
      rw [quadKummerF'_squareClass_eq_adjoin F' h2' hr₀]
      exact IntermediateField.mem_adjoin_simple_self F' r₀
    exact hle hmem
  · have hle : quadKummerF' F' h2' (squareClass u₁) ≤ ⨆ z ∈ W, quadKummerF' F' h2' z :=
      le_iSup₂ (f := fun z (_ : z ∈ W) ↦ quadKummerF' F' h2' z) (squareClass u₁)
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hmem : r₁ ∈ quadKummerF' F' h2' (squareClass u₁) := by
      rw [quadKummerF'_squareClass_eq_adjoin F' h2' hr₁]
      exact IntermediateField.mem_adjoin_simple_self F' r₁
    exact hle hmem

/-- Kummer correspondence inverse: `squareSubmodule` of `F'(r₀, r₁)` is the `ZMod 2`-span of
`{squareClass (d 0), squareClass (d 1)}`. -/
theorem squareSubmodule_adjoin_range {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (h2' : (2 : F') ≠ 0)
    {d : Fin 2 → F'ˣ} {root : Fin 2 → SeparableClosure F}
    (hroot : ∀ i, root i ^ 2 = algebraMap F' (SeparableClosure F) (d i : F')) :
    squareSubmodule F' h2' (IntermediateField.adjoin F' (Set.range root)) =
      Submodule.span (ZMod 2) ({squareClass (d 0), squareClass (d 1)} : Set _) := by
  have : NeZero (2 : F') := ⟨h2'⟩
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro z hz
    let v : F'ˣ := Additive.toMul (Quotient.out z)
    obtain ⟨y, hy⟩ := exists_sq_eq_sep F' h2' (v : F')
    have hyK : y ∈ IntermediateField.adjoin F' (Set.range root) :=
      mem_of_quadKummerF'_le hz (squareClass_toMul_out z) hy
    obtain ⟨T, s, hs⟩ := TauCeti.Multiquadratic.squareClass_of_sq_mem_fintype
      (fun i ↦ (d i : F')) root hroot hy hyK
    have hs0 : s ≠ 0 := fun h0 ↦ v.ne_zero (by simp [hs, h0])
    rw [← squareClass_toMul_out z, show Additive.toMul (Quotient.out z) = v from rfl,
      (Units.ext (by simpa [sq] using hs) : v = Units.mk0 s hs0 ^ 2 * ∏ i ∈ T, d i),
      squareClass_mul, squareClass_pow,
      show (2 : ℕ) • squareClass (Units.mk0 s hs0) = 0 by
        rw [← squareClass_pow, show Units.mk0 s hs0 ^ 2 = Units.mk0 s hs0 * Units.mk0 s hs0 from
          pow_two _, squareClass_eq_zero_iff]; exact ⟨_, rfl⟩,
      zero_add, squareClass_prod]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span (by fin_cases i <;> simp)
  · rintro z (rfl | rfl) <;> rw [SetLike.mem_coe, mem_squareSubmodule_iff]
    · rw [quadKummerF'_squareClass_eq_adjoin F' h2' (hroot 0),
        IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin F' _ ⟨0, rfl⟩
    · rw [quadKummerF'_squareClass_eq_adjoin F' h2' (hroot 1),
        IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin F' _ ⟨1, rfl⟩

/-- The `ZMod 2`-linear norm map on square classes `F'ˣ / (F'ˣ)² → Fˣ / (Fˣ)²`. -/
def normSquareClass (F : Type*) [Field F]
    (F' : IntermediateField F (SeparableClosure F)) :
    SquareClassGroup F' →ₗ[ZMod 2] SquareClassGroup F :=
  (elementaryTwoQuotientEquivSquareClassGroup (K := F)).toLinearMap.comp
    ((elementaryTwoQuotientMap (TauCeti.Algebra.normUnits F (S := F'))).comp
      (elementaryTwoQuotientEquivSquareClassGroup (K := F')).symm.toLinearMap)

@[simp]
theorem normSquareClass_apply (F : Type*) [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (u : F'ˣ) :
    normSquareClass F F' (squareClass u) = squareClass (TauCeti.Algebra.normUnits F u) := by
  have hu : (elementaryTwoQuotientEquivSquareClassGroup (K := F')).symm (squareClass u) =
      elementaryTwoQuotientMk u :=
    (elementaryTwoQuotientEquivSquareClassGroup (K := F')).injective (by
      rw [LinearEquiv.apply_symm_apply, elementaryTwoQuotientEquivSquareClassGroup_mk])
  rw [normSquareClass, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, hu, elementaryTwoQuotientMap_mk,
    elementaryTwoQuotientEquivSquareClassGroup_mk]

/-- For a cubic extension `F' / F`, `normSquareClass F F'` is a left inverse to
`(algebraMap F F').squareClassMap`. -/
theorem normSquareClass_comp_algebraMap (F : Type*) [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (hdeg : Module.finrank F F' = 3)
    (x : SquareClassGroup F) :
    normSquareClass F F' ((algebraMap F F').squareClassMap x) = x := by
  rw [← squareClass_toMul_out x]
  set a : Fˣ := Additive.toMul (Quotient.out x)
  rw [RingHom.squareClassMap_apply, normSquareClass_apply]
  change squareClass (TauCeti.Algebra.normUnits F
    (Units.map (algebraMap F F' : F →* F') a)) = squareClass a
  rw [TauCeti.Algebra.normUnits_unitsMap_algebraMap, hdeg, squareClass_pow,
    show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, ← squareClass_pow,
    show a ^ 2 = a * a from pow_two a, (squareClass_eq_zero_iff _).mpr ⟨a, rfl⟩, zero_add]

/-- The natural square-class map `Fˣ / (Fˣ)² → F'ˣ / (F'ˣ)²` is injective when `[F' : F] = 3`. -/
theorem algebraMap_squareClassMap_injective (F : Type*) [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (hdeg : Module.finrank F F' = 3) :
    Function.Injective ((algebraMap F F').squareClassMap) :=
  Function.LeftInverse.injective (normSquareClass_comp_algebraMap F F' hdeg)

/-- The `ZMod 2`-linear action of `σ ∈ Gal(F' / F)` on `SquareClassGroup F'`. -/
def galActionSquareClass {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ : Gal(F'/F)) :
    SquareClassGroup F' ≃ₗ[ZMod 2] SquareClassGroup F' :=
  LinearEquiv.ofLinearMap (σ.toRingEquiv.toRingHom.squareClassMap)
    (σ.symm.toRingEquiv.toRingHom.squareClassMap)
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change σ.toRingEquiv.toRingHom.squareClassMap
        (σ.symm.toRingEquiv.toRingHom.squareClassMap x) = x
      rw [← LinearMap.comp_apply, ← RingHom.squareClassMap_comp,
        show σ.toRingEquiv.toRingHom.comp σ.symm.toRingEquiv.toRingHom = RingHom.id F' by
          ext y; simp, RingHom.squareClassMap_id, LinearMap.id_apply])
    (by
      ext x
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change σ.symm.toRingEquiv.toRingHom.squareClassMap
        (σ.toRingEquiv.toRingHom.squareClassMap x) = x
      rw [← LinearMap.comp_apply, ← RingHom.squareClassMap_comp,
        show σ.symm.toRingEquiv.toRingHom.comp σ.toRingEquiv.toRingHom = RingHom.id F' by
          ext y; simp, RingHom.squareClassMap_id, LinearMap.id_apply])

@[simp]
theorem galActionSquareClass_apply {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ : Gal(F'/F)) (u : F'ˣ) :
    galActionSquareClass F' σ (squareClass u) = squareClass (Units.map σ.toMonoidHom u) :=
  RingHom.squareClassMap_apply σ.toRingEquiv.toRingHom u

private lemma galActionSquareClass_mul {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ τ : Gal(F'/F))
    (x : SquareClassGroup F') :
    galActionSquareClass F' (σ * τ) x =
      galActionSquareClass F' σ (galActionSquareClass F' τ x) := by
  rw [← squareClass_toMul_out x]; simp only [galActionSquareClass_apply]; rfl

@[simp]
private lemma galActionSquareClass_one {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (x : SquareClassGroup F') :
    galActionSquareClass F' 1 x = x := by
  rw [← squareClass_toMul_out x, galActionSquareClass_apply]; rfl

@[simp]
private lemma galActionSquareClass_algebraMap {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ : Gal(F'/F)) (x : SquareClassGroup F) :
    galActionSquareClass F' σ ((algebraMap F F').squareClassMap x) =
      (algebraMap F F').squareClassMap x := by
  rw [← squareClass_toMul_out x, RingHom.squareClassMap_apply, galActionSquareClass_apply]
  congr 1; ext; simp

@[simp]
theorem normSquareClass_galAction {F : Type*} [Field F]
    (F' : IntermediateField F (SeparableClosure F)) (σ : Gal(F'/F)) (x : SquareClassGroup F') :
    normSquareClass F F' (galActionSquareClass F' σ x) = normSquareClass F F' x := by
  rw [← squareClass_toMul_out x]
  set u : F'ˣ := Additive.toMul (Quotient.out x)
  rw [galActionSquareClass_apply, normSquareClass_apply, normSquareClass_apply]
  congr 1; ext; simpa [TauCeti.Algebra.coe_normUnits] using Algebra.norm_eq_of_algEquiv σ (u : F')

private lemma orderOf_eq_three_of_ne_one_card_three {G : Type*} [Group G]
    (hcard : Nat.card G = 3) {σ : G} (hσ : σ ≠ 1) : orderOf σ = 3 := by
  have _ : Finite G := Nat.finite_of_card_ne_zero (by omega)
  have hdvd : orderOf σ ∣ 3 := by
    have h := Subgroup.orderOf_dvd_natCard (⊤ : Subgroup G) (Subgroup.mem_top σ)
    rwa [Subgroup.card_top, hcard] at h
  exact (Nat.dvd_prime Nat.prime_three).mp hdvd |>.resolve_left (orderOf_eq_one_iff.not.mpr hσ)

private lemma univ_eq_one_sigma_sq_of_card_three {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : Nat.card G = 3) {σ : G} (hσ : σ ≠ 1) :
    (Finset.univ : Finset G) = {1, σ, σ ^ 2} := by
  have hord := orderOf_eq_three_of_ne_one_card_three hcard hσ
  have h1σ2 : (1 : G) ≠ σ ^ 2 := fun h ↦ by
    have h2 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h.symm
    rw [hord] at h2; omega
  have hσσ2 : σ ≠ σ ^ 2 := fun h ↦ hσ (by
    simpa [sq, mul_assoc] using (congrArg (fun g ↦ g * σ⁻¹) h).symm)
  have h1nmem : (1 : G) ∉ ({σ, σ ^ 2} : Finset G) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hσ h.symm
    · exact h1σ2 h
  have hcard3 : ({1, σ, σ ^ 2} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem h1nmem, Finset.card_pair hσσ2]
  exact (Finset.eq_univ_of_card _ (by rw [hcard3, ← Nat.card_eq_fintype_card, hcard])).symm

private lemma prod_eq_one_sigma_sq_of_card_three {G M : Type*} [Group G] [Fintype G]
    [CommMonoid M] (hcard : Nat.card G = 3) {σ : G} (hσ : σ ≠ 1) (f : G → M) :
    (∏ g : G, f g) = f 1 * f σ * f (σ ^ 2) := by
  classical
  have hord := orderOf_eq_three_of_ne_one_card_three hcard hσ
  have h1σ2 : (1 : G) ≠ σ ^ 2 := fun h ↦ by
    have h2 : orderOf σ ∣ 2 := orderOf_dvd_of_pow_eq_one h.symm; rw [hord] at h2; omega
  have hσσ2 : σ ≠ σ ^ 2 := fun h ↦
    hσ (by simpa [sq, mul_assoc] using (congrArg (fun g ↦ g * σ⁻¹) h).symm)
  have h1nmem : (1 : G) ∉ ({σ, σ ^ 2} : Finset G) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact hσ h.symm
    · exact h1σ2 h
  rw [univ_eq_one_sigma_sq_of_card_three hcard hσ, Finset.prod_insert h1nmem,
    Finset.prod_pair hσσ2, mul_assoc]

/-- For a cubic Galois extension `F' / F` with non-identity generator `σ`, the image of
`normSquareClass F F' x` in `SquareClassGroup F'` equals `x + σ x + σ² x`. -/
theorem algebraMap_normSquareClass_eq_sum {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    (x : SquareClassGroup F') :
    (algebraMap F F').squareClassMap (normSquareClass F F' x) =
      x + galActionSquareClass F' σ x +
        galActionSquareClass F' σ (galActionSquareClass F' σ x) := by
  have hcard : Nat.card Gal(F'/F) = 3 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  obtain ⟨u, rfl⟩ : ∃ u : F'ˣ, squareClass u = x := ⟨_, squareClass_toMul_out x⟩
  have hprod : algebraMap F F' (Algebra.norm F (u : F')) =
      (u : F') * σ (u : F') * σ (σ (u : F')) := by
    rw [Algebra.norm_eq_prod_automorphisms, prod_eq_one_sigma_sq_of_card_three hcard hσ,
      AlgEquiv.one_apply, show (σ ^ 2) (u : F') = σ (σ (u : F')) by rfl]
  have hu_eq : Units.map (algebraMap F F').toMonoidHom (TauCeti.Algebra.normUnits F u) =
      u * Units.map σ.toMonoidHom u * Units.map σ.toMonoidHom (Units.map σ.toMonoidHom u) :=
    Units.ext (by simpa [TauCeti.Algebra.coe_normUnits] using hprod)
  have lhs_eq : (algebraMap F F').squareClassMap (normSquareClass F F' (squareClass u)) =
      squareClass u + squareClass (Units.map σ.toMonoidHom u) +
        squareClass (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom u)) := by
    rw [normSquareClass_apply, RingHom.squareClassMap_apply, hu_eq, squareClass_mul,
      squareClass_mul]
  have h1 : squareClass (Units.map σ.toMonoidHom u) = galActionSquareClass F' σ (squareClass u) :=
    (galActionSquareClass_apply F' σ u).symm
  have h2 : squareClass (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom u)) =
      galActionSquareClass F' σ (galActionSquareClass F' σ (squareClass u)) :=
    (galActionSquareClass_apply F' σ (Units.map σ.toMonoidHom u)).symm.trans
      (congrArg (galActionSquareClass F' σ) h1)
  exact lhs_eq.trans (congrArg₂ (· + ·) (congrArg (squareClass u + ·) h1) h2)

/-- For a cubic subextension `F'` of a finite extension `F / ℚ_[2]`, the kernel of
`normSquareClass F F'` has cardinality `2 ^ (2 * [F : ℚ_[2]])`. -/
theorem card_ker_normSquareClass (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [FinitePadicExtension F 2]
    {F' : IntermediateField F (SeparableClosure F)} (hdeg : Module.finrank F F' = 3) :
    Nat.card (LinearMap.ker (normSquareClass F F')) = 2 ^ (2 * Module.finrank ℚ_[2] F) := by
  have _ : CharZero F := FinitePadicExtension.charZero F 2
  have h2F : (2 : F) ≠ 0 := by norm_num
  have _ : FiniteDimensional F F' := Module.finite_of_finrank_pos (by omega)
  let norm := (normSquareClass F F').toAddMonoidHom
  let e := QuotientAddGroup.quotientKerEquivOfSurjective norm fun x ↦
    ⟨(algebraMap F F').squareClassMap x, normSquareClass_comp_algebraMap F F' hdeg x⟩
  have hidx : norm.ker.index = Nat.card (SquareClassGroup F) := by
    rw [AddSubgroup.index_eq_card]; exact Nat.card_congr e.toEquiv
  have hker_card : Nat.card norm.ker = Nat.card (LinearMap.ker (normSquareClass F F')) :=
    Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmul := norm.ker.index_mul_card
  have hcard_V : Nat.card (SquareClassGroup F') = 4 * 2 ^ (3 * Module.finrank ℚ_[2] F) := by
    rw [TauCeti.natCard_squareClassGroup_eq_four_mul_pow_finrank h2F F', hdeg,
      ← absoluteRamificationIndex_eq_natCastValuation F 2,
      natCard_residueField_pow_absoluteRamificationIndex_eq F 2, ← pow_mul, mul_comm 3]
  have hcard_F : Nat.card (SquareClassGroup F) = 4 * 2 ^ Module.finrank ℚ_[2] F := by
    rw [TauCeti.natCard_squareClassGroup_dyadic,
      natCard_residueField_pow_absoluteRamificationIndex_eq F 2]
  rw [hidx, hker_card, hcard_F, hcard_V] at hmul
  have hpow : (4 * 2 ^ Module.finrank ℚ_[2] F) * 2 ^ (2 * Module.finrank ℚ_[2] F) =
      4 * 2 ^ (3 * Module.finrank ℚ_[2] F) := by
    rw [mul_assoc, ← pow_add, show Module.finrank ℚ_[2] F + 2 * Module.finrank ℚ_[2] F =
      3 * Module.finrank ℚ_[2] F by ring]
  exact Nat.mul_left_cancel (by positivity) (hmul.trans hpow.symm)

private lemma normal_of_forall_fieldRange_le {F : Type*} [Field F]
    {E : IntermediateField F (SeparableClosure F)}
    (h : ∀ f : E →ₐ[F] SeparableClosure F, f.fieldRange ≤ E) : Normal F E :=
  Normal.of_algEquiv (IntermediateField.equivOfEq
    (le_antisymm (normalClosure_le_iff.mpr h) (IntermediateField.le_normalClosure E)))

/-- Any `σ ∈ Gal(F' / F)` lifts to `Gal(K / F)` when `F' ≤ K` with `F' / F` and `K / F` Galois. -/
theorem lift_gal_to_ext {F : Type*} [Field F]
    {F' K : IntermediateField F (SeparableClosure F)} [IsGalois F F'] [IsGalois F K]
    (hF'K : F' ≤ K) (σ : Gal(F'/F)) :
    ∃ σ_hat : Gal(K/F), ∀ x : F',
      ((σ_hat ⟨x.1, hF'K x.2⟩ : K) : SeparableClosure F) = (σ x : SeparableClosure F) := by
  let F'_K : IntermediateField F K := IntermediateField.restrict hF'K
  let eF' : F' ≃ₐ[F] F'_K := IntermediateField.restrictAlgEquiv hF'K
  have _ : IsGalois F F'_K := IsGalois.of_algEquiv eF'
  let σ_K : Gal(F'_K/F) := eF'.symm.trans (σ.trans eF')
  obtain ⟨σ_hat, hσ_hat⟩ := AlgEquiv.restrictNormalHom_surjective K σ_K
  refine ⟨σ_hat, fun x ↦ ?_⟩
  have h1 := AlgEquiv.restrictNormal_commutes σ_hat F'_K (eF' x)
  rw [show σ_hat.restrictNormal F'_K = AlgEquiv.restrictNormalHom F'_K σ_hat from rfl,
    hσ_hat] at h1
  have hx1 : ((eF' x : F'_K) : K) = ⟨x.1, hF'K x.2⟩ := rfl
  have hx2 : ((eF' (σ x) : F'_K) : SeparableClosure F) = (σ x : SeparableClosure F) := rfl
  simpa [σ_K, hx1, hx2] using congrArg (fun y : K ↦ (y : SeparableClosure F)) h1.symm

private lemma exists_sq_mem_of_squareClass_eq {F : Type*} [Field F]
    {F' K : IntermediateField F (SeparableClosure F)} (hF'K : F' ≤ K)
    {u v : F'ˣ} {r : SeparableClosure F} (hrK : r ∈ K)
    (hr2 : r ^ 2 = algebraMap F' (SeparableClosure F) (v : F'))
    (huv : squareClass u = squareClass v) :
    ∃ w ∈ K, w ^ 2 = algebraMap F' (SeparableClosure F) (u : F') := by
  obtain ⟨c, hc⟩ := (squareClass_eq_iff_isSquare_mul u v).mp huv
  rw [← sq] at hc
  have hcu : (u : F') * (v : F') = (c : F') ^ 2 := by simpa using congrArg Units.val hc
  have hc' : (u : F') = (c : F') ^ 2 * (v : F')⁻¹ := by
    field_simp [v.ne_zero]; linear_combination hcu
  refine ⟨((c : F') : SeparableClosure F) * r⁻¹, K.mul_mem (hF'K (c : F').2) (K.inv_mem hrK), ?_⟩
  rw [mul_pow, inv_pow, hr2, ← map_inv₀]
  change (algebraMap F' (SeparableClosure F) (c : F')) ^ 2 *
    algebraMap F' (SeparableClosure F) (v : F')⁻¹ = _
  rw [← map_pow, ← map_mul, hc']

/-- The Kummer extension `F'(r₀, r₁) / F` is normal when the `ZMod 2`-span of
`{squareClass u₀, squareClass u₁}` is `Gal(F' / F)`-invariant. -/
theorem normal_kummerField_span_pair {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {W : Submodule (ZMod 2) (SquareClassGroup F')}
    (hWT : ∀ z ∈ W, galActionSquareClass F' σ z ∈ W)
    {u₀ u₁ : F'ˣ} {r₀ r₁ : SeparableClosure F}
    (hr₀ : r₀ ^ 2 = algebraMap F' (SeparableClosure F) (u₀ : F'))
    (hr₁ : r₁ ^ 2 = algebraMap F' (SeparableClosure F) (u₁ : F'))
    (hWeq : W = Submodule.span (ZMod 2) ({squareClass u₀, squareClass u₁} : Set _)) :
    Normal F ((IntermediateField.adjoin F' {r₀, r₁}).restrictScalars F) := by
  classical
  let _ : Fintype Gal(F'/F) := Fintype.ofFinite _
  let K_F' : IntermediateField F' (SeparableClosure F) := IntermediateField.adjoin F' {r₀, r₁}
  let K : IntermediateField F (SeparableClosure F) := K_F'.restrictScalars F
  have hF'K : F' ≤ K := fun x hx ↦ K_F'.algebraMap_mem ⟨x, hx⟩
  refine normal_of_forall_fieldRange_le fun f ↦ ?_
  let f_F' : F' →ₐ[F] SeparableClosure F := f.comp (IntermediateField.inclusion hF'K)
  have hf_range : f_F'.fieldRange = F' := AlgHom.fieldRange_of_normal f_F'
  let τ : Gal(F'/F) := f_F'.equivFieldRange.trans (IntermediateField.equivOfEq hf_range)
  have hτu : ∀ y : F', (f ⟨y.1, hF'K y.2⟩ : SeparableClosure F) = (τ y : SeparableClosure F) :=
    fun _ ↦ rfl
  have hcard_G' : Nat.card Gal(F'/F) = 3 := by rw [IsGalois.card_aut_eq_finrank, hdeg]
  have hτ_pres : ∀ z ∈ W, galActionSquareClass F' τ z ∈ W := fun z hz ↦ by
    have hmem : τ ∈ (Finset.univ : Finset Gal(F'/F)) := Finset.mem_univ τ
    rw [univ_eq_one_sigma_sq_of_card_three hcard_G' hσ] at hmem
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem :
        τ = 1 ∨ τ = σ ∨ τ = σ ^ 2) with hτ1 | hτ1 | hτ1
    · rw [hτ1]; simpa using hz
    · rw [hτ1]; exact hWT z hz
    · rw [hτ1, sq, galActionSquareClass_mul]; exact hWT _ (hWT z hz)
  have hr₀K : r₀ ∈ K := IntermediateField.subset_adjoin F' _ (by simp)
  have hr₁K : r₁ ∈ K := IntermediateField.subset_adjoin F' _ (by simp)
  have conj_mem_K : ∀ (u : F'ˣ) (r : SeparableClosure F) (hrK : r ∈ K),
      r ^ 2 = algebraMap F' (SeparableClosure F) (u : F') →
      squareClass u ∈ W → f ⟨r, hrK⟩ ∈ K := fun u r hrK hr2 huW ↦ by
    have hτu' := hτ_pres _ huW
    rw [hWeq, mem_span_pair_zmod_two_iff, galActionSquareClass_apply] at hτu'
    obtain ⟨w, hwK, hw2⟩ : ∃ w ∈ K, w ^ 2 =
        algebraMap F' (SeparableClosure F) ((Units.map τ.toMonoidHom u : F'ˣ) : F') := by
      rcases hτu' with h0 | h0 | h1 | h01
      · exact exists_sq_mem_of_squareClass_eq hF'K K.one_mem (by simp)
          (h0.trans squareClass_one.symm)
      · exact exists_sq_mem_of_squareClass_eq hF'K hr₀K hr₀ h0
      · exact exists_sq_mem_of_squareClass_eq hF'K hr₁K hr₁ h1
      · exact exists_sq_mem_of_squareClass_eq hF'K (K.mul_mem hr₀K hr₁K)
          (by rw [mul_pow, hr₀, hr₁, Units.val_mul, map_mul])
          (by simpa [squareClass_mul] using h01)
    have hfw : (f ⟨r, hrK⟩) ^ 2 = w ^ 2 := by
      rw [← map_pow, show (⟨r, hrK⟩ : K) ^ 2 = ⟨((u : F') : SeparableClosure F),
        hF'K (u : F').2⟩ from Subtype.ext hr2, hτu ⟨(u : F'), (u : F').2⟩]; exact hw2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfw with h | h
    · exact h ▸ hwK
    · exact h ▸ K.neg_mem hwK
  let M : IntermediateField F (SeparableClosure F) := (K.comap f).map K.val
  have hKM : K ≤ M := by
    change K_F'.restrictScalars F ≤ M
    rw [IntermediateField.restrictScalars_adjoin_eq_sup F F' ({r₀, r₁} : Set (SeparableClosure F))]
    refine sup_le (fun y hy ↦ ⟨⟨y, hF'K hy⟩, by
        change f ⟨y, hF'K hy⟩ ∈ K; rw [hτu ⟨y, hy⟩]; exact hF'K (τ ⟨y, hy⟩).2, rfl⟩)
      (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro y (hy | hy) <;> rw [hy]
    · exact ⟨⟨r₀, hr₀K⟩, conj_mem_K u₀ r₀ hr₀K hr₀ (hWeq ▸ Submodule.subset_span (by simp)), rfl⟩
    · exact ⟨⟨r₁, hr₁K⟩, conj_mem_K u₁ r₁ hr₁K hr₁ (hWeq ▸ Submodule.subset_span (by simp)), rfl⟩
  rintro y ⟨x, rfl⟩; obtain ⟨w, hw, hwx⟩ := hKM x.2; rwa [← show w = x from Subtype.ext hwx]

private lemma normal_adjoin_sq_of_galAction_fixed {F : Type*} [Field F]
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    {u : F'ˣ} {r : SeparableClosure F}
    (hr : r ^ 2 = algebraMap F' (SeparableClosure F) (u : F'))
    (hx : galActionSquareClass F' σ (squareClass u) = squareClass u) :
    Normal F ((IntermediateField.adjoin F' {r}).restrictScalars F) := by
  let W := Submodule.span (ZMod 2) ({squareClass u, squareClass u} : Set (SquareClassGroup F'))
  have hWT : ∀ z ∈ W, galActionSquareClass F' σ z ∈ W := fun z hz ↦ by
    rw [mem_span_pair_zmod_two_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · rw [map_zero]; exact Submodule.zero_mem _
    · rw [hx]; exact Submodule.subset_span (by simp)
    · rw [hx]; exact Submodule.subset_span (by simp)
    · rw [map_add, hx, zmod_two_add_self]; exact Submodule.zero_mem _
  have hnorm := normal_kummerField_span_pair hdeg hσ hWT hr hr rfl
  rwa [show ({r, r} : Set (SeparableClosure F)) = {r} from Set.pair_eq_singleton r] at hnorm

private lemma exists_quadratic_subfield_of_galois_six {F : Type*} [Field F]
    (F' K : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F F'] [FiniteDimensional F K] [IsGalois F F'] [IsGalois F K]
    (hF'K : F' ≤ K) (hF' : Module.finrank F F' = 3) (hK : Module.finrank F K = 6) :
    ∃ (M : IntermediateField F (SeparableClosure F)),
      M ≤ K ∧ Module.finrank F M = 2 := by
  have hcard_K : Nat.card Gal(K/F) = 6 := by rw [IsGalois.card_aut_eq_finrank, hK]
  let F'_K : IntermediateField F K := IntermediateField.restrict hF'K
  have _ : IsGalois F F'_K := IsGalois.of_algEquiv (IntermediateField.restrictAlgEquiv hF'K)
  let H : Subgroup Gal(K/F) := F'_K.fixingSubgroup
  have _ : H.Normal := inferInstance
  have hH_card : Nat.card H = 2 := by
    have hmul := H.index_mul_card
    have hidx : H.index = 3 := by
      rw [← IntermediateField.finrank_eq_fixingSubgroup_index,
        ← (IntermediateField.restrictAlgEquiv hF'K).toLinearEquiv.finrank_eq, hF']
    rw [hidx, hcard_K] at hmul; omega
  have _ : IsCyclic Gal(K/F) := isCyclic_of_card_eq_six_of_normal_card_eq_two hcard_K H hH_card
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Gal(K/F)) 3
    (by rw [← Nat.card_eq_fintype_card, hcard_K]; decide)
  let C₃ := Subgroup.zpowers g
  have hC₃_idx : C₃.index = 2 := by
    have hm := C₃.index_mul_card; rw [Nat.card_zpowers, hg, hcard_K] at hm; omega
  let M_K := IntermediateField.fixedField C₃
  refine ⟨IntermediateField.lift M_K, IntermediateField.lift_le _, ?_⟩
  rw [← (IntermediateField.liftAlgEquiv M_K).toLinearEquiv.finrank_eq,
    IntermediateField.finrank_eq_fixingSubgroup_index,
    IntermediateField.fixingSubgroup_fixedField, hC₃_idx]

private lemma sup_eq_of_finrank_three_two_six {F : Type*} [Field F]
    {F' M K : IntermediateField F (SeparableClosure F)}
    [FiniteDimensional F K]
    (hF'K : F' ≤ K) (hMK : M ≤ K)
    (hF' : Module.finrank F F' = 3) (hM : Module.finrank F M = 2) (hK : Module.finrank F K = 6) :
    F' ⊔ M = K := by
  have hle : F' ⊔ M ≤ K := sup_le hF'K hMK
  have _ : FiniteDimensional F ↥(F' ⊔ M) := Module.Finite.of_injective
    (IntermediateField.inclusion hle).toLinearMap (IntermediateField.inclusion hle).injective
  have hdiv6 : 6 ∣ Module.finrank F ↥(F' ⊔ M) := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide : Nat.Coprime 3 2)
    ⟨_, by have ht := IntermediateField.finrank_bot_mul_relfinrank (le_sup_left : F' ≤ F' ⊔ M)
           rw [hF'] at ht; exact ht.symm⟩
    ⟨_, by have ht := IntermediateField.finrank_bot_mul_relfinrank (le_sup_right : M ≤ F' ⊔ M)
           rw [hM] at ht; exact ht.symm⟩
  have hle6 : Module.finrank F ↥(F' ⊔ M) ≤ 6 :=
    hK ▸ IntermediateField.finrank_le_of_le_right hle
  obtain ⟨t, ht⟩ := hdiv6; have hpos : 0 < Module.finrank F ↥(F' ⊔ M) := Module.finrank_pos
  exact IntermediateField.eq_of_le_of_finrank_eq hle
    (by rw [show Module.finrank F ↥(F' ⊔ M) = 6 by rcases t with _ | _ <;> omega, hK])

/-- Galois descent on square classes for a cubic Galois extension `F' / F`:
`(F'ˣ / (F'ˣ)²)^{Gal(F'/F)} = Fˣ / (Fˣ)²`. -/
theorem fixedPoints_galAction_eq_range {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {F' : IntermediateField F (SeparableClosure F)} [FiniteDimensional F F'] [IsGalois F F']
    (hdeg : Module.finrank F F' = 3) {σ : Gal(F'/F)} (hσ : σ ≠ 1)
    (x : SquareClassGroup F') :
    galActionSquareClass F' σ x = x ↔ x ∈ LinearMap.range ((algebraMap F F').squareClassMap) := by
  refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ hy ▸ galActionSquareClass_algebraMap F' σ y⟩
  by_cases hx0 : x = 0
  · exact hx0 ▸ Submodule.zero_mem _
  have h2' : (2 : F') ≠ 0 := by
    simpa only [map_ofNat] using (map_ne_zero (algebraMap F F')).mpr h2
  set u : F'ˣ := Additive.toMul (Quotient.out x)
  obtain ⟨r, hr⟩ := exists_sq_eq_sep F' h2' (u : F')
  let K_F' : IntermediateField F' (SeparableClosure F) := IntermediateField.adjoin F' {r}
  let K : IntermediateField F (SeparableClosure F) := K_F'.restrictScalars F
  have hF'K : F' ≤ K := fun y hy ↦ K_F'.algebraMap_mem ⟨y, hy⟩
  have hK_ext : IntermediateField.extendScalars hF'K = K_F' :=
    IntermediateField.ext fun y ↦ by rw [IntermediateField.mem_extendScalars]; rfl
  have hK_fin : Module.finrank F K = 6 := by
    have htower := IntermediateField.finrank_bot_mul_relfinrank hF'K
    rw [IntermediateField.relfinrank_eq_finrank_of_le hF'K, hK_ext, hdeg,
      TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hr
        (not_isSquare_of_squareClass_ne_zero hx0)] at htower
    exact htower.symm
  have _ : FiniteDimensional F K := Module.finite_of_finrank_pos (by omega)
  have _ : Normal F K := normal_adjoin_sq_of_galAction_fixed hdeg hσ hr (by simpa [u] using hx)
  have _ : Algebra.IsSeparable F K :=
    Algebra.isSeparable_tower_bot_of_isSeparable F K (SeparableClosure F)
  have _ : IsGalois F K := ⟨⟩
  obtain ⟨M, hMK, hM_fin⟩ :=
    exists_quadratic_subfield_of_galois_six F' K hF'K hdeg hK_fin
  obtain ⟨r₀, _, hr₀bot, ⟨a₀, hr₀_sq⟩, hr₀_adj⟩ :=
    @TauCeti.IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two
      F (SeparableClosure F) _ _ _ ⟨h2⟩ M hM_fin
  have ha₀ : a₀ ≠ 0 := fun h0 ↦ hr₀bot
    ((pow_eq_zero_iff two_ne_zero).mp (by rw [hr₀_sq, h0, map_zero]) ▸ zero_mem _)
  let a : Fˣ := Units.mk0 a₀ ha₀
  have hF'M_sup : F' ⊔ M = K := sup_eq_of_finrank_three_two_six hF'K hMK hdeg hM_fin hK_fin
  have hK_F'_eq : K_F' = IntermediateField.adjoin F' {r₀} := by
    rw [← hK_ext]; apply IntermediateField.restrictScalars_injective F
    rw [IntermediateField.extendScalars_restrictScalars,
      IntermediateField.restrictScalars_adjoin_eq_sup, hr₀_adj, hF'M_sup]
  have _ : NeZero (2 : F') := ⟨h2'⟩
  obtain ⟨c, hc⟩ := TauCeti.IntermediateField.isSquare_mul_of_adjoin_simple_eq hr
    (by simpa only [a, Units.val_mk0, IsScalarTower.algebraMap_apply F F' (SeparableClosure F)]
      using hr₀_sq : r₀ ^ 2 = algebraMap F' (SeparableClosure F) (algebraMap F F' (a : F)))
    hK_F'_eq
  have hc0 : c ≠ 0 := fun h0 ↦
    mul_ne_zero u.ne_zero ((map_ne_zero _).mpr a.ne_zero) (by rw [hc, h0, mul_zero])
  have hx_eq : squareClass u = (algebraMap F F').squareClassMap (squareClass a) := by
    rw [RingHom.squareClassMap_apply, squareClass_eq_iff_isSquare_mul]
    refine ⟨Units.mk0 c hc0, Units.ext ?_⟩
    rw [Units.val_mul, Units.val_mul, Units.coe_map, Units.val_mk0]
    exact hc
  rw [← squareClass_toMul_out x]
  change squareClass u ∈ _
  rw [hx_eq]
  exact ⟨squareClass a, rfl⟩

end SquareClassGaloisDescent

end Papers.arxiv_2207_06575

end
