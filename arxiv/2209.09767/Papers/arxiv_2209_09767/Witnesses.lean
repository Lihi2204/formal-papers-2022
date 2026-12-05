module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09767.CaseKLarge
public import Papers.arxiv_2209_09767.CaseK3Main
public import Papers.arxiv_2209_09767.Geometry

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Non-Vacuity Witnesses for Headline Theorems and Paper-Local Predicates

Unconditional, non-degenerate joint-hypothesis witnesses (using standard Lean axioms only) for the
remaining headline theorems and paper-local predicates in the formalization of Sam Adriaensen and
Simeon Ball, *"On additive MDS codes with linear projections"* (`arXiv:2209.09767`):

1. `exists_nonvacuous_thmMainKLarge`: `4`-dimensional extended Reed–Solomon code of length `9`
   over `GF(8) / GF(2)` with disjoint singleton projection sets, simultaneously inhabiting
   `thmMainKLargeIntro_part1`, `thmMainKLargeIntro_part2`, `thmMainKLarge_part1`, and
   `thmMainKLarge_part2`.
2. `exists_nonvacuous_lemma_5_8`: concrete non-semilinear `GF(3)`-linear automorphism
   `x ↦ x + α * x^3` of `GF(9)` over `GF(3)(α)`, inhabiting all hypotheses of `lemma_5_8`.
3. `Grid3Line` and `exists_nonvacuous_generalizedQuadrangleOfOrder`: concrete `3 × 3` finite grid
   realizing `IsGeneralizedQuadrangleOfOrder (Fin 3 × Fin 3) Grid3Line 2 1`.
4. `exists_nonvacuous_hasPropM_and_standardForm`: concrete witness for `HasPropM 4` on
   `GF(8) / GF(2)` and a `3`-dimensional length-`5` additive MDS code in standard form over
   `GF(8) / GF(2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-- Local `Fintype` instance on `GaloisField 2 3` for witness construction. -/
local instance instWitnessFintypeGaloisFieldTwoThree : Fintype (GaloisField 2 3) :=
  Fintype.ofFinite (GaloisField 2 3)

/-- Local `DecidableEq` instance on `GaloisField 2 3` for witness construction. -/
local instance instWitnessDecidableEqGaloisFieldTwoThree : DecidableEq (GaloisField 2 3) :=
  Classical.decEq (GaloisField 2 3)

/-- Local `Fintype` instance on `GaloisField 3 2` for witness construction. -/
local instance instWitnessFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- Local `DecidableEq` instance on `GaloisField 3 2` for witness construction. -/
local instance instWitnessDecidableEqGaloisFieldThreeTwo : DecidableEq (GaloisField 3 2) :=
  Classical.decEq (GaloisField 3 2)

/-- Local `Fintype` instance on the degree-1 Frobenius subfield of `GaloisField 2 3`. -/
local instance instWitnessFintypeFrobeniusPowTwoThreeOne :
    Fintype (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1) :=
  Fintype.ofFinite _

/-- Local `DecidableEq` instance on the degree-1 Frobenius subfield of `GaloisField 2 3`. -/
local instance instWitnessDecidableEqFrobeniusPowTwoThreeOne :
    DecidableEq (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1) :=
  Classical.decEq _

/-! ### 1. Joint-Hypothesis Witness for `thmMainKLarge` and `thmMainKLargeIntro` -/

section WitnessKLarge

private theorem isAdditiveMDS_extendedRS4_restrictScalars
    (F E : Type*) [Field F] [Field E] [Fintype E] [DecidableEq E] [Algebra F E]
    (h4 : 4 ≤ Fintype.card (Option E)) :
    ∃ C : Submodule F (Option E → E),
      IsAdditiveMDS C 4 ∧ ∀ S : Set (Option E), IsEquivalentToLinear (codeProjSet C S) := by
  classical
  let ev : (Fin 4 → E) →ₗ[E] (Option E → E) :=
    { toFun := fun c o ↦
        Option.elim o (c 3) fun a ↦ c 0 + c 1 * a + c 2 * a ^ 2 + c 3 * a ^ 3
      map_add' := fun _ _ ↦ funext fun o ↦ by cases o <;> [simp; (simp; ring)]
      map_smul' := fun _ _ ↦ funext fun o ↦ by cases o <;> [simp; (simp; ring)] }
  have hnorm_ev : ∀ c : Fin 4 → E, c ≠ 0 →
      Fintype.card (Option E) - 4 + 1 ≤ hammingNorm (ev c) := fun c hc ↦ by
    let p : Polynomial E :=
      Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2) * Polynomial.X ^ 2 + Polynomial.C (c 3) * Polynomial.X ^ 3
    have hp0 : p ≠ 0 := fun h ↦ hc <| funext fun i ↦ by
      have h0 := congrArg (fun q : Polynomial E ↦ q.coeff i.1) h
      fin_cases i <;> simpa [p] using h0
    have hroots_le : (Finset.univ.filter fun a : E ↦ p.eval a = 0).card ≤ p.natDegree :=
      (Finset.card_le_card fun a ha ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr
        (Finset.mem_filter.mp ha).2)).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p))
    let Z : Finset (Option E) := Finset.univ.filter fun o : Option E ↦ ev c o = 0
    have hZ_sub : Z ⊆ (if c 3 = 0 then {none} else ∅) ∪
        (Finset.univ.filter fun a : E ↦ p.eval a = 0).image some := fun o ho ↦ by
      have ho0 : ev c o = 0 := (Finset.mem_filter.mp ho).2
      cases o with
      | none => simp [show c 3 = 0 by simpa [ev] using ho0]
      | some a =>
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, by simpa [p, ev] using ho0, rfl⟩)
    have hdeg1 : (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hdeg2 : (Polynomial.C (c 0) + Polynomial.C (c 1) * Polynomial.X +
        Polynomial.C (c 2) * Polynomial.X ^ 2).natDegree ≤ 2 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (hdeg1.trans (by omega)) ((Polynomial.natDegree_mul_le).trans (by simp)))
    have hZ_le : Z.card ≤ 3 := by
      refine (Finset.card_le_card hZ_sub).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Finset.card_image_of_injective _ (Option.some_injective E)]
      by_cases hc3 : c 3 = 0
      · have hdeg : p.natDegree ≤ 2 := by simpa [p, hc3] using hdeg2
        simp only [hc3, ↓reduceIte, Finset.card_singleton]; omega
      · have hdeg : p.natDegree ≤ 3 := (Polynomial.natDegree_add_le _ _).trans
          (max_le (hdeg2.trans (by omega)) ((Polynomial.natDegree_mul_le).trans (by simp)))
        simp only [hc3, ↓reduceIte, Finset.card_empty, zero_add]; omega
    have hcomp : hammingNorm (ev c) + Z.card = Fintype.card (Option E) := by
      rw [hammingNorm, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ ↦ id),
        ← Finset.card_univ]
      exact congrArg Finset.card (by ext o; simp [ne_or_eq])
    omega
  have hev_inj : Function.Injective ev := (injective_iff_map_eq_zero ev).mpr fun c hc ↦
    by_contra fun hc0 ↦ by have := hnorm_ev c hc0; rw [hc, hammingNorm_zero] at this; omega
  let D : TauCeti.LinearCode E (Option E) := LinearMap.range ev
  let C : Submodule F (Option E → E) := D.restrictScalars F
  refine ⟨C, (isAdditiveMDS_iff_forall_hammingNorm_ge (by omega : 1 ≤ 4) h4).mpr ⟨?_, ?_⟩,
    fun S ↦ (isEquivalentToLinear_iff.mpr ⟨D, IsFqEquivalent.refl C⟩).codeProjSet S⟩
  · let eCD : C ≃ₗ[F] D :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩, left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hdimD : Module.finrank E D = 4 := by
      simpa [D] using (LinearEquiv.ofInjective ev hev_inj).finrank_eq.symm
    rw [eCD.finrank_eq, ← Module.finrank_mul_finrank F E D, hdimD, mul_comm]
  · intro y hy hy0; obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hy
    exact hnorm_ev c fun hc0 ↦ hy0 (by simp [hc0])

/-- Unconditional non-degenerate joint-hypothesis witness simultaneously inhabiting
`thmMainKLargeIntro_part1`, `thmMainKLargeIntro_part2`, `thmMainKLarge_part1`, and
`thmMainKLarge_part2`, realized by the `4`-dimensional extended Reed–Solomon code of length `9`
over `GF(8) / GF(2)` with disjoint singleton projection sets `A = {none}` and `B = {some 0}`. -/
theorem exists_nonvacuous_thmMainKLarge :
    ∃ (C : Submodule (ZMod 2) (Option (GaloisField 2 3) → GaloisField 2 3))
      (A B : Finset (Option (GaloisField 2 3))),
      3 < 4 ∧ IsAdditiveMDS C 4 ∧ Disjoint A B ∧ A.card + B.card ≤ 4 - 2 ∧
        IsEquivalentToLinear (codeProjSet C (A : Set (Option (GaloisField 2 3)))) ∧
        IsEquivalentToLinear (codeProjSet C (B : Set (Option (GaloisField 2 3)))) ∧
        Fintype.card (ZMod 2) + 4 < Fintype.card (Option (GaloisField 2 3)) ∧
        1 ∣ Module.finrank (ZMod 2) (GaloisField 2 3) ∧
        1 < Module.finrank (ZMod 2) (GaloisField 2 3) ∧
        (∀ d, d ∣ Module.finrank (ZMod 2) (GaloisField 2 3) →
          d < Module.finrank (ZMod 2) (GaloisField 2 3) → d ≤ 1) ∧
        Fintype.card (ZMod 2) ^ 1 + 4 < Fintype.card (Option (GaloisField 2 3)) ∧
        (A ∪ B).card + maxLinearMDSLength (ZMod 2) (4 - (A ∪ B).card) <
          Fintype.card (Option (GaloisField 2 3)) ∧
        (A ∪ B).card +
          maxLinearMDSLength (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1)
            (4 - (A ∪ B).card) < Fintype.card (Option (GaloisField 2 3)) := by
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  have hcardOpt : Fintype.card (Option (GaloisField 2 3)) = 9 := by
    rw [Fintype.card_option, ← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  obtain ⟨C, hMDS, hproj⟩ :=
    isAdditiveMDS_extendedRS4_restrictScalars (ZMod 2) (GaloisField 2 3) (by omega)
  let A : Finset (Option (GaloisField 2 3)) := {none}
  let B : Finset (Option (GaloisField 2 3)) := {some 0}
  have hdisj : Disjoint A B := by simp [A, B]
  have hAB : A.card + B.card ≤ 4 - 2 := by simp [A, B]
  have hABu : (A ∪ B).card = 2 := by rw [Finset.card_union_of_disjoint hdisj]; simp [A, B]
  have hlt1 : Fintype.card (ZMod 2) + 4 < Fintype.card (Option (GaloisField 2 3)) := by
    rw [hcardOpt, ZMod.card 2]; decide
  have hubF : maxLinearMDSLength (ZMod 2) (4 - (A ∪ B).card) ≤
      Fintype.card (ZMod 2) + (4 - (A ∪ B).card) - 1 :=
    maxLinearMDSLength_le_card_add_sub_one (ZMod 2) (by omega)
  have hcardK :
      Fintype.card (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      IntermediateField.natCard_frobeniusPow_of_dvd (by rw [hfin]; exact one_dvd 3),
      Nat.card_eq_fintype_card, ZMod.card 2, pow_one]
  have hubK :
      maxLinearMDSLength (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1)
          (4 - (A ∪ B).card) ≤
        Fintype.card (IntermediateField.frobeniusPow (ZMod 2) (GaloisField 2 3) 1) +
          (4 - (A ∪ B).card) - 1 :=
    maxLinearMDSLength_le_card_add_sub_one _ (by omega)
  refine ⟨C, A, B, by decide, hMDS, hdisj, hAB, hproj _, hproj _, hlt1,
    one_dvd _, by rw [hfin]; decide, fun d hd hlt ↦ ?_, by simpa using hlt1,
    by rw [ZMod.card 2] at hubF; omega, by omega⟩
  rw [hfin] at hd hlt
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by decide)
  have hdiv : d = 1 ∨ d = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
  omega

end WitnessKLarge

/-! ### 2. Joint-Hypothesis Witness for `lemma_5_8` -/

section WitnessLemma58

/-- Unconditional non-degenerate joint-hypothesis witness for `lemma_5_8`, realized over
`GF(9) / GF(3)` (`n = 6`) by a primitive element `α = β` and the invertible
non-`GF(3)(α)`-semilinear map `g(x) = x + α * x^3`. -/
theorem exists_nonvacuous_lemma_5_8 :
    ∃ (a : Fin (6 - 4) → Fin 4 → ZMod 3) (α β : GaloisField 3 2)
      (g : GaloisField 3 2 ≃ₗ[ZMod 3] GaloisField 3 2),
      ⊥ < IntermediateField.adjoin (ZMod 3) {α} ⊓ IntermediateField.adjoin (ZMod 3) {β} ∧
        ¬ IsSubfieldSemilinear
          (IntermediateField.adjoin (ZMod 3) {α} ⊓ IntermediateField.adjoin (ZMod 3) {β})
          g.toLinearMap ∧
        IsEquivalentToLinear
          (codeProj (modifiedK4Code (le_rfl : 6 ≤ 6) a α β g) ⟨2, by decide⟩) ∧
        IsEquivalentToLinear
          (codeProj (modifiedK4Code (le_rfl : 6 ≤ 6) a α β g) ⟨3, by decide⟩) ∧
        ¬ IsEquivalentToLinear (modifiedK4Code (le_rfl : 6 ≤ 6) a α β g) := by
  let E := GaloisField 3 2
  have hh : Module.finrank (ZMod 3) E = 2 := GaloisField.finrank 3 (by decide)
  have hcardE : Fintype.card E = 9 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 2 (by decide)]
    norm_num
  have hcardU : Fintype.card Eˣ = 8 := by rw [Fintype.card_units, hcardE]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf ζ = 8 :=
    (orderOf_eq_card_of_forall_mem_zpowers hζ).trans (by rw [Nat.card_eq_fintype_card, hcardU])
  let α : E := (ζ : E)
  have hα_ne0 : α ≠ 0 := ζ.ne_zero
  have hα8 : α ^ 8 = 1 := by
    have h1 : ζ ^ 8 = 1 := hord ▸ pow_orderOf_eq_one ζ
    simpa [α] using congrArg Units.val h1
  have hα4_ne1 : α ^ 4 ≠ 1 := fun h ↦ by
    have hu : ζ ^ 4 = 1 := Units.ext (by simpa [α] using h)
    have hdvd : 8 ∣ 4 := hord ▸ orderOf_dvd_of_pow_eq_one hu
    omega
  have hα4 : α ^ 4 = -1 := by
    have hmul : (α ^ 4 - 1) * (α ^ 4 + 1) = 0 := by
      calc (α ^ 4 - 1) * (α ^ 4 + 1) = α ^ 8 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hα8
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hα4_ne1
    · exact eq_neg_of_add_eq_zero_left h2
  have hneg1_ne1 : (-1 : E) ≠ 1 := fun h ↦ by
    have hz : (-1 : ZMod 3) = 1 := (algebraMap (ZMod 3) E).injective (by simpa using h)
    exact absurd hz (by decide)
  have hα_not_bot : α ∉ (⊥ : IntermediateField (ZMod 3) E) := by
    rw [IntermediateField.mem_bot]
    rintro ⟨c, hc⟩
    have hc4 : c ^ 4 = 1 := by
      have hc0 : c ≠ 0 := fun h0 ↦ hα_ne0 (by rw [← hc, h0, map_zero])
      fin_cases c
      · exact absurd rfl hc0
      · decide
      · decide
    have : α ^ 4 = 1 := by rw [← hc, ← map_pow, hc4, map_one]
    exact hα4_ne1 this
  let gLin : E →ₗ[ZMod 3] E := FiniteField.qLinearizedFinEquiv (ZMod 3) E hh ![1, α]
  have hgLin_apply : ∀ x : E, gLin x = x + α * x ^ 3 := fun x ↦ by
    change (FiniteField.qLinearizedFinEquiv (ZMod 3) E hh ![1, α]) x = x + α * x ^ 3
    rw [FiniteField.qLinearizedFinEquiv_apply, Fin.sum_univ_two]
    simp [Nat.card_eq_fintype_card, ZMod.card 3]
  have hg_inj : Function.Injective gLin := (injective_iff_map_eq_zero gLin).mpr fun x hx ↦ by
    by_contra hx0
    rw [hgLin_apply] at hx
    have hx8 : x ^ 8 = 1 := by
      let u : Eˣ := Units.mk0 x hx0
      have hu8 : u ^ 8 = 1 := hcardU ▸ pow_card_eq_one
      simpa [u] using congrArg Units.val hu8
    have hmul : x * (1 + α * x ^ 2) = 0 := by linear_combination hx
    have hαx2 : α * x ^ 2 = -1 :=
      eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hx0)
    have hpow : (α * x ^ 2) ^ 4 = (-1 : E) ^ 4 := congrArg (· ^ 4) hαx2
    have h1 : (-1 : E) = 1 := by
      calc (-1 : E) = (-1 : E) * 1 := (mul_one _).symm
        _ = α ^ 4 * x ^ 8 := by rw [hα4, hx8]
        _ = (α * x ^ 2) ^ 4 := by ring
        _ = (-1 : E) ^ 4 := hpow
        _ = 1 := by ring
    exact hneg1_ne1 h1
  let g : E ≃ₗ[ZMod 3] E :=
    LinearEquiv.ofBijective gLin ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  have hK : ⊥ < IntermediateField.adjoin (ZMod 3) {α} ⊓ IntermediateField.adjoin (ZMod 3) {α} := by
    rw [inf_idem]
    exact lt_of_le_of_ne bot_le fun hbot ↦
      hα_not_bot (hbot ▸ IntermediateField.mem_adjoin_simple_self (ZMod 3) α)
  have hg_not : ¬ IsSubfieldSemilinear
      (IntermediateField.adjoin (ZMod 3) {α} ⊓ IntermediateField.adjoin (ZMod 3) {α})
      g.toLinearMap := by
    rw [inf_idem]
    intro hsemi
    have hc0 : (FiniteField.qLinearizedFinEquiv (ZMod 3) E hh).symm g.toLinearMap
        ⟨0, hh ▸ Module.finrank_pos⟩ ≠ 0 := by
      change (FiniteField.qLinearizedFinEquiv (ZMod 3) E hh).symm gLin ⟨0, _⟩ ≠ 0
      simp [gLin]
    have hlin := IsSubfieldSemilinear.linear_of_coeff_zero_ne_zero hh hsemi hc0 α
      (IntermediateField.mem_adjoin_simple_self (ZMod 3) α) 1
    change gLin (α * 1) = α * gLin 1 at hlin
    rw [mul_one, hgLin_apply α, hgLin_apply 1] at hlin
    have h42 : α ^ 4 = α ^ 2 := by linear_combination hlin
    have h2 : α ^ 2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 hα_ne0) (by linear_combination h42)
    have h4 : α ^ 4 = 1 := by
      calc α ^ 4 = (α ^ 2) ^ 2 := by ring
        _ = 1 := by rw [h2, one_pow]
    exact hα4_ne1 h4
  obtain ⟨hp2, hp3, hnlin⟩ := lemma_5_8 (le_rfl : 6 ≤ 6) (fun _ _ ↦ 0) α α g hK hg_not
  exact ⟨fun _ _ ↦ 0, α, α, g, hK, hg_not, hp2, hp3, hnlin⟩

end WitnessLemma58

/-! ### 3. Joint-Hypothesis Witness for `IsGeneralizedQuadrangleOfOrder` -/

section WitnessGQ

/-- Lines of the `3 × 3` finite grid incidence geometry on `Fin 3 × Fin 3`: three horizontal
rows `Grid3Line.row r` and three vertical columns `Grid3Line.col c`. -/
inductive Grid3Line : Type
  | row (r : Fin 3)
  | col (c : Fin 3)
  deriving DecidableEq

/-- Incidence relation between points of `Fin 3 × Fin 3` and lines of `Grid3Line`. -/
instance instMembershipGrid3Line : Membership (Fin 3 × Fin 3) Grid3Line where
  mem l p := match l with
    | .row r => p.1 = r
    | .col c => p.2 = c

/-- Membership of a grid point in a horizontal line `Grid3Line.row r`. -/
@[simp, grind =]
theorem mem_grid3Line_row (p : Fin 3 × Fin 3) (r : Fin 3) :
    p ∈ Grid3Line.row r ↔ p.1 = r := Iff.rfl

/-- Membership of a grid point in a vertical line `Grid3Line.col c`. -/
@[simp, grind =]
theorem mem_grid3Line_col (p : Fin 3 × Fin 3) (c : Fin 3) :
    p ∈ Grid3Line.col c ↔ p.2 = c := Iff.rfl

/-- Unconditional non-degenerate witness for `IsGeneralizedQuadrangleOfOrder`: the `3 × 3` grid
`(Fin 3 × Fin 3, Grid3Line)` is a generalized quadrangle of order `(2, 1)`. -/
theorem exists_nonvacuous_generalizedQuadrangleOfOrder :
    IsGeneralizedQuadrangleOfOrder (Fin 3 × Fin 3) Grid3Line 2 1 := by
  rw [isGeneralizedQuadrangleOfOrder_iff]
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro l₁ l₂ hne p hp q hq
    cases l₁ with
    | row r₁ =>
      cases l₂ with
      | row r₂ =>
        exact absurd (congrArg Grid3Line.row (hp.1.symm.trans hp.2)) hne
      | col c₂ =>
        exact Prod.ext (hp.1.trans hq.1.symm) (hp.2.trans hq.2.symm)
    | col c₁ =>
      cases l₂ with
      | row r₂ =>
        exact Prod.ext (hp.2.trans hq.2.symm) (hp.1.trans hq.1.symm)
      | col c₂ =>
        exact absurd (congrArg Grid3Line.col (hp.1.symm.trans hp.2)) hne
  · intro l
    cases l with
    | row r =>
      have hset : {p : Fin 3 × Fin 3 | p ∈ Grid3Line.row r} =
          (({(r, (0 : Fin 3)), (r, 1), (r, 2)} : Finset (Fin 3 × Fin 3)) : Set _) := by
        ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, mem_grid3Line_row, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro rfl; fin_cases b <;> simp
        · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> rfl
      rw [hset, Set.ncard_coe_finset]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
    | col c =>
      have hset : {p : Fin 3 × Fin 3 | p ∈ Grid3Line.col c} =
          (({((0 : Fin 3), c), (1, c), (2, c)} : Finset (Fin 3 × Fin 3)) : Set _) := by
        ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, mem_grid3Line_col, Finset.mem_coe,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro rfl; fin_cases a <;> simp
        · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) <;> rfl
      rw [hset, Set.ncard_coe_finset]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · intro p
    have hset : {l : Grid3Line | p ∈ l} =
        (({Grid3Line.row p.1, Grid3Line.col p.2} : Finset Grid3Line) : Set _) := by
      ext l; cases l with
      | row r => simp [eq_comm]
      | col c => simp [eq_comm]
    rw [hset, Set.ncard_coe_finset, Finset.card_pair (by intro h; cases h)]
  · intro p l hpl
    cases l with
    | row r =>
      have hne : p.1 ≠ r := hpl
      refine ⟨(r, p.2), ⟨rfl, Grid3Line.col p.2, rfl, rfl⟩, ?_⟩
      rintro q ⟨hqr, m, hpm, hqm⟩
      cases m with
      | row r' => exact absurd (hpm.trans (hqm.symm.trans hqr)) hne
      | col c' => exact Prod.ext hqr (hqm.trans hpm.symm)
    | col c =>
      have hne : p.2 ≠ c := hpl
      refine ⟨(p.1, c), ⟨rfl, Grid3Line.row p.1, rfl, rfl⟩, ?_⟩
      rintro q ⟨hqc, m, hpm, hqm⟩
      cases m with
      | row r' => exact Prod.ext (hqm.trans hpm.symm) hqc
      | col c' => exact absurd (hpm.trans (hqm.symm.trans hqc)) hne

end WitnessGQ

/-! ### 4. Joint-Hypothesis Witness for `HasPropM` and `IsInStandardForm` -/

section WitnessPropMAndStandardForm

/-- Unconditional non-degenerate witness for `HasPropM 4` (via `f = g = id` on `GF(8) / GF(2)`
with four distinct units from a cyclic generator) and `IsInStandardForm` (realized by a
`3`-dimensional length-`5` additive MDS code over `GF(8) / GF(2)` in standard form). -/
theorem exists_nonvacuous_hasPropM_and_standardForm :
    (∃ f g : GaloisField 2 3 ≃ₗ[ZMod 2] GaloisField 2 3, HasPropM 4 f g) ∧
      ∃ C : Submodule (ZMod 2) (Fin 5 → GaloisField 2 3),
        IsInStandardForm (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 5) C ∧
          IsAdditiveMDS C 3 := by
  let E := GaloisField 2 3
  have hcardE : Fintype.card E = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
    norm_num
  have hcardU : Fintype.card Eˣ = 7 := by rw [Fintype.card_units, hcardE]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf ζ = 7 :=
    (orderOf_eq_card_of_forall_mem_zpowers hζ).trans (by rw [Nat.card_eq_fintype_card, hcardU])
  have hpow_inj : ∀ {m₁ m₂ : ℕ}, m₁ < 7 → m₂ < 7 → ζ ^ m₁ = ζ ^ m₂ → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ hpow
    wlog hle : m₁ ≤ m₂ generalizing m₁ m₂
    · exact (this hm₂ hm₁ hpow.symm (Nat.le_of_not_le hle)).symm
    have hdiff : ζ ^ (m₂ - m₁) = 1 := by
      have : ζ ^ m₁ * ζ ^ (m₂ - m₁) = ζ ^ m₁ * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow]
      exact mul_left_cancel this
    have hdvd : 7 ∣ (m₂ - m₁) := hord ▸ orderOf_dvd_of_pow_eq_one hdiff
    have hzero : m₂ - m₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  constructor
  · refine ⟨LinearEquiv.refl (ZMod 2) E, LinearEquiv.refl (ZMod 2) E, ?_⟩
    rw [hasPropM_iff]
    refine ⟨fun j ↦ ζ ^ j.1, fun j ↦ ζ ^ j.1, fun j ↦ ζ ^ (2 * j.1),
      fun j₁ j₂ h ↦ Fin.ext (hpow_inj (by omega) (by omega) h),
      fun j₁ j₂ h ↦ Fin.ext (hpow_inj (by omega) (by omega) h),
      fun j₁ j₂ h ↦ Fin.ext (by have := hpow_inj (by omega) (by omega) h; omega),
      fun j x ↦ ?_⟩
    change (ζ : E) ^ j.1 * ((ζ : E) ^ j.1 * x) = (ζ : E) ^ (2 * j.1) * x
    rw [← mul_assoc, ← pow_add, two_mul]
  · let α : E := (ζ : E)
    have hα0 : α ≠ 0 := ζ.ne_zero
    have hα1 : α ≠ 1 := fun h ↦ by
      have := hpow_inj (m₁ := 1) (m₂ := 0) (by decide) (by decide)
        (Units.ext (by simpa [α] using h))
      omega
    have hα2_1 : α ^ 2 ≠ 1 := fun h ↦ by
      have := hpow_inj (m₁ := 2) (m₂ := 0) (by decide) (by decide)
        (Units.ext (by simpa [α] using h))
      omega
    have hα2_α : α ^ 2 ≠ α := fun h ↦ hα1 (mul_left_cancel₀ hα0 (by linear_combination h))
    let f : (Fin 3 → E) →ₗ[ZMod 2] (Fin (5 - 3) → E) :=
      { toFun := fun x r ↦ if r.1 = 0 then x 0 + x 1 + x 2 else x 0 + α * x 1 + α ^ 2 * x 2
        map_add' := fun x y ↦ funext fun r ↦ by
          by_cases hr : r.1 = 0 <;> simp only [hr, ↓reduceIte, Pi.add_apply] <;> ring
        map_smul' := fun c x ↦ funext fun r ↦ by
          by_cases hr : r.1 = 0 <;>
            simp only [hr, ↓reduceIte, Pi.smul_apply, RingHom.id_apply, Algebra.smul_def] <;>
            ring }
    have hf_std : IsStandardFormMap (by omega : 1 ≤ 3) (by omega : 3 + 1 ≤ 5) f := by
      rw [isStandardFormMap_iff]
      refine ⟨fun x ↦ by simp [f, Fin.sum_univ_three], fun r x ↦ ?_⟩
      by_cases hr : r.1 = 0 <;> simp only [f, LinearMap.coe_mk, AddHom.coe_mk, hr, ↓reduceIte] <;>
        simp
    refine ⟨standardFormCode f, isInStandardForm_iff _ _ |>.mpr ⟨f, hf_std, rfl⟩, ?_⟩
    rw [isAdditiveMDS_iff_forall_hammingNorm_ge (by omega : 1 ≤
      3) (by rw [Fintype.card_fin]; omega)]
    have hinj : Function.Injective (standardFormGraphMap f) := fun x y hxy ↦ funext fun j ↦ by
      simpa [standardFormGraphMap_apply_lt] using congrFun hxy ⟨j.1, by omega⟩
    have hdim : Module.finrank (ZMod 2) (standardFormCode f) = 3 * Module.finrank (ZMod 2) E := by
      rw [standardFormCode_def, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    refine ⟨hdim, fun y hy hy0 ↦ ?_⟩
    obtain ⟨x, rfl⟩ := mem_standardFormCode.mp hy
    by_contra hlt; push Not at hlt
    rw [Fintype.card_fin] at hlt
    let Z : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ standardFormGraphMap f x i = 0
    have hZ_card : Z.card = 5 - hammingNorm (standardFormGraphMap f x) := by
      rw [show Z = (Finset.univ.filter fun i : Fin 5 ↦ standardFormGraphMap f x i ≠ 0)ᶜ by
          ext; simp [Z], Finset.card_compl, Fintype.card_fin]; rfl
    have hZ3 : 3 ≤ Z.card := by omega
    have hx_zero : x = 0 := by
      have hz : ∀ i : Fin 5, i ∈ Z ↔ standardFormGraphMap f x i = 0 := fun i ↦ by simp [Z]
      have h0 : (0 : Fin 5) ∈ Z ↔ x 0 = 0 := by simp [hz, standardFormGraphMap_apply_lt]
      have h1 : (1 : Fin 5) ∈ Z ↔ x 1 = 0 := by simp [hz, standardFormGraphMap_apply_lt]
      have h2 : (2 : Fin 5) ∈ Z ↔ x 2 = 0 := by simp [hz, standardFormGraphMap_apply_lt]
      have h3 : (3 : Fin 5) ∈ Z ↔ x 0 + x 1 + x 2 = 0 := by
        simp [hz, standardFormGraphMap_apply_ge, f]
      have h4 : (4 : Fin 5) ∈ Z ↔ x 0 + α * x 1 + α ^ 2 * x 2 = 0 := by
        simp [hz, standardFormGraphMap_apply_ge, f]
      have hcount :
          Z.card = (if x 0 = 0 then 1 else 0) + (if x 1 = 0 then 1 else 0) +
            (if x 2 = 0 then 1 else 0) + (if x 0 + x 1 + x 2 = 0 then 1 else 0) +
            (if x 0 + α * x 1 + α ^ 2 * x 2 = 0 then 1 else 0) := by
        have hsum : Z.card = ∑ i : Fin 5, if i ∈ Z then 1 else 0 := by
          rw [Finset.sum_boole, Nat.cast_id]
          congr 1; ext i; simp
        rw [hsum, Fin.sum_univ_five]
        simp only [h0, h1, h2, h3, h4]
      rw [hcount] at hZ3
      by_cases hx0 : x 0 = 0 <;> by_cases hx1 : x 1 = 0 <;> by_cases hx2 : x 2 = 0
      · ext j; fin_cases j <;> assumption
      · simp only [hx0, hx1, hx2, ↓reduceIte, zero_add, mul_zero, add_zero] at hZ3
        have hα20 : α ^ 2 * x 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα0) hx2
        simp only [hα20, ↓reduceIte] at hZ3; omega
      · simp only [hx0, hx1, hx2, ↓reduceIte, zero_add, mul_zero, add_zero] at hZ3
        have hα10 : α * x 1 ≠ 0 := mul_ne_zero hα0 hx1
        simp only [hα10, ↓reduceIte] at hZ3; omega
      · simp only [hx0, hx1, hx2, ↓reduceIte, zero_add] at hZ3
        have hs1 : x 1 + x 2 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hs2 : α * x 1 + α ^ 2 * x 2 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hmul : (α ^ 2 - α) * x 2 = 0 := by linear_combination hs2 - α * hs1
        exact absurd ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα2_α)) hx2
      · simp only [hx0, hx1, hx2, ↓reduceIte, mul_zero, add_zero] at hZ3; omega
      · simp only [hx0, hx1, hx2, ↓reduceIte, mul_zero, add_zero] at hZ3
        have hs1 : x 0 + x 2 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hs2 : x 0 + α ^ 2 * x 2 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hmul : (α ^ 2 - 1) * x 2 = 0 := by linear_combination hs2 - hs1
        exact absurd ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα2_1)) hx2
      · simp only [hx0, hx1, hx2, ↓reduceIte, mul_zero, add_zero] at hZ3
        have hs1 : x 0 + x 1 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hs2 : x 0 + α * x 1 = 0 := by split_ifs at hZ3 <;> first | assumption | omega
        have hmul : (α - 1) * x 1 = 0 := by linear_combination hs2 - hs1
        exact absurd ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hα1)) hx1
      · simp only [hx0, hx1, hx2, ↓reduceIte] at hZ3
        split_ifs at hZ3 <;> omega
    exact hy0 (by rw [hx_zero, map_zero])

end WitnessPropMAndStandardForm

end Papers.arxiv_2209_09767
