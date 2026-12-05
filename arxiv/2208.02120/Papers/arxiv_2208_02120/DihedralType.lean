module

public import Mathlib.GroupTheory.Coxeter.Matrix
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Data.Set.Card
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Namanya, "Pure braid group
   presentations via longest elements", arXiv:2208.02120v1, https://arxiv.org/abs/2208.02120,
   DOI: https://doi.org/10.1016/j.jalgebra.2023.02.033. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Dihedral Coxeter Types and Non-Generation by Wall Monodromy

This module formalizes Section 3.3 (*Other Coxeter Types*) of Caroline Namanya,
*Pure braid group presentations via longest elements* (`arXiv:2208.02120v1`), under standard Lean
axioms:

1. The dihedral Coxeter matrix `I_n` (`n ≥ 2`), its Artin braid group `B_{I_n}`, its Weyl group
   `W_{I_n} ≃* DihedralGroup n`, the canonical surjection `B_{I_n} ↠ DihedralGroup n`, and the
   pure braid group `PB_{I_n} = ker(B_{I_n} ↠ W_{I_n})`.
2. The longest-element lift `Δ_{I_n}`, its square `Δ_{I_n}^2 ∈ PB_{I_n}`, and the 3-generator wall
   monodromy subgroup `K = ⟨s_1^2, s_2^2, Δ_{I_n}^2⟩ ≤ PB_{I_n}`.
3. A direct construction of the reflection-winding homomorphism
   `B_{I_n} →* Multiplicative (ZMod n → ℤ) ⋊ DihedralGroup n`, proving without external axioms
   that both the abelianization of `PB_{I_n}` and `PB_{I_n}` itself require at least `n`
   generators, and hence `K ≠ PB_{I_n}` whenever `n ≥ 4` (`Corollary cor:not gen`).
-/

namespace Papers.arxiv_2208_02120

open TauCeti

public section

/-! ### 1. Dihedral Coxeter matrix, Artin group, Weyl group, and pure braid group -/

/-- The Coxeter matrix of dihedral type `I_n` (for `n ≥ 2`, off-diagonal entry is `n`). -/
def dihedralCoxeterMatrix (n : ℕ) : CoxeterMatrix (Fin 2) :=
  CoxeterMatrix.I (n - 2)

theorem dihedralCoxeterMatrix_def (n : ℕ) :
    dihedralCoxeterMatrix n = CoxeterMatrix.I (n - 2) :=
  (rfl)

theorem dihedralCoxeterMatrix_diag (n : ℕ) (i : Fin 2) :
    dihedralCoxeterMatrix n i i = 1 :=
  (dihedralCoxeterMatrix n).diagonal i

theorem dihedralCoxeterMatrix_off_diag (n : ℕ) (hn : 2 ≤ n) {i j : Fin 2} (hij : i ≠ j) :
    dihedralCoxeterMatrix n i j = n := by
  rw [dihedralCoxeterMatrix_def]
  change (if i = j then 1 else (n - 2) + 2) = n
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  omega

@[simp]
theorem dihedralCoxeterMatrix_zero_one (n : ℕ) (hn : 2 ≤ n) :
    dihedralCoxeterMatrix n 0 1 = n :=
  dihedralCoxeterMatrix_off_diag n hn (by decide)

@[simp]
theorem dihedralCoxeterMatrix_one_zero (n : ℕ) (hn : 2 ≤ n) :
    dihedralCoxeterMatrix n 1 0 = n :=
  dihedralCoxeterMatrix_off_diag n hn (by decide)

/-- The Artin–Tits braid group `B_{I_n}` associated to the dihedral Coxeter diagram `I_n`. -/
abbrev DihedralArtinGroup (n : ℕ) : Type :=
  TauCeti.ArtinGroup (dihedralCoxeterMatrix n)

/-- The two standard Artin generators `s_1, s_2` of `B_{I_n}`, indexed by `Fin 2`. -/
def dihedralGen (n : ℕ) (i : Fin 2) : DihedralArtinGroup n :=
  TauCeti.ArtinGroup.gen (dihedralCoxeterMatrix n) i

theorem dihedralGen_def (n : ℕ) (i : Fin 2) :
    dihedralGen n i = TauCeti.ArtinGroup.gen (dihedralCoxeterMatrix n) i :=
  (rfl)

/-- The defining length-`n` alternating braid relation in `B_{I_n}` for `n ≥ 2`. -/
theorem dihedralGen_braid (n : ℕ) (hn : 2 ≤ n) :
    ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 n).map (dihedralGen n)).prod =
      ((CoxeterSystem.alternatingWord (1 : Fin 2) 0 n).map (dihedralGen n)).prod := by
  have h := ArtinGroup.prod_map_gen_braidWord (dihedralCoxeterMatrix n) 0 1
  simp only [CoxeterSystem.braidWord, dihedralCoxeterMatrix_zero_one n hn,
    dihedralCoxeterMatrix_one_zero n hn] at h
  exact h

/-- The Coxeter / Weyl group `W_{I_n}` associated to `I_n`. -/
abbrev DihedralWeylGroup (n : ℕ) : Type :=
  (dihedralCoxeterMatrix n).Group

private lemma dihedralWeylToDihedral_liftable (n : ℕ) (hn : 2 ≤ n) :
    (dihedralCoxeterMatrix n).IsLiftable
      (fun i : Fin 2 ↦ if i = 0 then DihedralGroup.sr (0 : ZMod n) else DihedralGroup.sr 1) := by
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero,
      dihedralCoxeterMatrix_zero_one n hn, DihedralGroup.sr_mul_sr, sub_zero,
      DihedralGroup.r_one_pow_n]
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte,
      dihedralCoxeterMatrix_one_zero n hn, DihedralGroup.sr_mul_sr, zero_sub,
      DihedralGroup.r_pow, neg_one_mul, ZMod.natCast_self, neg_zero, DihedralGroup.r_zero]
  · simp

private def dihedralWeylToDihedral (n : ℕ) (hn : 2 ≤ n) :
    DihedralWeylGroup n →* DihedralGroup n :=
  (dihedralCoxeterMatrix n).toCoxeterSystem.lift
    ⟨fun i : Fin 2 ↦ if i = 0 then DihedralGroup.sr (0 : ZMod n) else DihedralGroup.sr 1,
      dihedralWeylToDihedral_liftable n hn⟩

private lemma dihedralWeylToDihedral_simple (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    dihedralWeylToDihedral n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple i) =
      if i = 0 then DihedralGroup.sr 0 else DihedralGroup.sr 1 :=
  (dihedralCoxeterMatrix n).toCoxeterSystem.lift_apply_simple _ i

private def dihedralToDihedralWeyl (n : ℕ) (hn : 2 ≤ n) :
    DihedralGroup n →* DihedralWeylGroup n :=
  let cs := (dihedralCoxeterMatrix n).toCoxeterSystem
  TauCeti.dihedralHom (n := n)
    (cs.simple_mul_simple_self 0)
    (cs.simple_mul_simple_self 1)
    (by
      have h := cs.simple_mul_simple_pow 0 1
      rwa [dihedralCoxeterMatrix_zero_one n hn] at h)

private lemma zmod_cast_one_int {n : ℕ} (hn : 2 ≤ n) :
    (ZMod.cast (1 : ZMod n) : ℤ) = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨by omega⟩
  rw [ZMod.cast_eq_val, ZMod.val_one, Nat.cast_one]

private lemma dihedralWeylToDihedral_comp_inv (n : ℕ) (hn : 2 ≤ n) :
    (dihedralToDihedralWeyl n hn).comp (dihedralWeylToDihedral n hn) =
      MonoidHom.id (DihedralWeylGroup n) := by
  refine (dihedralCoxeterMatrix n).toCoxeterSystem.ext_simple fun i ↦ ?_
  fin_cases i
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Fin.zero_eta, Fin.isValue]
    rw [dihedralWeylToDihedral_simple]
    simp only [↓reduceIte, dihedralToDihedralWeyl, TauCeti.dihedralHom_sr, ZMod.cast_zero,
      zpow_zero, mul_one]
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, Fin.mk_one, Fin.isValue]
    rw [dihedralWeylToDihedral_simple]
    simp only [one_ne_zero, ↓reduceIte, dihedralToDihedralWeyl, TauCeti.dihedralHom_sr,
      zmod_cast_one_int hn, zpow_one]
    exact (dihedralCoxeterMatrix n).toCoxeterSystem.simple_mul_simple_cancel_left 0

private lemma dihedralToDihedralWeyl_comp_fwd (n : ℕ) (hn : 2 ≤ n) (x : DihedralGroup n) :
    dihedralWeylToDihedral n hn (dihedralToDihedralWeyl n hn x) = x := by
  have : NeZero n := ⟨by omega⟩
  have h0 : dihedralWeylToDihedral n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 0) =
      DihedralGroup.sr 0 := by
    rw [dihedralWeylToDihedral_simple]
    simp
  have h1 : dihedralWeylToDihedral n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 1) =
      DihedralGroup.sr 1 := by
    rw [dihedralWeylToDihedral_simple]
    simp
  cases x with
  | r i =>
    simp only [dihedralToDihedralWeyl, TauCeti.dihedralHom_r, map_zpow, map_mul, h0, h1,
      DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_one_zpow, ZMod.intCast_cast,
      ZMod.cast_id', id_eq]
  | sr i =>
    simp only [dihedralToDihedralWeyl, TauCeti.dihedralHom_sr, map_mul, map_zpow, h0, h1,
      DihedralGroup.sr_mul_sr, sub_zero, DihedralGroup.r_one_zpow, ZMod.intCast_cast,
      ZMod.cast_id', id_eq, DihedralGroup.sr_mul_r, zero_add]

/-- The Weyl group `W_{I_n}` is isomorphic to the dihedral group `DihedralGroup n` of order `2n`,
sending the two simple reflections to `sr 0` and `sr 1`. -/
def dihedralWeylEquiv (n : ℕ) (hn : 2 ≤ n) : DihedralWeylGroup n ≃* DihedralGroup n :=
  { dihedralWeylToDihedral n hn with
    invFun := dihedralToDihedralWeyl n hn
    left_inv := fun w ↦ by
      have h := DFunLike.congr_fun (dihedralWeylToDihedral_comp_inv n hn) w
      simpa using h
    right_inv := dihedralToDihedralWeyl_comp_fwd n hn }

theorem dihedralWeylEquiv_simple_zero (n : ℕ) (hn : 2 ≤ n) :
    dihedralWeylEquiv n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 0) =
      DihedralGroup.sr 0 := by
  change dihedralWeylToDihedral n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 0) = _
  rw [dihedralWeylToDihedral_simple]
  simp

theorem dihedralWeylEquiv_simple_one (n : ℕ) (hn : 2 ≤ n) :
    dihedralWeylEquiv n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 1) =
      DihedralGroup.sr 1 := by
  change dihedralWeylToDihedral n hn ((dihedralCoxeterMatrix n).toCoxeterSystem.simple 1) = _
  rw [dihedralWeylToDihedral_simple]
  simp

/-- The natural quotient homomorphism `B_{I_n} →* DihedralGroup n` sending `s_1 ↦ sr 0` and
`s_2 ↦ sr 1`. -/
def dihedralToWeyl (n : ℕ) (hn : 2 ≤ n) : DihedralArtinGroup n →* DihedralGroup n :=
  (dihedralWeylEquiv n hn).toMonoidHom.comp
    (ArtinGroup.toCoxeterGroup (dihedralCoxeterMatrix n).toCoxeterSystem)

theorem dihedralToWeyl_def (n : ℕ) (hn : 2 ≤ n) :
    dihedralToWeyl n hn =
      (dihedralWeylEquiv n hn).toMonoidHom.comp
        (ArtinGroup.toCoxeterGroup (dihedralCoxeterMatrix n).toCoxeterSystem) :=
  (rfl)

@[simp]
theorem dihedralToWeyl_gen_zero (n : ℕ) (hn : 2 ≤ n) :
    dihedralToWeyl n hn (dihedralGen n 0) = DihedralGroup.sr 0 := by
  rw [dihedralToWeyl_def, dihedralGen_def, MonoidHom.comp_apply, ArtinGroup.toCoxeterGroup_gen,
    MulEquiv.coe_toMonoidHom, dihedralWeylEquiv_simple_zero]

@[simp]
theorem dihedralToWeyl_gen_one (n : ℕ) (hn : 2 ≤ n) :
    dihedralToWeyl n hn (dihedralGen n 1) = DihedralGroup.sr 1 := by
  rw [dihedralToWeyl_def, dihedralGen_def, MonoidHom.comp_apply, ArtinGroup.toCoxeterGroup_gen,
    MulEquiv.coe_toMonoidHom, dihedralWeylEquiv_simple_one]

theorem dihedralToWeyl_surjective (n : ℕ) (hn : 2 ≤ n) :
    Function.Surjective (dihedralToWeyl n hn) := by
  rw [dihedralToWeyl_def]
  exact (dihedralWeylEquiv n hn).surjective.comp
    (ArtinGroup.toCoxeterGroup_surjective (dihedralCoxeterMatrix n).toCoxeterSystem)

/-- The pure braid group `PB_{I_n}` of dihedral type `I_n`, defined as the kernel of the natural
surjection `B_{I_n} ↠ W_{I_n} ≃* DihedralGroup n`. -/
def DihedralPureBraidGroup (n : ℕ) (hn : 2 ≤ n) : Subgroup (DihedralArtinGroup n) :=
  (dihedralToWeyl n hn).ker

theorem DihedralPureBraidGroup_def (n : ℕ) (hn : 2 ≤ n) :
    DihedralPureBraidGroup n hn = (dihedralToWeyl n hn).ker :=
  (rfl)

@[simp]
theorem mem_dihedralPureBraidGroup_iff (n : ℕ) (hn : 2 ≤ n) (g : DihedralArtinGroup n) :
    g ∈ DihedralPureBraidGroup n hn ↔ dihedralToWeyl n hn g = 1 :=
  (Iff.rfl)

theorem dihedralPureBraidGroup_eq_ker_toCoxeterGroup (n : ℕ) (hn : 2 ≤ n) :
    DihedralPureBraidGroup n hn =
      (ArtinGroup.toCoxeterGroup (dihedralCoxeterMatrix n).toCoxeterSystem).ker := by
  ext g
  simp [DihedralPureBraidGroup_def, dihedralToWeyl_def]

/-! ### 2. Longest element lift `Δ_{I_n}`, full twist `Δ_{I_n}^2`, and wall monodromy subgroup -/

/-- The positive lift `Δ_{I_n}` of the longest element of `W_{I_n}` to `B_{I_n}`, given by the
alternating product of length `n` in `s_1` and `s_2`. -/
def dihedralHalfTwist (n : ℕ) : DihedralArtinGroup n :=
  ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 n).map (dihedralGen n)).prod

theorem dihedralHalfTwist_def (n : ℕ) :
    dihedralHalfTwist n =
      ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 n).map (dihedralGen n)).prod :=
  (rfl)

theorem dihedralHalfTwist_eq_swap (n : ℕ) (hn : 2 ≤ n) :
    dihedralHalfTwist n =
      ((CoxeterSystem.alternatingWord (1 : Fin 2) 0 n).map (dihedralGen n)).prod :=
  dihedralGen_braid n hn

/-- The full twist `Δ_{I_n}^2` in `B_{I_n}`. -/
def dihedralFullTwist (n : ℕ) : DihedralArtinGroup n :=
  dihedralHalfTwist n ^ 2

theorem dihedralFullTwist_def (n : ℕ) :
    dihedralFullTwist n = dihedralHalfTwist n ^ 2 :=
  (rfl)

theorem dihedralGen_sq_mem_pure (n : ℕ) (hn : 2 ≤ n) (i : Fin 2) :
    dihedralGen n i ^ 2 ∈ DihedralPureBraidGroup n hn := by
  rw [mem_dihedralPureBraidGroup_iff, map_pow, sq]
  fin_cases i
  · simp
  · simp

private lemma toCoxeterGroup_prod_map_gen (n : ℕ) (ω : List (Fin 2)) :
    ArtinGroup.toCoxeterGroup (dihedralCoxeterMatrix n).toCoxeterSystem
      ((ω.map (dihedralGen n)).prod) =
      (dihedralCoxeterMatrix n).toCoxeterSystem.wordProd ω := by
  induction ω with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, dihedralGen_def,
      ArtinGroup.toCoxeterGroup_gen, CoxeterSystem.wordProd_cons, ih]

theorem dihedralFullTwist_mem_pure (n : ℕ) (hn : 2 ≤ n) :
    dihedralFullTwist n ∈ DihedralPureBraidGroup n hn := by
  rw [mem_dihedralPureBraidGroup_iff, dihedralFullTwist_def, map_pow, dihedralHalfTwist_def,
    dihedralToWeyl_def, MonoidHom.comp_apply, toCoxeterGroup_prod_map_gen,
    CoxeterSystem.prod_alternatingWord_eq_mul_pow]
  by_cases h : Even n
  · simp only [h, ↓reduceIte, one_mul, map_pow, map_mul, MulEquiv.coe_toMonoidHom,
      dihedralWeylEquiv_simple_zero, dihedralWeylEquiv_simple_one, DihedralGroup.sr_mul_sr,
      sub_zero, ← pow_mul]
    have hmul : n / 2 * 2 = n := by
      rcases h with ⟨k, rfl⟩
      omega
    rw [hmul, DihedralGroup.r_one_pow_n]
  · simp only [h, ↓reduceIte, map_mul, map_pow, MulEquiv.coe_toMonoidHom,
      dihedralWeylEquiv_simple_zero, dihedralWeylEquiv_simple_one, DihedralGroup.sr_mul_sr,
      sub_zero, DihedralGroup.r_one_pow, DihedralGroup.sr_mul_r, sq, sub_self,
      DihedralGroup.r_zero]

/-- The wall monodromy subgroup `K ≤ PB_{I_n}` generated by monodromy around the three walls of a
chamber in `ℝ^2`: the two codimension-one walls `s_1^2, s_2^2` and the codimension-two wall
`Δ_{I_n}^2`. -/
def wallMonodromySubgroup (n : ℕ) (hn : 2 ≤ n) : Subgroup (DihedralPureBraidGroup n hn) :=
  Subgroup.closure
    {⟨dihedralGen n 0 ^ 2, dihedralGen_sq_mem_pure n hn 0⟩,
     ⟨dihedralGen n 1 ^ 2, dihedralGen_sq_mem_pure n hn 1⟩,
     ⟨dihedralFullTwist n, dihedralFullTwist_mem_pure n hn⟩}

theorem wallMonodromySubgroup_def (n : ℕ) (hn : 2 ≤ n) :
    wallMonodromySubgroup n hn =
      Subgroup.closure
        {⟨dihedralGen n 0 ^ 2, dihedralGen_sq_mem_pure n hn 0⟩,
         ⟨dihedralGen n 1 ^ 2, dihedralGen_sq_mem_pure n hn 1⟩,
         ⟨dihedralFullTwist n, dihedralFullTwist_mem_pure n hn⟩} :=
  (rfl)

/-- The wall monodromy subgroup `K` admits a generating set of cardinality at most `3`. -/
theorem wallMonodromySubgroup_exists_finset_le_three (n : ℕ) (hn : 2 ≤ n) :
    ∃ S : Finset (DihedralPureBraidGroup n hn),
      S.card ≤ 3 ∧
        wallMonodromySubgroup n hn = Subgroup.closure (S : Set (DihedralPureBraidGroup n hn)) := by
  classical
  let g0 : DihedralPureBraidGroup n hn := ⟨dihedralGen n 0 ^ 2, dihedralGen_sq_mem_pure n hn 0⟩
  let g1 : DihedralPureBraidGroup n hn := ⟨dihedralGen n 1 ^ 2, dihedralGen_sq_mem_pure n hn 1⟩
  let gΔ : DihedralPureBraidGroup n hn := ⟨dihedralFullTwist n, dihedralFullTwist_mem_pure n hn⟩
  refine ⟨{g0, g1, gΔ}, ?_, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
  · simp [wallMonodromySubgroup_def, g0, g1, gΔ]

/-! ### 3. Reflection-winding representation and generator lower bound -/

private def dihedralReflFun (n : ℕ) : DihedralGroup n → (ZMod n → ZMod n)
  | .r i => fun j ↦ j - 2 * i
  | .sr i => fun j ↦ 2 * i - j

private lemma dihedralReflFun_mul (n : ℕ) (x y : DihedralGroup n) (j : ZMod n) :
    dihedralReflFun n (x * y) j = dihedralReflFun n x (dihedralReflFun n y j) := by
  cases x <;> cases y <;> simp [dihedralReflFun] <;> ring

private lemma dihedralReflFun_one (n : ℕ) (j : ZMod n) :
    dihedralReflFun n 1 j = j := by
  change dihedralReflFun n (.r 0) j = j
  simp [dihedralReflFun]

/-- The permutation action of `DihedralGroup n` on the `n` reflection indices `ZMod n` induced by
conjugation on reflections: `w * sr j * w⁻¹ = sr (dihedralReflPerm n w j)`. -/
def dihedralReflPerm (n : ℕ) : DihedralGroup n →* Equiv.Perm (ZMod n) where
  toFun w :=
    { toFun := dihedralReflFun n w
      invFun := dihedralReflFun n w⁻¹
      left_inv := fun j ↦ by
        rw [← dihedralReflFun_mul, inv_mul_cancel, dihedralReflFun_one]
      right_inv := fun j ↦ by
        rw [← dihedralReflFun_mul, mul_inv_cancel, dihedralReflFun_one] }
  map_one' := by
    ext j
    exact dihedralReflFun_one n j
  map_mul' x y := by
    ext j
    exact dihedralReflFun_mul n x y j

@[simp]
theorem dihedralReflPerm_r (n : ℕ) (i j : ZMod n) :
    dihedralReflPerm n (.r i) j = j - 2 * i :=
  (rfl)

@[simp]
theorem dihedralReflPerm_sr (n : ℕ) (i j : ZMod n) :
    dihedralReflPerm n (.sr i) j = 2 * i - j :=
  (rfl)

theorem dihedralReflPerm_conj_sr (n : ℕ) (w : DihedralGroup n) (j : ZMod n) :
    w * DihedralGroup.sr j * w⁻¹ = DihedralGroup.sr (dihedralReflPerm n w j) := by
  cases w with
  | r i =>
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
      dihedralReflPerm_r]
    congr 1
    ring
  | sr i =>
    simp only [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
      dihedralReflPerm_sr]
    congr 1
    ring

/-- The permutation action of `DihedralGroup n` by automorphisms on `Multiplicative (ZMod n → ℤ)`,
permuting standard basis vectors via `dihedralReflPerm n`. -/
def dihedralWindingAction (n : ℕ) :
    DihedralGroup n →* MulAut (Multiplicative (ZMod n → ℤ)) where
  toFun w :=
    { toFun := fun v ↦
        Multiplicative.ofAdd (fun j ↦ Multiplicative.toAdd v ((dihedralReflPerm n w)⁻¹ j))
      invFun := fun v ↦
        Multiplicative.ofAdd (fun j ↦ Multiplicative.toAdd v (dihedralReflPerm n w j))
      left_inv := fun v ↦ by
        apply Multiplicative.toAdd.injective
        ext j
        simp
      right_inv := fun v ↦ by
        apply Multiplicative.toAdd.injective
        ext j
        simp
      map_mul' := fun u v ↦ by
        apply Multiplicative.toAdd.injective
        ext j
        simp }
  map_one' := by
    ext v : 1
    apply Multiplicative.toAdd.injective
    ext j
    simp
  map_mul' x y := by
    ext v : 1
    apply Multiplicative.toAdd.injective
    ext j
    simp [map_mul, Equiv.Perm.mul_apply]

theorem dihedralWindingAction_ofAdd (n : ℕ) (w : DihedralGroup n) (v : ZMod n → ℤ) :
    dihedralWindingAction n w (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd (fun j ↦ v ((dihedralReflPerm n w)⁻¹ j)) :=
  (rfl)

@[simp]
theorem dihedralWindingAction_ofAdd_single (n : ℕ) (w : DihedralGroup n) (k : ZMod n) (c : ℤ) :
    dihedralWindingAction n w (Multiplicative.ofAdd (Pi.single k c)) =
      Multiplicative.ofAdd (Pi.single (dihedralReflPerm n w k) c) := by
  rw [dihedralWindingAction_ofAdd]
  congr 1
  ext j
  by_cases h : j = dihedralReflPerm n w k
  · subst h
    simp
  · have h' : (dihedralReflPerm n w)⁻¹ j ≠ k := by
      intro heq
      apply h
      simpa using congrArg (dihedralReflPerm n w) heq
    rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- The semidirect product target `Multiplicative (ZMod n → ℤ) ⋊ DihedralGroup n` for the
reflection-winding homomorphism on `B_{I_n}`. -/
abbrev DihedralWindingTarget (n : ℕ) : Type :=
  Multiplicative (ZMod n → ℤ) ⋊[dihedralWindingAction n] DihedralGroup n

private def windingGen (n : ℕ) (i : Fin 2) : DihedralWindingTarget n :=
  if i = 0 then
    ⟨Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)), DihedralGroup.sr 0⟩
  else
    ⟨Multiplicative.ofAdd (Pi.single (1 : ZMod n) (1 : ℤ)), DihedralGroup.sr 1⟩

private lemma dihedralWindingAction_ofAdd_sum (n : ℕ) (w : DihedralGroup n) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod n → ℤ) :
    dihedralWindingAction n w (Multiplicative.ofAdd (∑ t ∈ s, f t)) =
      Multiplicative.ofAdd (∑ t ∈ s, Multiplicative.toAdd
        (dihedralWindingAction n w (Multiplicative.ofAdd (f t)))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact map_one (dihedralWindingAction n w)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ofAdd_add, ofAdd_add, map_mul, ih, ofAdd_toAdd]

private lemma winding_alternatingWord_zero_one (n m : ℕ) :
    ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 m).map (windingGen n)).prod =
      if Even m then
        ⟨Multiplicative.ofAdd (∑ t ∈ Finset.range m, Pi.single (-(t : ZMod n)) (1 : ℤ)),
          DihedralGroup.r ((m / 2 : ℕ) : ZMod n)⟩
      else
        ⟨Multiplicative.ofAdd (∑ t ∈ Finset.range m, Pi.single (((t + 1 : ℕ) : ZMod n)) (1 : ℤ)),
          DihedralGroup.sr (((m / 2 + 1 : ℕ) : ZMod n))⟩ := by
  induction m with
  | zero =>
    simp [CoxeterSystem.alternatingWord, DihedralGroup.r_zero]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by
        rcases hm with ⟨k, rfl⟩
        intro ⟨l, hl⟩
        omega
      have hdiv : (m + 1) / 2 = m / 2 := by
        rcases hm with ⟨k, rfl⟩
        omega
      simp only [hm, hm1, ↓reduceIte, windingGen, Fin.isValue, one_ne_zero, hdiv]
      ext1
      · simp only [SemidirectProduct.mul_left, dihedralWindingAction_ofAdd_sum,
          dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr, toAdd_ofAdd, ← ofAdd_add]
        congr 1
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          congr 1
          push_cast
          ring
        · simp
      · simp only [SemidirectProduct.mul_right, DihedralGroup.sr_mul_r]
        congr 1
        push_cast
        ring
    · have hm1 : Even (m + 1) := by
        rw [Nat.not_even_iff_odd] at hm
        exact hm.add_one
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by
        rw [Nat.not_even_iff_odd] at hm
        rcases hm with ⟨k, rfl⟩
        omega
      simp only [hm, hm1, ↓reduceIte, windingGen, Fin.isValue, hdiv]
      ext1
      · simp only [SemidirectProduct.mul_left, dihedralWindingAction_ofAdd_sum,
          dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr, toAdd_ofAdd, ← ofAdd_add]
        congr 1
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          congr 1
          push_cast
          ring
        · simp
      · simp only [SemidirectProduct.mul_right, DihedralGroup.sr_mul_sr, sub_zero]

private lemma winding_alternatingWord_one_zero (n m : ℕ) :
    ((CoxeterSystem.alternatingWord (1 : Fin 2) 0 m).map (windingGen n)).prod =
      if Even m then
        ⟨Multiplicative.ofAdd (∑ t ∈ Finset.range m, Pi.single (((t + 1 : ℕ) : ZMod n)) (1 : ℤ)),
          DihedralGroup.r (-((m / 2 : ℕ) : ZMod n))⟩
      else
        ⟨Multiplicative.ofAdd (∑ t ∈ Finset.range m, Pi.single (-(t : ZMod n)) (1 : ℤ)),
          DihedralGroup.sr (-((m / 2 : ℕ) : ZMod n))⟩ := by
  induction m with
  | zero =>
    simp [CoxeterSystem.alternatingWord, DihedralGroup.r_zero]
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', List.map_cons, List.prod_cons, ih]
    by_cases hm : Even m
    · have hm1 : ¬ Even (m + 1) := by
        rcases hm with ⟨k, rfl⟩
        intro ⟨l, hl⟩
        omega
      have hdiv : (m + 1) / 2 = m / 2 := by
        rcases hm with ⟨k, rfl⟩
        omega
      simp only [hm, hm1, ↓reduceIte, windingGen, Fin.isValue, hdiv]
      ext1
      · simp only [SemidirectProduct.mul_left, dihedralWindingAction_ofAdd_sum,
          dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr, toAdd_ofAdd, ← ofAdd_add]
        congr 1
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          congr 1
          push_cast
          ring
        · simp
      · simp only [SemidirectProduct.mul_right, DihedralGroup.sr_mul_r, zero_add]
    · have hm1 : Even (m + 1) := by
        rw [Nat.not_even_iff_odd] at hm
        exact hm.add_one
      have hdiv : (m + 1) / 2 = m / 2 + 1 := by
        rw [Nat.not_even_iff_odd] at hm
        rcases hm with ⟨k, rfl⟩
        omega
      simp only [hm, hm1, ↓reduceIte, windingGen, Fin.isValue, one_ne_zero, hdiv]
      ext1
      · simp only [SemidirectProduct.mul_left, dihedralWindingAction_ofAdd_sum,
          dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr, toAdd_ofAdd, ← ofAdd_add]
        congr 1
        rw [Finset.sum_range_succ']
        rw [add_comm]
        congr 1
        · apply Finset.sum_congr rfl
          intro t _
          congr 1
          push_cast
          ring
        · simp
      · simp only [SemidirectProduct.mul_right, DihedralGroup.sr_mul_sr]
        congr 1
        push_cast
        ring

private lemma sum_range_single_neg_eq_one (n : ℕ) [NeZero n] :
    (∑ t ∈ Finset.range n, Pi.single (-(t : ZMod n)) (1 : ℤ)) = fun _ ↦ (1 : ℤ) := by
  ext j
  rw [Finset.sum_apply]
  have hmem : (-j).val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt (-j))
  rw [Finset.sum_eq_single (-j).val]
  · simp
  · intro t ht hne
    apply Pi.single_eq_of_ne
    intro heq
    apply hne
    have htlt : t < n := Finset.mem_range.mp ht
    have hneg : (t : ZMod n) = -j := by
      rw [← neg_neg (t : ZMod n), ← heq]
    rw [← hneg, ZMod.val_natCast_of_lt htlt]
  · intro hnot
    exact absurd hmem hnot

private lemma sum_range_single_succ_eq_one (n : ℕ) [NeZero n] :
    (∑ t ∈ Finset.range n, Pi.single (((t + 1 : ℕ) : ZMod n)) (1 : ℤ)) = fun _ ↦ (1 : ℤ) := by
  ext j
  rw [Finset.sum_apply]
  have hmem : (j - 1).val ∈ Finset.range n := Finset.mem_range.mpr (ZMod.val_lt (j - 1))
  rw [Finset.sum_eq_single (j - 1).val]
  · simp
  · intro t ht hne
    apply Pi.single_eq_of_ne
    intro heq
    apply hne
    have htlt : t < n := Finset.mem_range.mp ht
    have hsub : (t : ZMod n) = j - 1 := by
      have : (t : ZMod n) + 1 = j := by simpa using heq.symm
      rw [← this]
      ring
    rw [← hsub, ZMod.val_natCast_of_lt htlt]
  · intro hnot
    exact absurd hmem hnot

private lemma windingGen_braid (n : ℕ) (hn : 2 ≤ n) (i j : Fin 2) :
    ((CoxeterSystem.braidWord (dihedralCoxeterMatrix n) i j).map (windingGen n)).prod =
      ((CoxeterSystem.braidWord (dihedralCoxeterMatrix n) j i).map (windingGen n)).prod := by
  have : NeZero n := ⟨by omega⟩
  have hmain :
      ((CoxeterSystem.alternatingWord (0 : Fin 2) 1 n).map (windingGen n)).prod =
        ((CoxeterSystem.alternatingWord (1 : Fin 2) 0 n).map (windingGen n)).prod := by
    rw [winding_alternatingWord_zero_one, winding_alternatingWord_one_zero]
    by_cases h : Even n
    · simp only [h, ↓reduceIte, sum_range_single_neg_eq_one, sum_range_single_succ_eq_one]
      congr 2
      apply eq_neg_of_add_eq_zero_left
      have h2 : (n / 2) + (n / 2) = n := by
        rcases h with ⟨k, rfl⟩
        omega
      exact_mod_cast (by rw [h2, ZMod.natCast_self] : (((n / 2 + n / 2 : ℕ) : ZMod n)) = 0)
    · simp only [h, ↓reduceIte, sum_range_single_neg_eq_one, sum_range_single_succ_eq_one]
      congr 2
      apply eq_neg_of_add_eq_zero_left
      have h2 : (n / 2 + 1) + (n / 2) = n := by
        rw [Nat.not_even_iff_odd] at h
        rcases h with ⟨k, rfl⟩
        omega
      exact_mod_cast (by rw [h2, ZMod.natCast_self] : (((n / 2 + 1 + n / 2 : ℕ) : ZMod n)) = 0)
  fin_cases i <;> fin_cases j
  · rfl
  · simp only [CoxeterSystem.braidWord, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      dihedralCoxeterMatrix_zero_one n hn, dihedralCoxeterMatrix_one_zero n hn]
    exact hmain
  · simp only [CoxeterSystem.braidWord, Fin.mk_one, Fin.zero_eta, Fin.isValue,
      dihedralCoxeterMatrix_one_zero n hn, dihedralCoxeterMatrix_zero_one n hn]
    exact hmain.symm
  · rfl

/-- The reflection-winding homomorphism
`B_{I_n} →* Multiplicative (ZMod n → ℤ) ⋊ DihedralGroup n`, tracking the signed crossing count
across each of the `n` reflection hyperplanes together with the Weyl group image. -/
def windingHom (n : ℕ) (hn : 2 ≤ n) : DihedralArtinGroup n →* DihedralWindingTarget n :=
  ArtinGroup.lift (dihedralCoxeterMatrix n) (windingGen n) (windingGen_braid n hn)

@[simp]
theorem windingHom_gen_zero (n : ℕ) (hn : 2 ≤ n) :
    windingHom n hn (dihedralGen n 0) =
      ⟨Multiplicative.ofAdd (Pi.single (0 : ZMod n) (1 : ℤ)), DihedralGroup.sr 0⟩ := by
  rw [windingHom, dihedralGen_def, ArtinGroup.lift_gen]
  simp [windingGen]

@[simp]
theorem windingHom_gen_one (n : ℕ) (hn : 2 ≤ n) :
    windingHom n hn (dihedralGen n 1) =
      ⟨Multiplicative.ofAdd (Pi.single (1 : ZMod n) (1 : ℤ)), DihedralGroup.sr 1⟩ := by
  rw [windingHom, dihedralGen_def, ArtinGroup.lift_gen]
  simp [windingGen]

theorem rightHom_comp_windingHom (n : ℕ) (hn : 2 ≤ n) :
    SemidirectProduct.rightHom.comp (windingHom n hn) = dihedralToWeyl n hn := by
  apply ArtinGroup.hom_ext
  intro i
  fin_cases i
  · change (windingHom n hn (dihedralGen n 0)).right = dihedralToWeyl n hn (dihedralGen n 0)
    simp
  · change (windingHom n hn (dihedralGen n 1)).right = dihedralToWeyl n hn (dihedralGen n 1)
    simp

/-- Restriction of the winding cocycle to the pure braid group `PB_{I_n}`, yielding a group
homomorphism `PB_{I_n} →* Multiplicative (ZMod n → ℤ)`. -/
def pureWindingHom (n : ℕ) (hn : 2 ≤ n) :
    DihedralPureBraidGroup n hn →* Multiplicative (ZMod n → ℤ) where
  toFun p := (windingHom n hn p.1).left
  map_one' := by
    simp
  map_mul' p q := by
    have hp : (windingHom n hn p.1).right = 1 := by
      have h := DFunLike.congr_fun (rightHom_comp_windingHom n hn) p.1
      have hp' := (mem_dihedralPureBraidGroup_iff n hn p.1).mp p.2
      simpa [SemidirectProduct.rightHom_eq_right, hp'] using h
    simp [map_mul, SemidirectProduct.mul_left, hp]

theorem pureWindingHom_apply (n : ℕ) (hn : 2 ≤ n) (p : DihedralPureBraidGroup n hn) :
    pureWindingHom n hn p = (windingHom n hn p.1).left :=
  (rfl)

theorem pureWindingHom_gen_zero_sq (n : ℕ) (hn : 2 ≤ n) :
    pureWindingHom n hn ⟨dihedralGen n 0 ^ 2, dihedralGen_sq_mem_pure n hn 0⟩ =
      Multiplicative.ofAdd (2 • Pi.single (0 : ZMod n) (1 : ℤ)) := by
  rw [pureWindingHom_apply]
  dsimp only
  rw [sq, map_mul, windingHom_gen_zero, SemidirectProduct.mul_left,
    dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr]
  have h0 : (2 : ZMod n) * 0 - 0 = 0 := by ring
  rw [h0, ← ofAdd_add, two_nsmul]

theorem pureWindingHom_gen_one_sq (n : ℕ) (hn : 2 ≤ n) :
    pureWindingHom n hn ⟨dihedralGen n 1 ^ 2, dihedralGen_sq_mem_pure n hn 1⟩ =
      Multiplicative.ofAdd (2 • Pi.single (1 : ZMod n) (1 : ℤ)) := by
  rw [pureWindingHom_apply]
  dsimp only
  rw [sq, map_mul, windingHom_gen_one, SemidirectProduct.mul_left,
    dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr]
  have h1 : (2 : ZMod n) * 1 - 1 = 1 := by ring
  rw [h1, ← ofAdd_add, two_nsmul]

private lemma pureWindingHom_conj (n : ℕ) (hn : 2 ≤ n) (g : DihedralArtinGroup n)
    (p : DihedralPureBraidGroup n hn) :
    pureWindingHom n hn
      ⟨g * p.1 * g⁻¹, by
        rw [mem_dihedralPureBraidGroup_iff, map_mul, map_mul, map_inv,
          (mem_dihedralPureBraidGroup_iff n hn p.1).mp p.2, mul_one, mul_inv_cancel]⟩ =
      dihedralWindingAction n (dihedralToWeyl n hn g) (pureWindingHom n hn p) := by
  have hp : (windingHom n hn p.1).right = 1 := by
    have h := DFunLike.congr_fun (rightHom_comp_windingHom n hn) p.1
    have hp' := (mem_dihedralPureBraidGroup_iff n hn p.1).mp p.2
    simpa [SemidirectProduct.rightHom_eq_right, hp'] using h
  have hg : (windingHom n hn g).right = dihedralToWeyl n hn g := by
    have h := DFunLike.congr_fun (rightHom_comp_windingHom n hn) g
    simpa [SemidirectProduct.rightHom_eq_right] using h
  rw [pureWindingHom_apply, pureWindingHom_apply]
  dsimp only
  rw [map_mul, map_mul, map_inv]
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.inv_left,
    hp, mul_one, ← hg]
  have hinv :
      dihedralWindingAction n (windingHom n hn g).right
        (dihedralWindingAction n (windingHom n hn g).right⁻¹ (windingHom n hn g).left⁻¹) =
        (windingHom n hn g).left⁻¹ := by
    simp
  rw [hinv, mul_comm ((windingHom n hn g).left), mul_assoc, mul_inv_cancel, mul_one]

/-- Every reflection coordinate `2 • e_j` (`j : ZMod n`) lies in the image of `pureWindingHom`. -/
theorem exists_pureWindingHom_two_single (n : ℕ) (hn : 2 ≤ n) (j : ZMod n) :
    ∃ p : DihedralPureBraidGroup n hn,
      pureWindingHom n hn p = Multiplicative.ofAdd (2 • Pi.single j (1 : ℤ)) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hpar : j.val % 2 = 0
  · obtain ⟨g, hg⟩ := dihedralToWeyl_surjective n hn (DihedralGroup.sr ((j.val / 2 : ℕ) : ZMod n))
    let p0 : DihedralPureBraidGroup n hn := ⟨dihedralGen n 0 ^ 2, dihedralGen_sq_mem_pure n hn 0⟩
    refine ⟨⟨g * p0.1 * g⁻¹, by
      rw [mem_dihedralPureBraidGroup_iff, map_mul, map_mul, map_inv,
        (mem_dihedralPureBraidGroup_iff n hn p0.1).mp p0.2, mul_one, mul_inv_cancel]⟩, ?_⟩
    rw [pureWindingHom_conj, hg, pureWindingHom_gen_zero_sq]
    have h2 :
        (2 • Pi.single (0 : ZMod n) (1 : ℤ) : ZMod n → ℤ) = Pi.single (0 : ZMod n) (2 : ℤ) := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h2, dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr, sub_zero]
    have hval : (2 : ZMod n) * ((j.val / 2 : ℕ) : ZMod n) = j := by
      have hm : 2 * (j.val / 2) = j.val := by omega
      calc
        (2 : ZMod n) * ((j.val / 2 : ℕ) : ZMod n)
            = ((2 * (j.val / 2) : ℕ) : ZMod n) := by push_cast; rfl
        _ = (j.val : ZMod n) := by rw [hm]
        _ = j := ZMod.natCast_zmod_val j
    rw [hval]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  · obtain ⟨g, hg⟩ :=
      dihedralToWeyl_surjective n hn (DihedralGroup.sr ((j.val / 2 + 1 : ℕ) : ZMod n))
    let p1 : DihedralPureBraidGroup n hn := ⟨dihedralGen n 1 ^ 2, dihedralGen_sq_mem_pure n hn 1⟩
    refine ⟨⟨g * p1.1 * g⁻¹, by
      rw [mem_dihedralPureBraidGroup_iff, map_mul, map_mul, map_inv,
        (mem_dihedralPureBraidGroup_iff n hn p1.1).mp p1.2, mul_one, mul_inv_cancel]⟩, ?_⟩
    rw [pureWindingHom_conj, hg, pureWindingHom_gen_one_sq]
    have h2 :
        (2 • Pi.single (1 : ZMod n) (1 : ℤ) : ZMod n → ℤ) = Pi.single (1 : ZMod n) (2 : ℤ) := by
      ext k
      by_cases hk : k = 1
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    rw [h2, dihedralWindingAction_ofAdd_single, dihedralReflPerm_sr]
    have hval : (2 : ZMod n) * ((j.val / 2 + 1 : ℕ) : ZMod n) - 1 = j := by
      have hm : 2 * (j.val / 2 + 1) = j.val + 1 := by omega
      calc
        (2 : ZMod n) * ((j.val / 2 + 1 : ℕ) : ZMod n) - 1
            = ((2 * (j.val / 2 + 1) : ℕ) : ZMod n) - 1 := by push_cast; rfl
        _ = ((j.val + 1 : ℕ) : ZMod n) - 1 := by rw [hm]
        _ = (j.val : ZMod n) := by push_cast; ring
        _ = j := ZMod.natCast_zmod_val j
    rw [hval]
    congr 1
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]

/-- The rational winding homomorphism `PB_{I_n} →* Multiplicative (ZMod n → ℚ)` obtained by
composing `pureWindingHom` with `ℤ → ℚ`. -/
def pureWindingRat (n : ℕ) (hn : 2 ≤ n) :
    DihedralPureBraidGroup n hn →* Multiplicative (ZMod n → ℚ) where
  toFun p := Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd (pureWindingHom n hn p) j : ℚ))
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext j
    simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext j
    simp [map_mul]

/-- The induced rational winding homomorphism on the abelianization of `PB_{I_n}`. -/
def pureAbelianizationWindingRat (n : ℕ) (hn : 2 ≤ n) :
    Group.Abelianization (DihedralPureBraidGroup n hn) →* Multiplicative (ZMod n → ℚ) :=
  Group.Abelianization.lift (pureWindingRat n hn)

@[simp]
theorem pureAbelianizationWindingRat_of (n : ℕ) (hn : 2 ≤ n) (p : DihedralPureBraidGroup n hn) :
    pureAbelianizationWindingRat n hn (Group.Abelianization.of p) = pureWindingRat n hn p :=
  Group.Abelianization.lift_apply_of _ _

/-- Every finite generating set of the abelianization of `PB_{I_n}` has cardinality at least `n`.
-/
theorem abelianization_dihedralPureBraid_card_ge (n : ℕ) (hn : 2 ≤ n)
    (S : Finset (Group.Abelianization (DihedralPureBraidGroup n hn)))
    (hS : Subgroup.closure (S : Set (Group.Abelianization (DihedralPureBraidGroup n hn))) = ⊤) :
    n ≤ S.card := by
  classical
  have : NeZero n := ⟨by omega⟩
  let T : Set (Group.Abelianization (DihedralPureBraidGroup n hn)) := ↑S
  let f : Group.Abelianization (DihedralPureBraidGroup n hn) → (ZMod n → ℚ) :=
    fun x ↦ Multiplicative.toAdd (pureAbelianizationWindingRat n hn x)
  let W : Submodule ℚ (ZMod n → ℚ) := Submodule.span ℚ (f '' T)
  have hf_one : f 1 = 0 := by
    simp [f]
  have hf_mul : ∀ x y, f (x * y) = f x + f y := fun x y ↦ by
    simp [f, map_mul]
  have hf_inv : ∀ x, f x⁻¹ = -f x := fun x ↦ by
    simp [f, map_inv]
  have hmem_span : ∀ x, f x ∈ W := by
    intro x
    have hx : x ∈ Subgroup.closure T := by
      rw [hS]
      trivial
    refine Subgroup.closure_induction (p := fun y _ ↦ f y ∈ W) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    · rw [hf_one]
      exact Submodule.zero_mem _
    · intro y z _ _ hy hz
      rw [hf_mul]
      exact Submodule.add_mem _ hy hz
    · intro y _ hy
      rw [hf_inv]
      exact Submodule.neg_mem _ hy
  have hsingle : ∀ j : ZMod n, (Pi.single j (1 : ℚ) : ZMod n → ℚ) ∈ W := by
    intro j
    obtain ⟨p, hp⟩ := exists_pureWindingHom_two_single n hn j
    have hfp : f (Group.Abelianization.of p) = (2 : ℚ) • (Pi.single j (1 : ℚ) : ZMod n → ℚ) := by
      ext k
      simp only [f, pureAbelianizationWindingRat_of, pureWindingRat, MonoidHom.coe_mk,
        OneHom.coe_mk, toAdd_ofAdd, hp, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have h2mem : (2 : ℚ) • (Pi.single j (1 : ℚ) : ZMod n → ℚ) ∈ W := by
      rw [← hfp]
      exact hmem_span (Group.Abelianization.of p)
    have hsmul := W.smul_mem ((2 : ℚ)⁻¹) h2mem
    rwa [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul] at hsmul
  have hspan : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : ZMod n, v j • (Pi.single j (1 : ℚ) : ZMod n → ℚ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (v j) (hsingle j)
  have hfinrank_eq : Module.finrank ℚ W = n := by
    rw [hspan, finrank_top, Module.finrank_pi, ZMod.card]
  have hset : f '' T = ((S.image f : Finset (ZMod n → ℚ)) : Set (ZMod n → ℚ)) := by
    simp [T]
  have hle : Module.finrank ℚ W ≤ (S.image f).card := by
    change Module.finrank ℚ (Submodule.span ℚ (f '' T)) ≤ (S.image f).card
    rw [hset]
    simpa using finrank_span_le_card (R := ℚ) ((S.image f : Finset (ZMod n → ℚ)) : Set (ZMod n → ℚ))
  calc
    n = Module.finrank ℚ W := hfinrank_eq.symm
    _ ≤ (S.image f).card := hle
    _ ≤ S.card := Finset.card_image_le

/-- Every finite generating set of the pure braid group `PB_{I_n}` (`n ≥ 2`) has cardinality at
least `n`. -/
theorem dihedralPureBraid_card_ge (n : ℕ) (hn : 2 ≤ n)
    (S : Finset (DihedralPureBraidGroup n hn))
    (hS : Subgroup.closure (S : Set (DihedralPureBraidGroup n hn)) = ⊤) :
    n ≤ S.card := by
  classical
  have hAb :
      Subgroup.closure
        ((S.image Group.Abelianization.of :
            Finset (Group.Abelianization (DihedralPureBraidGroup n hn))) :
          Set (Group.Abelianization (DihedralPureBraidGroup n hn))) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS, Subgroup.map_top]
    rw [eq_top_iff]
    intro x _
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨p, rfl⟩
  exact le_trans (abelianization_dihedralPureBraid_card_ge n hn (S.image Group.Abelianization.of)
    hAb)
    Finset.card_image_le

/-- Extended-natural-number form: every generating set (finite or infinite) of `PB_{I_n}` has
cardinality at least `n`. -/
theorem dihedralPureBraid_encard_ge (n : ℕ) (hn : 2 ≤ n)
    (S : Set (DihedralPureBraidGroup n hn))
    (hS : Subgroup.closure S = ⊤) :
    (n : ℕ∞) ≤ S.encard := by
  by_cases hfin : S.Finite
  · have hcl : Subgroup.closure (hfin.toFinset : Set (DihedralPureBraidGroup n hn)) = ⊤ := by
      simpa [Set.Finite.coe_toFinset] using hS
    have hle := dihedralPureBraid_card_ge n hn hfin.toFinset hcl
    rw [hfin.encard_eq_coe_toFinset_card]
    exact_mod_cast hle
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

/-- For `n ≥ 4`, the 3-generator wall monodromy subgroup `K` is a proper subgroup of `PB_{I_n}`.
-/
theorem wallMonodromySubgroup_ne_top (n : ℕ) (hn : 4 ≤ n) :
    wallMonodromySubgroup n (by omega) ≠ ⊤ := by
  intro htop
  obtain ⟨S, hScard, hSeq⟩ := wallMonodromySubgroup_exists_finset_le_three n (by omega)
  have hcl : Subgroup.closure (S : Set (DihedralPureBraidGroup n (by omega))) = ⊤ :=
    hSeq.symm.trans htop
  have hge := dihedralPureBraid_card_ge n (by omega) S hcl
  omega

/-- Corollary (`cor:not gen`, Section 3.3): the pure braid group `PB_{I_n}` requires at least `n`
generators, and hence the wall monodromy subgroup `K` is strictly smaller than `PB_{I_n}` whenever
`n ≥ 4`. -/
theorem cor_not_gen (n : ℕ) (hn : 4 ≤ n) :
    (∀ S : Finset (DihedralPureBraidGroup n (by omega)),
        Subgroup.closure (S : Set (DihedralPureBraidGroup n (by omega))) = ⊤ → n ≤ S.card) ∧
      wallMonodromySubgroup n (by omega) ≠ ⊤ :=
  ⟨fun S hS ↦ dihedralPureBraid_card_ge n (by omega) S hS, wallMonodromySubgroup_ne_top n hn⟩

end

end Papers.arxiv_2208_02120
