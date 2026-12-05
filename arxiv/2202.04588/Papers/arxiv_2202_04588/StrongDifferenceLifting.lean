module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakić,
   "Super-regular Steiner 2-designs", arXiv:2202.04588, https://arxiv.org/abs/2202.04588.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.PartialSpreadDF
public import PaperLib.Combinatorics.BlockDesign.StrongDifferenceFamily
public import PaperLib.NumberTheory.ExponentialSum.CyclotomicCoset
public import Papers.arxiv_2202_04588.DifferenceFamilies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/-!
# Strong Difference Families and Lifting Constructions (`arXiv:2202.04588v1`, Section 5)

Formalizes Section 5 of Marco Buratti and Anamari Nakić, *"Super-regular Steiner 2-designs"*
(`arXiv:2202.04588v1`) under standard Lean axioms, including the necessary counting identity for
strong difference families, the concrete `(ZMod 5, 5, 4)`-SDF, the Paley
`(q, q, q - 1)` difference multisets, and the lifting construction producing
relative and additive relative difference families over `G × F`.

## Main declarations

- `sdf_card_mul_eq`: counting identity `S.card * (k * (k - 1)) = lam * Fintype.card G`.
- `ex_zmodFive_sdf`: additive `(ZMod 5, 5, 4)`-SDF `{0, 1, 1, 4, 4}`.
- `paley_diffMultiset_additiveSDF`: Paley `(q, q, q - 1)` additive SDF for odd `q > 3`.
- `sdfLiftSecondDiff`, `sdfLiftBlocks`, `constr_sdf_lifting_relativeDF`,
  `constr_sdf_lifting_additiveRelativeDF`, `constr_sdf_lifting_cyclotomic`,
  `constr_sdf_lifting_cyclotomic_additive`: lifting strong difference families
  to `(G × F, G × {0}, k, 1)` relative difference families (and cyclotomic specialization).

## Source correspondence

- `main.tex` (`arXiv:2202.04588v1`):
  - Section 5 (`L708-L799`): , , .

## Formalization Notes

None for Section 5.
-/

public section

namespace Papers.arxiv_2202_04588

section Section5StrongDifferenceFamilies

/-- Counting identity for a `(G, k, lam)`-strong difference family:
`S.card * (k * (k - 1)) = lam * Fintype.card G`. -/
theorem sdf_card_mul_eq {G : Type*} [AddCommGroup G] [Fintype G] {S : Multiset (Multiset G)}
    {k lam : ℕ} (hS : S.IsStrongDiffFamily k lam) :
    S.card * (k * (k - 1)) = lam * Fintype.card G :=
  hS.card_mul_eq

/-- **Example 5.2**: `{ {0, 1, 1, 4, 4} }` is an additive `(ZMod 5, 5, 4)`-strong
difference family. -/
theorem ex_zmodFive_sdf : Multiset.IsAdditiveSDF Multiset.zmodFiveSDF 5 4 :=
  Multiset.isAdditiveSDF_zmodFiveSDF

/-- For any finite field `F` of odd cardinality `q > 3`, `{FiniteField.paleyDiffMultiset F}` is an
additive `(F, q, q - 1)`-strong difference family of the first type. -/
theorem paley_diffMultiset_additiveSDF {F : Type*} [Field F] [Fintype F]
    (hq : 3 < Fintype.card F) (hodd : Fintype.card F % 2 = 1) :
    Multiset.IsAdditiveSDF ({FiniteField.paleyDiffMultiset F} : Multiset (Multiset F))
      (Fintype.card F) (Fintype.card F - 1) :=
  FiniteField.isAdditiveSDF_paleyDiffMultiset hq hodd

/-- Second-coordinate difference multiset `Δ_g` at `g : G` for a lifted family
`L : Fin s → Finset (G × F)` (`main.tex` L783). -/
noncomputable def sdfLiftSecondDiff {G F : Type*} [AddCommGroup G] [Field F] {s : ℕ}
    (L : Fin s → Finset (G × F)) (g : G) : Multiset F := by
  classical
  exact (Finset.univ : Finset (Fin s)).val.bind fun h ↦
    (((L h).val.product (L h).val).filter fun p ↦ p.1 ≠ p.2 ∧ p.1.1 - p.2.1 = g).map
      fun p ↦ p.1.2 - p.2.2

/-- Definitional unfolding of `sdfLiftSecondDiff`. -/
lemma sdfLiftSecondDiff_def {G F : Type*} [AddCommGroup G] [Field F] {s : ℕ}
    (L : Fin s → Finset (G × F)) (g : G) :
    sdfLiftSecondDiff L g =
      (by
        classical
        exact (Finset.univ : Finset (Fin s)).val.bind fun h ↦
          (((L h).val.product (L h).val).filter fun p ↦ p.1 ≠ p.2 ∧ p.1.1 - p.2.1 = g).map
            fun p ↦ p.1.2 - p.2.2) := by
  rfl

/-- Explicit expression for `sdfLiftSecondDiff` using `[DecidableEq G]`. -/
lemma sdfLiftSecondDiff_eq {G F : Type*} [AddCommGroup G] [Field F] [DecidableEq G]
    {s : ℕ} (L : Fin s → Finset (G × F)) (g : G) :
    sdfLiftSecondDiff L g =
      (Finset.univ : Finset (Fin s)).val.bind fun h ↦
        (((L h).offDiag.val).filter fun p ↦ p.1.1 - p.2.1 = g).map fun p ↦ p.1.2 - p.2.2 := by
  classical
  rw [sdfLiftSecondDiff_def]
  refine Multiset.bind_congr fun h _ ↦ congrArg (Multiset.map _) ?_
  ext p
  have hnod : ((L h).val.product (L h).val).Nodup :=
    Multiset.Nodup.product (L h).nodup (L h).nodup
  simp only [Multiset.count_filter]
  by_cases hp : p ∈ (L h).offDiag
  · have hmem := Finset.mem_offDiag.mp hp
    have hprod : p ∈ (L h).val.product (L h).val :=
      Multiset.mem_product.mpr ⟨Finset.mem_val.mpr hmem.1, Finset.mem_val.mpr hmem.2.1⟩
    simp [Multiset.count_eq_one_of_mem (L h).offDiag.nodup hp,
      Multiset.count_eq_one_of_mem hnod hprod, hmem.2.2]
  · by_cases hprod : p ∈ (L h).val.product (L h).val
    · have hp1 := (Multiset.mem_product.mp hprod).1
      have hp2 := (Multiset.mem_product.mp hprod).2
      have hne : p.1 = p.2 := by_contra fun h1 ↦ hp (Finset.mem_offDiag.mpr ⟨hp1, hp2, h1⟩)
      simp [hne, hp]
    · simp [hp, hprod]

/-- Base block family `ℱ` obtained by scaling second coordinates of `L` by `M : Finset Fˣ`
(`main.tex` L786). -/
noncomputable def sdfLiftBlocks {G F : Type*} [Field F] {s : ℕ}
    (L : Fin s → Finset (G × F)) (M : Finset Fˣ) : Finset (Finset (G × F)) := by
  classical
  exact (Finset.univ ×ˢ M).image fun p ↦ (L p.1).image fun x ↦ (x.1, (p.2 : F) * x.2)

/-- Definitional unfolding of `sdfLiftBlocks`. -/
lemma sdfLiftBlocks_def {G F : Type*} [Field F] {s : ℕ}
    (L : Fin s → Finset (G × F)) (M : Finset Fˣ) :
    sdfLiftBlocks L M =
      (by
        classical
        exact (Finset.univ ×ˢ M).image fun p ↦ (L p.1).image fun x ↦ (x.1, (p.2 : F) * x.2)) := by
  rfl

/-- Membership characterization for `sdfLiftBlocks`. -/
lemma mem_sdfLiftBlocks_iff {G F : Type*} [Field F] [DecidableEq G] [DecidableEq F] {s : ℕ}
    {L : Fin s → Finset (G × F)} {M : Finset Fˣ} {B : Finset (G × F)} :
    B ∈ sdfLiftBlocks L M ↔
      ∃ (h : Fin s) (m : Fˣ), m ∈ M ∧ (L h).image (fun x ↦ (x.1, (m : F) * x.2)) = B := by
  classical
  rw [sdfLiftBlocks_def]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨h, m, hm, hB⟩ ↦ ⟨h, m, hm, by convert hB⟩,
    fun ⟨h, m, hm, hB⟩ ↦ ⟨h, m, hm, by convert hB⟩⟩

private def scaleSndHom (G F : Type*) [AddCommGroup G] [Field F] (m : Fˣ) : G × F →+ G × F where
  toFun x := (x.1, (m : F) * x.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

private lemma scaleSndHom_injective (G F : Type*) [AddCommGroup G] [Field F] (m : Fˣ) :
    Function.Injective (scaleSndHom G F m) := fun _ _ h ↦
  Prod.ext (Prod.mk.inj h).1 (mul_left_cancel₀ m.ne_zero (Prod.mk.inj h).2)

private lemma count_sdfLiftSecondDiff {G F : Type*} [AddCommGroup G] [Field F] [DecidableEq G]
    [DecidableEq F] {s : ℕ} (L : Fin s → Finset (G × F)) (g : G) (y : F) :
    (sdfLiftSecondDiff L g).count y = ∑ h : Fin s, (L h).diffMultiset.count (g, y) := by
  rw [sdfLiftSecondDiff_eq, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Multiset.count_map, Multiset.filter_filter]
  by_cases hgy : (g, y) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hgy
    change _ = (L h).diffMultiset.count (0 : G × F)
    rw [Finset.count_diffMultiset_zero, Multiset.card_eq_zero, Multiset.filter_eq_nil]
    rintro ⟨a, b⟩ hab ⟨h1, h2⟩
    exact (Finset.mem_offDiag.mp hab).2.2
      (Prod.ext (sub_eq_zero.mp h2) (sub_eq_zero.mp h1.symm))
  · rw [Finset.count_diffMultiset_of_ne (L h) hgy, Finset.card_def]
    congr 1; rw [Finset.filter_val]; ext p; simp only [Multiset.count_filter]
    by_cases hp : p ∈ (L h).offDiag
    · have hpr : p ∈ (L h) ×ˢ (L h) :=
        Finset.mem_product.mpr ⟨(Finset.mem_offDiag.mp hp).1, (Finset.mem_offDiag.mp hp).2.1⟩
      have hc1 : (L h).offDiag.val.count p = 1 :=
        Multiset.count_eq_one_of_mem (L h).offDiag.nodup hp
      have hc2 : ((L h) ×ˢ (L h)).val.count p = 1 :=
        Multiset.count_eq_one_of_mem ((L h) ×ˢ (L h)).nodup hpr
      change (if y = p.1.2 - p.2.2 ∧ p.1.1 - p.2.1 = g then (L h).offDiag.val.count p else 0) =
        if p.1 - p.2 = (g, y) then ((L h) ×ˢ (L h)).val.count p else 0
      rw [hc1, hc2]
      by_cases hcond : p.1 - p.2 = (g, y)
      · have hcond' : y = p.1.2 - p.2.2 ∧ p.1.1 - p.2.1 = g :=
          ⟨(congrArg Prod.snd hcond).symm, congrArg Prod.fst hcond⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcond).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hcond').elim]
      · have hcond' : ¬ (y = p.1.2 - p.2.2 ∧ p.1.1 - p.2.1 = g) :=
          fun hc ↦ hcond (Prod.ext hc.2 hc.1.symm)
        rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hcond' h).elim]
    · by_cases hpr : p ∈ (L h) ×ˢ (L h)
      · have hp1 := (Finset.mem_product.mp hpr).1
        have hp2 := (Finset.mem_product.mp hpr).2
        have hpeq : p.1 = p.2 := by_contra fun hne ↦ hp (Finset.mem_offDiag.mpr ⟨hp1, hp2, hne⟩)
        have hne : p.1 - p.2 ≠ (g, y) := fun hsub ↦ hgy (by rw [← hsub, hpeq, sub_self])
        simp [hp, hne]
      · have hc1 : (L h).offDiag.val.count p = 0 := Multiset.count_eq_zero.mpr hp
        have hc2 : ((L h) ×ˢ (L h)).val.count p = 0 := Multiset.count_eq_zero.mpr hpr
        change (if y = p.1.2 - p.2.2 ∧ p.1.1 - p.2.1 = g then (L h).offDiag.val.count p else 0) =
          if p.1 - p.2 = (g, y) then ((L h) ×ˢ (L h)).val.count p else 0
        rw [hc1, hc2]; simp

/-- Cardinality of `sdfLiftSecondDiff L g` equals `lam` for a `(G, k, lam)`-SDF projection. -/
lemma card_sdfLiftSecondDiff {G F : Type*} [AddCommGroup G] [Fintype G] [Field F] {s k lam : ℕ}
    {L : Fin s → Finset (G × F)}
    (hL : Multiset.IsStrongDiffFamily ((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst) k lam) (g : G) :
    (sdfLiftSecondDiff L g).card = lam := by
  classical
  have hfst : (((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst).bind Multiset.diffMultiset).count g = lam := by
    rw [hL.bind_diffMultiset_eq, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ g), mul_one]
  rw [← hfst, sdfLiftSecondDiff_eq, Multiset.count_bind, Multiset.card_bind, Multiset.map_map]
  change (Finset.univ.val.map fun h : Fin s ↦
      ((((L h).offDiag.val).filter fun p ↦ p.1.1 - p.2.1 = g).map fun p ↦ p.1.2 - p.2.2).card).sum =
    (Finset.univ.val.map fun h : Fin s ↦ ((L h).val.map Prod.fst).diffMultiset.count g).sum
  rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  have hmap : ((L h).val.map Prod.fst).diffMultiset = (L h).val.diffMultiset.map Prod.fst :=
    Multiset.diffMultiset_map (AddMonoidHom.fst G F) (L h).val
  rw [hmap, Multiset.diffMultiset_finset_val, Multiset.map_map, Multiset.card_map,
    Multiset.count_map]
  congr 1; ext p; simp [eq_comm]

/-- **Construction 5.3 (, relative DF)**: Lifting a `(G, k, lam)`-SDF `L` via a
multiplier set `M ⊆ Fˣ` covering `Fˣ` once against each `Δ_g` yields a simple
`(G × F, G × {0}, k, 1)`-relative difference family. -/
theorem constr_sdf_lifting_relativeDF {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k lam s : ℕ} {L : Fin s → Finset (G × F)}
    (hL_sdf : Multiset.IsStrongDiffFamily ((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst) k lam)
    {M : Finset Fˣ}
    (hM : ∀ g : G, (sdfLiftSecondDiff L g).bind (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y) =
      by classical exact (Finset.univ : Finset Fˣ).val.map Units.val) :
    AddSubgroup.IsSimpleRelativeDF (sdfLiftBlocks L M) (leftZeroSubgroup G F) k 1 := by
  classical
  have hk2 : 2 ≤ k := hL_sdf.two_le_k
  have hcard_L : ∀ h : Fin s, (L h).card = k := fun h ↦ by
    have hc := hL_sdf.card_mem (Multiset.mem_map_of_mem _ (Finset.mem_univ h))
    rwa [Multiset.card_map, Finset.card_val] at hc
  let mkBlock : Fin s × Fˣ → Finset (G × F) :=
    fun p ↦ (L p.1).image fun x ↦ (x.1, (p.2 : F) * x.2)
  let ℱm : Multiset (Finset (G × F)) := ((Finset.univ : Finset (Fin s)) ×ˢ M).val.map mkBlock
  have hℱm_bind : ∀ d : G × F, (ℱm.bind Finset.diffMultiset).count d =
      if d.2 = 0 then 0 else 1 := by
    intro ⟨g, z⟩
    have hbind_eq : (ℱm.bind Finset.diffMultiset).count (g, z) =
        ∑ m ∈ M, ∑ h : Fin s,
          ((L h).image fun x ↦ (x.1, (m : F) * x.2)).diffMultiset.count (g, z) := by
      dsimp only [ℱm]
      rw [Multiset.bind_map, Multiset.count_bind]
      change (Multiset.map (fun b : Fin s × Fˣ ↦ (mkBlock b).diffMultiset.count (g, z))
          ((Finset.univ : Finset (Fin s)) ×ˢ M).val).sum = _
      rw [← Finset.sum_eq_multiset_sum, Finset.sum_product, Finset.sum_comm]
    have hterm : ∀ h : Fin s, ∀ m ∈ M,
        ((L h).image fun x ↦ (x.1, (m : F) * x.2)).diffMultiset.count (g, z) =
          (L h).diffMultiset.count (g, (m : F)⁻¹ * z) := fun h m _ ↦ by
      have himg : ((L h).image fun x ↦ (x.1, (m : F) * x.2)) =
          (L h).map ⟨scaleSndHom G F m, scaleSndHom_injective G F m⟩ := by
        ext x; simp [scaleSndHom]
      rw [himg, Finset.diffMultiset_map _ (scaleSndHom_injective G F m), Multiset.count_map]
      rw [Multiset.count_eq_card_filter_eq]; congr 2; ext d
      simp [scaleSndHom, Prod.ext_iff, eq_inv_mul_iff_mul_eq₀ m.ne_zero, eq_comm]
    have hright :
        ((sdfLiftSecondDiff L g).bind (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y)).count z =
          ∑ m ∈ M, (sdfLiftSecondDiff L g).count ((m : F)⁻¹ * z) := by
      rw [Multiset.count_bind]
      have hmap : ∀ y : F, (M.val.map fun m : Fˣ ↦ (m : F) * y).count z =
          ∑ m ∈ M, if (m : F)⁻¹ * z = y then 1 else 0 := fun y ↦ by
        rw [Multiset.count_map]
        change (M.filter fun m : Fˣ ↦ z = (m : F) * y).card = _
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [eq_comm, eq_inv_mul_iff_mul_eq₀ m.ne_zero]
      change ((sdfLiftSecondDiff L g).map
        (fun y ↦ (M.val.map fun m : Fˣ ↦ (m : F) * y).count z)).sum = _
      rw [Multiset.map_congr rfl fun y _ ↦ hmap y]
      induction sdfLiftSecondDiff L g using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ ↦ by rw [Multiset.count_cons, add_comm]
    have hsum_eq : (ℱm.bind Finset.diffMultiset).count (g, z) =
        ((sdfLiftSecondDiff L g).bind (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y)).count z := by
      rw [hbind_eq, hright]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.sum_congr rfl fun h _ ↦ hterm h m hm, count_sdfLiftSecondDiff L g ((m : F)⁻¹ * z)]
    have hMg : (sdfLiftSecondDiff L g).bind (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y) =
        (Finset.univ : Finset Fˣ).val.map Units.val := by convert hM g
    rw [hsum_eq, hMg]
    by_cases hz : z = 0
    · subst hz; simp [Units.ne_zero]
    · simp only [hz, ↓reduceIte]
      change ((Finset.univ : Finset Fˣ).val.map Units.val).count ((Units.mk0 z hz : Fˣ) : F) = 1
      rw [Multiset.count_map_eq_count' Units.val _ Units.val_injective]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ _)
  have hℱm_rel : AddSubgroup.IsRelativeDF ℱm (leftZeroSubgroup G F) k 1 := by
    rw [AddSubgroup.isRelativeDF_iff, AddSubgroup.isPartialSpreadDF_iff]
    refine ⟨AddSubgroup.isPartialSpread_singleton _, Nat.zero_lt_one, fun B hB ↦ ?_, ?_⟩
    · rcases Multiset.mem_map.mp hB with ⟨⟨h, m⟩, _, rfl⟩
      have hinj : Function.Injective (fun x : G × F ↦ (x.1, (m : F) * x.2)) :=
        fun x y hxy ↦ scaleSndHom_injective G F m (Prod.ext (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2)
      change ((L h).image fun x ↦ (x.1, (m : F) * x.2)).card = k
      rw [Finset.card_image_of_injective _ hinj, hcard_L h]
    · ext d; rw [hℱm_bind d, one_smul]
      have hcnt : ((Finset.univ : Finset (G × F)).filter
          (fun g : G × F ↦ ∀ H ∈ ({leftZeroSubgroup G F} : Finset _), g ∉ H)).val.count d =
          if d.2 = 0 then 0 else 1 := by
        rw [Finset.filter_val, Multiset.count_filter,
          Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ d)]
        simp [mem_leftZeroSubgroup_iff]
      convert hcnt.symm
  have hval : (sdfLiftBlocks L M).val = ℱm := by
    rw [sdfLiftBlocks_def, Finset.image_val,
      ((AddSubgroup.isRelativeDF_iff.mp hℱm_rel).nodup_of_eq_one hk2).dedup]
  rw [AddSubgroup.isSimpleRelativeDF_iff, AddSubgroup.isSimplePartialSpreadDF_iff, hval]
  exact AddSubgroup.isRelativeDF_iff.mp hℱm_rel

private lemma sum_scaleSnd_eq_zero {G F : Type*} [AddCommGroup G] [Field F]
    {s : ℕ} {L : Fin s → Finset (G × F)} (hL_sum : ∀ h : Fin s, ∑ x ∈ L h, x = 0)
    {M : Finset Fˣ} {B : Finset (G × F)} (hB : B ∈ sdfLiftBlocks L M) : ∑ x ∈ B, x = 0 := by
  classical
  rcases mem_sdfLiftBlocks_iff.mp hB with ⟨h, m, _, rfl⟩
  have hinj : Function.Injective (fun x : G × F ↦ (x.1, (m : F) * x.2)) :=
    fun x y hxy ↦ scaleSndHom_injective G F m (Prod.ext (Prod.mk.inj hxy).1 (Prod.mk.inj hxy).2)
  rw [Finset.sum_image (fun x _ y _ hxy ↦ hinj hxy)]
  change ∑ x ∈ L h, scaleSndHom G F m x = 0
  rw [← map_sum (scaleSndHom G F m), hL_sum h, map_zero]

/-- **Construction 5.3 (, additive upgrade)**: If additionally every lifted base
block `L h` sums to `0` in `G × F`, then `sdfLiftBlocks L M` is a simple additive
`(G × F, G × {0}, k, 1)`-relative difference family. -/
theorem constr_sdf_lifting_additiveRelativeDF {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k lam s : ℕ} {L : Fin s → Finset (G × F)}
    (hL_sdf : Multiset.IsStrongDiffFamily ((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst) k lam)
    (hL_sum : ∀ h : Fin s, ∑ x ∈ L h, x = 0) {M : Finset Fˣ}
    (hM : ∀ g : G, (sdfLiftSecondDiff L g).bind (fun y ↦ M.val.map fun m : Fˣ ↦ (m : F) * y) =
      by classical exact (Finset.univ : Finset Fˣ).val.map Units.val) :
    AddSubgroup.IsSimpleAdditiveRelativeDF (sdfLiftBlocks L M) (leftZeroSubgroup G F) k 1 := by
  classical
  rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff]
  exact ⟨AddSubgroup.isRelativeDF_iff.mpr
      ((AddSubgroup.isSimpleRelativeDF_iff.mp
        (constr_sdf_lifting_relativeDF hL_sdf hM)).isPartialSpreadDF),
    fun B hB ↦ sum_scaleSnd_eq_zero hL_sum hB⟩

/-- **Construction 5.3 (`main.tex` L791–798, cyclotomic specialization)**: If each `Δ_g` hits every
cyclotomic class `ExponentialSum.cyclotomicClass F r lam γ` (`γ : ZMod lam`), then taking
`M = C^λ ⊆ Fˣ` produces a simple `(G × F, G × {0}, k, 1)`-relative difference family. -/
theorem constr_sdf_lifting_cyclotomic {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k lam s : ℕ} {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) {L : Fin s → Finset (G × F)}
    (hL_sdf : Multiset.IsStrongDiffFamily ((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst) k lam)
    (hrep : ∀ g : G, ∀ γ : ZMod lam,
      ∃ y ∈ sdfLiftSecondDiff L g, y ∈ ExponentialSum.cyclotomicClass F r lam γ) :
    let M : Finset Fˣ := by
      classical
      exact (Finset.univ : Finset Fˣ).filter fun m ↦
        (m : F) ∈ ExponentialSum.cyclotomicClass F r lam 0
    AddSubgroup.IsSimpleRelativeDF (sdfLiftBlocks L M) (leftZeroSubgroup G F) k 1 := by
  classical
  intro M
  have _ : NeZero lam := ⟨hlam.ne'⟩
  have hq1 : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hr0 : r ≠ 0 := hr.ne_zero hq1.ne'
  refine constr_sdf_lifting_relativeDF hL_sdf fun g ↦ ?_
  choose y hy_mem hy_class using hrep g
  have hy_inj : Function.Injective y := fun γ₁ γ₂ heq ↦ by_contra fun hne ↦
    Finset.disjoint_left.mp (ExponentialSum.disjoint_cyclotomicClass_of_ne hr hlam hdvd hne)
      (hy_class γ₁) (heq ▸ hy_class γ₂)
  have hΔ_eq : sdfLiftSecondDiff L g = (Finset.univ : Finset (ZMod lam)).val.map y := by
    have hnod : ((Finset.univ : Finset (ZMod lam)).val.map y).Nodup :=
      Finset.univ.nodup.map fun _ _ h ↦ hy_inj h
    have hle : (Finset.univ : Finset (ZMod lam)).val.map y ≤ sdfLiftSecondDiff L g :=
      Multiset.le_iff_count.mpr fun z ↦ by
        by_cases hz : z ∈ (Finset.univ : Finset (ZMod lam)).val.map y
        · rcases Multiset.mem_map.mp hz with ⟨γ, _, rfl⟩
          rw [Multiset.count_eq_one_of_mem hnod hz]
          exact Multiset.count_pos.mpr (hy_mem γ)
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    refine (Multiset.eq_of_le_of_card_le hle ?_).symm
    rw [card_sdfLiftSecondDiff hL_sdf g, Multiset.card_map, Finset.card_val, Finset.card_univ,
      ZMod.card]
  have hM_val : M.val.map Units.val = (ExponentialSum.cyclotomicClass F r lam 0).val := by
    have hnod : (M.val.map Units.val).Nodup := M.nodup.map fun _ _ h ↦ Units.ext h
    refine (Multiset.Nodup.ext hnod (ExponentialSum.cyclotomicClass F r lam 0).nodup).mpr fun x ↦ ?_
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and, M]
    exact ⟨fun ⟨m, hm, hm'⟩ ↦ hm' ▸ hm, fun hx ↦ ⟨Units.mk0 x fun h0 ↦
      ExponentialSum.zero_notMem_cyclotomicClass hr0 lam 0 (h0 ▸ hx), hx, rfl⟩⟩
  have hM_card : M.card = (Fintype.card F - 1) / lam := by
    have h := congrArg Multiset.card hM_val
    rwa [Multiset.card_map, Finset.card_val, Finset.card_val,
      ExponentialSum.card_cyclotomicClass hr hdvd 0] at h
  have hslice : ∀ γ : ZMod lam,
      M.val.map (fun m : Fˣ ↦ (m : F) * y γ) =
        (ExponentialSum.cyclotomicClass F r lam γ).val := fun γ ↦ by
    have hy0 : y γ ≠ 0 := fun h0 ↦
      ExponentialSum.zero_notMem_cyclotomicClass hr0 lam γ (h0 ▸ hy_class γ)
    have hnod : (M.val.map (fun m : Fˣ ↦ (m : F) * y γ)).Nodup :=
      M.nodup.map fun _ _ hm ↦ Units.ext (mul_right_cancel₀ hy0 hm)
    have hle : M.val.map (fun m : Fˣ ↦ (m : F) * y γ) ≤
        (ExponentialSum.cyclotomicClass F r lam γ).val :=
      Multiset.le_iff_count.mpr fun z ↦ by
        by_cases hz : z ∈ M.val.map (fun m : Fˣ ↦ (m : F) * y γ)
        · rcases Multiset.mem_map.mp hz with ⟨m, hm, rfl⟩
          rw [Multiset.count_eq_one_of_mem hnod hz]
          have hm0 : (m : F) ∈ ExponentialSum.cyclotomicClass F r lam 0 :=
            (Finset.mem_filter.mp hm).2
          have hmul := ExponentialSum.mul_mem_cyclotomicClass hr0 hm0 (hy_class γ)
          rw [zero_add] at hmul; exact Multiset.count_pos.mpr hmul
        · rw [Multiset.count_eq_zero.mpr hz]; exact Nat.zero_le _
    refine Multiset.eq_of_le_of_card_le hle ?_
    rw [Finset.card_val, ExponentialSum.card_cyclotomicClass hr hdvd γ, Multiset.card_map,
      Finset.card_val, hM_card]
  rw [hΔ_eq, Multiset.bind_map, Multiset.bind_congr fun γ _ ↦ hslice γ]
  have hnod_bind : ((Finset.univ : Finset (ZMod lam)).val.bind
      (fun γ ↦ (ExponentialSum.cyclotomicClass F r lam γ).val)).Nodup :=
    Multiset.nodup_bind.mpr ⟨fun γ _ ↦ (ExponentialSum.cyclotomicClass F r lam γ).nodup,
      Finset.univ.nodup.pairwise fun _ _ _ _ hne ↦
        Finset.disjoint_val.mpr (ExponentialSum.disjoint_cyclotomicClass_of_ne hr hlam hdvd hne)⟩
  have hbiUnion : (Finset.univ : Finset (ZMod lam)).val.bind
      (fun γ ↦ (ExponentialSum.cyclotomicClass F r lam γ).val) =
      ((Finset.univ : Finset (ZMod lam)).biUnion (ExponentialSum.cyclotomicClass F r lam)).val := by
    rw [Finset.biUnion_val, hnod_bind.dedup]
  rw [hbiUnion, ExponentialSum.biUnion_cyclotomicClass_eq_erase_zero hr hdvd]
  have hnod_u : ((Finset.univ : Finset Fˣ).val.map Units.val).Nodup :=
    Finset.univ.nodup.map fun _ _ h ↦ Units.ext h
  refine (Multiset.Nodup.ext ((Finset.univ : Finset F).erase 0).nodup hnod_u).mpr fun x ↦ ?_
  simp only [Finset.mem_val, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, Multiset.mem_map,
    true_and]
  exact ⟨fun hx0 ↦ ⟨Units.mk0 x hx0, rfl⟩, fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero⟩

/-- Additive version of `constr_sdf_lifting_cyclotomic` when every lifted block `L h` sums to `0`.
-/
theorem constr_sdf_lifting_cyclotomic_additive {G F : Type*} [AddCommGroup G] [Fintype G]
    [Field F] [Fintype F] {k lam s : ℕ} {r : F} (hr : IsPrimitiveRoot r (Fintype.card F - 1))
    (hlam : 0 < lam) (hdvd : lam ∣ Fintype.card F - 1) {L : Fin s → Finset (G × F)}
    (hL_sdf : Multiset.IsStrongDiffFamily ((Finset.univ : Finset (Fin s)).val.map fun h ↦
      (L h).val.map Prod.fst) k lam)
    (hL_sum : ∀ h : Fin s, ∑ x ∈ L h, x = 0)
    (hrep : ∀ g : G, ∀ γ : ZMod lam,
      ∃ y ∈ sdfLiftSecondDiff L g, y ∈ ExponentialSum.cyclotomicClass F r lam γ) :
    let M : Finset Fˣ := by
      classical
      exact (Finset.univ : Finset Fˣ).filter fun m ↦
        (m : F) ∈ ExponentialSum.cyclotomicClass F r lam 0
    AddSubgroup.IsSimpleAdditiveRelativeDF (sdfLiftBlocks L M) (leftZeroSubgroup G F) k 1 := by
  classical
  intro M
  rw [AddSubgroup.isSimpleAdditiveRelativeDF_iff, AddSubgroup.isAdditiveRelativeDF_iff]
  exact ⟨AddSubgroup.isRelativeDF_iff.mpr
      ((AddSubgroup.isSimpleRelativeDF_iff.mp
        (constr_sdf_lifting_cyclotomic hr hlam hdvd hL_sdf hrep)).isPartialSpreadDF),
    fun B hB ↦ sum_scaleSnd_eq_zero hL_sum hB⟩

end Section5StrongDifferenceFamilies

end Papers.arxiv_2202_04588
