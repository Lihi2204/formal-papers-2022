module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, and Sagnik Mukherjee,
   "Class Numbers and Pell's Equation $x^2 + 105y^2 = z^2$", arXiv:2203.16709 (v1),
   https://arxiv.org/abs/2203.16709. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.NumberTheory.QuadraticOrder.NormOneSplitting

import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2203_16709.PellStructure
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant

/-!
# Symmetry Group Orbits and Exact Counting Formulas on the Norm-One Ellipse

This module formalizes the Klein $4$-group $\Gamma$ and dihedral $D_4$ symmetry actions on
$G_D(\mathbb{Q})$ and $G_1(\mathbb{Q})$ together with the exact $2^{\omega(c)-1}$ counting
formulas for normalized Pell and Pythagorean triples (`arXiv:2203.16709v1`, Section 1.2–1.3).

## Main declarations

* `Papers.arxiv_2203_16709.pellTripleOfNormOne_eq_iff_orbitRel`,
  `Papers.arxiv_2203_16709.pythagTripleOfNormOne_eq_iff_orbitRel`: Klein $4$-group and $D_4$
  orbit characterizations of normalized Pell and Pythagorean triples.
* `Papers.arxiv_2203_16709.normOnePointsOfDenom`,
  `Papers.arxiv_2203_16709.card_normOnePointsOfDenom_of_one_lt`,
  `Papers.arxiv_2203_16709.card_normalizedPellSolutions_of_one_lt`: exact count of norm-one
  points and normalized Pell solutions of denominator $c$.
* `Papers.arxiv_2203_16709.card_normOnePointsOfDenom_one_of_pos`,
  `Papers.arxiv_2203_16709.card_normalizedPythagTriples`: Yekutieli's counting formula for
  normalized Pythagorean triples of hypotenuse $c > 1$.

## Source correspondence

* Section 1.2–1.3 (`arXiv:2203.16709v1`, lines 462–533): `pellTripleOfNormOne_eq_iff_orbitRel`,
  `pythagTripleOfNormOne_eq_iff_orbitRel`, `card_normalizedPellSolutions_of_one_lt`,
  `card_normalizedPythagTriples`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_16709

open QuadraticAlgebra
open scoped NumberField QuadraticAlgebra

attribute [local instance] instFactNotIsSquareNegNatCastRatNormOneSplitting
  instFactNotIsSquareNegOneRatNormOneSplitting

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The Klein 4-group `Γ = {±1} × {id, star}` acting on `unitary (QuadraticAlgebra ℚ a 0)`. -/
@[nolint defsWithUnderscore]
local instance instMulActionKleinUnitary {a : ℚ} :
    MulAction (Multiplicative (ZMod 2 × ZMod 2)) (unitary (QuadraticAlgebra ℚ a 0)) where
  smul g z := (if (Multiplicative.toAdd g).1 = 0 then (1 : unitary _) else -1) *
    (if (Multiplicative.toAdd g).2 = 0 then z else star z)
  one_smul z := by
    change (if (0 : ZMod 2) = 0 then (1 : unitary _) else -1) *
      (if (0 : ZMod 2) = 0 then z else star z) = z
    simp
  mul_smul g₁ g₂ z := by
    have hmul : Multiplicative.toAdd (g₁ * g₂) =
        ((Multiplicative.toAdd g₁).1 + (Multiplicative.toAdd g₂).1,
          (Multiplicative.toAdd g₁).2 + (Multiplicative.toAdd g₂).2) := rfl
    apply Subtype.ext
    rcases zmod2_cases (Multiplicative.toAdd g₁).1 with hs₁ | hs₁ <;>
      rcases zmod2_cases (Multiplicative.toAdd g₁).2 with ht₁ | ht₁ <;>
      rcases zmod2_cases (Multiplicative.toAdd g₂).1 with hs₂ | hs₂ <;>
      rcases zmod2_cases (Multiplicative.toAdd g₂).2 with ht₂ | ht₂ <;>
      simp only [HSMul.hSMul, SMul.smul, hmul, hs₁, ht₁, hs₂, ht₂, zero_add, add_zero, ↓reduceIte,
        one_ne_zero, show (1 : ZMod 2) + 1 = 0 by decide, Unitary.coe_neg, Unitary.coe_star,
        star_neg, star_star, one_mul, neg_mul, mul_neg, neg_neg]

/-! ### Klein 4-group and dihedral group actions and orbit characterizations -/

section SymmetryOrbits

private theorem klein_smul_def {a : ℚ} (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ a 0)) :
    g • z = (if (Multiplicative.toAdd g).1 = 0 then (1 : unitary _) else -1) *
      (if (Multiplicative.toAdd g).2 = 0 then z else star z) := rfl

@[simp] theorem reducedDenom_klein_smul {a : ℚ} (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ a 0)) :
    reducedDenom ((g • z : unitary (QuadraticAlgebra ℚ a 0)) : QuadraticAlgebra ℚ a 0) =
      reducedDenom (z : QuadraticAlgebra ℚ a 0) := by
  rcases zmod2_cases (Multiplicative.toAdd g).1 with h1 | h1 <;>
    rcases zmod2_cases (Multiplicative.toAdd g).2 with h2 | h2 <;>
    simp [klein_smul_def, h1, h2, Unitary.coe_neg, Unitary.coe_star]

@[simp] theorem natAbs_reducedRe_klein_smul {a : ℚ} (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ a 0)) :
    (reducedRe ((g • z : unitary (QuadraticAlgebra ℚ a 0)) :
      QuadraticAlgebra ℚ a 0)).natAbs =
      (reducedRe (z : QuadraticAlgebra ℚ a 0)).natAbs := by
  rcases zmod2_cases (Multiplicative.toAdd g).1 with h1 | h1 <;>
    rcases zmod2_cases (Multiplicative.toAdd g).2 with h2 | h2 <;>
    simp [klein_smul_def, h1, h2, Unitary.coe_neg, Unitary.coe_star]

@[simp] theorem natAbs_reducedIm_klein_smul {a : ℚ} (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ a 0)) :
    (reducedIm ((g • z : unitary (QuadraticAlgebra ℚ a 0)) :
      QuadraticAlgebra ℚ a 0)).natAbs =
      (reducedIm (z : QuadraticAlgebra ℚ a 0)).natAbs := by
  rcases zmod2_cases (Multiplicative.toAdd g).1 with h1 | h1 <;>
    rcases zmod2_cases (Multiplicative.toAdd g).2 with h2 | h2 <;>
    simp [klein_smul_def, h1, h2, Unitary.coe_neg, Unitary.coe_star]

@[simp] theorem pellTripleOfNormOne_smul {D : ℕ} (g : Multiplicative (ZMod 2 × ZMod 2))
    (z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    pellTripleOfNormOne (g • z) = pellTripleOfNormOne z := by
  simp [pellTripleOfNormOne_def]

private theorem exists_klein_of_abs {D : ℕ}
    {z₁ z₂ : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)}
    (ha : (reducedRe (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs =
      (reducedRe (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs)
    (hb : (reducedIm (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs =
      (reducedIm (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs)
    (hc : reducedDenom (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
      reducedDenom (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
    ∃ g : Multiplicative (ZMod 2 × ZMod 2), g • z₁ = z₂ := by
  have hz1 := eq_mk_reduced (z₁ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  have hz2 := eq_mk_reduced (z₂ : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
  rcases Int.natAbs_eq_natAbs_iff.mp ha with hre | hre <;>
    rcases Int.natAbs_eq_natAbs_iff.mp hb with him | him
  · refine ⟨Multiplicative.ofAdd (0, 0), Subtype.ext ?_⟩
    rw [klein_smul_def]; simp only [toAdd_ofAdd, ↓reduceIte, one_mul]; rw [hz1, hz2, hre, him, hc]
  · refine ⟨Multiplicative.ofAdd (0, 1), Subtype.ext ?_⟩
    rw [klein_smul_def]
    simp only [toAdd_ofAdd, ↓reduceIte, one_ne_zero, one_mul, Unitary.coe_star]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]
  · refine ⟨Multiplicative.ofAdd (1, 1), Subtype.ext ?_⟩
    rw [klein_smul_def]
    simp only [toAdd_ofAdd, one_ne_zero, ↓reduceIte, neg_mul, one_mul, Unitary.coe_neg,
      Unitary.coe_star]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]
  · refine ⟨Multiplicative.ofAdd (1, 0), Subtype.ext ?_⟩
    rw [klein_smul_def]
    simp only [toAdd_ofAdd, one_ne_zero, ↓reduceIte, neg_mul, one_mul, Unitary.coe_neg]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]

/-- Two norm-one points have the same `pellTripleOfNormOne` iff they lie in the same `Γ`-orbit. -/
theorem pellTripleOfNormOne_eq_iff_orbitRel {D : ℕ}
    {z₁ z₂ : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)} :
    pellTripleOfNormOne z₁ = pellTripleOfNormOne z₂ ↔
      MulAction.orbitRel (Multiplicative (ZMod 2 × ZMod 2))
        (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) z₁ z₂ := by
  constructor
  · intro h
    rw [pellTripleOfNormOne_def, pellTripleOfNormOne_def, Prod.mk.injEq, Prod.mk.injEq] at h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact exists_klein_of_abs h.1.symm h.2.1.symm h.2.2.symm
  · intro h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact pellTripleOfNormOne_smul g z₂

private theorem omegaUnitary_pow_mod_four (n : ℕ) :
    omegaUnitary ^ (n % 4) = omegaUnitary ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, omegaUnitary_pow_four, one_pow, one_mul]

private theorem omegaUnitary_zpow_zmod_add (i j : ZMod 4) :
    omegaUnitary ^ (i + j).val = omegaUnitary ^ i.val * omegaUnitary ^ j.val := by
  rw [ZMod.val_add, omegaUnitary_pow_mod_four, pow_add]

private theorem omegaUnitary_zpow_neg_val (i : ZMod 4) :
    omegaUnitary ^ (-i).val * omegaUnitary ^ i.val = 1 := by
  rw [← omegaUnitary_zpow_zmod_add, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- The order-8 dihedral group `DihedralGroup 4` acting on
`unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)` via `z ↦ i^k z` and `z ↦ i^{-k} star z`. -/
@[nolint defsWithUnderscore]
local instance instMulActionDihedralUnitary :
    MulAction (DihedralGroup 4) (unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) where
  smul
    | .r i, z => omegaUnitary ^ i.val * z
    | .sr i, z => omegaUnitary ^ (-i).val * star z
  one_smul z := by change omegaUnitary ^ (0 : ZMod 4).val * z = z; simp
  mul_smul g₁ g₂ z := by
    rcases g₁ with i | i <;> rcases g₂ with j | j
    · change omegaUnitary ^ (i + j).val * z = omegaUnitary ^ i.val * (omegaUnitary ^ j.val * z)
      rw [omegaUnitary_zpow_zmod_add, mul_assoc]
    · change omegaUnitary ^ (-(j - i)).val * star z =
        omegaUnitary ^ i.val * (omegaUnitary ^ (-j).val * star z)
      rw [neg_sub, sub_eq_add_neg, add_comm i (-j), omegaUnitary_zpow_zmod_add]; ac_rfl
    · change omegaUnitary ^ (-(i + j)).val * star z =
        omegaUnitary ^ (-i).val * star (omegaUnitary ^ j.val * z)
      rw [star_mul, star_pow, star_omegaUnitary, inv_omegaUnitary.symm]
      have hstar : omegaUnitary⁻¹ ^ j.val = omegaUnitary ^ (-j).val := by
        apply mul_right_cancel (b := omegaUnitary ^ j.val)
        rw [← mul_pow, inv_mul_cancel, one_pow, omegaUnitary_zpow_neg_val]
      rw [hstar, neg_add, omegaUnitary_zpow_zmod_add]; ac_rfl
    · change omegaUnitary ^ (j - i).val * z =
        omegaUnitary ^ (-i).val * star (omegaUnitary ^ (-j).val * star z)
      rw [star_mul, star_star, star_pow, star_omegaUnitary]
      have hneg : (-omegaUnitary) ^ (-j).val = omegaUnitary ^ j.val := by
        apply mul_right_cancel (b := omegaUnitary ^ (-j).val)
        rw [← mul_pow, ← inv_omegaUnitary, inv_mul_cancel, one_pow,
          mul_comm, omegaUnitary_zpow_neg_val]
      rw [hneg, sub_eq_add_neg, add_comm j (-i), omegaUnitary_zpow_zmod_add]; ac_rfl

/-- Action formula for `DihedralGroup 4` rotations on
`unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)`. -/
theorem dihedral_r_smul (i : ZMod 4) (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    (DihedralGroup.r i) • z = omegaUnitary ^ i.val * z := rfl

/-- Action formula for `DihedralGroup 4` reflections on
`unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)`. -/
theorem dihedral_sr_smul (i : ZMod 4) (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    (DihedralGroup.sr i) • z = omegaUnitary ^ (-i).val * star z := rfl

@[simp] theorem pythagTripleOfNormOne_smul (g : DihedralGroup 4)
    (z : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    pythagTripleOfNormOne (g • z) = pythagTripleOfNormOne z := by
  have hpow : ∀ (k : ℕ) (w : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)),
      pythagTripleOfNormOne (omegaUnitary ^ k * w) = pythagTripleOfNormOne w := by
    intro k w
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ← ih]
      simp [pythagTripleOfNormOne_def, coe_omegaUnitary, min_comm, max_comm]
  rcases g with i | i
  · rw [dihedral_r_smul, hpow]
  · rw [dihedral_sr_smul, hpow]; simp [pythagTripleOfNormOne_def]

private theorem exists_dihedral_of_abs_eq (z₁ z₂ : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0))
    (ha : (reducedRe (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs =
      (reducedRe (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs)
    (hb : (reducedIm (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs =
      (reducedIm (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs)
    (hc : reducedDenom (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0) =
      reducedDenom (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)) :
    ∃ g : DihedralGroup 4, g • z₁ = z₂ := by
  have hz1 := eq_mk_reduced (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  have hz2 := eq_mk_reduced (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)
  rcases Int.natAbs_eq_natAbs_iff.mp ha with hre | hre <;>
    rcases Int.natAbs_eq_natAbs_iff.mp hb with him | him
  · exact ⟨1, Subtype.ext (by rw [one_smul, hz1, hz2, hre, him, hc])⟩
  · refine ⟨DihedralGroup.sr 0, Subtype.ext ?_⟩
    rw [dihedral_sr_smul]; simp only [neg_zero, ZMod.val_zero, pow_zero, one_mul, Unitary.coe_star]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]
  · refine ⟨DihedralGroup.sr 2, Subtype.ext ?_⟩
    rw [dihedral_sr_smul, show ((-2 : ZMod 4)).val = 2 by decide, omegaUnitary_sq]
    simp only [neg_mul, one_mul, Unitary.coe_neg, Unitary.coe_star]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]
  · refine ⟨DihedralGroup.r 2, Subtype.ext ?_⟩
    rw [dihedral_r_smul, show (2 : ZMod 4).val = 2 by decide, omegaUnitary_sq]
    simp only [neg_mul, one_mul, Unitary.coe_neg]
    rw [hz1, hz2, hre, him, hc]; ext <;> simp [neg_div]

/-- Two elements of `unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)` have the same
`pythagTripleOfNormOne` iff they lie in the same `DihedralGroup 4`-orbit. -/
theorem pythagTripleOfNormOne_eq_iff_orbitRel
    {z₁ z₂ : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)} :
    pythagTripleOfNormOne z₁ = pythagTripleOfNormOne z₂ ↔
      MulAction.orbitRel (DihedralGroup 4) (unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)) z₁ z₂ := by
  constructor
  · intro h
    rw [pythagTripleOfNormOne_def, pythagTripleOfNormOne_def, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hmin, hmax, hc⟩
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    set a₁ := (reducedRe (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    set b₁ := (reducedIm (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    set a₂ := (reducedRe (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    set b₂ := (reducedIm (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs
    have hr : (DihedralGroup.r (1 : ZMod 4) • z₂ : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0)).1 =
        ω * (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0) := by
      rw [dihedral_r_smul, show (1 : ZMod 4).val = 1 by decide, pow_one]; rfl
    have hswap : ∀ (hax : (reducedRe (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs =
          (reducedIm (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs)
        (hby : (reducedIm (z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs =
          (reducedRe (z₂ : QuadraticAlgebra ℚ (-1 : ℚ) 0)).natAbs),
        ∃ g : DihedralGroup 4, g • z₂ = z₁ := fun hax hby ↦ by
      obtain ⟨g, hg⟩ := exists_dihedral_of_abs_eq (DihedralGroup.r (1 : ZMod 4) • z₂) z₁
        (by rw [hr, reducedRe_omega_mul, Int.natAbs_neg]; exact hax.symm)
        (by rw [hr, reducedIm_omega_mul]; exact hby.symm)
        (by rw [hr, reducedDenom_omega_mul]; exact hc.symm)
      exact ⟨g * DihedralGroup.r (1 : ZMod 4), by rw [mul_smul, hg]⟩
    by_cases h1 : a₁ ≤ b₁ <;> by_cases h2 : a₂ ≤ b₂
    · rw [min_eq_left h1, min_eq_left h2] at hmin
      rw [max_eq_right h1, max_eq_right h2] at hmax
      exact exists_dihedral_of_abs_eq z₂ z₁ hmin.symm hmax.symm hc.symm
    · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2)] at hmin
      rw [max_eq_right h1, max_eq_left (le_of_not_ge h2)] at hmax
      exact hswap hmin hmax
    · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2] at hmin
      rw [max_eq_left (le_of_not_ge h1), max_eq_right h2] at hmax
      exact hswap hmax hmin
    · rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)] at hmin
      rw [max_eq_left (le_of_not_ge h1), max_eq_left (le_of_not_ge h2)] at hmax
      exact exists_dihedral_of_abs_eq z₂ z₁ hmax.symm hmin.symm hc.symm
  · intro h
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact pythagTripleOfNormOne_smul g z₂

end SymmetryOrbits

/-! ### Exact counting of norm-one points, Pell solutions, and Pythagorean triples -/

section Counting

/-- The finite set of norm-one points `z ∈ G_D(ℚ)` with `reducedDenom z = c`. -/
@[expose, nolint defsWithUnderscore] def normOnePointsOfDenom (D c : ℕ) :
    Finset (unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :=
  if hc : c = 0 then ∅
  else
    let coords := (Finset.Icc (-(c : ℤ)) c ×ˢ Finset.Icc (-(c : ℤ)) c).filter fun p : ℤ × ℤ ↦
      p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = (c : ℤ) ^ 2 ∧
        Nat.gcd p.1.natAbs (Nat.gcd p.2.natAbs c) = 1
    coords.attach.map
      ⟨fun x ↦ ⟨⟨(x.1.1 : ℚ) / c, (x.1.2 : ℚ) / c⟩, by
        rw [mem_unitary_neg_natCast_iff]
        have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        have hq : (x.1.1 : ℚ) ^ 2 + (D : ℚ) * (x.1.2 : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
          exact_mod_cast (Finset.mem_filter.mp x.2).2.1
        field_simp; linarith⟩,
       fun x y hxy ↦ by
        have h := congrArg Subtype.val hxy
        have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        have hre : (x.1.1 : ℚ) = (y.1.1 : ℚ) := (div_left_inj₀ hc0).mp (congrArg re h)
        have him : (x.1.2 : ℚ) = (y.1.2 : ℚ) := (div_left_inj₀ hc0).mp (congrArg im h)
        exact Subtype.ext (Prod.ext (by exact_mod_cast hre) (by exact_mod_cast him))⟩

/-- Membership in `QuadraticAlgebra.normOnePointsOfDenom` for `0 < D`. -/
@[simp] theorem mem_normOnePointsOfDenom {D c : ℕ} [NeZero D]
    {z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0)} :
    z ∈ normOnePointsOfDenom D c ↔
      reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) = c := by
  by_cases hc : c = 0
  · subst hc
    simp [normOnePointsOfDenom, (reducedDenom_ne_zero (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0))]
  · unfold normOnePointsOfDenom
    simp only [hc, ↓reduceDIte, Finset.mem_map, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨⟨x, y⟩, hmem⟩, rfl⟩
      rw [Finset.mem_filter] at hmem
      exact (reduced_unique (Nat.pos_of_ne_zero hc) hmem.2.2 rfl).1
    · intro hden
      set x := reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      set y := reducedIm (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      have hsq := reducedRe_sq_add_mul_reducedIm_sq z
      rw [hden] at hsq
      have hgcd := gcd_reduced_eq_one (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      rw [hden] at hgcd
      have hDpos : 0 < (D : ℤ) := Nat.cast_pos.mpr (NeZero.pos D)
      have hx_le : x ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith [sq_nonneg y]
      have hy_le : y ^ 2 ≤ (c : ℤ) ^ 2 := by nlinarith [sq_nonneg x]
      have hxb : -(c : ℤ) ≤ x ∧ x ≤ c := abs_le.mp (by
        have := sq_le_sq.mp hx_le
        rwa [abs_of_nonneg (Nat.cast_nonneg c : (0 : ℤ) ≤ c)] at this)
      have hyb : -(c : ℤ) ≤ y ∧ y ≤ c := abs_le.mp (by
        have := sq_le_sq.mp hy_le
        rwa [abs_of_nonneg (Nat.cast_nonneg c : (0 : ℤ) ≤ c)] at this)
      have hmem : (x, y) ∈ (Finset.Icc (-(c : ℤ)) c ×ˢ Finset.Icc (-(c : ℤ)) c).filter
          (fun p : ℤ × ℤ ↦ p.1 ^ 2 + (D : ℤ) * p.2 ^ 2 = (c : ℤ) ^ 2 ∧
            Nat.gcd p.1.natAbs (Nat.gcd p.2.natAbs c) = 1) := by
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hxb, hyb⟩, hsq, hgcd⟩
      refine ⟨⟨(x, y), hmem⟩, Subtype.ext ?_⟩
      change (⟨(x : ℚ) / c, (y : ℚ) / c⟩ : QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
        (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)
      conv_rhs => rw [eq_mk_reduced (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0), hden]

private theorem card_finsupp_sign_choice {D c : ℕ}
    (hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    Nat.card { e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ //
      ∀ q, (e q).natAbs = c.factorization q.1 } = 2 ^ c.primeFactors.card := by
  classical
  let toSign : { e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ //
      ∀ q, (e q).natAbs = c.factorization q.1 } → (c.primeFactors → Bool) :=
    fun e p ↦ decide (0 ≤ e.1 ⟨p.1, hall p.1 p.2⟩)
  let fromSign : (c.primeFactors → Bool) → { e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ //
      ∀ q, (e q).natAbs = c.factorization q.1 } := fun s ↦
    ⟨c.primeFactors.attach.sum fun p ↦
        Finsupp.single (⟨p.1, hall p.1 p.2⟩ : {p : ℕ // IsSplitOddPrime D p})
          ((if s p then (1 : ℤ) else -1) * (c.factorization p.1 : ℤ)),
     fun q ↦ by
      rw [Finset.sum_apply']
      by_cases hq : q.1 ∈ c.primeFactors
      · have hq' : (⟨q.1, hall q.1 hq⟩ : {p : ℕ // IsSplitOddPrime D p}) = q := Subtype.ext rfl
        rw [Finset.sum_eq_single ⟨q.1, hq⟩]
        · simp only [hq', Finsupp.single_eq_same, Int.natAbs_mul]
          split_ifs <;> simp
        · intro b _ hbq
          have hne : (⟨b.1, hall b.1 b.2⟩ : {p : ℕ // IsSplitOddPrime D p}) ≠ q := fun heq ↦
            hbq (Subtype.ext (congrArg (fun x : {p : ℕ // IsSplitOddPrime D p} ↦ x.1) heq))
          rw [Finsupp.single_eq_of_ne hne.symm]
        · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
      · rw [Finset.sum_eq_zero]
        · have h0 : c.factorization q.1 = 0 := Finsupp.notMem_support_iff.mp hq
          simp [h0]
        · intro b _
          have hne : (⟨b.1, hall b.1 b.2⟩ : {p : ℕ // IsSplitOddPrime D p}) ≠ q := fun heq ↦
            hq (congrArg (fun x : {p : ℕ // IsSplitOddPrime D p} ↦ x.1) heq ▸ b.2)
          rw [Finsupp.single_eq_of_ne hne.symm]⟩
  have hbij : { e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ //
      ∀ q, (e q).natAbs = c.factorization q.1 } ≃ (c.primeFactors → Bool) :=
    { toFun := toSign
      invFun := fromSign
      left_inv := fun e ↦ by
        apply Subtype.ext
        ext q
        dsimp only [fromSign]
        rw [Finset.sum_apply']
        by_cases hq : q.1 ∈ c.primeFactors
        · rw [Finset.sum_eq_single ⟨q.1, hq⟩]
          · have hsub : (⟨q.1, hall q.1 hq⟩ : {p : ℕ // IsSplitOddPrime D p}) = q :=
              Subtype.ext rfl
            rw [hsub, Finsupp.single_eq_same]
            dsimp only [toSign]
            have he2 : (e.1 q).natAbs = c.factorization q.1 := e.2 q
            rw [← he2]
            change (if decide (0 ≤ e.1 ⟨q.1, hall q.1 hq⟩) = true then (1 : ℤ) else -1) *
              ((e.1 q).natAbs : ℤ) = e.1 q
            rw [hsub]
            by_cases h0 : 0 ≤ e.1 q
            · simp [h0, Int.natAbs_of_nonneg h0]
            · simp [h0, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h0)]
          · intro b _ hbq
            have hne : (⟨b.1, hall b.1 b.2⟩ : {p : ℕ // IsSplitOddPrime D p}) ≠ q := fun heq ↦
              hbq (Subtype.ext (congrArg (fun x : {p : ℕ // IsSplitOddPrime D p} ↦ x.1) heq))
            rw [Finsupp.single_eq_of_ne hne.symm]
          · intro hmem; exact absurd (Finset.mem_attach _ _) hmem
        · rw [Finset.sum_eq_zero]
          · have h0 : c.factorization q.1 = 0 := Finsupp.notMem_support_iff.mp hq
            exact (Int.natAbs_eq_zero.mp ((e.2 q).trans h0)).symm
          · intro b _
            have hne : (⟨b.1, hall b.1 b.2⟩ : {p : ℕ // IsSplitOddPrime D p}) ≠ q := fun heq ↦
              hq (congrArg (fun x : {p : ℕ // IsSplitOddPrime D p} ↦ x.1) heq ▸ b.2)
            rw [Finsupp.single_eq_of_ne hne.symm]
      right_inv := fun s ↦ by
        ext ⟨p, hp⟩
        dsimp only [toSign, fromSign]
        rw [Finset.sum_apply', Finset.sum_eq_single ⟨p, hp⟩]
        · rw [Finsupp.single_eq_same]
          have hpos : 0 < (c.factorization p : ℤ) := Nat.cast_pos.mpr
            (Finsupp.mem_support_iff.mp hp |> Nat.pos_of_ne_zero)
          cases hsb : s ⟨p, hp⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul, decide_eq_false_iff_not,
              not_le]
            linarith
          · simp only [↓reduceIte, one_mul, decide_eq_true_eq]
            linarith
        · intro b _ hbp
          have hne : (⟨b.1, hall b.1 b.2⟩ : {p : ℕ // IsSplitOddPrime D p}) ≠ ⟨p, hall p hp⟩ :=
            fun heq ↦ hbp (Subtype.ext (congrArg (fun x : {p : ℕ // IsSplitOddPrime D p} ↦ x.1)
              heq))
          rw [Finsupp.single_eq_of_ne hne.symm]
        · intro hmem; exact absurd (Finset.mem_attach _ _) hmem }
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

private theorem card_normOnePointsOfDenom_eq_mul {D c : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 0 < c) :
    (∀ p ∈ c.primeFactors, IsSplitOddPrime D p) →
      (normOnePointsOfDenom D c).card =
        Nat.card (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ * 2 ^ c.primeFactors.card := by
  classical
  intro hall
  have hbij : { z : unitary (QuadraticAlgebra ℚ (-(D : ℚ)) 0) //
      z ∈ normOnePointsOfDenom D c } ≃
      (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ×
        { e : {p : ℕ // IsSplitOddPrime D p} →₀ ℤ //
          ∀ q, (e q).natAbs = c.factorization q.1 } :=
    { toFun := fun z ↦
        ((unitaryMulEquiv hsf hmod hCl z.1).1,
          ⟨Multiplicative.toAdd (unitaryMulEquiv hsf hmod hCl z.1).2, fun q ↦ by
            rw [unitaryMulEquiv_snd, splitValHom_natAbs_eq_factorization,
              mem_normOnePointsOfDenom.mp z.2]⟩)
      invFun := fun p ↦
        ⟨(unitaryMulEquiv hsf hmod hCl).symm (p.1, Multiplicative.ofAdd p.2.1), by
          rw [mem_normOnePointsOfDenom]
          set z := (unitaryMulEquiv hsf hmod hCl).symm (p.1, Multiplicative.ofAdd p.2.1)
          have hz_snd : Multiplicative.toAdd (splitValHom hsf hmod hCl z) = p.2.1 := by
            rw [← unitaryMulEquiv_snd, (unitaryMulEquiv hsf hmod hCl).apply_symm_apply]
            rfl
          apply Nat.factorization_inj (reducedDenom_ne_zero _) hc.ne'
          ext r
          by_cases hr : IsSplitOddPrime D r
          · have hnat := splitValHom_natAbs_eq_factorization hsf hmod hCl z ⟨r, hr⟩
            rw [hz_snd] at hnat
            exact hnat.symm.trans (p.2.2 ⟨r, hr⟩)
          · have h1 : (reducedDenom (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).factorization r = 0 := by
              by_contra hne
              exact hr (mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z
                (Finsupp.mem_support_iff.mpr hne))
            have h2 : c.factorization r = 0 := by
              by_contra hne
              exact hr (hall r (Finsupp.mem_support_iff.mpr hne))
            rw [h1, h2]⟩
      left_inv := fun z ↦ Subtype.ext ((unitaryMulEquiv hsf hmod hCl).symm_apply_apply z.1)
      right_inv := fun ⟨u, e, he⟩ ↦ by
        have h := (unitaryMulEquiv hsf hmod hCl).apply_symm_apply (u, Multiplicative.ofAdd e)
        have h1 : ((unitaryMulEquiv hsf hmod hCl)
            ((unitaryMulEquiv hsf hmod hCl).symm (u, Multiplicative.ofAdd e))).1 = u :=
          congrArg Prod.fst h
        have h2 : Multiplicative.toAdd ((unitaryMulEquiv hsf hmod hCl)
            ((unitaryMulEquiv hsf hmod hCl).symm (u, Multiplicative.ofAdd e))).2 = e := by
          have hsnd := congrArg Prod.snd h
          exact (congrArg Multiplicative.toAdd hsnd).trans (toAdd_ofAdd e)
        exact Prod.ext h1 (Subtype.ext h2) }
  have hcard := Nat.card_congr hbij
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod,
    card_finsupp_sign_choice hall] at hcard
  exact hcard

private theorem card_normOnePointsOfDenom_eq_zero {D c : ℕ} [NeZero D]
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hn : ¬ ∀ p ∈ c.primeFactors, IsSplitOddPrime D p) :
    (normOnePointsOfDenom D c).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [mem_normOnePointsOfDenom] at hz
  apply hn
  intro p hp
  rw [← hz] at hp
  exact mem_primeFactors_reducedDenom_isSplitOddPrime hsf hmod hCl z hp

/-- Exact count of norm-one points of denominator `c > 0` for `1 < D`. -/
theorem card_normOnePointsOfDenom_of_one_lt {D c : ℕ} [NeZero D] (hD : 1 < D)
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 0 < c)
    [Decidable (∀ p ∈ c.primeFactors, IsSplitOddPrime D p)] :
    (normOnePointsOfDenom D c).card =
      if ∀ p ∈ c.primeFactors, IsSplitOddPrime D p then 2 * 2 ^ c.primeFactors.card else 0 := by
  classical
  by_cases hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      card_normOnePointsOfDenom_eq_mul hsf hmod hCl hc hall]
    have hcard2 : Nat.card (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ = 2 := by
      have hbij : Bool ≃ (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ :=
        { toFun := fun b ↦ if b then 1 else -1
          invFun := fun u ↦ decide (u = 1)
          left_inv := fun b ↦ by
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
              intro h1
              have hcoe := congrArg (fun u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ↦
                ((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
                  QuadraticAlgebra ℚ (-(D : ℚ)) 0)) h1
              simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hcoe
              have hre := congrArg re hcoe
              norm_num at hre
            · simp
          right_inv := fun u ↦ by
            rcases units_eq_one_or_neg_one_of_one_lt D hD hsf hmod u with rfl | rfl
            · simp
            · have hne : (-1 : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ) ≠ 1 := by
                intro h1
                have hcoe := congrArg (fun u : (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0))ˣ ↦
                  ((u : 𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)) :
                    QuadraticAlgebra ℚ (-(D : ℚ)) 0)) h1
                simp only [Units.val_neg, Units.val_one, map_neg, map_one] at hcoe
                have hre := congrArg re hcoe
                norm_num at hre
              simp [hne] }
      rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_bool]
    rw [hcard2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall,
      card_normOnePointsOfDenom_eq_zero hsf hmod hCl hall]

private theorem card_normalizedPellSolutions_mul_four {D c : ℕ} [NeZero D] (hc : 1 < c)
    (hre_nz : ∀ z ∈ normOnePointsOfDenom D c,
      reducedRe (z : QuadraticAlgebra ℚ (-(D : ℚ)) 0) ≠ 0) :
    (normalizedPellSolutions D c).card * 4 = (normOnePointsOfDenom D c).card := by
  let proj : {z // z ∈ normOnePointsOfDenom D c} → {p // p ∈ normalizedPellSolutions D c} :=
    fun z ↦ ⟨((reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs,
        (reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)).natAbs), by
      rw [mem_normalizedPellSolutions (NeZero.pos D)]
      have hden := mem_normOnePointsOfDenom.mp z.2
      have hre := hre_nz z.1 z.2
      have him := reducedIm_ne_zero_of_one_lt_reducedDenom (hden ▸ hc)
      simpa [pellTripleOfNormOne_def, hden] using
        isNormalizedPellSolution_pellTripleOfNormOne hre him⟩
  let signPair : {z // z ∈ normOnePointsOfDenom D c} → Multiplicative (ZMod 2 × ZMod 2) :=
    fun z ↦ Multiplicative.ofAdd
      (if 0 < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) then 0 else 1,
       if 0 < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
         reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) then 0 else 1)
  have hbij : {p // p ∈ normalizedPellSolutions D c} × Multiplicative (ZMod 2 × ZMod 2) ≃
      {z // z ∈ normOnePointsOfDenom D c} :=
    { toFun := fun ⟨p, g⟩ ↦
        ⟨g • ofPellSolution D p.1.1 p.1.2 c
          ((mem_normalizedPellSolutions (NeZero.pos D)).mp p.2), by
          rw [mem_normOnePointsOfDenom, reducedDenom_klein_smul, reducedDenom_ofPellSolution]⟩
      invFun := fun z ↦ (proj z, signPair z)
      left_inv := fun ⟨p, g⟩ ↦ by
        have hp := (mem_normalizedPellSolutions (NeZero.pos D)).mp p.2
        have hsol : IsNormalizedPellSolution D p.1.1 p.1.2 c := hp
        have hre_of : reducedRe ((ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
            QuadraticAlgebra ℚ (-(D : ℚ)) 0) = p.1.1 := by simp
        have him_of : reducedIm ((ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
            QuadraticAlgebra ℚ (-(D : ℚ)) 0) = p.1.2 := by simp
        have hp1 : (0 : ℤ) < (p.1.1 : ℤ) := Nat.cast_pos.mpr hp.1
        have hp2 : (0 : ℤ) < (p.1.2 : ℤ) := Nat.cast_pos.mpr hp.2.1
        have hprod_pos : (0 : ℤ) < (p.1.1 : ℤ) * (p.1.2 : ℤ) := mul_pos hp1 hp2
        ext1
        · ext <;> simp [proj]
        · apply Multiplicative.toAdd.injective
          dsimp only [signPair]
          rw [toAdd_ofAdd]
          rcases zmod2_cases (Multiplicative.toAdd g).1 with hs | hs <;>
            rcases zmod2_cases (Multiplicative.toAdd g).2 with ht | ht
          · have h1 : ((g • ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
                ((ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                  QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
              rw [klein_smul_def, hs, ht]; simp
            rw [h1, hre_of, him_of, Prod.ext_iff, hs, ht]
            exact ⟨ite_eq_left_iff.mpr fun h ↦ absurd hp1 h,
              ite_eq_left_iff.mpr fun h ↦ absurd hprod_pos h⟩
          · have h1 : ((g • ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
                ((star (ofPellSolution D p.1.1 p.1.2 c hsol) : unitary _) :
                  QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
              rw [klein_smul_def, hs, ht]; simp
            rw [h1, Unitary.coe_star, reducedRe_star, reducedIm_star, hre_of, him_of,
              Prod.ext_iff, hs, ht]
            exact ⟨ite_eq_left_iff.mpr fun h ↦ absurd hp1 h,
              ite_eq_right_iff.mpr fun h ↦ by nlinarith⟩
          · have h1 : ((g • ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
                ((-ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                  QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
              rw [klein_smul_def, hs, ht]; simp
            rw [h1, Unitary.coe_neg, reducedRe_neg, reducedIm_neg, hre_of, him_of,
              Prod.ext_iff, hs, ht]
            exact ⟨ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_left_iff.mpr fun h ↦ by nlinarith⟩
          · have h1 : ((g • ofPellSolution D p.1.1 p.1.2 c hsol : unitary _) :
                QuadraticAlgebra ℚ (-(D : ℚ)) 0) =
                ((-star (ofPellSolution D p.1.1 p.1.2 c hsol) : unitary _) :
                  QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
              rw [klein_smul_def, hs, ht]; simp
            rw [h1, Unitary.coe_neg, Unitary.coe_star, reducedRe_neg, reducedIm_neg,
              reducedRe_star, reducedIm_star, hre_of, him_of, Prod.ext_iff, hs, ht]
            exact ⟨ite_eq_right_iff.mpr fun h ↦ by omega,
              ite_eq_right_iff.mpr fun h ↦ by nlinarith⟩
      right_inv := fun z ↦ by
        ext1; apply Subtype.ext
        have hden := mem_normOnePointsOfDenom.mp z.2
        have hre0 := hre_nz z.1 z.2
        have him0 := reducedIm_ne_zero_of_one_lt_reducedDenom (hden ▸ hc)
        dsimp only [signPair]
        rw [klein_smul_def]
        simp only [toAdd_ofAdd]
        conv_rhs => rw [eq_mk_reduced (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0)]
        rcases lt_or_gt_of_ne hre0 with hre_neg | hre_pos <;>
          rcases lt_or_gt_of_ne him0 with him_neg | him_pos
        · have hre_n : ¬ (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
            not_lt.mpr hre_neg.le
          have hprod_p : (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
              reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
            mul_pos_of_neg_of_neg hre_neg him_neg
          simp only [hre_n, hprod_p, ↓reduceIte, one_ne_zero, neg_mul, one_mul, Unitary.coe_neg]
          have h1 : (-(proj z).1.1 : ℤ) = reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.ofNat_natAbs_of_nonpos hre_neg.le, neg_neg]
          have h2 : (-(proj z).1.2 : ℤ) = reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.ofNat_natAbs_of_nonpos him_neg.le, neg_neg]
          ext <;> simp [hden, ← h1, ← h2, neg_div]
        · have hre_n : ¬ (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
            not_lt.mpr hre_neg.le
          have hprod_n : ¬ (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
              reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
            not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hre_neg.le him_pos.le)
          simp only [hre_n, hprod_n, ↓reduceIte, one_ne_zero, neg_mul, one_mul, Unitary.coe_neg,
            Unitary.coe_star]
          have h1 : (-(proj z).1.1 : ℤ) = reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.ofNat_natAbs_of_nonpos hre_neg.le, neg_neg]
          have h2 : ((proj z).1.2 : ℤ) = reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.natAbs_of_nonneg him_pos.le]
          ext
          · simp [hden, ← h1, neg_div]
          · simp [hden, ← h2]
        · have hprod_n : ¬ (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
              reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) :=
            not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hre_pos.le him_neg.le)
          simp only [hre_pos, hprod_n, ↓reduceIte, one_ne_zero, one_mul, Unitary.coe_star]
          have h1 : ((proj z).1.1 : ℤ) = reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.natAbs_of_nonneg hre_pos.le]
          have h2 : (-(proj z).1.2 : ℤ) = reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.ofNat_natAbs_of_nonpos him_neg.le, neg_neg]
          ext <;> simp [hden, ← h1, ← h2, neg_div]
        · have hprod_p : (0 : ℤ) < reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) *
              reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := mul_pos hre_pos him_pos
          simp only [hre_pos, hprod_p, ↓reduceIte, one_mul]
          have h1 : ((proj z).1.1 : ℤ) = reducedRe (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.natAbs_of_nonneg hre_pos.le]
          have h2 : ((proj z).1.2 : ℤ) = reducedIm (z.1 : QuadraticAlgebra ℚ (-(D : ℚ)) 0) := by
            dsimp [proj]; rw [Int.natAbs_of_nonneg him_pos.le]
          ext <;> simp [hden, ← h1, ← h2] }
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_multiplicative,
    ZMod.card, Nat.reduceMul] using Fintype.card_congr hbij

/-- **Exact Pell counting theorem**: for `1 < D`, `Squarefree D`,
`D % 4 = 1 ∨ D % 4 = 2`, and elementary-2 class group, the number of normalized positive integer
solutions `(a, b)` to `a^2 + D b^2 = c^2` (`c > 0`) is `0` when `c = 1` or when some prime factor
of `c` is not a split odd prime, and `2 ^ (ω(c) - 1)` otherwise. -/
theorem card_normalizedPellSolutions_of_one_lt {D c : ℕ} [NeZero D] (hD : 1 < D)
    (hsf : Squarefree D) (hmod : D % 4 = 1 ∨ D % 4 = 2)
    (hCl : ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(D : ℚ)) 0)), x ^ 2 = 1)
    (hc : 0 < c)
    [Decidable (∀ p ∈ c.primeFactors, IsSplitOddPrime D p)] :
    (normalizedPellSolutions D c).card =
      if c = 1 then 0
      else if ∀ p ∈ c.primeFactors, IsSplitOddPrime D p then
        2 ^ (c.primeFactors.card - 1)
      else 0 := by
  by_cases hc1 : c = 1
  · subst hc1
    simp [normalizedPellSolutions_one (NeZero.pos D)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc1]
    have hcgt : 1 < c := by omega
    have hns : ¬ IsSquare D := fun ⟨r, hr⟩ ↦ by
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [mul_zero] at hr; exact (NeZero.ne D) hr
      · have hr2 : 2 ≤ r := by nlinarith
        have hunit := hsf r (by rw [hr])
        exact absurd (Nat.isUnit_iff.mp hunit) (by omega)
    have h4 := card_normalizedPellSolutions_mul_four hcgt
      (fun z _ ↦ reducedRe_ne_zero_of_not_isSquare hns z)
    rw [card_normOnePointsOfDenom_of_one_lt hD hsf hmod hCl hc] at h4
    by_cases hall : ∀ p ∈ c.primeFactors, IsSplitOddPrime D p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h] at h4 ⊢
      have hne : c.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hcgt
      have hpos_card : 1 ≤ c.primeFactors.card := Finset.card_pos.mpr hne
      have hpow : 2 * 2 ^ c.primeFactors.card = 2 ^ (c.primeFactors.card - 1) * 4 := by
        conv_lhs => rw [← Nat.sub_add_cancel hpos_card, pow_succ]
        ring
      rw [hpow] at h4
      exact Nat.mul_right_cancel (by decide : 0 < 4) h4
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall] at h4 ⊢
      omega

private theorem gaussian_classGroup_sq_eq_one :
    ∀ x : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)), x ^ 2 = 1 := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = 2 := finrank_eq_two _ _
  have hsfZ : Squarefree (-(1 : ℤ)) := by simp
  have hdisc : NumberField.discr (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = 4 * (-(1 : ℤ)) :=
    NumberField.discr_eq_four_mul_of_mod_four_ne_one (minpoly_sqrtNegNat 1) (adjoin_sqrtNegNat 1)
      hsfZ (by decide)
  have hpid : IsPrincipalIdealRing (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :=
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine hK
      (by rw [hdisc]; decide)
  intro x
  have hcard : Fintype.card (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))) = 1 :=
    card_classGroup_eq_one_iff.mpr hpid
  exact classGroup_sq_eq_one_of_classNumber_le_two
    (by rw [NumberField.classNumber, hcard]; norm_num) x

/-- Exact count of points in `G_1(ℚ)` of denominator `c > 0`: `4 * 2 ^ ω(c)` if every prime
factor of `c` satisfies `p ≡ 1 (mod 4)`, and `0` otherwise. -/
theorem card_normOnePointsOfDenom_one_of_pos {c : ℕ} (hc : 0 < c) :
    (normOnePointsOfDenom 1 c).card =
      if ∀ p ∈ c.primeFactors, p % 4 = 1 then 4 * 2 ^ c.primeFactors.card else 0 := by
  have heq_cond : (∀ p ∈ c.primeFactors, IsSplitOddPrime 1 p) ↔
      (∀ p ∈ c.primeFactors, p % 4 = 1) := by
    constructor
    · intro h p hp; exact (isSplitOddPrime_one_iff.mp (h p hp)).2
    · intro h p hp; exact isSplitOddPrime_one_iff.mpr ⟨Nat.prime_of_mem_primeFactors hp, h p hp⟩
  by_cases hall : ∀ p ∈ c.primeFactors, p % 4 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h,
      card_normOnePointsOfDenom_eq_mul squarefree_one (Or.inl rfl)
        gaussian_classGroup_sq_eq_one hc (heq_cond.mpr hall)]
    have hu4 : Nat.card (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ = 4 := by
      have hu_i : IsUnit (sqrtNegNat 1) := IsUnit.of_mul_eq_one (-sqrtNegNat 1)
        (NumberField.RingOfIntegers.coe_injective (by
          rw [map_mul, map_neg, map_one, ← NumberField.RingOfIntegers.coe_eq_algebraMap,
            coe_sqrtNegNat]
          ext <;> simp))
      let iUnit : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ := hu_i.unit
      have hre1 : (((1 : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ) :
          𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
          QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = 1 := by simp
      have hre_neg1 : (((-1 : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ) :
          𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
          QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = -1 := by
        rw [Units.val_neg, Units.val_one, NumberField.RingOfIntegers.coe_eq_algebraMap,
          map_neg, map_one]
      have hi_coe : ((iUnit : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
          QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = ω := by
        rw [IsUnit.unit_spec, coe_sqrtNegNat]
      have hni_coe : (((-iUnit : (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ) :
          𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
          QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = -ω := by
        rw [Units.val_neg, NumberField.RingOfIntegers.coe_eq_algebraMap, map_neg,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap, hi_coe]
      have hbij : Fin 4 ≃ (𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0))ˣ :=
        { toFun := fun k ↦ match k with
            | 0 => 1
            | 1 => -1
            | 2 => iUnit
            | 3 => -iUnit
          invFun := fun u ↦
            let w := ((u : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
              QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)
            if w.re = 1 then 0 else if w.re = -1 then 1 else if w.im = 1 then 2 else 3
          left_inv := fun k ↦ by
            fin_cases k
            · simp
            · have hre1 : ((-1 : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)).re = -1 := by simp
              dsimp only
              rw [hre_neg1, hre1]
              norm_num
            · dsimp only
              rw [hi_coe]
              norm_num
            · dsimp only
              rw [hni_coe]
              norm_num
          right_inv := fun u ↦ by
            rcases units_eq_of_one u with rfl | rfl | hu | hu
            · simp
            · dsimp only
              rw [hre_neg1]
              norm_num
            · apply Units.ext
              have hw : ((u : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
                  QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = ω := by
                rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
                  ← NumberField.RingOfIntegers.coe_eq_algebraMap, hu, coe_sqrtNegNat]
              dsimp only
              rw [hw]
              simp only [re_omega, im_omega, zero_ne_one, ↓reduceIte,
                (by norm_num : (0 : ℚ) ≠ -1)]
              exact hu.symm
            · apply Units.ext
              have hw : ((u : 𝓞 (QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0)) :
                  QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0) = -ω := by
                rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
                  ← NumberField.RingOfIntegers.coe_eq_algebraMap, hu,
                  NumberField.RingOfIntegers.coe_eq_algebraMap, map_neg,
                  ← NumberField.RingOfIntegers.coe_eq_algebraMap, coe_sqrtNegNat]
              dsimp only
              rw [hw]
              simp only [re_neg, re_omega, im_neg, im_omega, neg_zero, zero_ne_one, ↓reduceIte,
                (by norm_num : (0 : ℚ) ≠ -1), (by norm_num : (-1 : ℚ) ≠ 1)]
              rw [Units.val_neg, IsUnit.unit_spec, hu] }
      rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hu4]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall,
      card_normOnePointsOfDenom_eq_zero squarefree_one (Or.inl rfl)
        gaussian_classGroup_sq_eq_one (mt heq_cond.mp hall)]

/-- **Yekutieli's Pythagorean triple counting theorem**: for `1 < c`, the number of normalized
Pythagorean triples `(a, b, c)` is `2 ^ (ω(c) - 1)` if every prime factor of `c` satisfies
`p ≡ 1 (mod 4)`, and `0` otherwise. -/
theorem card_normalizedPythagTriples {c : ℕ} (hc : 1 < c) :
    (normalizedPythagTriples c).card =
      if ∀ p ∈ c.primeFactors, p % 4 = 1 then 2 ^ (c.primeFactors.card - 1) else 0 := by
  classical
  have hpell_card : (normalizedPellSolutions 1 c).card * 4 = (normOnePointsOfDenom 1 c).card := by
    refine card_normalizedPellSolutions_mul_four hc fun z hz ↦ ?_
    let z' : unitary (QuadraticAlgebra ℚ (-1 : ℚ) 0) :=
      ⟨⟨(z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0).re,
          (z : QuadraticAlgebra ℚ (-(1 : ℕ) : ℚ) 0).im⟩, by
        have h := z.2
        rw [mem_unitary_neg_natCast_iff] at h
        rw [← norm_eq_one_iff_mem_unitary, norm_def]
        simpa [sq] using h⟩
    have hden' : reducedDenom (z' : QuadraticAlgebra ℚ (-1 : ℚ) 0) = c :=
      mem_normOnePointsOfDenom.mp hz
    exact reducedRe_ne_zero_of_one_lt_reducedDenom_one (hden'.symm ▸ hc)
  have htwo_pythag : (normalizedPythagTriples c).card * 2 = (normalizedPellSolutions 1 c).card := by
    have hbij2 : {p // p ∈ normalizedPythagTriples c} × Bool ≃
        {p // p ∈ normalizedPellSolutions 1 c} :=
      { toFun := fun ⟨p, b⟩ ↦
          if b then
            ⟨p.1, (mem_normalizedPellSolutions Nat.one_pos).mpr
              (mem_normalizedPythagTriples.mp p.2).1⟩
          else ⟨(p.1.2, p.1.1), by
            have hp := (mem_normalizedPythagTriples.mp p.2).1
            rw [mem_normalizedPellSolutions Nat.one_pos, isNormalizedPellSolution_iff]
            have hsq : p.1.2 ^ 2 + 1 * p.1.1 ^ 2 = c ^ 2 := by linarith [hp.2.2.2.1]
            refine ⟨hp.2.1, hp.1, hp.2.2.1, hsq, ?_⟩
            rw [gcd_eq_one_iff_coprime_of_sq_add_mul_sq hsq]
            exact hp.coprime.symm⟩
        invFun := fun q ↦
          if hle : q.1.1 ≤ q.1.2 then
            (⟨q.1, mem_normalizedPythagTriples.mpr
              ⟨(mem_normalizedPellSolutions Nat.one_pos).mp q.2, hle⟩⟩, true)
          else
            (⟨(q.1.2, q.1.1), mem_normalizedPythagTriples.mpr ⟨by
              have hq := (mem_normalizedPellSolutions Nat.one_pos).mp q.2
              rw [isNormalizedPellSolution_iff]
              have hsq : q.1.2 ^ 2 + 1 * q.1.1 ^ 2 = c ^ 2 := by linarith [hq.2.2.2.1]
              exact ⟨hq.2.1, hq.1, hq.2.2.1, hsq,
                (gcd_eq_one_iff_coprime_of_sq_add_mul_sq hsq).mpr hq.coprime.symm⟩,
              le_of_not_ge hle⟩⟩, false)
        left_inv := fun ⟨p, b⟩ ↦ by
          have hlt := (mem_normalizedPythagTriples.mp p.2).lt
          cases b
          · simp [not_le.mpr hlt]
          · simp [hlt.le]
        right_inv := fun q ↦ by
          dsimp only
          by_cases hle : q.1.1 ≤ q.1.2
          · simp only [hle, ↓reduceDIte, ↓reduceIte]
          · simp only [hle, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte] }
    simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] using
      Fintype.card_congr hbij2
  have h8 : (normalizedPythagTriples c).card * 8 = (normOnePointsOfDenom 1 c).card := by
    calc (normalizedPythagTriples c).card * 8
      _ = ((normalizedPythagTriples c).card * 2) * 4 := by ring
      _ = (normalizedPellSolutions 1 c).card * 4 := by rw [htwo_pythag]
      _ = (normOnePointsOfDenom 1 c).card := hpell_card
  rw [card_normOnePointsOfDenom_one_of_pos (by omega)] at h8
  by_cases hall : ∀ p ∈ c.primeFactors, p % 4 = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h] at h8 ⊢
    have hpos_card : 1 ≤ c.primeFactors.card :=
      Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hc)
    have hpow : 4 * 2 ^ c.primeFactors.card = 2 ^ (c.primeFactors.card - 1) * 8 := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos_card, pow_succ]
      ring
    rw [hpow] at h8
    exact Nat.mul_right_cancel (by decide : 0 < 8) h8
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall] at h8 ⊢
    omega

/-- Sanity witness: `c = 5` has `1` normalized Pythagorean triple (`(3, 4, 5)`). -/
theorem card_normalizedPythagTriples_five : (normalizedPythagTriples 5).card = 1 := by
  rw [card_normalizedPythagTriples (by decide)]
  have hpf : (5 : ℕ).primeFactors = {5} := Nat.Prime.primeFactors (by decide)
  simp [hpf]

/-- Sanity witness: `c = 65 = 5 * 13` has `2` normalized Pythagorean triples
(`(16, 63, 65)` and `(33, 56, 65)`). -/
theorem card_normalizedPythagTriples_65 : (normalizedPythagTriples 65).card = 2 := by
  rw [card_normalizedPythagTriples (by decide)]
  have hpf : (65 : ℕ).primeFactors = {5, 13} := by
    rw [show (65 : ℕ) = 5 * 13 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.Prime.primeFactors (by decide), Nat.Prime.primeFactors (by decide)]
    ext p; simp
  simp [hpf]

/-- Negative sanity witness: `c = 15 = 3 * 5` has `0` normalized Pythagorean triples because
`3 ≡ 3 (mod 4)`. -/
theorem card_normalizedPythagTriples_15 : (normalizedPythagTriples 15).card = 0 := by
  rw [card_normalizedPythagTriples (by decide)]
  have h3 : 3 ∈ (15 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  have hcond : ¬ ∀ p ∈ (15 : ℕ).primeFactors, p % 4 = 1 := fun h ↦ by
    have := h 3 h3; omega
  rw [ite_eq_right_iff]
  intro h; exact absurd h hcond

end Counting


end Papers.arxiv_2203_16709
