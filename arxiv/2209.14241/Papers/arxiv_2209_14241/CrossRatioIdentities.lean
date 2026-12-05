module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Cross Ratio
   Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field",
   arXiv:2209.14241 (v1), https://arxiv.org/abs/2209.14241, DOI:
   https://doi.org/10.5269/bspm.75627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14241.CrossRatio
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Algebraic Identities, Symmetries, and Commutativity Criteria for Cross-Ratios

This module formalizes algebraic identities, anharmonic `S₃` permutations, reciprocal-point
conjugation, and center/centralizer commutativity criteria for affine cross-ratios over an
arbitrary division ring `K` (and commutative field `K` in the Pappian corollaries), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.14241».crossRatio_neg`, `Papers.«arxiv-2209.14241».inv_crossRatio`,
  `Papers.«arxiv-2209.14241».crossRatio_eq_sub_inv`, `Papers.«arxiv-2209.14241».one_sub_crossRatio`,
  `Papers.«arxiv-2209.14241».crossRatio_perm_a`, `Papers.«arxiv-2209.14241».crossRatio_perm_b`,
  `Papers.«arxiv-2209.14241».crossRatio_perm_c`, `Papers.«arxiv-2209.14241».crossRatio_inv`,
  `Papers.«arxiv-2209.14241».crossRatio_inv_mem_conjugacySet`: negation, inversion,
  difference-of-inverses, anharmonic `S₃`, and reciprocal-point conjugation identities.
- `Papers.«arxiv-2209.14241».crossRatio_inv_eq_of_mem_center`,
  `Papers.«arxiv-2209.14241».crossRatio_inv_eq_of_field`: center and Pappian invariance under
  point inversion.
- `Papers.«arxiv-2209.14241».crossRatio_eq_swap_pairs_iff`,
  `Papers.«arxiv-2209.14241».crossRatio_ne_swap_pairs_iff`,
  `Papers.«arxiv-2209.14241».exists_crossRatio_ne_swap_pairs`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_field`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_mem_center`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_ratio_left_mem_center`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_ratio_right_mem_center`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_mem_centralizer`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_mem_centralizer'`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_mem_centralizer_first`,
  `Papers.«arxiv-2209.14241».crossRatio_swap_pairs_of_mem_centralizer_first'`: necessary and
  sufficient commutation criteria for `crossRatio A B C D = crossRatio B A D C`.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Section 2:
- Theorem 2 (`line 638`): `crossRatio_neg`.
- Theorem 3 (`line 662`): `inv_crossRatio`.
- Theorem 4 (`line 682`): `crossRatio_eq_sub_inv`.
- Theorem 5 (`line 768`): `one_sub_crossRatio`.
- Theorem 6 (`lines 808–810`): `crossRatio_perm_a`, `crossRatio_perm_b`, `crossRatio_perm_c`.
- Theorem 7 (`line 847`): `crossRatio_inv`, `crossRatio_inv_mem_conjugacySet`.
- Corollary 1 (`line 902`) and Corollary 2 (`line 913`): `crossRatio_inv_eq_of_mem_center`,
  `crossRatio_inv_eq_of_field`.
- Theorem 8 (`line 919`) and Corollary 3 (`line 947`): `crossRatio_ne_swap_pairs_iff`,
  `exists_crossRatio_ne_swap_pairs`, `crossRatio_swap_pairs_of_field`.
- Theorem 9 (`lines 968–971`): `crossRatio_swap_pairs_of_mem_center`,
  `crossRatio_swap_pairs_of_ratio_left_mem_center`,
  `crossRatio_swap_pairs_of_ratio_right_mem_center`, `crossRatio_swap_pairs_of_mem_centralizer*`.
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

/-! ### Algebraic identities, symmetries, and commutativity criteria -/

section IdentitiesAndSymmetries

variable {K : Type*} [DivisionRing K]

/-- Negating all four elements preserves `crossRatio`. -/
theorem crossRatio_neg (A B C D : K) :
    crossRatio (-A) (-B) (-C) (-D) = crossRatio A B C D := by
  have h1 : -A - -D = -(A - D) := by noncomm_ring
  have h2 : -B - -D = -(B - D) := by noncomm_ring
  have h3 : -B - -C = -(B - C) := by noncomm_ring
  have h4 : -A - -C = -(A - C) := by noncomm_ring
  rw [crossRatio_def, h1, h2, h3, h4, inv_neg, neg_mul_neg, inv_neg, neg_mul_neg, crossRatio_def]

/-- Inverting a cross-ratio swaps its last two arguments:
`(crossRatio A B C D)⁻¹ = crossRatio A B D C`. -/
theorem inv_crossRatio (A B C D : K) :
    (crossRatio A B C D)⁻¹ = crossRatio A B D C := by
  rw [crossRatio_def, mul_inv_rev, mul_inv_rev, inv_inv, mul_inv_rev, inv_inv, crossRatio_def]

private lemma mul_sub_inv_eq_sub_inv {A B X : K} (hAB : A ≠ B) (hAX : A ≠ X) :
    ((A - X)⁻¹ * (B - X)) * (A - B)⁻¹ = (A - B)⁻¹ - (A - X)⁻¹ := by
  have hsub : B - X = (A - X) - (A - B) := by noncomm_ring
  calc
    ((A - X)⁻¹ * (B - X)) * (A - B)⁻¹
        = ((A - X)⁻¹ * ((A - X) - (A - B))) * (A - B)⁻¹ := by rw [hsub]
    _ = ((A - X)⁻¹ * (A - X) - (A - X)⁻¹ * (A - B)) * (A - B)⁻¹ := by rw [mul_sub]
    _ = (1 - (A - X)⁻¹ * (A - B)) * (A - B)⁻¹ := by
      rw [inv_mul_cancel₀ (sub_ne_zero.mpr hAX)]
    _ = 1 * (A - B)⁻¹ - (A - X)⁻¹ * ((A - B) * (A - B)⁻¹) := by rw [sub_mul, mul_assoc]
    _ = (A - B)⁻¹ - (A - X)⁻¹ := by
      rw [one_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hAB), mul_one]

/-- Difference-of-inverses identity for `crossRatio A B C D` when `A ≠ B`, `A ≠ C`, `A ≠ D`,
and `B ≠ C`. -/
theorem crossRatio_eq_sub_inv {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A B C D = ((A - B)⁻¹ - (A - D)⁻¹) * ((A - B)⁻¹ - (A - C)⁻¹)⁻¹ := by
  have hden : (A - B)⁻¹ - (A - C)⁻¹ ≠ 0 := by
    intro h
    exact hBC (sub_right_inj.mp (inv_injective (sub_eq_zero.mp h)))
  have hmul :
      crossRatio A B C D * ((A - B)⁻¹ - (A - C)⁻¹) = (A - B)⁻¹ - (A - D)⁻¹ := by
    calc
      crossRatio A B C D * ((A - B)⁻¹ - (A - C)⁻¹)
          = (((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C))) *
              (((A - C)⁻¹ * (B - C)) * (A - B)⁻¹) := by
            rw [crossRatio_def, mul_sub_inv_eq_sub_inv hAB hAC]
      _ = ((A - D)⁻¹ * (B - D)) *
            (((B - C)⁻¹ * (A - C)) * ((A - C)⁻¹ * (B - C))) * (A - B)⁻¹ := by
          simp only [mul_assoc]
      _ = ((A - D)⁻¹ * (B - D)) *
            ((B - C)⁻¹ * ((A - C) * (A - C)⁻¹) * (B - C)) * (A - B)⁻¹ := by
          simp only [mul_assoc]
      _ = ((A - D)⁻¹ * (B - D)) * 1 * (A - B)⁻¹ := by
          rw [mul_inv_cancel₀ (sub_ne_zero.mpr hAC), mul_one,
            inv_mul_cancel₀ (sub_ne_zero.mpr hBC)]
      _ = (A - B)⁻¹ - (A - D)⁻¹ := by
          rw [mul_one, mul_sub_inv_eq_sub_inv hAB hAD]
  calc
    crossRatio A B C D
        = (crossRatio A B C D * ((A - B)⁻¹ - (A - C)⁻¹)) *
            ((A - B)⁻¹ - (A - C)⁻¹)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hden, mul_one]
    _ = ((A - B)⁻¹ - (A - D)⁻¹) * ((A - B)⁻¹ - (A - C)⁻¹)⁻¹ := by rw [hmul]

/-- Complement identity `1 - crossRatio A B C D = crossRatio A C B D` when `A ≠ B`, `A ≠ C`,
`A ≠ D`, and `B ≠ C`. -/
theorem one_sub_crossRatio {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    1 - crossRatio A B C D = crossRatio A C B D := by
  let u : K := (A - B)⁻¹ - (A - C)⁻¹
  have hu : u ≠ 0 := by
    intro h
    exact hBC (sub_right_inj.mp (inv_injective (sub_eq_zero.mp h)))
  have hsub : u - ((A - B)⁻¹ - (A - D)⁻¹) = -((A - C)⁻¹ - (A - D)⁻¹) := by
    simp only [u]
    noncomm_ring
  have hneg_u : u = -((A - C)⁻¹ - (A - B)⁻¹) := by
    simp only [u]
    noncomm_ring
  have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  have hsub_mul :
      u * u⁻¹ - ((A - B)⁻¹ - (A - D)⁻¹) * u⁻¹ = (u - ((A - B)⁻¹ - (A - D)⁻¹)) * u⁻¹ :=
    (sub_mul u _ u⁻¹).symm
  calc
    1 - crossRatio A B C D
        = u * u⁻¹ - ((A - B)⁻¹ - (A - D)⁻¹) * u⁻¹ := by
          rw [h1, crossRatio_eq_sub_inv hAB hAC hAD hBC]
    _ = (u - ((A - B)⁻¹ - (A - D)⁻¹)) * u⁻¹ := hsub_mul
    _ = (-((A - C)⁻¹ - (A - D)⁻¹)) * (-((A - C)⁻¹ - (A - B)⁻¹))⁻¹ := by
          rw [hsub, hneg_u]
    _ = ((A - C)⁻¹ - (A - D)⁻¹) * ((A - C)⁻¹ - (A - B)⁻¹)⁻¹ := by
          rw [inv_neg, neg_mul_neg]
    _ = crossRatio A C B D :=
          (crossRatio_eq_sub_inv hAC hAB hAD hBC.symm).symm

/-- Permutation identity `crossRatio A D B C = 1 - (crossRatio A B C D)⁻¹` when `A ≠ B`,
`A ≠ C`, `A ≠ D`, and `B ≠ D`. -/
theorem crossRatio_perm_a {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBD : B ≠ D) :
    crossRatio A D B C = 1 - (crossRatio A B C D)⁻¹ := by
  rw [inv_crossRatio, one_sub_crossRatio hAB hAD hAC hBD]

/-- Permutation identity `crossRatio A C D B = (1 - crossRatio A B C D)⁻¹` when `A ≠ B`,
`A ≠ C`, `A ≠ D`, and `B ≠ C`. -/
theorem crossRatio_perm_b {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A C D B = (1 - crossRatio A B C D)⁻¹ := by
  rw [one_sub_crossRatio hAB hAC hAD hBC, inv_crossRatio]

/-- Permutation identity `crossRatio A D C B = (crossRatio A B C D - 1)⁻¹ * crossRatio A B C D`
for pairwise distinct `A, B, C, D`. -/
theorem crossRatio_perm_c {A B C D : K}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) :
    crossRatio A D C B = (crossRatio A B C D - 1)⁻¹ * crossRatio A B C D := by
  let R : K := crossRatio A B C D
  have hR0 : R ≠ 0 := crossRatio_ne_zero hAC hAD hBC hBD
  have hR1 : R ≠ 1 := crossRatio_ne_one hAB hAC hAD hCD
  have hR1' : R - 1 ≠ 0 := sub_ne_zero.mpr hR1
  have hinv : (1 - R⁻¹)⁻¹ = (R - 1)⁻¹ * R := by
    refine inv_eq_of_mul_eq_one_left ?_
    calc
      ((R - 1)⁻¹ * R) * (1 - R⁻¹)
          = (R - 1)⁻¹ * (R * (1 - R⁻¹)) := mul_assoc _ _ _
      _ = (R - 1)⁻¹ * (R * 1 - R * R⁻¹) := by rw [mul_sub]
      _ = (R - 1)⁻¹ * (R - 1) := by rw [mul_one, mul_inv_cancel₀ hR0]
      _ = 1 := inv_mul_cancel₀ hR1'
  calc
    crossRatio A D C B = (crossRatio A D B C)⁻¹ := (inv_crossRatio A D B C).symm
    _ = (1 - R⁻¹)⁻¹ := by rw [crossRatio_perm_a hAB hAC hAD hBD]
    _ = (R - 1)⁻¹ * R := hinv

private lemma inv_sub_inv_self {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) :
    X⁻¹ - Y⁻¹ = Y⁻¹ * (Y - X) * X⁻¹ := by
  calc
    X⁻¹ - Y⁻¹ = 1 * X⁻¹ - Y⁻¹ * 1 := by noncomm_ring
    _ = (Y⁻¹ * Y) * X⁻¹ - Y⁻¹ * (X * X⁻¹) := by rw [inv_mul_cancel₀ hY, mul_inv_cancel₀ hX]
    _ = Y⁻¹ * (Y - X) * X⁻¹ := by noncomm_ring

private lemma inv_inv_sub_inv_self {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : X ≠ Y) :
    (X⁻¹ - Y⁻¹)⁻¹ = X * (Y - X)⁻¹ * Y := by
  have hYX : Y - X ≠ 0 := sub_ne_zero.mpr hXY.symm
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    (X⁻¹ - Y⁻¹) * (X * (Y - X)⁻¹ * Y)
        = (Y⁻¹ * (Y - X) * X⁻¹) * (X * (Y - X)⁻¹ * Y) := by rw [inv_sub_inv_self hX hY]
    _ = Y⁻¹ * (Y - X) * (X⁻¹ * X) * (Y - X)⁻¹ * Y := by simp only [mul_assoc]
    _ = Y⁻¹ * ((Y - X) * (Y - X)⁻¹) * Y := by
      rw [inv_mul_cancel₀ hX, mul_one, mul_assoc Y⁻¹ (Y - X) (Y - X)⁻¹]
    _ = Y⁻¹ * 1 * Y := by rw [mul_inv_cancel₀ hYX]
    _ = 1 := by rw [mul_one, inv_mul_cancel₀ hY]

/-- For nonzero `A, B, C, D` with `A ≠ D` and `B ≠ C`, the cross-ratio of their inverses is
conjugate to `crossRatio A B C D` by `A`:
`crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = A * crossRatio A B C D * A⁻¹`. -/
theorem crossRatio_inv {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = A * crossRatio A B C D * A⁻¹ := by
  have h1 : (A⁻¹ - D⁻¹)⁻¹ * (B⁻¹ - D⁻¹) = A * ((A - D)⁻¹ * (B - D)) * B⁻¹ := by
    have hneg : (D - A)⁻¹ * (D - B) = (A - D)⁻¹ * (B - D) := by
      rw [← neg_sub A D, ← neg_sub B D, inv_neg, neg_mul_neg]
    calc
      (A⁻¹ - D⁻¹)⁻¹ * (B⁻¹ - D⁻¹)
          = (A * (D - A)⁻¹ * D) * (D⁻¹ * (D - B) * B⁻¹) := by
            rw [inv_inv_sub_inv_self hA hD hAD, inv_sub_inv_self hB hD]
      _ = A * (D - A)⁻¹ * (D * D⁻¹) * (D - B) * B⁻¹ := by simp only [mul_assoc]
      _ = A * ((D - A)⁻¹ * (D - B)) * B⁻¹ := by
          rw [mul_inv_cancel₀ hD, mul_one, mul_assoc A (D - A)⁻¹ (D - B)]
      _ = A * ((A - D)⁻¹ * (B - D)) * B⁻¹ := by rw [hneg]
  have h2 : (B⁻¹ - C⁻¹)⁻¹ * (A⁻¹ - C⁻¹) = B * ((B - C)⁻¹ * (A - C)) * A⁻¹ := by
    have hneg : (C - B)⁻¹ * (C - A) = (B - C)⁻¹ * (A - C) := by
      rw [← neg_sub B C, ← neg_sub A C, inv_neg, neg_mul_neg]
    calc
      (B⁻¹ - C⁻¹)⁻¹ * (A⁻¹ - C⁻¹)
          = (B * (C - B)⁻¹ * C) * (C⁻¹ * (C - A) * A⁻¹) := by
            rw [inv_inv_sub_inv_self hB hC hBC, inv_sub_inv_self hA hC]
      _ = B * (C - B)⁻¹ * (C * C⁻¹) * (C - A) * A⁻¹ := by simp only [mul_assoc]
      _ = B * ((C - B)⁻¹ * (C - A)) * A⁻¹ := by
          rw [mul_inv_cancel₀ hC, mul_one, mul_assoc B (C - B)⁻¹ (C - A)]
      _ = B * ((B - C)⁻¹ * (A - C)) * A⁻¹ := by rw [hneg]
  calc
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹
        = ((A⁻¹ - D⁻¹)⁻¹ * (B⁻¹ - D⁻¹)) * ((B⁻¹ - C⁻¹)⁻¹ * (A⁻¹ - C⁻¹)) := rfl
    _ = (A * ((A - D)⁻¹ * (B - D)) * B⁻¹) * (B * ((B - C)⁻¹ * (A - C)) * A⁻¹) := by
          rw [h1, h2]
    _ = A * ((A - D)⁻¹ * (B - D)) * (B⁻¹ * B) * ((B - C)⁻¹ * (A - C)) * A⁻¹ := by
          simp only [mul_assoc]
    _ = A * (((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C))) * A⁻¹ := by
          rw [inv_mul_cancel₀ hB, mul_one]
          simp only [mul_assoc]
    _ = A * crossRatio A B C D * A⁻¹ := rfl

/-- For nonzero `A, B, C, D` with `A ≠ D` and `B ≠ C`, the cross-ratio of their inverses
lies in the conjugacy class `conjugacySet (crossRatio A B C D)`. -/
theorem crossRatio_inv_mem_conjugacySet {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ ∈ conjugacySet (crossRatio A B C D) :=
  ⟨A⁻¹, inv_ne_zero hA, by simp [crossRatio_inv hA hB hC hD hAD hBC]⟩

/-- When `A` lies in the center `Subfield.center K`, inversion of all four points with `A ≠ D`
and `B ≠ C` leaves `crossRatio` invariant. -/
theorem crossRatio_inv_eq_of_mem_center {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) (hBC : B ≠ C)
    (hA_center : A ∈ Subfield.center K) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = crossRatio A B C D := by
  rw [crossRatio_inv hA hB hC hD hAD hBC, (mem_center_iff.mp hA_center _).symm,
    mul_assoc, mul_inv_cancel₀ hA, mul_one]

/-- Pair-swapping symmetry `crossRatio A B C D = crossRatio B A D C` holds if and only if
`threePointRatio A B C` and `threePointRatio B A D` commute. -/
theorem crossRatio_eq_swap_pairs_iff (A B C D : K) :
    crossRatio A B C D = crossRatio B A D C ↔
      Commute (threePointRatio A B C) (threePointRatio B A D) := by
  rw [crossRatio_eq_mul_threePointRatio, crossRatio_eq_mul_threePointRatio, Commute, SemiconjBy,
    eq_comm]

/-- Pair-swapping inequality `crossRatio A B C D ≠ crossRatio B A D C` holds if and only if
`threePointRatio A B C` and `threePointRatio B A D` do not commute. -/
theorem crossRatio_ne_swap_pairs_iff (A B C D : K) :
    crossRatio A B C D ≠ crossRatio B A D C ↔
      ¬ Commute (threePointRatio A B C) (threePointRatio B A D) :=
  not_congr (crossRatio_eq_swap_pairs_iff A B C D)

/-- In any noncommutative division ring `K`, there exist four pairwise distinct elements
`A, B, C, D : K` with `crossRatio A B C D ≠ crossRatio B A D C`. -/
theorem exists_crossRatio_ne_swap_pairs (hnc : ∃ x y : K, x * y ≠ y * x) :
    ∃ A B C D : K, List.Pairwise (· ≠ ·) [A, B, C, D] ∧
      crossRatio A B C D ≠ crossRatio B A D C := by
  obtain ⟨x, y, hxy⟩ := hnc
  have hx0 : x ≠ 0 := fun h ↦ hxy (by simp [h])
  have hx1 : x ≠ 1 := fun h ↦ hxy (by simp [h])
  have hy0 : y ≠ 0 := fun h ↦ hxy (by simp [h])
  have hy1 : y ≠ 1 := fun h ↦ hxy (by simp [h])
  have hx_inv : 1 - x⁻¹ ≠ 0 := by
    intro h
    apply hx1
    have h1 : x⁻¹ = 1 := (sub_eq_zero.mp h).symm
    calc
      x = x * 1 := (mul_one x).symm
      _ = x * x⁻¹ := by rw [h1]
      _ = 1 := mul_inv_cancel₀ hx0
  have hy_sub : 1 - y ≠ 0 := sub_ne_zero.mpr hy1.symm
  let C : K := (1 - x⁻¹)⁻¹
  let D : K := (1 - y)⁻¹
  have hC0 : C ≠ 0 := inv_ne_zero hx_inv
  have hC1 : C ≠ 1 := by
    intro h
    have h1 : 1 - x⁻¹ = 1 := inv_injective (h.trans inv_one.symm)
    exact inv_ne_zero hx0 (sub_eq_self.mp h1)
  have hD0 : D ≠ 0 := inv_ne_zero hy_sub
  have hD1 : D ≠ 1 := by
    intro h
    have h1 : 1 - y = 1 := inv_injective (h.trans inv_one.symm)
    exact hy0 (sub_eq_self.mp h1)
  have hCD : C ≠ D := by
    intro h
    have h1 : 1 - x⁻¹ = 1 - y := inv_injective h
    have h2 : x⁻¹ = y := sub_right_inj.mp h1
    apply hxy
    calc
      x * y = x * x⁻¹ := by rw [h2]
      _ = 1 := mul_inv_cancel₀ hx0
      _ = x⁻¹ * x := (inv_mul_cancel₀ hx0).symm
      _ = y * x := by rw [h2]
  have hrC : threePointRatio 0 1 C = x := by
    have hswap : threePointRatio 1 0 C = x⁻¹ := by
      calc
        threePointRatio 1 0 C = (0 - C)⁻¹ * (1 - C) := rfl
        _ = (-C)⁻¹ * (1 - C) := by rw [zero_sub]
        _ = -(C⁻¹ * (1 - C)) := by rw [inv_neg, neg_mul]
        _ = -(C⁻¹ - C⁻¹ * C) := by rw [mul_sub, mul_one]
        _ = 1 - C⁻¹ := by rw [inv_mul_cancel₀ hC0, neg_sub]
        _ = 1 - (1 - x⁻¹) := by simp only [C, inv_inv]
        _ = x⁻¹ := sub_sub_cancel 1 x⁻¹
    rw [← inv_inv (threePointRatio 0 1 C), inv_threePointRatio, hswap, inv_inv]
  have hrD : threePointRatio 1 0 D = y := by
    calc
      threePointRatio 1 0 D = (0 - D)⁻¹ * (1 - D) := rfl
      _ = (-D)⁻¹ * (1 - D) := by rw [zero_sub]
      _ = -(D⁻¹ * (1 - D)) := by rw [inv_neg, neg_mul]
      _ = -(D⁻¹ - D⁻¹ * D) := by rw [mul_sub, mul_one]
      _ = 1 - D⁻¹ := by rw [inv_mul_cancel₀ hD0, neg_sub]
      _ = 1 - (1 - y) := by simp only [D, inv_inv]
      _ = y := sub_sub_cancel 1 y
  refine ⟨0, 1, C, D, ?_, ?_⟩
  · simp [zero_ne_one, hC0.symm, hD0.symm, hC1.symm, hD1.symm, hCD]
  · rw [crossRatio_ne_swap_pairs_iff, hrC, hrD]
    exact hxy

/-- If `A, B, C, D` all lie in the center `Subfield.center K`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_mem_center {A B C D : K}
    (hA : A ∈ Subfield.center K) (hB : B ∈ Subfield.center K)
    (hC : C ∈ Subfield.center K) (hD : D ∈ Subfield.center K) :
    crossRatio A B C D = crossRatio B A D C := by
  have hABC : threePointRatio A B C ∈ Subfield.center K :=
    mul_mem_center (inv_mem_center (sub_mem_center hB hC)) (sub_mem_center hA hC)
  have hBAD : threePointRatio B A D ∈ Subfield.center K :=
    mul_mem_center (inv_mem_center (sub_mem_center hA hD)) (sub_mem_center hB hD)
  exact (crossRatio_eq_swap_pairs_iff A B C D).mpr (center_comm_of_mem hABC hBAD)

/-- If `threePointRatio A B C ∈ Subfield.center K`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_ratio_left_mem_center {A B C D : K}
    (h : threePointRatio A B C ∈ Subfield.center K) :
    crossRatio A B C D = crossRatio B A D C :=
  (crossRatio_eq_swap_pairs_iff A B C D).mpr ((mem_center_iff.mp h _).symm)

/-- If `threePointRatio B A D ∈ Subfield.center K`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_ratio_right_mem_center {A B C D : K}
    (h : threePointRatio B A D ∈ Subfield.center K) :
    crossRatio A B C D = crossRatio B A D C :=
  (crossRatio_eq_swap_pairs_iff A B C D).mpr (mem_center_iff.mp h _)

/-- If `threePointRatio B A D` lies in the centralizer of `threePointRatio A B C`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_mem_centralizer {A B C D : K}
    (h : threePointRatio B A D ∈ Subfield.centralizer ({threePointRatio A B C} : Set K)) :
    crossRatio A B C D = crossRatio B A D C :=
  (crossRatio_eq_swap_pairs_iff A B C D).mpr (mem_centralizer_singleton_iff.mp h)

/-- If `threePointRatio A B C` lies in the centralizer of `threePointRatio B A D`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_mem_centralizer' {A B C D : K}
    (h : threePointRatio A B C ∈ Subfield.centralizer ({threePointRatio B A D} : Set K)) :
    crossRatio A B C D = crossRatio B A D C :=
  (crossRatio_eq_swap_pairs_iff A B C D).mpr (mem_centralizer_singleton_iff.mp h).symm

/-- If `threePointRatio A B D` lies in the centralizer of `threePointRatio A B C`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_mem_centralizer_first {A B C D : K}
    (h : threePointRatio A B D ∈ Subfield.centralizer ({threePointRatio A B C} : Set K)) :
    crossRatio A B C D = crossRatio B A D C := by
  apply crossRatio_swap_pairs_of_mem_centralizer
  rw [← inv_threePointRatio A B D]
  exact (Subfield.centralizer ({threePointRatio A B C} : Set K)).inv_mem h

/-- If `threePointRatio A B C` lies in the centralizer of `threePointRatio A B D`, then
`crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_mem_centralizer_first' {A B C D : K}
    (h : threePointRatio A B C ∈ Subfield.centralizer ({threePointRatio A B D} : Set K)) :
    crossRatio A B C D = crossRatio B A D C := by
  apply crossRatio_swap_pairs_of_mem_centralizer_first
  rw [mem_centralizer_singleton_iff] at h ⊢
  exact h.symm

end IdentitiesAndSymmetries

section PappianCorollaries

variable {K : Type*} [Field K]

/-- In a commutative field `K` (Pappian plane), inverting four nonzero points with `A ≠ D` and
`B ≠ C` preserves `crossRatio`. -/
theorem crossRatio_inv_eq_of_field {A B C D : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = crossRatio A B C D := by
  have hmul : A * crossRatio A B C D * A⁻¹ = crossRatio A B C D * (A * A⁻¹) := by ring
  rw [crossRatio_inv hA hB hC hD hAD hBC, hmul, mul_inv_cancel₀ hA, mul_one]

/-- In a commutative field `K` (Pappian plane), swapping the two pairs of points preserves
`crossRatio`: `crossRatio A B C D = crossRatio B A D C`. -/
theorem crossRatio_swap_pairs_of_field (A B C D : K) :
    crossRatio A B C D = crossRatio B A D C :=
  (crossRatio_eq_swap_pairs_iff A B C D).mpr (Commute.all _ _)

end PappianCorollaries

end Papers.arxiv_2209_14241
