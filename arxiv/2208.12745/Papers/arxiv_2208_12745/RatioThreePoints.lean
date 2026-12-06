module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Advances in
   the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field",
   arXiv:2208.12745 (v1), https://arxiv.org/abs/2208.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Papers.arxiv_2208_12745.Defs

import Mathlib.Tactic.NoncommRing

/-!
# Ratio of Three Points in a Skew Field (`arXiv:2208.12745v1`, Section 3.2)

Formalizes every theorem, property, remark, corollary, line-equation analysis, characteristic `2`
vs `≠ 2` midpoint characterization, bijection, and sub-skew-field construction of Section 3.2 of
Zaka and Peters (`arXiv:2208.12745v1`, `Paper.1.Ratio.22.August.2022.tex`, L574–1155) for
`ratio3 A B C = (B - C)⁻¹ * (A - C)` over `[DivisionRing K]`, together with standard Lean axioms
counterexamples and sharp repairs for the local source discrepancies in Theorem 13(2) (L719), the
simultaneous line equation at L806, and Theorem 17 (L1065).

## Main declarations

- Uniqueness, Lüneburg equation, and noncommutativity:
  `Papers.arxiv_2208_12745.ratio3_eq_iff`,
  `Papers.arxiv_2208_12745.ratio3_luneburg_iff`,
  `Papers.arxiv_2208_12745.ratio3_unique`,
  `Papers.arxiv_2208_12745.quaternion_ratio3_ne_right`.
- Core identities and Properties 2:
  `Papers.arxiv_2208_12745.ratio3_neg`, `Papers.arxiv_2208_12745.ratio3_inv`,
  `Papers.arxiv_2208_12745.ratio3_eq_one_of_eq`,
  `Papers.arxiv_2208_12745.ratio3_eq_zero_of_eq`,
  `Papers.arxiv_2208_12745.ratio3_zero_denom_impossible`,
  `Papers.arxiv_2208_12745.ratio3_luneburg_eq_right`,
  `Papers.arxiv_2208_12745.ratio3_eq_left_ne_counterexample`,
  `Papers.arxiv_2208_12745.ratio3_luneburg_eq_left`.
- Inverses and Pappian corollary:
  `Papers.arxiv_2208_12745.ratio3_inverses`,
  `Papers.arxiv_2208_12745.ratio3_inverses_pappian`.
- Line equation `r_{BC}(X) = M * X + N` and midpoint/characteristic analysis:
  `Papers.arxiv_2208_12745.ratio3Map_eq_linear`,
  `Papers.arxiv_2208_12745.ratio3Map_coeffs_unique`,
  `Papers.arxiv_2208_12745.ratio3Map_same_linear_forces_eq`,
  `Papers.arxiv_2208_12745.ratio3Map_same_linear_counterexample`,
  `Papers.arxiv_2208_12745.ratio3Map_eval_midpoint_char`.
- Ratio map and sub-skew-field `R₃`: `Papers.arxiv_2208_12745.ratio3Map_bijective`,
  `Papers.arxiv_2208_12745.ratio3AddSubgroup`,
  `Papers.arxiv_2208_12745.ratio3Set_not_mulGroup`,
  `Papers.arxiv_2208_12745.ratio3Map_mul_swap_inv`,
  `Papers.arxiv_2208_12745.ratio3Subfield`,
  `Papers.arxiv_2208_12745.ratio3Subfield_eq_top`.

## Source correspondence

- `Paper.1.Ratio.22.August.2022.tex` Section 3.2 (L574–1155).

## Formalization Notes

Local discrepancies disproved and repaired under standard Lean axioms:
1. Theorem 13(2) (L719) claims `A = C → A = C = B` unconditionally; when `A = C = 0`, `B = 1`,
   and `R = 0`, `(B - C) * R = A - C` holds (`ratio3 A B C = 0`) yet `A ≠ B`
   (`ratio3_eq_left_ne_counterexample`). The sharp repair adds `R ≠ 0` (`ratio3_luneburg_eq_left`).
2. Line L760 in the proof of Theorem 14 (L727) misprints `r(B, A; C)` for `r(A, B; C)`.
3. Line L806 writes `r_{CA}(X) = M · X + N` and `r_{CB}(X) = M · X + N` identically in `X`,
   which forces `A = B` whenever `C ≠ A, B` (`ratio3Map_same_linear_forces_eq`,
   `ratio3Map_same_linear_counterexample`). The subsequent derivation (L810–884) actually uses
   pointwise evaluation at `X = B` and `X = A`, where `M = (C - B)⁻¹ + (C - A)⁻¹` and
   `M = 0 ↔ (2 : K) ≠ 0 ∧ C + C = A + B` with `N = 2` (`ratio3Map_eval_midpoint_char`).
4. Proof L1022/1028/1053 of Theorem 16 misprints `B⁻¹(X - C)` for `(B - C)⁻¹(X - C)` and
   `r_B(2C - X)` for `r_{BC}(2C - X)`.
5. Theorem 17 (L1065) asserts `R₃ = {r_{BC}(X) | X ∈ K}` is a multiplicative group, which fails
   at `0 = r_{BC}(C) ∈ R₃`; removing `0` yields a multiplicative group `R₃ \ {0}` with unit
   `r_{BC}(B) = 1` and inverse `(r_{BC}(X))⁻¹ = r_{XC}(B)` (`ratio3Set_not_mulGroup`,
   `ratio3Map_mul_swap_inv`).
-/

public section

namespace Papers.arxiv_2208_12745

section UniquenessAndProperties

/-- Equation form of `ratio3` (L598, L630):
when `B ≠ C`, `ratio3 A B C = R ↔ A = (B - C) * R + C`. -/
theorem ratio3_eq_iff {K : Type*} [DivisionRing K] {A B C R : K} (hBC : B ≠ C) :
    ratio3 A B C = R ↔ A = (B - C) * R + C := by
  have hne : B - C ≠ 0 := sub_ne_zero.mpr hBC
  rw [ratio3_def]
  constructor
  · intro h
    calc A = (B - C) * ((B - C)⁻¹ * (A - C)) + C := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, sub_add_cancel]
      _ = (B - C) * R + C := by rw [h]
  · rintro rfl
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Lüneburg ratio equation (L703): `A - C = (B - C) * R ↔ A = B * R + C * (1 - R)`. -/
theorem ratio3_luneburg_iff {K : Type*} [DivisionRing K] (A B C R : K) :
    (B - C) * R = A - C ↔ A = B * R + C * (1 - R) := by
  constructor
  · intro h
    calc A = (A - C) + C := (sub_add_cancel A C).symm
      _ = (B - C) * R + C := by rw [h]
      _ = B * R + C * (1 - R) := by noncomm_ring
  · intro h
    rw [h]
    noncomm_ring

/-- Uniqueness (L630): given `R` and `B ≠ C`, there is a unique `A` with `ratio3 A B C = R`. -/
theorem ratio3_unique {K : Type*} [DivisionRing K] {B C R : K} (hBC : B ≠ C) :
    ∃! A : K, ratio3 A B C = R :=
  ⟨(B - C) * R + C, (ratio3_eq_iff hBC).mpr rfl, fun _ hA ↦ (ratio3_eq_iff hBC).mp hA⟩

/-- Remark (L617): in a noncommutative skew field (`Quaternion ℝ`), `ratio3 A B C` differs in
general from `(A - C) * (B - C)⁻¹`. -/
theorem quaternion_ratio3_ne_right :
    ∃ A B C : Quaternion ℝ, B ≠ C ∧ ratio3 A B C ≠ (A - C) * (B - C)⁻¹ := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  refine ⟨qi, qj, 0, ?_, ?_⟩
  · intro h
    have him := congrArg QuaternionAlgebra.imJ h
    norm_num [qj] at him
  · have hqj_inv : qj⁻¹ = -qj :=
      inv_eq_of_mul_eq_one_right (by ext <;> norm_num [qj])
    rw [ratio3_def]
    simp only [sub_zero]
    rw [hqj_inv]
    intro h
    have hk := congrArg QuaternionAlgebra.imK h
    norm_num [qi, qj] at hk

/-- Theorem 10 (L632): for `B ≠ C`, `ratio3 (-A) (-B) (-C) = ratio3 A B C`. -/
theorem ratio3_neg {K : Type*} [DivisionRing K] (A B C : K) (_hBC : B ≠ C) :
    ratio3 (-A) (-B) (-C) = ratio3 A B C := by
  rw [ratio3_def, ratio3_def]
  have h1 : -B - -C = -(B - C) := by noncomm_ring
  have h2 : -A - -C = -(A - C) := by noncomm_ring
  rw [h1, h2, inv_neg, neg_mul_neg]

/-- Theorem 11 (L653): if `A ≠ C` and `B ≠ C`, then
`(ratio3 A B C)⁻¹ = ratio3 B A C`. -/
theorem ratio3_inv {K : Type*} [DivisionRing K] {A B C : K} (_hAC : A ≠ C) (_hBC : B ≠ C) :
    (ratio3 A B C)⁻¹ = ratio3 B A C := by
  rw [ratio3_def, ratio3_def, mul_inv_rev, inv_inv]

/-- Properties 2 (L674–687) and Theorem 12 (L695): if `A = B` and `C ≠ A`,
then `ratio3 A B C = 1`. -/
theorem ratio3_eq_one_of_eq {K : Type*} [DivisionRing K] {A B C : K}
    (hAB : A = B) (hCA : C ≠ A) : ratio3 A B C = 1 := by
  subst hAB
  rw [ratio3_def, inv_mul_cancel₀ (sub_ne_zero.mpr hCA.symm)]

/-- Properties 2 (L688): if `A = C` and `B ≠ C`, then `ratio3 A B C = 0`. -/
theorem ratio3_eq_zero_of_eq {K : Type*} [DivisionRing K] {A B C : K}
    (hAC : A = C) (_hBC : B ≠ C) : ratio3 A B C = 0 := by
  subst hAC
  rw [ratio3_def, sub_self, mul_zero]

/-- Properties 2 (L689): if `B = C` and `A ≠ C`, then `(B - C) * R = A - C`
has no solution (the formal "infinite point"). -/
theorem ratio3_zero_denom_impossible {K : Type*} [DivisionRing K] {A B C : K}
    (hBC : B = C) (hAC : A ≠ C) : ¬ ∃ R : K, (B - C) * R = A - C := by
  rintro ⟨R, hR⟩
  rw [hBC, sub_self, zero_mul] at hR
  exact hAC (sub_eq_zero.mp hR.symm)

/-- Theorem 13(1) (L719): if `(B - C) * R = A - C` (equivalently Lüneburg's
`A = B * R + C * (1 - R)`) and `B = C`, then `B = C ∧ C = A`. -/
theorem ratio3_luneburg_eq_right {K : Type*} [DivisionRing K] {A B C R : K}
    (hR : (B - C) * R = A - C) (hBC : B = C) : B = C ∧ C = A := by
  subst hBC
  rw [sub_self, zero_mul] at hR
  exact ⟨rfl, (sub_eq_zero.mp hR.symm).symm⟩

/-- Counterexample to Theorem 13(2) (L719): `A = C = 0`, `B = 1`, `R = 0` satisfy `A = C` and
`ratio3 A B C = R` (as well as `(B - C) * R = A - C`), yet `A ≠ B`. -/
theorem ratio3_eq_left_ne_counterexample :
    ∃ A B C R : ℝ, A = C ∧ (B - C) * R = A - C ∧ ratio3 A B C = R ∧ A ≠ B :=
  ⟨0, 1, 0, 0, rfl, by norm_num, by norm_num [ratio3_def], by norm_num⟩

/-- Sharp repair of Theorem 13(2) (L719): if `(B - C) * R = A - C`, `A = C`, and `R ≠ 0`, then
`A = C ∧ C = B`. -/
theorem ratio3_luneburg_eq_left {K : Type*} [DivisionRing K] {A B C R : K}
    (hR : (B - C) * R = A - C) (hAC : A = C) (hR0 : R ≠ 0) : A = C ∧ C = B := by
  subst hAC
  rw [sub_self] at hR
  rcases mul_eq_zero.mp hR with hBC | h0
  · exact ⟨rfl, (sub_eq_zero.mp hBC).symm⟩
  · exact False.elim (hR0 h0)

/-- Translation invariance (Section 3 introduction): for `B ≠ C`,
`ratio3 (A + T) (B + T) (C + T) = ratio3 A B C`. -/
theorem ratio3_add_right_invariant {K : Type*} [DivisionRing K] (A B C T : K) (_hBC : B ≠ C) :
    ratio3 (A + T) (B + T) (C + T) = ratio3 A B C := by
  rw [ratio3_def, ratio3_def, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Left-dilation invariance (Section 3 introduction): for `k ≠ 0` and `B ≠ C`,
`ratio3 (k * A) (k * B) (k * C) = ratio3 A B C`. -/
theorem ratio3_left_mul_invariant {K : Type*} [DivisionRing K] {k : K} (hk : k ≠ 0)
    (A B C : K) (_hBC : B ≠ C) :
    ratio3 (k * A) (k * B) (k * C) = ratio3 A B C := by
  rw [ratio3_def, ratio3_def, ← mul_sub k B C, ← mul_sub k A C, mul_inv_rev, mul_assoc,
    ← mul_assoc k⁻¹ k (A - C), inv_mul_cancel₀ hk, one_mul]

end UniquenessAndProperties

section RatioInversesAndLineEquation

private lemma inv_sub_inv_skew {K : Type*} [DivisionRing K] {X Y : K} (hX : X ≠ 0) (hY : Y ≠ 0) :
    X⁻¹ - Y⁻¹ = Y⁻¹ * (Y - X) * X⁻¹ := by
  rw [mul_sub, sub_mul, inv_mul_cancel₀ hY, one_mul, mul_assoc, mul_inv_cancel₀ hX, mul_one]

/-- Theorem 14 (L727): for nonzero `A, B, C : K` with `A ≠ C` and `B ≠ C`,
`ratio3 A⁻¹ B⁻¹ C⁻¹ = B * ratio3 A B C * A⁻¹`. -/
theorem ratio3_inverses {K : Type*} [DivisionRing K] {A B C : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (_hAC : A ≠ C) (hBC : B ≠ C) :
    ratio3 A⁻¹ B⁻¹ C⁻¹ = B * ratio3 A B C * A⁻¹ := by
  rw [ratio3_def, inv_sub_inv_skew hB hC, inv_sub_inv_skew hA hC]
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
  calc B * ((C - B)⁻¹ * C) * (C⁻¹ * (C - A) * A⁻¹)
      = B * (C - B)⁻¹ * (C * C⁻¹) * (C - A) * A⁻¹ := by noncomm_ring
    _ = B * (C - B)⁻¹ * 1 * (C - A) * A⁻¹ := by rw [mul_inv_cancel₀ hC]
    _ = B * ((C - B)⁻¹ * (C - A)) * A⁻¹ := by noncomm_ring
    _ = B * ratio3 (-A) (-B) (-C) * A⁻¹ := by
        rw [ratio3_def]
        have h1 : -B - -C = C - B := by noncomm_ring
        have h2 : -A - -C = C - A := by noncomm_ring
        rw [h1, h2]
    _ = B * ratio3 A B C * A⁻¹ := by rw [ratio3_neg A B C hBC]

/-- Corollary 1 (L766, Pappian case): when `K` is a commutative field,
`ratio3 A⁻¹ B⁻¹ C⁻¹ = ratio3 A B C * ratio3 B A 0`. -/
theorem ratio3_inverses_pappian {K : Type*} [Field K] {A B C : K}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hAC : A ≠ C) (hBC : B ≠ C) :
    ratio3 A⁻¹ B⁻¹ C⁻¹ = ratio3 A B C * ratio3 B A 0 := by
  rw [ratio3_inverses hA hB hC hAC hBC, ratio3_def, ratio3_def, sub_zero, sub_zero]
  ring

/-- Linear-equation representation (L793–795): for `B ≠ C`,
`ratio3Map B C X = (B - C)⁻¹ * X + (-(B - C)⁻¹ * C)`. -/
theorem ratio3Map_eq_linear {K : Type*} [DivisionRing K] {B C : K} (_hBC : B ≠ C) (X : K) :
    ratio3Map B C X = (B - C)⁻¹ * X + (-(B - C)⁻¹ * C) := by
  rw [ratio3Map_apply, ratio3_def]
  noncomm_ring

/-- Endpoint evaluations (L787–788): for `B ≠ C`, `r_{BC}(C) = 0` and `r_{BC}(B) = 1`. -/
theorem ratio3Map_at_endpoints {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    ratio3Map B C C = 0 ∧ ratio3Map B C B = 1 :=
  ⟨by rw [ratio3Map_apply]; exact ratio3_eq_zero_of_eq rfl hBC,
   by rw [ratio3Map_apply]; exact ratio3_eq_one_of_eq rfl hBC.symm⟩

/-- Uniqueness of line coefficients `M` and `N` (L888–924): if `B ≠ C` and
`∀ X, ratio3Map B C X = M * X + N`, then `M = (B - C)⁻¹` and `N = -(B - C)⁻¹ * C`. -/
theorem ratio3Map_coeffs_unique {K : Type*} [DivisionRing K] {B C M N : K} (hBC : B ≠ C)
    (h : ∀ X : K, ratio3Map B C X = M * X + N) :
    M = (B - C)⁻¹ ∧ N = -(B - C)⁻¹ * C := by
  have h0 := h 0
  rw [ratio3Map_eq_linear hBC, mul_zero, mul_zero, zero_add, zero_add] at h0
  have h1 := h 1
  rw [ratio3Map_eq_linear hBC, mul_one, mul_one, ← h0] at h1
  exact ⟨(add_right_cancel h1).symm, h0.symm⟩

/-- Disproof of L806: assuming `r_{CA}(X) = M * X + N` and `r_{CB}(X) = M * X + N` hold
for all `X : K` simultaneously forces `A = B` whenever `C ≠ A` and `C ≠ B`. -/
theorem ratio3Map_same_linear_forces_eq {K : Type*} [DivisionRing K] {A B C M N : K}
    (hCA : C ≠ A) (hCB : C ≠ B)
    (hA : ∀ X : K, ratio3Map C A X = M * X + N)
    (hB : ∀ X : K, ratio3Map C B X = M * X + N) :
    A = B := by
  have h1 := (ratio3Map_coeffs_unique hCA hA).1
  have h2 := (ratio3Map_coeffs_unique hCB hB).1
  have heq : C - A = C - B := inv_injective (h1.symm.trans h2)
  exact sub_right_inj.mp heq

/-- Concrete counterexample to L806 over `ℝ`: for `A = 0, B = 1, C = 2`, no `(M, N)` makes
`r_{CA}(X) = M * X + N` and `r_{CB}(X) = M * X + N` agree for all `X`. -/
theorem ratio3Map_same_linear_counterexample :
    ¬ ∃ M N : ℝ,
      (∀ X : ℝ, ratio3Map 2 0 X = M * X + N) ∧ (∀ X : ℝ, ratio3Map 2 1 X = M * X + N) := by
  rintro ⟨M, N, hA, hB⟩
  have heq := ratio3Map_same_linear_forces_eq (show (2 : ℝ) ≠ 0 by norm_num)
    (show (2 : ℝ) ≠ 1 by norm_num) hA hB
  norm_num at heq

/-- Faithful midpoint and characteristic analysis (L810–884):
when `r_{CA}(B) = M * B + N` and `r_{CB}(A) = M * A + N` with `A ≠ B`, `C ≠ A`, and `C ≠ B`,
one has `M = (C - B)⁻¹ + (C - A)⁻¹`, `M = 0 ↔ (2 : K) ≠ 0 ∧ C + C = A + B` (`C` is the
midpoint of `A` and `B` in characteristic `≠ 2`), and in that `M = 0` case, `N = 2`. -/
theorem ratio3Map_eval_midpoint_char {K : Type*} [DivisionRing K] {A B C M N : K}
    (hAB : A ≠ B) (hCA : C ≠ A) (hCB : C ≠ B)
    (hB : ratio3Map C A B = M * B + N)
    (hA : ratio3Map C B A = M * A + N) :
    M = (C - B)⁻¹ + (C - A)⁻¹ ∧
      (M = 0 ↔ (2 : K) ≠ 0 ∧ C + C = A + B) ∧
      (M = 0 → N = 2) := by
  have hdiff : ratio3Map C B A - ratio3Map C A B = (M * A + N) - (M * B + N) := by
    rw [hA, hB]
  have hlhs : ratio3Map C B A - ratio3Map C A B = ((C - B)⁻¹ + (C - A)⁻¹) * (A - B) := by
    rw [ratio3Map_apply, ratio3Map_apply, ratio3_def, ratio3_def]
    noncomm_ring
  have hrhs : M * A + N - (M * B + N) = M * (A - B) := by noncomm_ring
  rw [hlhs, hrhs] at hdiff
  have hM : M = (C - B)⁻¹ + (C - A)⁻¹ :=
    (mul_left_inj' (sub_ne_zero.mpr hAB)).mp hdiff.symm
  refine ⟨hM, ?_, ?_⟩
  · rw [hM]
    have hinv_sum : (C - B)⁻¹ + (C - A)⁻¹ = 0 ↔ C + C = A + B := by
      have hneB : C - B ≠ 0 := sub_ne_zero.mpr hCB
      have hneA : C - A ≠ 0 := sub_ne_zero.mpr hCA
      constructor
      · intro h
        have hi : (C - B)⁻¹ = (-(C - A))⁻¹ := by
          rw [inv_neg]
          exact eq_neg_of_add_eq_zero_left h
        have hsub : C - B = -(C - A) := inv_injective hi
        calc C + C = (C - B) + (C - A) + (A + B) := by noncomm_ring
          _ = (-(C - A) + (C - A)) + (A + B) := by rw [hsub]
          _ = A + B := by rw [neg_add_cancel, zero_add]
      · intro hmid
        have hsub : C - B = -(C - A) := by
          calc C - B = (C + C) - C - B := by noncomm_ring
            _ = (A + B) - C - B := by rw [hmid]
            _ = -(C - A) := by noncomm_ring
        rw [hsub, inv_neg, neg_add_cancel]
    rw [hinv_sum]
    constructor
    · intro hmid
      refine ⟨?_, hmid⟩
      intro h2
      have h0 : A + B = 0 := by
        calc A + B = C + C := hmid.symm
          _ = 2 * C := (two_mul C).symm
          _ = 0 := by rw [h2, zero_mul]
      have h2B : B + B = 0 := by
        calc B + B = 2 * B := (two_mul B).symm
          _ = 0 := by rw [h2, zero_mul]
      have hBeq : A = B := by
        calc A = (A + B) - B := by noncomm_ring
          _ = 0 - B := by rw [h0]
          _ = (B + B) - B := by rw [h2B]
          _ = B := by noncomm_ring
      exact hAB hBeq
    · exact fun ⟨_, hmid⟩ ↦ hmid
  · intro hM0
    have hmid : C + C = A + B := by
      have h0 : (C - B)⁻¹ + (C - A)⁻¹ = 0 := hM ▸ hM0
      have hi : (C - B)⁻¹ = (-(C - A))⁻¹ := by
        rw [inv_neg]
        exact eq_neg_of_add_eq_zero_left h0
      have hsub : C - B = -(C - A) := inv_injective hi
      calc C + C = (C - B) + (C - A) + (A + B) := by noncomm_ring
        _ = (-(C - A) + (C - A)) + (A + B) := by rw [hsub]
        _ = A + B := by rw [neg_add_cancel, zero_add]
    have hCB_ne : C - B ≠ 0 := by
      intro h0
      have hCB : C = B := sub_eq_zero.mp h0
      have hCA : C = A := by
        calc C = (C + C) - C := by noncomm_ring
          _ = (A + B) - C := by rw [hmid]
          _ = A := by rw [hCB]; noncomm_ring
      exact hAB (hCA.symm.trans hCB)
    rw [hM0, zero_mul, zero_add] at hA
    rw [← hA, ratio3Map_apply, ratio3_def]
    have hAB' : A - B = (C - B) + (C - B) := by
      calc A - B = (A + B) - B - B := by noncomm_ring
        _ = (C + C) - B - B := by rw [hmid]
        _ = (C - B) + (C - B) := by noncomm_ring
    rw [hAB', mul_add, inv_mul_cancel₀ hCB_ne, one_add_one_eq_two]

end RatioInversesAndLineEquation

section RatioThreeMapAndSubfield

/-- Theorem 15 (L937): for `B ≠ C`, the ratio map `r_{BC} : K → K`, `X ↦ ratio3 X B C`,
is bijective. -/
theorem ratio3Map_bijective {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    Function.Bijective (ratio3Map B C) := by
  constructor
  · intro X Y hXY
    rw [ratio3Map_apply, ratio3Map_apply] at hXY
    have hX := (ratio3_eq_iff hBC).mp hXY
    have hY := (ratio3_eq_iff hBC).mp (rfl : ratio3 Y B C = ratio3 Y B C)
    exact hX.trans hY.symm
  · intro R
    refine ⟨(B - C) * R + C, ?_⟩
    rw [ratio3Map_apply, (ratio3_eq_iff hBC).mpr rfl]

/-- Closure of `ratio3Set B C` under `0` with witness `r_{BC}(C) = 0` for `B ≠ C`
(Theorem 16, step 3). -/
theorem ratio3Set_zero_mem {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    (0 : K) ∈ ratio3Set B C :=
  mem_ratio3Set_iff.mpr ⟨C, ratio3_eq_zero_of_eq rfl hBC⟩

/-- Explicit addition law inside `ratio3Set B C` for `B ≠ C` (Theorem 16):
`r_{BC}(X) + r_{BC}(Y) = r_{BC}(X + Y - C)`. -/
theorem ratio3Map_add {K : Type*} [DivisionRing K] {B C : K} (_hBC : B ≠ C) (X Y : K) :
    ratio3Map B C X + ratio3Map B C Y = ratio3Map B C (X + Y - C) := by
  simp only [ratio3Map_apply, ratio3_def]
  noncomm_ring

/-- Explicit negation law inside `ratio3Set B C` for `B ≠ C` (Theorem 16, step 4, fixing L1053
printing slip `r_B(2C - X)`): `-(r_{BC}(X)) = r_{BC}(2 * C - X)`. -/
theorem ratio3Map_neg {K : Type*} [DivisionRing K] {B C : K} (_hBC : B ≠ C) (X : K) :
    -(ratio3Map B C X) = ratio3Map B C (2 * C - X) := by
  simp only [ratio3Map_apply, ratio3_def]
  have h1 : 2 * C - X - C = -(X - C) := by noncomm_ring
  rw [h1, mul_neg]

/-- Theorem 16 (L983): for `B ≠ C`, `R₃ = {r_{BC}(X) | X ∈ K}` is an abelian additive subgroup of
`K` (`AddSubgroup K`, equipping `ratio3AddSubgroup hBC` with an `AddCommGroup` instance). -/
def ratio3AddSubgroup {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) : AddSubgroup K where
  carrier := ratio3Set B C
  zero_mem' := ratio3Set_zero_mem hBC
  add_mem' := by
    intro a b ha hb
    change a ∈ ratio3Set B C at ha
    change b ∈ ratio3Set B C at hb
    rw [mem_ratio3Set_iff] at ha hb ⊢
    rcases ha with ⟨X, rfl⟩
    rcases hb with ⟨Y, rfl⟩
    refine ⟨X + Y - C, ?_⟩
    simpa [ratio3Map_apply] using (ratio3Map_add hBC X Y).symm
  neg_mem' := by
    intro a ha
    change a ∈ ratio3Set B C at ha
    rw [mem_ratio3Set_iff] at ha ⊢
    rcases ha with ⟨X, rfl⟩
    refine ⟨2 * C - X, ?_⟩
    simpa [ratio3Map_apply] using (ratio3Map_neg hBC X).symm

/-- Membership in `ratio3AddSubgroup hBC` agrees with `ratio3Set B C`. -/
lemma mem_ratio3AddSubgroup_iff {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) {r : K} :
    r ∈ ratio3AddSubgroup hBC ↔ r ∈ ratio3Set B C :=
  Iff.rfl

/-- Disproof of Theorem 17 (L1065): for `B ≠ C`, because `0 = r_{BC}(C) ∈ R₃` lacks a
multiplicative inverse, the whole set `R₃` cannot form a multiplicative group. -/
theorem ratio3Set_not_mulGroup {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    (0 : K) ∈ ratio3Set B C ∧ ¬ ∃ Y : K, (0 : K) * Y = 1 :=
  ⟨ratio3Set_zero_mem hBC, fun ⟨Y, hY⟩ ↦ by rw [zero_mul] at hY; exact zero_ne_one hY⟩

/-- Multiplicative identity `1 = r_{BC}(B)` in `R₃ \ {0}` for `B ≠ C`
(Theorem 17, step 2). -/
theorem ratio3Set_one_mem {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    (1 : K) ∈ ratio3Set B C :=
  mem_ratio3Set_iff.mpr ⟨B, ratio3_eq_one_of_eq rfl hBC.symm⟩

/-- Multiplicative closure inside `R₃` for `B ≠ C`:
`r_{BC}(X) * r_{BC}(Y) = r_{BC}((X - C) * (B - C)⁻¹ * (Y - C) + C)`. -/
theorem ratio3Map_mul {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) (X Y : K) :
    ratio3Map B C X * ratio3Map B C Y =
      ratio3Map B C ((X - C) * (B - C)⁻¹ * (Y - C) + C) := by
  have hne : B - C ≠ 0 := sub_ne_zero.mpr hBC
  simp only [ratio3Map_apply, ratio3_def, add_sub_cancel_right]
  calc (B - C)⁻¹ * (X - C) * ((B - C)⁻¹ * (Y - C))
      = ((B - C)⁻¹ * (B - C)) * ((B - C)⁻¹ * ((X - C) * (B - C)⁻¹ * (Y - C))) := by
          simp [mul_assoc, inv_mul_cancel₀ hne]
    _ = (B - C)⁻¹ * ((X - C) * (B - C)⁻¹ * (Y - C)) := by
          rw [inv_mul_cancel₀ hne, one_mul]

/-- Sharp repair of Theorem 17 (L1065, step 3) on `R₃ \ {0}`: for `B ≠ C` and
`X ≠ C`, `r_{BC}(X)` belongs to `R₃ \ {0}` and its two-sided multiplicative inverse is
`r_{XC}(B) = r_{BC}((B - C) * (X - C)⁻¹ * (B - C) + C) ∈ R₃ \ {0}`. -/
theorem ratio3Map_mul_swap_inv {K : Type*} [DivisionRing K] {B C X : K}
    (hBC : B ≠ C) (hXC : X ≠ C) :
    ratio3Map B C X ∈ ratio3Set B C \ {0} ∧
      ratio3Map X C B ∈ ratio3Set B C \ {0} ∧
      ratio3Map B C X * ratio3Map X C B = 1 ∧
      ratio3Map X C B * ratio3Map B C X = 1 := by
  have hBC' : B - C ≠ 0 := sub_ne_zero.mpr hBC
  have hXC' : X - C ≠ 0 := sub_ne_zero.mpr hXC
  have h1 : ratio3Map B C X ≠ 0 := by
    rw [ratio3Map_apply, ratio3_def]
    exact mul_ne_zero (inv_ne_zero hBC') hXC'
  have h2 : ratio3Map X C B ≠ 0 := by
    rw [ratio3Map_apply, ratio3_def]
    exact mul_ne_zero (inv_ne_zero hXC') hBC'
  have hmem1 : ratio3Map B C X ∈ ratio3Set B C :=
    mem_ratio3Set_iff.mpr ⟨X, (ratio3Map_apply B C X).symm⟩
  have hmem2 : ratio3Map X C B ∈ ratio3Set B C := by
    refine mem_ratio3Set_iff.mpr ⟨(B - C) * (X - C)⁻¹ * (B - C) + C, ?_⟩
    rw [ratio3_def, add_sub_cancel_right, ratio3Map_apply, ratio3_def, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hBC', one_mul]
  have hL : ratio3Map B C X * ratio3Map X C B = 1 := by
    rw [ratio3Map_apply, ratio3Map_apply, ratio3_def, ratio3_def, mul_assoc,
      ← mul_assoc (X - C), mul_inv_cancel₀ hXC', one_mul, inv_mul_cancel₀ hBC']
  have hR : ratio3Map X C B * ratio3Map B C X = 1 := by
    rw [ratio3Map_apply, ratio3Map_apply, ratio3_def, ratio3_def, mul_assoc,
      ← mul_assoc (B - C), mul_inv_cancel₀ hBC', one_mul, inv_mul_cancel₀ hXC']
  exact ⟨⟨hmem1, h1⟩, ⟨hmem2, h2⟩, hL, hR⟩

/-- Theorem 18 (L1112, part 1): left distributivity on `R₃` (for `B ≠ C`). -/
theorem ratio3Map_left_distrib {K : Type*} [DivisionRing K] {B C : K} (_hBC : B ≠ C)
    (X Y Z : K) :
    ratio3Map B C X * (ratio3Map B C Y + ratio3Map B C Z) =
      ratio3Map B C X * ratio3Map B C Y + ratio3Map B C X * ratio3Map B C Z :=
  mul_add _ _ _

/-- Theorem 18 (L1112, part 2): right distributivity on `R₃` (for `B ≠ C`). -/
theorem ratio3Map_right_distrib {K : Type*} [DivisionRing K] {B C : K} (_hBC : B ≠ C)
    (X Y Z : K) :
    (ratio3Map B C X + ratio3Map B C Y) * ratio3Map B C Z =
      ratio3Map B C X * ratio3Map B C Z + ratio3Map B C Y * ratio3Map B C Z :=
  add_mul _ _ _

/-- Theorem 19 (L1150): for `B ≠ C`, the ratio-image set `R₃ = {r_{BC}(X) | X ∈ K}` is a
sub-skew-field (`Subfield K`) of `K`. -/
def ratio3Subfield {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) : Subfield K where
  toSubring :=
    { (ratio3AddSubgroup hBC).toAddSubmonoid with
      neg_mem' := (ratio3AddSubgroup hBC).neg_mem'
      one_mem' := ratio3Set_one_mem hBC
      mul_mem' := by
        intro a b ha hb
        change a ∈ ratio3Set B C at ha
        change b ∈ ratio3Set B C at hb
        change a * b ∈ ratio3Set B C
        rw [mem_ratio3Set_iff] at ha hb ⊢
        rcases ha with ⟨X, rfl⟩
        rcases hb with ⟨Y, rfl⟩
        refine ⟨(X - C) * (B - C)⁻¹ * (Y - C) + C, ?_⟩
        simpa [ratio3Map_apply] using (ratio3Map_mul hBC X Y).symm }
  inv_mem' := by
    intro x hx
    change x ∈ ratio3Set B C at hx
    change x⁻¹ ∈ ratio3Set B C
    rw [mem_ratio3Set_iff] at hx
    rcases hx with ⟨X, rfl⟩
    by_cases hX : X = C
    · rw [hX, ratio3_eq_zero_of_eq rfl hBC, inv_zero]; exact ratio3Set_zero_mem hBC
    · rw [ratio3_inv hX hBC, ← ratio3Map_apply X C B]
      exact (ratio3Map_mul_swap_inv hBC hX).2.1.1

/-- Membership in `ratio3Subfield hBC` agrees with `ratio3Set B C`. -/
@[simp] lemma mem_ratio3Subfield_iff {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C)
    {r : K} :
    r ∈ ratio3Subfield hBC ↔ r ∈ ratio3Set B C :=
  Iff.rfl

/-- Because `r_{BC} : K → K` is surjective for `B ≠ C`, `ratio3Subfield hBC` equals the full skew
field `⊤ : Subfield K`, and its nonzero elements form a multiplicative group `Units _`. -/
theorem ratio3Subfield_eq_top {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    ratio3Subfield hBC = ⊤ := by
  ext r
  simp only [mem_ratio3Subfield_iff, mem_ratio3Set_iff, Subfield.mem_top, iff_true]
  simpa only [ratio3Map_apply] using (ratio3Map_bijective hBC).2 r

/-- Division-ring structure on `ratio3Subfield hBC` (Theorem L1150). -/
@[expose, instance_reducible]
def ratio3SubfieldDivisionRing {K : Type*} [DivisionRing K] {B C : K} (hBC : B ≠ C) :
    DivisionRing (ratio3Subfield hBC) :=
  inferInstance

/-- In the commutative (Pappian) case `[Field K]`, `ratio3Subfield hBC` inherits a commutative
`Field` structure. -/
@[expose, instance_reducible]
def ratio3SubfieldField {K : Type*} [Field K] {B C : K} (hBC : B ≠ C) :
    Field (ratio3Subfield hBC) :=
  inferInstance

end RatioThreeMapAndSubfield

end Papers.arxiv_2208_12745

end
