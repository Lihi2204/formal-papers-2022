module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.SupplementaryDifferenceSet
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

/-!
# Nebe--Villar Ternary Self-Dual Codes and Associated Hadamard Matrices

Formalizes Section 2.3 and Section 3 matrix constructions of `arXiv:2205.15498v1` under standard
Lean axioms: `quarticEntry`, `rXMatrix`, `rYMatrix`, `nvMatrixX`, `nvMatrixY`, `nvBlockW`,
`nvBlockEpsW`, `nvGenMatrixInt`, `nvGenMatrix`, `nvCode`, `nvCode60`, `nvHadamard`, `nvMatrixA`,
`nvMatrixB`, `nvMatrixA'`, `nvMatrixB'`, skew-symmetry (`Xᵀ = -X`, `Yᵀ = -Y`), row membership in
`nvCode p a` (`p % 24 = 5`), and Eq. `(eq:AB)` via `FiniteField.quarticCoset`.
-/

public section

namespace Papers.arxiv_2205_15498

open scoped BigOperators Matrix OnePoint

/-! ### 1. Quartic Character Entries and $p \times p$ Matrices $R_X, R_Y$ -/

private lemma card_zmod_mod_eight {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    Fintype.card (ZMod p) % 8 = 5 := by simpa [ZMod.card p] using hp

private lemma ringChar_zmod_ne_two {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n p]; omega

private lemma quadraticChar_neg_one_zmod {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    quadraticChar (ZMod p) (-1) = 1 := by
  have hneg1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [quadraticChar_one_iff_isSquare hneg1, FiniteField.isSquare_neg_one_iff, ZMod.card p]
  omega

/-- Entry defined from the quadratic character of a chosen square root in `ZMod p`: `0` when
`x = 0` or `x` is a nonsquare, and `quadraticChar (ZMod p) c` when `x = c * c` for nonzero `c`.
When `p % 8 = 5`, `-1` is a square so this is independent of `c`. -/
@[expose] noncomputable def quarticEntry (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℤ :=
  if x = 0 then 0
  else if hsq : IsSquare x then quadraticChar (ZMod p) hsq.choose else 0

theorem quarticEntry_def (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    quarticEntry p x =
      if x = 0 then 0
      else if hsq : IsSquare x then quadraticChar (ZMod p) hsq.choose else 0 := rfl

@[simp, grind =] theorem quarticEntry_zero (p : ℕ) [Fact p.Prime] :
    quarticEntry p 0 = 0 := by simp [quarticEntry]

/-- `quarticEntry p x` vanishes when `x` is not a square in `ZMod p`. -/
theorem quarticEntry_of_not_isSquare {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hnsq : ¬ IsSquare x) : quarticEntry p x = 0 := by
  by_cases hx : x = 0 <;> simp [quarticEntry, hx, hnsq]

/-- For `p % 8 = 5`, `quarticEntry p x` equals `quadraticChar (ZMod p) c` whenever `x = c * c`,
independently of the choice of square root `c`. -/
theorem quarticEntry_eq_quadraticChar_of_sq {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {x c : ZMod p} (hxc : x = c * c) : quarticEntry p x = quadraticChar (ZMod p) c := by
  by_cases hc : c = 0
  · subst hc; simp [hxc]
  · have hx0 : x ≠ 0 := by rw [hxc]; exact mul_ne_zero hc hc
    have hsq : IsSquare x := ⟨c, hxc⟩
    simp only [quarticEntry, hx0, ↓reduceIte, ↓reduceDIte, hsq]
    rcases mul_self_eq_mul_self_iff.mp (hsq.choose_spec.symm.trans hxc) with h | h
    · rw [h]
    · rw [h, neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one_zmod hp, one_mul]

/-- Euler's quartic power formula for `quarticEntry` when `p % 8 = 5`: `0` at `0`, `1` if
`x ^ ((p - 1) / 4) = 1`, `-1` if `x ^ ((p - 1) / 4) = -1`, and `0` otherwise. -/
theorem quarticEntry_eq_ite_pow {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (x : ZMod p) :
    quarticEntry p x = if x = 0 then 0
      else if x ^ ((p - 1) / 4) = 1 then 1
      else if x ^ ((p - 1) / 4) = -1 then -1 else 0 := by
  classical
  have hchar := ringChar_zmod_ne_two hp
  have hne : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hchar
  have hp2 : p / 2 = 2 * ((p - 1) / 4) := by omega
  by_cases hx0 : x = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    by_cases hsq : IsSquare x
    · rcases hsq with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := fun h ↦ hx0 (by simp [h])
      rw [quarticEntry_eq_quadraticChar_of_sq hp rfl]
      have hpow : (c * c) ^ ((p - 1) / 4) = (quadraticChar (ZMod p) c : ZMod p) := by
        rw [quadraticChar_eq_pow_of_char_ne_two' hchar c, ZMod.card p, hp2, ← pow_two,
          ← pow_mul, mul_comm 2]
      rcases quadraticChar_dichotomy hc0 with h1 | hm1
      · simp [h1, show (c * c) ^ ((p - 1) / 4) = 1 by simpa [h1] using hpow]
      · simp [hm1, show (c * c) ^ ((p - 1) / 4) = -1 by simpa [hm1] using hpow, hne]
    · rw [quarticEntry_of_not_isSquare hsq]
      have hnot : x ^ (p / 2) ≠ 1 := by
        simpa [FiniteField.isSquare_iff hchar hx0, ZMod.card p] using hsq
      have hne1 : x ^ ((p - 1) / 4) ≠ 1 := fun h1 ↦
        hnot (by rw [hp2, mul_comm, pow_mul, h1, one_pow])
      have hnem1 : x ^ ((p - 1) / 4) ≠ -1 := fun hm1 ↦
        hnot (by rw [hp2, mul_comm, pow_mul, hm1, neg_one_sq])
      simp [hne1, hnem1]

/-- For `p % 8 = 5`, `quarticEntry p` is odd: `quarticEntry p (-x) = -quarticEntry p x`. -/
theorem quarticEntry_neg {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (x : ZMod p) :
    quarticEntry p (-x) = -quarticEntry p x := by
  have hne : (-1 : ZMod p) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two (ringChar_zmod_ne_two hp)
  have hodd : Odd ((p - 1) / 4) := ⟨(p - 1) / 8, by omega⟩
  rw [quarticEntry_eq_ite_pow hp (-x), quarticEntry_eq_ite_pow hp x, hodd.neg_pow]
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
    have hneg : ∀ y : ZMod p, (-y = 1 ↔ y = -1) ∧ (-y = -1 ↔ y = 1) :=
      fun y ↦ ⟨neg_eq_iff_eq_neg, neg_inj⟩
    simp only [hx0, hnx0, ↓reduceIte, hneg]
    split_ifs <;> simp_all

/-- Characterization of `quarticEntry p x` via quartic cosets when `p % 8 = 5`:
`1` on `C_0`, `-1` on `C_2`, and `0` elsewhere. -/
theorem quarticEntry_eq_quarticCoset {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) {ω : ZMod p}
    (hω : IsPrimitiveRoot ω (p - 1)) (x : ZMod p) :
    quarticEntry p x = if x ∈ FiniteField.quarticCoset ω 0 then 1
      else if x ∈ FiniteField.quarticCoset ω 2 then -1 else 0 := by
  have hF : Fintype.card (ZMod p) % 8 = 5 := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  have h0 := FiniteField.quarticCoset_zero_eq_filter_pow hF hω'
  have h2 := FiniteField.quarticCoset_two_eq_filter_pow hF hω'
  rw [quarticEntry_eq_ite_pow hp x]
  by_cases hx0 : x = 0
  · simp [hx0, FiniteField.zero_notMem_quarticCoset hω']
  · simp only [hx0, ↓reduceIte, h0, h2, Finset.mem_filter, Finset.mem_univ, true_and,
      ZMod.card p, ne_eq, not_false_eq_true]

/-- The `p × p` matrix `R_X` over `ZMod p` with entries `(R_X)_{a,b} = quarticEntry p (b - a)`. -/
@[expose] noncomputable def rXMatrix (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℤ :=
  Matrix.of fun a b ↦ quarticEntry p (b - a)
theorem rXMatrix_def (p : ℕ) [Fact p.Prime] :
    rXMatrix p = Matrix.of fun a b ↦ quarticEntry p (b - a) := rfl
@[simp, grind =] theorem rXMatrix_apply (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    rXMatrix p a b = quarticEntry p (b - a) := rfl
theorem rXMatrix_diag (p : ℕ) [Fact p.Prime] (a : ZMod p) : rXMatrix p a a = 0 := by simp

/-- When `p % 8 = 5` and `b - a = c ^ 2`, `(rXMatrix p) a b = quadraticChar (ZMod p) c`. -/
theorem rXMatrix_apply_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a b c : ZMod p} (hbc : b - a = c ^ 2) : rXMatrix p a b = quadraticChar (ZMod p) c :=
  quarticEntry_eq_quadraticChar_of_sq hp (by simpa [pow_two] using hbc)

/-- For `p % 8 = 5`, `rXMatrix p` is skew-symmetric: `(rXMatrix p)ᵀ = -rXMatrix p`. -/
theorem rXMatrix_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (rXMatrix p)ᵀ = -rXMatrix p := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, rXMatrix_apply]
  rw [show a - b = -(b - a) by ring, quarticEntry_neg hp]

/-- The `p × p` matrix `R_Y` over `ZMod p` with entries
`(R_Y)_{a,b} = quarticEntry p (2 * (b - a))`. -/
@[expose] noncomputable def rYMatrix (p : ℕ) [Fact p.Prime] : Matrix (ZMod p) (ZMod p) ℤ :=
  Matrix.of fun a b ↦ quarticEntry p (2 * (b - a))
theorem rYMatrix_def (p : ℕ) [Fact p.Prime] :
    rYMatrix p = Matrix.of fun a b ↦ quarticEntry p (2 * (b - a)) := rfl
@[simp, grind =] theorem rYMatrix_apply (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    rYMatrix p a b = quarticEntry p (2 * (b - a)) := rfl
theorem rYMatrix_diag (p : ℕ) [Fact p.Prime] (a : ZMod p) : rYMatrix p a a = 0 := by simp

/-- When `p % 8 = 5` and `2 * (b - a) = c ^ 2`, `(rYMatrix p) a b = quadraticChar (ZMod p) c`. -/
theorem rYMatrix_apply_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {a b c : ZMod p} (hbc : 2 * (b - a) = c ^ 2) : rYMatrix p a b = quadraticChar (ZMod p) c :=
  quarticEntry_eq_quadraticChar_of_sq hp (by simpa [pow_two] using hbc)

/-- For `p % 8 = 5`, `rYMatrix p` is skew-symmetric: `(rYMatrix p)ᵀ = -rYMatrix p`. -/
theorem rYMatrix_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (rYMatrix p)ᵀ = -rYMatrix p := by
  ext a b; simp only [Matrix.transpose_apply, Matrix.neg_apply, rYMatrix_apply]
  rw [show 2 * (a - b) = -(2 * (b - a)) by ring, quarticEntry_neg hp]

/-! ### 2. $(p + 1) \times (p + 1)$ Matrices $X, Y$ on `OnePoint (ZMod p)` -/

/-- The `(p + 1) × (p + 1)` matrix `X` indexed by `OnePoint (ZMod p)`, with `0` at `(∞, ∞)`,
`1` along row `∞`, `-1` along column `∞`, and `rXMatrix p` on finite pairs. -/
@[expose] noncomputable def nvMatrixX (p : ℕ) [Fact p.Prime] :
    Matrix (OnePoint (ZMod p)) (OnePoint (ZMod p)) ℤ :=
  Matrix.of fun
    | ∞, ∞ => 0 | ∞, (_ : ZMod p) => 1 | (_ : ZMod p), ∞ => -1
    | (x : ZMod p), (y : ZMod p) => rXMatrix p x y
theorem nvMatrixX_def (p : ℕ) [Fact p.Prime] :
    nvMatrixX p = Matrix.of fun
      | ∞, ∞ => 0 | ∞, (_ : ZMod p) => 1 | (_ : ZMod p), ∞ => -1
      | (x : ZMod p), (y : ZMod p) => rXMatrix p x y := rfl
@[simp, grind =] theorem nvMatrixX_infty_infty (p : ℕ) [Fact p.Prime] :
    nvMatrixX p ∞ ∞ = 0 := rfl
@[simp, grind =] theorem nvMatrixX_infty_coe (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    nvMatrixX p ∞ (y : OnePoint (ZMod p)) = 1 := rfl
@[simp, grind =] theorem nvMatrixX_coe_infty (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    nvMatrixX p (x : OnePoint (ZMod p)) ∞ = -1 := rfl
@[simp, grind =] theorem nvMatrixX_coe_coe (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    nvMatrixX p (x : OnePoint (ZMod p)) (y : OnePoint (ZMod p)) = rXMatrix p x y := rfl
theorem nvMatrixX_diag (p : ℕ) [Fact p.Prime] (u : OnePoint (ZMod p)) :
    nvMatrixX p u u = 0 := by cases u using OnePoint.rec <;> simp

/-- For `p % 8 = 5`, `nvMatrixX p` is skew-symmetric: `(nvMatrixX p)ᵀ = -nvMatrixX p`. -/
theorem nvMatrixX_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (nvMatrixX p)ᵀ = -nvMatrixX p := by
  ext u v
  cases u using OnePoint.rec <;> cases v using OnePoint.rec <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply, nvMatrixX_infty_infty,
      nvMatrixX_infty_coe, nvMatrixX_coe_infty, nvMatrixX_coe_coe, neg_zero, neg_neg]
  rw [← Matrix.transpose_apply (rXMatrix p), rXMatrix_transpose hp, Matrix.neg_apply]

/-- The `(p + 1) × (p + 1)` matrix `Y` indexed by `OnePoint (ZMod p)`, bordered by zeros around
`rYMatrix p`. -/
@[expose] noncomputable def nvMatrixY (p : ℕ) [Fact p.Prime] :
    Matrix (OnePoint (ZMod p)) (OnePoint (ZMod p)) ℤ :=
  Matrix.of fun
    | ∞, ∞ => 0 | ∞, (_ : ZMod p) => 0 | (_ : ZMod p), ∞ => 0
    | (x : ZMod p), (y : ZMod p) => rYMatrix p x y
theorem nvMatrixY_def (p : ℕ) [Fact p.Prime] :
    nvMatrixY p = Matrix.of fun
      | ∞, ∞ => 0 | ∞, (_ : ZMod p) => 0 | (_ : ZMod p), ∞ => 0
      | (x : ZMod p), (y : ZMod p) => rYMatrix p x y := rfl
@[simp, grind =] theorem nvMatrixY_infty_infty (p : ℕ) [Fact p.Prime] :
    nvMatrixY p ∞ ∞ = 0 := rfl
@[simp, grind =] theorem nvMatrixY_infty_coe (p : ℕ) [Fact p.Prime] (y : ZMod p) :
    nvMatrixY p ∞ (y : OnePoint (ZMod p)) = 0 := rfl
@[simp, grind =] theorem nvMatrixY_coe_infty (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    nvMatrixY p (x : OnePoint (ZMod p)) ∞ = 0 := rfl
@[simp, grind =] theorem nvMatrixY_coe_coe (p : ℕ) [Fact p.Prime] (x y : ZMod p) :
    nvMatrixY p (x : OnePoint (ZMod p)) (y : OnePoint (ZMod p)) = rYMatrix p x y := rfl
theorem nvMatrixY_diag (p : ℕ) [Fact p.Prime] (u : OnePoint (ZMod p)) :
    nvMatrixY p u u = 0 := by cases u using OnePoint.rec <;> simp

/-- For `p % 8 = 5`, `nvMatrixY p` is skew-symmetric: `(nvMatrixY p)ᵀ = -nvMatrixY p`. -/
theorem nvMatrixY_transpose {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) :
    (nvMatrixY p)ᵀ = -nvMatrixY p := by
  ext u v
  cases u using OnePoint.rec <;> cases v using OnePoint.rec <;>
    simp only [Matrix.transpose_apply, Matrix.neg_apply, nvMatrixY_infty_infty,
      nvMatrixY_infty_coe, nvMatrixY_coe_infty, nvMatrixY_coe_coe, neg_zero]
  rw [← Matrix.transpose_apply (rYMatrix p), rYMatrix_transpose hp, Matrix.neg_apply]

/-! ### 3. $2(p + 1) \times 2(p + 1)$ Blocks $B_w, B_{\epsilon w}$ and Nebe--Villar Codes -/

/-- The `2(p + 1) × 2(p + 1)` integer block matrix `B_w = [[X, Y], [-Yᵀ, Xᵀ]]`. -/
@[expose] noncomputable def nvBlockW (p : ℕ) [Fact p.Prime] :
    Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ :=
  Matrix.of fun
    | (false, u), (false, v) => nvMatrixX p u v
    | (false, u), (true, v) => nvMatrixY p u v
    | (true, u), (false, v) => -(nvMatrixY p)ᵀ u v
    | (true, u), (true, v) => (nvMatrixX p)ᵀ u v
theorem nvBlockW_def (p : ℕ) [Fact p.Prime] :
    nvBlockW p = Matrix.of fun
      | (false, u), (false, v) => nvMatrixX p u v
      | (false, u), (true, v) => nvMatrixY p u v
      | (true, u), (false, v) => -(nvMatrixY p)ᵀ u v
      | (true, u), (true, v) => (nvMatrixX p)ᵀ u v := rfl
@[simp, grind =] theorem nvBlockW_false_false (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockW p (false, u) (false, v) = nvMatrixX p u v := rfl
@[simp, grind =] theorem nvBlockW_false_true (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockW p (false, u) (true, v) = nvMatrixY p u v := rfl
@[simp, grind =] theorem nvBlockW_true_false (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockW p (true, u) (false, v) = -(nvMatrixY p)ᵀ u v := rfl
@[simp, grind =] theorem nvBlockW_true_true (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockW p (true, u) (true, v) = (nvMatrixX p)ᵀ u v := rfl

/-- The `2(p + 1) × 2(p + 1)` integer block matrix `B_{\epsilon w} = [[-Yᵀ, Xᵀ], [-X, -Y]]`. -/
@[expose] noncomputable def nvBlockEpsW (p : ℕ) [Fact p.Prime] :
    Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ :=
  Matrix.of fun
    | (false, u), (false, v) => -(nvMatrixY p)ᵀ u v
    | (false, u), (true, v) => (nvMatrixX p)ᵀ u v
    | (true, u), (false, v) => -nvMatrixX p u v
    | (true, u), (true, v) => -nvMatrixY p u v
theorem nvBlockEpsW_def (p : ℕ) [Fact p.Prime] :
    nvBlockEpsW p = Matrix.of fun
      | (false, u), (false, v) => -(nvMatrixY p)ᵀ u v
      | (false, u), (true, v) => (nvMatrixX p)ᵀ u v
      | (true, u), (false, v) => -nvMatrixX p u v
      | (true, u), (true, v) => -nvMatrixY p u v := rfl
@[simp, grind =] theorem nvBlockEpsW_false_false (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockEpsW p (false, u) (false, v) = -(nvMatrixY p)ᵀ u v := rfl
@[simp, grind =] theorem nvBlockEpsW_false_true (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockEpsW p (false, u) (true, v) = (nvMatrixX p)ᵀ u v := rfl
@[simp, grind =] theorem nvBlockEpsW_true_false (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockEpsW p (true, u) (false, v) = -nvMatrixX p u v := rfl
@[simp, grind =] theorem nvBlockEpsW_true_true (p : ℕ) [Fact p.Prime]
    (u v : OnePoint (ZMod p)) : nvBlockEpsW p (true, u) (true, v) = -nvMatrixY p u v := rfl

/-- The integer generator matrix `M` of `NV^{(a)}(p)`:
`a • 1 + B_w + B_{\epsilon w}` when `p % 24 = 13`, and `a • 1 + B_w` otherwise. -/
@[expose] noncomputable def nvGenMatrixInt (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ :=
  if p % 24 = 13 then a • 1 + nvBlockW p + nvBlockEpsW p else a • 1 + nvBlockW p
theorem nvGenMatrixInt_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvGenMatrixInt p a =
      if p % 24 = 13 then a • 1 + nvBlockW p + nvBlockEpsW p else a • 1 + nvBlockW p := rfl
theorem nvGenMatrixInt_of_mod_24_eq_five {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5) (a : ℤ) :
    nvGenMatrixInt p a = a • 1 + nvBlockW p := by simp [nvGenMatrixInt_def, hp]
theorem nvGenMatrixInt_of_mod_24_eq_thirteen {p : ℕ} [Fact p.Prime] (hp : p % 24 = 13)
    (a : ℤ) : nvGenMatrixInt p a = a • 1 + nvBlockW p + nvBlockEpsW p := by
  simp [nvGenMatrixInt_def, hp]

/-- The ternary generator matrix of `NV^{(a)}(p)` over `ZMod 3`. -/
@[expose] noncomputable def nvGenMatrix (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) (ZMod 3) :=
  (nvGenMatrixInt p a).map Int.cast
theorem nvGenMatrix_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvGenMatrix p a = (nvGenMatrixInt p a).map Int.cast := rfl
@[simp, grind =] theorem nvGenMatrix_apply (p : ℕ) [Fact p.Prime] (a : ℤ)
    (r c : Bool × OnePoint (ZMod p)) :
    nvGenMatrix p a r c = (nvGenMatrixInt p a r c : ZMod 3) := rfl

/-- The ternary Nebe--Villar code `NV^{(a)}(p)` of length `2(p + 1)` over `ZMod 3`. -/
@[expose] noncomputable def nvCode (p : ℕ) [Fact p.Prime] (a : ℤ) :
    TauCeti.LinearCode (ZMod 3) (Bool × OnePoint (ZMod p)) :=
  (nvGenMatrix p a).generatedBy
theorem nvCode_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvCode p a = (nvGenMatrix p a).generatedBy := rfl

/-- The ternary extremal self-dual Nebe--Villar code `NV_{60} = NV^{(1)}(29)` of length `60`. -/
@[expose] noncomputable def nvCode60 :
    TauCeti.LinearCode (ZMod 3) (Bool × OnePoint (ZMod 29)) :=
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  nvCode 29 1
theorem nvCode60_def : have : Fact (Nat.Prime 29) := ⟨by decide⟩; nvCode60 = nvCode 29 1 := rfl

/-! ### 4. Hadamard Matrix $H_{NV^{(a)}(p)}$ and Blocks $A, B, A', B'$ -/

/-- The `2(p + 1) × 2(p + 1)` integer matrix `H_{NV^{(a)}(p)}`:
`[[X - Yᵀ + a • 1, Y + Xᵀ + a • 1], [-Yᵀ - X - a • 1, Xᵀ - Y + a • 1]]`. -/
@[expose] noncomputable def nvHadamard (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (Bool × OnePoint (ZMod p)) (Bool × OnePoint (ZMod p)) ℤ :=
  Matrix.of fun
    | (false, u), (false, v) => (nvMatrixX p - (nvMatrixY p)ᵀ + a • 1) u v
    | (false, u), (true, v) => (nvMatrixY p + (nvMatrixX p)ᵀ + a • 1) u v
    | (true, u), (false, v) => (-(nvMatrixY p)ᵀ - nvMatrixX p - a • 1) u v
    | (true, u), (true, v) => ((nvMatrixX p)ᵀ - nvMatrixY p + a • 1) u v
theorem nvHadamard_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvHadamard p a = Matrix.of fun
      | (false, u), (false, v) => (nvMatrixX p - (nvMatrixY p)ᵀ + a • 1) u v
      | (false, u), (true, v) => (nvMatrixY p + (nvMatrixX p)ᵀ + a • 1) u v
      | (true, u), (false, v) => (-(nvMatrixY p)ᵀ - nvMatrixX p - a • 1) u v
      | (true, u), (true, v) => ((nvMatrixX p)ᵀ - nvMatrixY p + a • 1) u v := rfl
@[simp, grind =] theorem nvHadamard_false_false (p : ℕ) [Fact p.Prime] (a : ℤ)
    (u v : OnePoint (ZMod p)) :
    nvHadamard p a (false, u) (false, v) = (nvMatrixX p - (nvMatrixY p)ᵀ + a • 1) u v := rfl
@[simp, grind =] theorem nvHadamard_false_true (p : ℕ) [Fact p.Prime] (a : ℤ)
    (u v : OnePoint (ZMod p)) :
    nvHadamard p a (false, u) (true, v) = (nvMatrixY p + (nvMatrixX p)ᵀ + a • 1) u v := rfl
@[simp, grind =] theorem nvHadamard_true_false (p : ℕ) [Fact p.Prime] (a : ℤ)
    (u v : OnePoint (ZMod p)) :
    nvHadamard p a (true, u) (false, v) = (-(nvMatrixY p)ᵀ - nvMatrixX p - a • 1) u v := rfl
@[simp, grind =] theorem nvHadamard_true_true (p : ℕ) [Fact p.Prime] (a : ℤ)
    (u v : OnePoint (ZMod p)) :
    nvHadamard p a (true, u) (true, v) = ((nvMatrixX p)ᵀ - nvMatrixY p + a • 1) u v := rfl

/-- The `(p + 1) × (p + 1)` upper-left block `A = X - Yᵀ + a • 1` of `H_{NV^{(a)}(p)}`. -/
@[expose] noncomputable def nvMatrixA (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (OnePoint (ZMod p)) (OnePoint (ZMod p)) ℤ :=
  nvMatrixX p - (nvMatrixY p)ᵀ + a • 1
theorem nvMatrixA_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixA p a = nvMatrixX p - (nvMatrixY p)ᵀ + a • 1 := rfl

/-- The `(p + 1) × (p + 1)` upper-right block `B = Y + Xᵀ + a • 1` of `H_{NV^{(a)}(p)}`. -/
@[expose] noncomputable def nvMatrixB (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (OnePoint (ZMod p)) (OnePoint (ZMod p)) ℤ :=
  nvMatrixY p + (nvMatrixX p)ᵀ + a • 1
theorem nvMatrixB_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixB p a = nvMatrixY p + (nvMatrixX p)ᵀ + a • 1 := rfl

private lemma smul_one_apply {α : Type*} [DecidableEq α] (a : ℤ) (i j : α) :
    (a • (1 : Matrix α α ℤ)) i j = if i = j then a else 0 := by
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma matrix_sub_add_smul_apply {α : Type*} [DecidableEq α]
    (M N : Matrix α α ℤ) (a : ℤ) (i j : α) :
    (M - Nᵀ + a • 1) i j = M i j - N j i + if i = j then a else 0 := by
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_one_apply]

private lemma matrix_add_add_smul_apply {α : Type*} [DecidableEq α]
    (M N : Matrix α α ℤ) (a : ℤ) (i j : α) :
    (M + Nᵀ + a • 1) i j = M i j + N j i + if i = j then a else 0 := by
  simp only [Matrix.add_apply, Matrix.transpose_apply, smul_one_apply]

/-- The finite `p × p` core `A' = R_X - R_Yᵀ + a • 1` of `nvMatrixA`. -/
@[expose] noncomputable def nvMatrixA' (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (ZMod p) (ZMod p) ℤ := rXMatrix p - (rYMatrix p)ᵀ + a • 1
theorem nvMatrixA'_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixA' p a = rXMatrix p - (rYMatrix p)ᵀ + a • 1 := rfl
@[simp, grind =] theorem nvMatrixA'_apply (p : ℕ) [Fact p.Prime] (a : ℤ) (s t : ZMod p) :
    nvMatrixA' p a s t = rXMatrix p s t - rYMatrix p t s + (if s = t then a else 0) := by
  rw [nvMatrixA'_def, matrix_sub_add_smul_apply]

/-- The finite `p × p` core `B' = R_Y + R_Xᵀ + a • 1` of `nvMatrixB`. -/
@[expose] noncomputable def nvMatrixB' (p : ℕ) [Fact p.Prime] (a : ℤ) :
    Matrix (ZMod p) (ZMod p) ℤ := rYMatrix p + (rXMatrix p)ᵀ + a • 1
theorem nvMatrixB'_def (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixB' p a = rYMatrix p + (rXMatrix p)ᵀ + a • 1 := rfl
@[simp, grind =] theorem nvMatrixB'_apply (p : ℕ) [Fact p.Prime] (a : ℤ) (s t : ZMod p) :
    nvMatrixB' p a s t = rYMatrix p s t + rXMatrix p t s + (if s = t then a else 0) := by
  rw [nvMatrixB'_def, matrix_add_add_smul_apply]

@[simp, grind =] theorem nvMatrixA_infty_infty (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixA p a ∞ ∞ = a := by rw [nvMatrixA_def, matrix_sub_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixA_infty_coe (p : ℕ) [Fact p.Prime] (a : ℤ) (t : ZMod p) :
    nvMatrixA p a ∞ (t : OnePoint (ZMod p)) = 1 := by
  rw [nvMatrixA_def, matrix_sub_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixA_coe_infty (p : ℕ) [Fact p.Prime] (a : ℤ) (s : ZMod p) :
    nvMatrixA p a (s : OnePoint (ZMod p)) ∞ = -1 := by
  rw [nvMatrixA_def, matrix_sub_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixA_coe_coe (p : ℕ) [Fact p.Prime] (a : ℤ) (s t : ZMod p) :
    nvMatrixA p a (s : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) = nvMatrixA' p a s t := by
  rw [nvMatrixA_def, matrix_sub_add_smul_apply, nvMatrixA'_apply]; simp

@[simp, grind =] theorem nvMatrixB_infty_infty (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvMatrixB p a ∞ ∞ = a := by rw [nvMatrixB_def, matrix_add_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixB_infty_coe (p : ℕ) [Fact p.Prime] (a : ℤ) (t : ZMod p) :
    nvMatrixB p a ∞ (t : OnePoint (ZMod p)) = -1 := by
  rw [nvMatrixB_def, matrix_add_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixB_coe_infty (p : ℕ) [Fact p.Prime] (a : ℤ) (s : ZMod p) :
    nvMatrixB p a (s : OnePoint (ZMod p)) ∞ = 1 := by
  rw [nvMatrixB_def, matrix_add_add_smul_apply]; simp
@[simp, grind =] theorem nvMatrixB_coe_coe (p : ℕ) [Fact p.Prime] (a : ℤ) (s t : ZMod p) :
    nvMatrixB p a (s : OnePoint (ZMod p)) (t : OnePoint (ZMod p)) = nvMatrixB' p a s t := by
  rw [nvMatrixB_def, matrix_add_add_smul_apply, nvMatrixB'_apply]; simp

/-- For `p % 8 = 5`, `nvMatrixA' p a = rXMatrix p + rYMatrix p + a • 1`. -/
theorem nvMatrixA'_eq_add {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (a : ℤ) :
    nvMatrixA' p a = rXMatrix p + rYMatrix p + a • 1 := by
  rw [nvMatrixA'_def, rYMatrix_transpose hp, sub_neg_eq_add]

/-- For `p % 8 = 5`, `nvMatrixB' p a = rYMatrix p - rXMatrix p + a • 1`. -/
theorem nvMatrixB'_eq_sub {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5) (a : ℤ) :
    nvMatrixB' p a = rYMatrix p - rXMatrix p + a • 1 := by
  rw [nvMatrixB'_def, rXMatrix_transpose hp, ← sub_eq_add_neg]

/-- Block decomposition `H_{NV^{(a)}(p)} = [[A, B], [-Bᵀ, Aᵀ]]`. -/
theorem nvHadamard_eq_fromBlocks_AB (p : ℕ) [Fact p.Prime] (a : ℤ) :
    nvHadamard p a =
      (Matrix.fromBlocks (nvMatrixA p a) (nvMatrixB p a)
        (-(nvMatrixB p a)ᵀ) (nvMatrixA p a)ᵀ).reindex
        (Equiv.boolProdEquivSum _).symm (Equiv.boolProdEquivSum _).symm := by
  ext ⟨b₁, u⟩ ⟨b₂, v⟩
  cases b₁ <;> cases b₂ <;>
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Equiv.boolProdEquivSum_apply]
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.fromBlocks_apply₁₁, nvHadamard_false_false,
      nvMatrixA_def]
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.fromBlocks_apply₁₂, nvHadamard_false_true,
      nvMatrixB_def]
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.fromBlocks_apply₂₁, nvHadamard_true_false,
      Matrix.neg_apply, Matrix.transpose_apply, nvMatrixB_def, Matrix.add_apply, Matrix.sub_apply,
      smul_one_apply, eq_comm (a := v)]
    ring
  · simp only [↓reduceIte, Matrix.fromBlocks_apply₂₂, nvHadamard_true_true,
      Matrix.transpose_apply, nvMatrixA_def, Matrix.add_apply, Matrix.sub_apply, smul_one_apply,
      eq_comm (a := v)]

/-- For `p % 24 = 5`, the first half of rows of `nvHadamard p a` are sums of corresponding rows
of `nvGenMatrixInt p a`. -/
theorem nvHadamard_row_false {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5) (a : ℤ)
    (u : OnePoint (ZMod p)) :
    (nvHadamard p a).row (false, u) =
      (nvGenMatrixInt p a).row (false, u) + (nvGenMatrixInt p a).row (true, u) := by
  ext ⟨b, v⟩
  rw [Pi.add_apply, Matrix.row_apply, Matrix.row_apply, Matrix.row_apply,
    nvGenMatrixInt_of_mod_24_eq_five hp]
  cases b <;>
    simp only [nvHadamard_false_false, nvHadamard_false_true, Matrix.add_apply,
      Matrix.sub_apply, Matrix.transpose_apply, smul_one_apply, nvBlockW_false_false,
      nvBlockW_false_true, nvBlockW_true_false, nvBlockW_true_true, Prod.mk.injEq,
      Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte, true_and] <;>
    ring

/-- For `p % 24 = 5`, the second half of rows of `nvHadamard p a` are differences of
corresponding rows of `nvGenMatrixInt p a`. -/
theorem nvHadamard_row_true {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5) (a : ℤ)
    (u : OnePoint (ZMod p)) :
    (nvHadamard p a).row (true, u) =
      (nvGenMatrixInt p a).row (true, u) - (nvGenMatrixInt p a).row (false, u) := by
  ext ⟨b, v⟩
  rw [Pi.sub_apply, Matrix.row_apply, Matrix.row_apply, Matrix.row_apply,
    nvGenMatrixInt_of_mod_24_eq_five hp]
  cases b <;>
    simp only [nvHadamard_true_false, nvHadamard_true_true, Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.transpose_apply, smul_one_apply,
      nvBlockW_false_false, nvBlockW_false_true, nvBlockW_true_false, nvBlockW_true_true,
      Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, ↓reduceIte, true_and] <;>
    ring

/-- For `p % 24 = 5`, every row of `nvHadamard p a` reduced modulo `3` belongs to `nvCode p a`. -/
theorem nvHadamard_row_cast_mem_nvCode {p : ℕ} [Fact p.Prime] (hp : p % 24 = 5) (a : ℤ)
    (r : Bool × OnePoint (ZMod p)) :
    ((nvHadamard p a).map (Int.cast : ℤ → ZMod 3)).row r ∈ nvCode p a := by
  rw [nvCode_def]
  rcases r with ⟨_ | _, u⟩
  · have hsum : ((nvHadamard p a).map (Int.cast : ℤ → ZMod 3)).row (false, u) =
        (nvGenMatrix p a).row (false, u) + (nvGenMatrix p a).row (true, u) := by
      ext c
      simpa [nvGenMatrix_apply, Int.cast_add] using
        congrArg (Int.cast : ℤ → ZMod 3) (congr_fun (nvHadamard_row_false hp a u) c)
    exact hsum ▸ Submodule.add_mem _ (Matrix.row_mem_generatedBy _ _)
      (Matrix.row_mem_generatedBy _ _)
  · have hsub : ((nvHadamard p a).map (Int.cast : ℤ → ZMod 3)).row (true, u) =
        (nvGenMatrix p a).row (true, u) - (nvGenMatrix p a).row (false, u) := by
      ext c
      simpa [nvGenMatrix_apply, Int.cast_sub] using
        congrArg (Int.cast : ℤ → ZMod 3) (congr_fun (nvHadamard_row_true hp a u) c)
    exact hsub ▸ Submodule.sub_mem _ (Matrix.row_mem_generatedBy _ _)
      (Matrix.row_mem_generatedBy _ _)

private lemma zmod4_cases : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide

private lemma mem_quarticCoset_iff_of_mem {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {x : ZMod p} {i : ZMod 4}
    (hi : x ∈ FiniteField.quarticCoset ω i) (j : ZMod 4) :
    (x ∈ FiniteField.quarticCoset ω j) ↔ i = j := by
  have hF : Fintype.card (ZMod p) % 8 = 5 := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  exact ⟨fun hj ↦ by_contra fun hij ↦
    (Finset.disjoint_left.mp (FiniteField.disjoint_quarticCoset hF hω' hij)) hi hj,
    fun hij ↦ hij ▸ hi⟩

private lemma exists_mem_quarticCoset {p : ℕ} [Fact p.Prime]
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {x : ZMod p} (hx : x ≠ 0) :
    ∃ i : ZMod 4, x ∈ FiniteField.quarticCoset ω i := by
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  have hmem : x ∈ Finset.univ.biUnion (FiniteField.quarticCoset ω) := by
    rw [FiniteField.biUnion_quarticCoset hω']; exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
  exact ⟨i, hi⟩

/-- For `p % 8 = 5` and primitive root `ω` of `ZMod p`, `-2` lies in `quarticCoset ω 1`
or `quarticCoset ω 3`. -/
theorem neg_two_mem_quarticCoset_one_or_three {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 ∨
      (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 3 := by
  have hF : Fintype.card (ZMod p) % 8 = 5 := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  have hne0 : (-2 : ZMod p) ≠ 0 := neg_ne_zero.mpr (Ring.two_ne_zero (ringChar_zmod_ne_two hp))
  have hnsq : ¬ IsSquare (-2 : ZMod p) := by rw [FiniteField.isSquare_neg_two_iff, hF]; simp
  have hnot02 : ¬ ((-2 : ZMod p) ∈ FiniteField.quarticCoset ω 0 ∨
      (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 2) := by
    rwa [← FiniteField.isSquare_iff_mem_quarticCoset_zero_or_two hF hω' hne0]
  obtain ⟨j, hj⟩ := exists_mem_quarticCoset hω hne0
  rcases zmod4_cases j with rfl | rfl | rfl | rfl
  · exact absurd (Or.inl hj) hnot02
  · exact Or.inl hj
  · exact absurd (Or.inr hj) hnot02
  · exact Or.inr hj

/-- For `p % 8 = 5` and primitive root `ω` of `ZMod p`, setting
`ε := if (-2 : ZMod p) ∈ quarticCoset ω 1 then 1 else 3` gives `-2 ∈ quarticCoset ω ε` and
`ε = 1 ∨ ε = 3`. -/
theorem neg_two_mem_quarticCoset_ite {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    (-2 : ZMod p) ∈ FiniteField.quarticCoset ω ε ∧ (ε = 1 ∨ ε = 3) := by
  classical
  dsimp only
  rcases neg_two_mem_quarticCoset_one_or_three hp hω with h1 | h3
  · simp [h1]
  · by_cases h1 : (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 <;> simp [h1, h3]

private lemma quarticEntry_two_mul_of_neg_two_mem {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {ε : ZMod 4} (hε : ε = 1 ∨ ε = 3)
    (hneg2 : (-2 : ZMod p) ∈ FiniteField.quarticCoset ω ε) (u : ZMod p) :
    quarticEntry p (2 * u) = if u ∈ FiniteField.quarticCoset ω ε then 1
      else if u ∈ FiniteField.quarticCoset ω (ε + 2) then -1 else 0 := by
  have hF : Fintype.card (ZMod p) % 8 = 5 := card_zmod_mod_eight hp
  have hω' : IsPrimitiveRoot ω (Fintype.card (ZMod p) - 1) := by simpa [ZMod.card p] using hω
  rw [quarticEntry_eq_quarticCoset hp hω (2 * u)]
  by_cases hu0 : u = 0
  · subst hu0; simp [FiniteField.zero_notMem_quarticCoset hω']
  · have htwo : (2 : ZMod p) ∈ FiniteField.quarticCoset ω (ε + 2) := by
      simpa using (FiniteField.neg_mem_quarticCoset_iff hF hω' ε (-2)).mpr hneg2
    obtain ⟨i, hi⟩ := exists_mem_quarticCoset hω hu0
    have h2mem : 2 * u ∈ FiniteField.quarticCoset ω (i + (ε + 2)) := by
      rw [← FiniteField.mul_quarticCoset_eq hω' (i := i) htwo, Finset.mem_image]
      exact ⟨u, hi, rfl⟩
    simp only [mem_quarticCoset_iff_of_mem hp hω hi, mem_quarticCoset_iff_of_mem hp hω h2mem]
    rcases hε with rfl | rfl <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide

/-- Quartic-coset evaluation of `nvMatrixA'` (Eq. `(eq:AB)`) for `ε ∈ {1, 3}` with
`-2 ∈ quarticCoset ω ε`. -/
theorem nvMatrixA'_apply_of_mem_quarticCoset {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {ε : ZMod 4} (hε : ε = 1 ∨ ε = 3)
    (hneg2 : (-2 : ZMod p) ∈ FiniteField.quarticCoset ω ε) (a : ℤ) (s t : ZMod p) :
    nvMatrixA' p a s t = if t = s then a
      else if t - s ∈ FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε then 1
      else -1 := by
  rw [nvMatrixA'_eq_add hp]
  by_cases hst : t = s
  · subst hst
    simp only [↓reduceIte, Matrix.add_apply, smul_one_apply, rXMatrix_apply, rYMatrix_apply,
      sub_self, mul_zero, quarticEntry_zero, add_zero, zero_add]
  · obtain ⟨i, hi⟩ := exists_mem_quarticCoset hω (sub_ne_zero.mpr hst)
    simp only [hst, ↓reduceIte, Matrix.add_apply, smul_one_apply, Ne.symm hst, add_zero,
      rXMatrix_apply, rYMatrix_apply, quarticEntry_eq_quarticCoset hp hω (t - s),
      quarticEntry_two_mul_of_neg_two_mem hp hω hε hneg2 (t - s),
      Finset.mem_union, mem_quarticCoset_iff_of_mem hp hω hi]
    rcases hε with rfl | rfl <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide

/-- Quartic-coset evaluation of `nvMatrixB'` (Eq. `(eq:AB)`) for `ε ∈ {1, 3}` with
`-2 ∈ quarticCoset ω ε`. -/
theorem nvMatrixB'_apply_of_mem_quarticCoset {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) {ε : ZMod 4} (hε : ε = 1 ∨ ε = 3)
    (hneg2 : (-2 : ZMod p) ∈ FiniteField.quarticCoset ω ε) (a : ℤ) (s t : ZMod p) :
    nvMatrixB' p a s t = if t = s then a
      else if t - s ∈ FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε then 1
      else -1 := by
  rw [nvMatrixB'_eq_sub hp]
  by_cases hst : t = s
  · subst hst
    simp only [↓reduceIte, Matrix.add_apply, Matrix.sub_apply, smul_one_apply, rXMatrix_apply,
      rYMatrix_apply, sub_self, mul_zero, quarticEntry_zero, zero_add]
  · obtain ⟨i, hi⟩ := exists_mem_quarticCoset hω (sub_ne_zero.mpr hst)
    simp only [hst, ↓reduceIte, Matrix.add_apply, Matrix.sub_apply, smul_one_apply, Ne.symm hst,
      add_zero, rXMatrix_apply, rYMatrix_apply, quarticEntry_eq_quarticCoset hp hω (t - s),
      quarticEntry_two_mul_of_neg_two_mem hp hω hε hneg2 (t - s),
      Finset.mem_union, mem_quarticCoset_iff_of_mem hp hω hi]
    rcases hε with rfl | rfl <;> rcases zmod4_cases i with rfl | rfl | rfl | rfl <;> decide

/-- Eq. `(eq:AB)` for `nvMatrixA'` with `ε = if (-2 : ZMod p) ∈ quarticCoset ω 1 then 1 else 3`.
-/
theorem nvMatrixA'_apply_eq_quarticCoset {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) (a : ℤ) (s t : ZMod p) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    nvMatrixA' p a s t = if t = s then a
      else if t - s ∈ FiniteField.quarticCoset ω 0 ∪ FiniteField.quarticCoset ω ε then 1
      else -1 := by
  classical
  obtain ⟨hneg2, hε⟩ := neg_two_mem_quarticCoset_ite hp hω
  exact nvMatrixA'_apply_of_mem_quarticCoset hp hω hε hneg2 a s t

/-- Eq. `(eq:AB)` for `nvMatrixB'` with `ε = if (-2 : ZMod p) ∈ quarticCoset ω 1 then 1 else 3`.
-/
theorem nvMatrixB'_apply_eq_quarticCoset {p : ℕ} [Fact p.Prime] (hp : p % 8 = 5)
    {ω : ZMod p} (hω : IsPrimitiveRoot ω (p - 1)) (a : ℤ) (s t : ZMod p) :
    let ε : ZMod 4 := if (-2 : ZMod p) ∈ FiniteField.quarticCoset ω 1 then 1 else 3
    nvMatrixB' p a s t = if t = s then a
      else if t - s ∈ FiniteField.quarticCoset ω 2 ∪ FiniteField.quarticCoset ω ε then 1
      else -1 := by
  classical
  obtain ⟨hneg2, hε⟩ := neg_two_mem_quarticCoset_ite hp hω
  exact nvMatrixB'_apply_of_mem_quarticCoset hp hω hε hneg2 a s t

end Papers.arxiv_2205_15498
