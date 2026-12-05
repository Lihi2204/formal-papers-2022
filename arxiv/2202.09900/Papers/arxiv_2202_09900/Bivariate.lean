module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "A
   Linear Time, and Constant Space, Algorithm to Compute the Mixed Moments of the Multivariate
   Normal Distributions", arXiv:2202.09900, https://arxiv.org/abs/2202.09900. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09900.GeneratingAndIBP

import Mathlib.Tactic.LinearCombination

/-!
# Bivariate Pure Recurrence and Linear-Time, Constant-Space Algorithm (`arXiv:2202.09900`)

Formalizes the bivariate (`k = 2`) pure order-2 even-step (order-4 single-step) recurrence with
polynomial coefficients in `(m₁, m₂)` and the resulting linear-time, constant-space algorithm `mom2`
over any commutative ring `R`, matching `symMixedMoment` universally and `mixedMoment` whenever
the correlation matrix `bivarMatrix c` is positive semidefinite (`|c| ≤ 1`).

## Main declarations

- `Papers.arxiv_2202_09900.bivarMatrix`: standardized `2 × 2` covariance matrix `!![1, c; c, 1]`.
- `Papers.arxiv_2202_09900.bivarMatrix_posSemidef_iff` and
  `Papers.arxiv_2202_09900.bivarMatrix_posDef_iff`: PSD (`|c| ≤ 1`) and PD (`|c| < 1`)
  characterizations.
- `Papers.arxiv_2202_09900.bivariate_pure_recurrence`: universal pure recurrence
  `M(m₁ + 4, m₂) = (2m₁ + 5 + c^2 (m₂ - m₁ - 2)) M(m₁ + 2, m₂)`
  `- (1 - c^2)(m₁ + 1)(m₁ + 2) M(m₁, m₂)` over any commutative ring `R`.
- `Papers.arxiv_2202_09900.bivariate_pure_recurrence_mixedMoment`: corresponding pure recurrence
  for the analytic bivariate normal mixed moment `mixedMoment (bivarMatrix c)` when `|c| ≤ 1`.
- `Papers.arxiv_2202_09900.mom2` and `Papers.arxiv_2202_09900.mom2StepCount`: linear-time,
  constant-space (fixed 3-register / 2-register state) algorithm computing bivariate moments over
  any commutative ring `R` in `m₂ + m₁ / 2` loop steps.
- `Papers.arxiv_2202_09900.mom2_eq_symMixedMoment` and
  `Papers.arxiv_2202_09900.mom2_eq_mixedMoment`: exact correctness theorems.

## Source correspondence

- `main.tex`: lines 130–134 (explicit second-order pure recurrence
  in the bivariate case and linear-time, constant-space algorithm) and line 186–190 (bivariate
  combinatorial specialization).

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators Nat

namespace Papers.arxiv_2202_09900

/-! ### 1. Bivariate Unit-Variance Covariance Matrix and Positivity -/

/-- Standardized `2 × 2` covariance matrix with unit variances and correlation `c`. -/
def bivarMatrix {R : Type*} [CommRing R] (c : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = j then 1 else c

theorem bivarMatrix_def {R : Type*} [CommRing R] (c : R) :
    bivarMatrix c = Matrix.of fun i j ↦ if i = j then 1 else c := rfl

@[simp]
theorem bivarMatrix_apply {R : Type*} [CommRing R] (c : R) (i j : Fin 2) :
    bivarMatrix c i j = if i = j then 1 else c := rfl

theorem bivarMatrix_isSymm {R : Type*} [CommRing R] (c : R) :
    (bivarMatrix c).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `bivarMatrix c` over `ℝ` is positive semidefinite iff `|c| ≤ 1`. -/
theorem bivarMatrix_posSemidef_iff (c : ℝ) :
    (bivarMatrix c).PosSemidef ↔ |c| ≤ 1 := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hnonneg⟩
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have h1 := hnonneg v
    let w : Fin 2 → ℝ := fun _ ↦ 1
    have h2 := hnonneg w
    have hv : star v ⬝ᵥ (bivarMatrix c).mulVec v = 2 * (1 - c) := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hw : star w ⬝ᵥ (bivarMatrix c).mulVec w = 2 * (1 + c) := by
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hv] at h1
    rw [hw] at h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hc
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (bivarMatrix_isSymm c), fun x ↦ ?_⟩
    have hsq : c ^ 2 ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
    have hquad : star x ⬝ᵥ (bivarMatrix c).mulVec x =
        (x 0 + c * x 1) ^ 2 + (1 - c ^ 2) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    nlinarith [sq_nonneg (x 0 + c * x 1), sq_nonneg (x 1)]

/-- `bivarMatrix c` over `ℝ` is positive definite iff `|c| < 1`. -/
theorem bivarMatrix_posDef_iff (c : ℝ) :
    (bivarMatrix c).PosDef ↔ |c| < 1 := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hv_ne : v ≠ 0 := by intro h; have := congrFun h 0; simp [v] at this
    have h1 := hpos hv_ne
    let w : Fin 2 → ℝ := fun _ ↦ 1
    have hw_ne : w ≠ 0 := by intro h; have := congrFun h 0; simp [w] at this
    have h2 := hpos hw_ne
    have hv : star v ⬝ᵥ (bivarMatrix c).mulVec v = 2 * (1 - c) := by
      simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hw : star w ⬝ᵥ (bivarMatrix c).mulVec w = 2 * (1 + c) := by
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hv] at h1
    rw [hw] at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · intro hc
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (bivarMatrix_isSymm c), fun x hx ↦ ?_⟩
    have hpos_coeff : 0 < 1 - c ^ 2 := by nlinarith [sq_abs c, abs_nonneg c]
    have hquad : star x ⬝ᵥ (bivarMatrix c).mulVec x =
        (x 0 + c * x 1) ^ 2 + (1 - c ^ 2) * (x 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      have hsq0 : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero hx0
      simpa [hx1] using hsq0
    · have h1 : 0 < (1 - c ^ 2) * (x 1) ^ 2 := mul_pos hpos_coeff (sq_pos_of_ne_zero hx1)
      linarith [sq_nonneg (x 0 + c * x 1)]

/-! ### 2. Bivariate Stein Mixed Identities and Pure Second-Order Recurrence -/

private def bivarTuple (m₁ m₂ : ℕ) : Fin 2 → ℕ := ![m₁, m₂]

private lemma bivarTuple_zero (m₁ m₂ : ℕ) : bivarTuple m₁ m₂ 0 = m₁ := rfl

private lemma bivarTuple_one (m₁ m₂ : ℕ) : bivarTuple m₁ m₂ 1 = m₂ := rfl

private lemma update_bivarTuple_zero (m₁ m₂ k : ℕ) :
    Function.update (bivarTuple m₁ m₂) 0 k = bivarTuple k m₂ := by
  ext i; fin_cases i <;> simp [bivarTuple]

private lemma update_bivarTuple_one (m₁ m₂ k : ℕ) :
    Function.update (bivarTuple m₁ m₂) 1 k = bivarTuple m₁ k := by
  ext i; fin_cases i <;> simp [bivarTuple]

private lemma symMixedMoment_bivar_stein0 {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![m₁ + 1, m₂] =
      (m₁ : R) * (if m₁ = 0 then 0 else symMixedMoment (bivarMatrix c) ![m₁ - 1, m₂]) +
        c * (m₂ : R) * (if m₂ = 0 then 0 else symMixedMoment (bivarMatrix c) ![m₁, m₂ - 1]) := by
  have h := symMixedMoment_mixed_recurrence (bivarMatrix_isSymm c) (bivarTuple m₁ m₂) 0
  rw [update_bivarTuple_zero] at h
  simp only [Fin.sum_univ_two, bivarMatrix_apply, ↓reduceIte, one_mul,
    show (0 : Fin 2) ≠ 1 by decide,
    bivarTuple_zero, bivarTuple_one, update_bivarTuple_zero, update_bivarTuple_one] at h
  exact h

private lemma symMixedMoment_bivar_stein1 {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![m₁, m₂ + 1] =
      c * (m₁ : R) * (if m₁ = 0 then 0 else symMixedMoment (bivarMatrix c) ![m₁ - 1, m₂]) +
        (m₂ : R) * (if m₂ = 0 then 0 else symMixedMoment (bivarMatrix c) ![m₁, m₂ - 1]) := by
  have h := symMixedMoment_mixed_recurrence (bivarMatrix_isSymm c) (bivarTuple m₁ m₂) 1
  rw [update_bivarTuple_one] at h
  simp only [Fin.sum_univ_two, bivarMatrix_apply, ↓reduceIte, one_mul,
    show (1 : Fin 2) ≠ 0 by decide,
    bivarTuple_zero, bivarTuple_one, update_bivarTuple_zero, update_bivarTuple_one] at h
  exact h

private lemma symMixedMoment_bivar_zero_step {R : Type*} [CommRing R] (c : R) (m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![0, m₂ + 2] =
      ((m₂ + 1 : ℕ) : R) * symMixedMoment (bivarMatrix c) ![0, m₂] := by
  have h := symMixedMoment_bivar_stein1 c 0 (m₂ + 1)
  simpa using h

private lemma symMixedMoment_bivar_one_left {R : Type*} [CommRing R] (c : R) (m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![1, m₂] =
      c * (m₂ : R) * (if m₂ = 0 then 0 else symMixedMoment (bivarMatrix c) ![0, m₂ - 1]) := by
  have h := symMixedMoment_bivar_stein0 c 0 m₂
  simpa using h

private lemma symMixedMoment_bivar_zero_pair_eq :
    (![0, 0] : Fin 2 → ℕ) = (0 : Fin 2 → ℕ) := by
  ext i; fin_cases i <;> rfl

private lemma symMixedMoment_bivar_two_left {R : Type*} [CommRing R] (c : R) (m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![2, m₂] =
      symMixedMoment (bivarMatrix c) ![0, m₂] +
        c ^ 2 * (m₂ : R) * ((m₂ - 1 : ℕ) : R) *
          (if m₂ ≤ 1 then 0 else symMixedMoment (bivarMatrix c) ![0, m₂ - 2]) := by
  have h0 := symMixedMoment_bivar_stein0 c 1 m₂
  rcases m₂ with _ | _ | k
  · have h1 := symMixedMoment_bivar_one_left c 0
    simp only [Nat.cast_zero, mul_zero, ↓reduceIte] at h1
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.sub_self, one_mul,
      Nat.cast_zero, mul_zero, add_zero, zero_le] at h0 ⊢
    exact h0
  · have h1 := symMixedMoment_bivar_one_left c 0
    simp only [Nat.cast_zero, mul_zero, ↓reduceIte] at h1
    have hs := symMixedMoment_bivar_stein0 c 1 1
    simp only [Nat.cast_one, one_ne_zero, ↓reduceIte, Nat.sub_self, one_mul,
      mul_one] at hs
    rw [hs, h1]
    simp
  · have h1 := symMixedMoment_bivar_one_left c (k + 1)
    have hs := symMixedMoment_bivar_stein0 c 1 (k + 2)
    have hne : k + 2 ≠ 0 := Nat.succ_ne_zero _
    have hne1 : k + 1 ≠ 0 := Nat.succ_ne_zero _
    have hnot : ¬ k + 2 ≤ 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ (one_ne_zero h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)] at hs
    rw [ite_eq_right_iff.mpr (fun h ↦ (hne1 h).elim)] at h1
    change symMixedMoment (bivarMatrix c) ![2, k + 2] =
      symMixedMoment (bivarMatrix c) ![0, k + 2] +
        c ^ 2 * ((k + 2 : ℕ) : R) * ((k + 2 - 1 : ℕ) : R) *
          (if k + 2 ≤ 1 then 0 else symMixedMoment (bivarMatrix c) ![0, k + 2 - 2])
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)]
    have hsub1 : k + 1 - 1 = k := rfl
    change symMixedMoment (bivarMatrix c) ![2, k + 2] =
      symMixedMoment (bivarMatrix c) ![0, k + 2] +
        c ^ 2 * ((k + 2 : ℕ) : R) * ((k + 1 : ℕ) : R) * symMixedMoment (bivarMatrix c) ![0, k]
    rw [show (1 + 1 : ℕ) = 2 by rfl, show (1 - 1 : ℕ) = 0 by rfl,
      show k + 2 - 1 = k + 1 by rfl] at hs
    rw [hsub1] at h1
    rw [hs, h1]
    push_cast
    ring

private lemma symMixedMoment_bivar_elim {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![m₁ + 1, m₂] -
        c * symMixedMoment (bivarMatrix c) ![m₁, m₂ + 1] =
      (1 - c ^ 2) * (m₁ : R) *
        (if m₁ = 0 then 0 else symMixedMoment (bivarMatrix c) ![m₁ - 1, m₂]) := by
  rw [symMixedMoment_bivar_stein0 c m₁ m₂, symMixedMoment_bivar_stein1 c m₁ m₂]
  ring

private lemma symMixedMoment_bivar_three_left {R : Type*} [CommRing R] (c : R) (m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![3, m₂] =
      (3 + c ^ 2 * ((m₂ : R) - 1)) * symMixedMoment (bivarMatrix c) ![1, m₂] := by
  rcases m₂ with _ | k
  · have h30 : symMixedMoment (bivarMatrix c) ![3, 0] = 0 :=
      symMixedMoment_eq_zero_of_odd _ (by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, add_zero]
        exact ⟨1, rfl⟩)
    have h10 : symMixedMoment (bivarMatrix c) ![1, 0] = 0 :=
      symMixedMoment_eq_zero_of_odd _ (by
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, add_zero]
        exact ⟨0, rfl⟩)
    rw [h30, h10, mul_zero]
  · have he := symMixedMoment_bivar_elim c 2 (k + 1)
    have hs0 := symMixedMoment_bivar_stein0 c 1 (k + 2)
    have h2ne : (2 : ℕ) ≠ 0 := by omega
    have h1ne : (1 : ℕ) ≠ 0 := by omega
    have hk2 : k + 2 ≠ 0 := Nat.succ_ne_zero _
    rw [ite_eq_right_iff.mpr (fun h ↦ (h2ne h).elim)] at he
    rw [ite_eq_right_iff.mpr (fun h ↦ (h1ne h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hk2 h).elim)] at hs0
    have h0k2 : symMixedMoment (bivarMatrix c) ![0, k + 2] =
        ((k + 1 : ℕ) : R) * symMixedMoment (bivarMatrix c) ![0, k] :=
      symMixedMoment_bivar_zero_step c k
    have h1k1 : symMixedMoment (bivarMatrix c) ![1, k + 1] =
        c * ((k + 1 : ℕ) : R) * symMixedMoment (bivarMatrix c) ![0, k] := by
      have h := symMixedMoment_bivar_one_left c (k + 1)
      rwa [ite_eq_right_iff.mpr (fun h' ↦ (Nat.succ_ne_zero k h').elim)] at h
    push_cast at he hs0 h0k2 h1k1 ⊢
    -- `c * M(0, k + 2) = c * (k + 1) * M(0, k) = M(1, k + 1)`, so subtracting `h1k1` cancels it.
    linear_combination he + c * hs0 + c * h0k2 - h1k1

/-- **Bivariate Pure Recurrence (Symbolic / General Ring Case)**:
for any commutative ring `R`, correlation parameter `c : R`, and all `m₁, m₂ : ℕ`,
`M(m₁ + 4, m₂) = (2m₁ + 5 + c^2 (m₂ - m₁ - 2)) M(m₁ + 2, m₂)`
`- (1 - c^2)(m₁ + 1)(m₁ + 2) M(m₁, m₂)`. -/
theorem bivariate_pure_recurrence {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) :
    symMixedMoment (bivarMatrix c) ![m₁ + 4, m₂] =
      ((2 * (m₁ : R) + 5) + c ^ 2 * ((m₂ : R) - (m₁ : R) - 2)) *
          symMixedMoment (bivarMatrix c) ![m₁ + 2, m₂] -
        (1 - c ^ 2) * ((m₁ : R) + 1) * ((m₁ : R) + 2) *
          symMixedMoment (bivarMatrix c) ![m₁, m₂] := by
  have he1 := symMixedMoment_bivar_elim c (m₁ + 1) m₂
  have he3 := symMixedMoment_bivar_elim c (m₁ + 3) m₂
  have hs0_21 := symMixedMoment_bivar_stein0 c (m₁ + 2) (m₂ + 1)
  have hm1 : m₁ + 1 ≠ 0 := Nat.succ_ne_zero _
  have hm2 : m₁ + 2 ≠ 0 := Nat.succ_ne_zero _
  have hm3 : m₁ + 3 ≠ 0 := Nat.succ_ne_zero _
  have hm2' : m₂ + 1 ≠ 0 := Nat.succ_ne_zero _
  rw [ite_eq_right_iff.mpr (fun h ↦ (hm1 h).elim)] at he1
  rw [ite_eq_right_iff.mpr (fun h ↦ (hm3 h).elim)] at he3
  rw [ite_eq_right_iff.mpr (fun h ↦ (hm2 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hm2' h).elim)] at hs0_21
  push_cast at he1 he3 hs0_21 ⊢
  linear_combination he3 + c * hs0_21 - ((m₁ : R) + 2) * he1

/-- **Bivariate Pure Recurrence (Analytic Multivariate Normal Case)**:
for `|c| ≤ 1`, the analytic bivariate normal mixed moments `mixedMoment (bivarMatrix c)` satisfy
the pure second-order even-step recurrence. -/
theorem bivariate_pure_recurrence_mixedMoment {c : ℝ} (hc : |c| ≤ 1) (m₁ m₂ : ℕ) :
    mixedMoment (bivarMatrix c) ![m₁ + 4, m₂] =
      ((2 * (m₁ : ℝ) + 5) + c ^ 2 * ((m₂ : ℝ) - (m₁ : ℝ) - 2)) *
          mixedMoment (bivarMatrix c) ![m₁ + 2, m₂] -
        (1 - c ^ 2) * ((m₁ : ℝ) + 1) * ((m₁ : ℝ) + 2) *
          mixedMoment (bivarMatrix c) ![m₁, m₂] := by
  have hpsd := (bivarMatrix_posSemidef_iff c).mpr hc
  simp_rw [mixedMoment_eq_symMixedMoment hpsd]
  exact bivariate_pure_recurrence c m₁ m₂

/-! ### 3. Linear-Time, Constant-Space Algorithm `mom2` -/

/-- Constant-space (`3`-register) helper computing `(M(0, m₂ - 2), M(0, m₂ - 1), M(0, m₂))` in
`m₂` iterations using `M(0, j + 1) = j * M(0, j - 1)`. -/
def mom2BaseTriple {R : Type*} [CommRing R] : ℕ → R × R × R
  | 0 => (0, 0, 1)
  | n + 1 =>
    let st := mom2BaseTriple n
    (st.2.1, st.2.2, (n : R) * st.2.1)

private lemma mom2BaseTriple_spec {R : Type*} [CommRing R] (c : R) (n : ℕ) :
    (mom2BaseTriple (R := R) n).2.2 = symMixedMoment (bivarMatrix c) ![0, n] ∧
      (mom2BaseTriple (R := R) n).2.1 =
        (if n = 0 then 0 else symMixedMoment (bivarMatrix c) ![0, n - 1]) ∧
      (mom2BaseTriple (R := R) n).1 =
        (if n ≤ 1 then 0 else symMixedMoment (bivarMatrix c) ![0, n - 2]) := by
  induction n with
  | zero =>
    rw [symMixedMoment_bivar_zero_pair_eq]
    simp [mom2BaseTriple]
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, _⟩
    simp only [mom2BaseTriple]
    refine ⟨?_, ?_, ?_⟩
    · rcases n with _ | k
      · have h01 : symMixedMoment (bivarMatrix c) ![0, 1] = 0 :=
          symMixedMoment_eq_zero_of_odd _ (by simp [Fin.sum_univ_two])
        rw [h01]
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim)] at ih1
        rw [ih1, symMixedMoment_bivar_zero_step c k]
        push_cast
        ring
    · simp [ih0]
    · rcases n with _ | k
      · simp [ih1]
      · simp [ih1]

/-- Constant-space (`2`-register) recurrence stepper advancing `(M(k, m₂), M(k + 2, m₂))` by `n`
even steps along coordinate `1` to `(M(k + 2n, m₂), M(k + 2n + 2, m₂))`. -/
def mom2Step {R : Type*} [CommRing R] (c : R) (m₂ k0 : ℕ) (init : R × R) : ℕ → R × R
  | 0 => init
  | n + 1 =>
    let st := mom2Step c m₂ k0 init n
    let k : R := ((k0 + 2 * n : ℕ) : R)
    let nxt : R :=
      ((2 * k + 5) + c ^ 2 * ((m₂ : R) - k - 2)) * st.2 -
        (1 - c ^ 2) * (k + 1) * (k + 2) * st.1
    (st.2, nxt)

private lemma mom2Step_spec {R : Type*} [CommRing R] (c : R) (m₂ k0 : ℕ) (n : ℕ) :
    mom2Step c m₂ k0
        (symMixedMoment (bivarMatrix c) ![k0, m₂],
          symMixedMoment (bivarMatrix c) ![k0 + 2, m₂]) n =
      (symMixedMoment (bivarMatrix c) ![k0 + 2 * n, m₂],
        symMixedMoment (bivarMatrix c) ![k0 + 2 * n + 2, m₂]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mom2Step, ih]
    refine Prod.ext rfl ?_
    have hrec := bivariate_pure_recurrence c (k0 + 2 * n) m₂
    have h4 : (k0 + 2 * n + 4 : ℕ) = k0 + 2 * (n + 1) + 2 := by omega
    rw [h4] at hrec
    rw [hrec]

/-- **Linear-Time, Constant-Space Bivariate Moment Algorithm (`MOM2`)**:
computes the mixed moment `M_{[[1,c],[c,1]]}(m₁, m₂)` over any commutative ring `R` using only
fixed-size register tuples and exact ring operations (zero divisions). -/
def mom2 {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) : R :=
  let base := mom2BaseTriple (R := R) m₂
  let a0 := base.2.2
  let a1 := c * (m₂ : R) * base.2.1
  let a2 := base.2.2 + c ^ 2 * (m₂ : R) * ((m₂ - 1 : ℕ) : R) * base.1
  let a3 := (3 + c ^ 2 * ((m₂ : R) - 1)) * a1
  match m₁ with
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | m + 4 =>
    if (m + 4) % 2 = 0 then
      (mom2Step c m₂ 0 (a0, a2) ((m + 4) / 2 - 1)).2
    else
      (mom2Step c m₂ 1 (a1, a3) ((m + 3) / 2 - 1)).2

/-- Exact loop-iteration count of `mom2 c m₁ m₂`: at most `m₂ + m₁ / 2` steps (linear time). -/
def mom2StepCount (m₁ m₂ : ℕ) : ℕ :=
  m₂ + if m₁ ≤ 3 then 0 else if m₁ % 2 = 0 then m₁ / 2 - 1 else (m₁ - 1) / 2 - 1

theorem mom2StepCount_le (m₁ m₂ : ℕ) : mom2StepCount m₁ m₂ ≤ m₂ + m₁ / 2 := by
  dsimp [mom2StepCount]
  split_ifs <;> omega

private lemma mom2_succ4 {R : Type*} [CommRing R] (c : R) (m m₂ : ℕ) :
    mom2 c (m + 4) m₂ =
      let base := mom2BaseTriple (R := R) m₂
      let a0 := base.2.2
      let a1 := c * (m₂ : R) * base.2.1
      let a2 := base.2.2 + c ^ 2 * (m₂ : R) * ((m₂ - 1 : ℕ) : R) * base.1
      let a3 := (3 + c ^ 2 * ((m₂ : R) - 1)) * a1
      if (m + 4) % 2 = 0 then
        (mom2Step c m₂ 0 (a0, a2) ((m + 4) / 2 - 1)).2
      else
        (mom2Step c m₂ 1 (a1, a3) ((m + 3) / 2 - 1)).2 := rfl

/-- Exactness of `mom2` for `symMixedMoment (bivarMatrix c)` over any commutative ring `R`. -/
theorem mom2_eq_symMixedMoment {R : Type*} [CommRing R] (c : R) (m₁ m₂ : ℕ) :
    mom2 c m₁ m₂ = symMixedMoment (bivarMatrix c) ![m₁, m₂] := by
  have hbase := mom2BaseTriple_spec (R := R) c m₂
  rcases hbase with ⟨hb0, hb1, hb2⟩
  have ha0 : (mom2BaseTriple (R := R) m₂).2.2 = symMixedMoment (bivarMatrix c) ![0, m₂] := hb0
  have ha1 : c * (m₂ : R) * (mom2BaseTriple (R := R) m₂).2.1 =
      symMixedMoment (bivarMatrix c) ![1, m₂] := by
    rw [hb1, symMixedMoment_bivar_one_left c m₂]
  have ha2 : (mom2BaseTriple (R := R) m₂).2.2 +
      c ^ 2 * (m₂ : R) * ((m₂ - 1 : ℕ) : R) * (mom2BaseTriple (R := R) m₂).1 =
      symMixedMoment (bivarMatrix c) ![2, m₂] := by
    rw [hb0, hb2, symMixedMoment_bivar_two_left c m₂]
  have ha3 : (3 + c ^ 2 * ((m₂ : R) - 1)) *
      (c * (m₂ : R) * (mom2BaseTriple (R := R) m₂).2.1) =
      symMixedMoment (bivarMatrix c) ![3, m₂] := by
    rw [ha1, symMixedMoment_bivar_three_left c m₂]
  rcases m₁ with _ | _ | _ | _ | m
  · exact ha0
  · exact ha1
  · exact ha2
  · exact ha3
  · rw [mom2_succ4]
    dsimp only
    rw [ha2, ha3, ha0, ha1]
    by_cases heven : (m + 4) % 2 = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h heven).elim)]
      have hspec := mom2Step_spec c m₂ 0 ((m + 4) / 2 - 1)
      have hidx : 0 + 2 * ((m + 4) / 2 - 1) + 2 = m + 4 := by omega
      have h2 := congrArg Prod.snd hspec
      rw [h2, hidx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (heven h).elim)]
      have hspec := mom2Step_spec c m₂ 1 ((m + 3) / 2 - 1)
      have hidx : 1 + 2 * ((m + 3) / 2 - 1) + 2 = m + 4 := by omega
      have h2 := congrArg Prod.snd hspec
      rw [h2, hidx]

/-- Exactness of `mom2` for the analytic bivariate normal mixed moment `mixedMoment (bivarMatrix c)`
whenever `|c| ≤ 1`. -/
theorem mom2_eq_mixedMoment {c : ℝ} (hc : |c| ≤ 1) (m₁ m₂ : ℕ) :
    mom2 c m₁ m₂ = mixedMoment (bivarMatrix c) ![m₁, m₂] := by
  have hpsd := (bivarMatrix_posSemidef_iff c).mpr hc
  rw [mom2_eq_symMixedMoment, ← mixedMoment_eq_symMixedMoment hpsd]

/-! ### 4. Bivariate Evaluation Benchmarks -/

/-- Exactness of `mom2` at `(m₁, m₂) = (4, 4)`:
`M(4, 4) = 9 + 72 c^2 + 24 c^4`. -/
theorem mom2_four_four {R : Type*} [CommRing R] (c : R) :
    mom2 c 4 4 = 9 + 72 * c ^ 2 + 24 * c ^ 4 := by
  simp only [mom2, mom2BaseTriple, mom2Step]
  push_cast
  ring

/-- Polynomial evaluation check for `(m₁, m₂) = (6, 4)` in `ℚ[X]`. -/
theorem symMixedMoment_bivar_six_four (c : ℚ) :
    symMixedMoment (bivarMatrix c) ![6, 4] = mom2 c 6 4 :=
  (mom2_eq_symMixedMoment c 6 4).symm

end Papers.arxiv_2202_09900
