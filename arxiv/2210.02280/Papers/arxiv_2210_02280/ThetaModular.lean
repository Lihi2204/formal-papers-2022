module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minoru Wakimoto, "Mock theta functions and
   indefinite modular forms II", arXiv:2210.02280, https://arxiv.org/abs/2210.02280. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_02280.ThetaFunctions

import TauCeti.Analysis.Complex.Sqrt

/-!
# Modular Transformations of Jacobi Theta Functions (Notes 8.1 and 9.1)

This module establishes the general residue-class splitting for `jacobiTheta₂`, the master
$S$-transformation `thetaPlus_S_transform_int` and `thetaPlus_symm_S_transform` for Wakimoto's
theta series $\theta_{j, N/2}$, and the $S$- and $T$-transformations recorded in Note 8.1 and
Note 9.1 of Minoru Wakimoto, *Mock theta functions and indefinite modular forms II*
(`arXiv:2210.02280v1`).

## Main declarations

- `jacobiTheta₂_div_nat`: residue-class splitting for `jacobiTheta₂ w (τ / N)`.
- `thetaPlus_S_transform_int`, `thetaPlus_symm_S_transform`: general $S$-transformations for
  $\theta_{j, N/2}$ and $[\theta_{j, N/2} + \theta_{-j, N/2}]$.
- `thetaPlus_half_symm_S_transform`, `thetaPlus_half_symm_S_transform_pos`,
  `thetaMinus_half_S_transform`, `thetaMinus_half_add_one_tau`,
  `thetaPlus_half_symm_add_one_tau`: Note 8.1.
- `thetaPlus_nat_symm_S_transform`, `thetaPlus_nat_zero_S_transform`,
  `thetaPlus_nat_self_S_transform`, `thetaPlus_nat_add_one_tau`,
  `thetaPlus_nat_symm_add_one_tau`, `thetaPlus_nat_zero_add_one_tau`,
  `thetaPlus_nat_self_add_one_tau`: Note 9.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.02280v1`):
- Section 8, Note 8.1 (`\label{m1:note:2022-923a}`, lines 4162--4220).
- Section 9, Note 9.1 (`\label{m1:note:2022-923b}`, lines 4567--4615).

## Formalization Notes

None.
-/

public section

open Complex
open scoped BigOperators Real UpperHalfPlane

namespace Papers.arxiv_2210_02280

private lemma cexp_eq_cexp_of_add_int {a b : ℂ} (k : ℤ) (h : a = b + (k : ℂ) * (2 * π * I)) :
    cexp a = cexp b := by
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_pi_I_mul_int (n : ℤ) : cexp (2 * π * I * n * (1 / 2 : ℂ)) = (-1 : ℂ) ^ n := by
  rw [show (2 : ℂ) * π * I * n * (1 / 2 : ℂ) = n * (π * I) by ring, Complex.exp_int_mul,
    Complex.exp_pi_mul_I]

private def equivIntFinProd (N : ℕ) (hN : 0 < N) : ℤ ≃ Fin N × ℤ where
  toFun n := (⟨(n % (N : ℤ)).toNat, by
    have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (by exact_mod_cast hN.ne')
    have h2 : n % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos n (by exact_mod_cast hN)
    omega⟩, n / (N : ℤ))
  invFun p := (N : ℤ) * p.2 + (p.1 : ℤ)
  left_inv n := by
    have h1 : 0 ≤ n % (N : ℤ) := Int.emod_nonneg n (by exact_mod_cast hN.ne')
    have hk : ((n % (N : ℤ)).toNat : ℤ) = n % (N : ℤ) := Int.toNat_of_nonneg h1
    dsimp only
    rw [hk, Int.mul_ediv_add_emod]
  right_inv p := by
    ext
    · dsimp only
      have hmod : ((N : ℤ) * p.2 + (p.1.1 : ℤ)) % (N : ℤ) = (p.1.1 : ℤ) := by
        rw [Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.1.isLt)]
      rw [hmod, Int.toNat_natCast]
    · dsimp only
      rw [Int.mul_add_ediv_left _ _ (by exact_mod_cast hN.ne'),
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast p.1.isLt), add_zero]

private lemma eq_of_sq_eq_of_re_pos {w₁ w₂ : ℂ} (hsq : w₁ ^ 2 = w₂ ^ 2)
    (h₁ : 0 < w₁.re) (h₂ : 0 < w₂.re) : w₁ = w₂ := by
  have hprod : (w₁ - w₂) * (w₁ + w₂) = 0 := by linear_combination hsq
  have hne : w₁ + w₂ ≠ 0 := by
    intro h0
    have hre : (w₁ + w₂).re = 0 := by rw [h0, Complex.zero_re]
    rw [Complex.add_re] at hre
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hne)

private lemma cpow_half_div_natCast {a : ℂ} (ha : 0 < a.re) {N : ℕ} (hN : 0 < N) :
    (a / (N : ℂ)) ^ (1 / 2 : ℂ) = a ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hdiv_re : 0 < (a / (N : ℂ)).re := by
    rw [← Complex.ofReal_natCast N, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos ha (inv_pos.mpr hNpos)
  have h1 : (a / (N : ℂ)) ^ (1 / 2 : ℂ) = Complex.sqrt (a / (N : ℂ)) := by rw [one_div]; rfl
  have h2 : a ^ (1 / 2 : ℂ) = Complex.sqrt a := by rw [one_div]; rfl
  have hre1 : 0 < ((a / (N : ℂ)) ^ (1 / 2 : ℂ)).re := by
    rw [h1]; exact (Complex.sqrt_re_pos_iff _).mpr (Or.inl hdiv_re)
  have hre2 : 0 < (a ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ)).re := by
    rw [h2, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_pos ((Complex.sqrt_re_pos_iff _).mpr (Or.inl ha))
      (inv_pos.mpr (Real.sqrt_pos.mpr hNpos))
  refine eq_of_sq_eq_of_re_pos ?_ hre1 hre2
  rw [h1, div_pow, h2, Complex.sq_sqrt, Complex.sq_sqrt, ← Complex.ofReal_pow,
    Real.sq_sqrt hNpos.le, Complex.ofReal_natCast]

private lemma cpow_half_div_ne_zero {τ : ℂ} (hτ : 0 < τ.im) {N : ℕ} (hN : 0 < N) :
    (-I * (τ / (N : ℂ))) ^ (1 / 2 : ℂ) ≠ 0 := by
  have hre : 0 < (-I * τ).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact hτ
  intro h0
  have hre_s : 0 < ((-I * (τ / (N : ℂ))) ^ (1 / 2 : ℂ)).re := by
    rw [show -I * (τ / (N : ℂ)) = (-I * τ) / N by ring, cpow_half_div_natCast hre hN,
      div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hsqre : 0 < ((-I * τ) ^ (1 / 2 : ℂ)).re := by
      rw [one_div]; exact (Complex.sqrt_re_pos_iff _).mpr (Or.inl hre)
    exact mul_pos hsqre (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hN)))
  rw [h0, Complex.zero_re] at hre_s
  exact lt_irrefl _ hre_s

private lemma jacobiTheta₂_S_inv (w s : ℂ) (hs : (-I * s) ^ (1 / 2 : ℂ) ≠ 0) :
    jacobiTheta₂ (w / s) (-1 / s) =
      (-I * s) ^ (1 / 2 : ℂ) * cexp (π * I * w ^ 2 / s) * jacobiTheta₂ w s := by
  have hfe := jacobiTheta₂_functional_equation w s
  set rt := (-I * s) ^ (1 / 2 : ℂ)
  set ex := cexp (-π * I * w ^ 2 / s)
  have hex_ne : ex ≠ 0 := Complex.exp_ne_zero _
  have hinv : cexp (π * I * w ^ 2 / s) = ex⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hfe, hinv]
  field_simp [hs, hex_ne]

private lemma one_div_sqrt_two_mul_mul_two {m : ℕ} (hm : 0 < m) :
    (1 : ℝ) / Real.sqrt (2 * (m : ℝ)) * 2 = Real.sqrt (2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hm_pos.ne']

private lemma sqrt_two_div_div_two {m : ℕ} (hm : 0 < m) :
    Real.sqrt (2 / (m : ℝ)) / 2 = 1 / Real.sqrt (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, div_pow, one_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hm_pos.ne']

/-! ### Residue-class splitting and master `S`-transformation -/

private lemma jacobiTheta₂_add_int (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂ (z + k) τ = jacobiTheta₂ z τ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, jacobiTheta₂_add_left, ih]
  | pred k ih =>
    have hpred : ((-(k : ℤ) - 1 : ℤ) : ℂ) = ((-(k : ℤ) : ℤ) : ℂ) - 1 := by push_cast; ring
    rw [hpred, ← jacobiTheta₂_add_left (z + (((-(k : ℤ) : ℤ) : ℂ) - 1)) τ,
      show z + (((-(k : ℤ) : ℤ) : ℂ) - 1) + 1 = z + ((-(k : ℤ) : ℤ) : ℂ) by ring, ih]

/-- Residue-class splitting of `jacobiTheta₂ w (τ / N)` into a finite sum over `k < N` of
`jacobiTheta₂ (N * w + k * τ) (N * τ)`. -/
theorem jacobiTheta₂_div_nat {N : ℕ} (hN : 0 < N) (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₂ w (τ / N) =
      ∑ k ∈ Finset.range N,
        cexp (2 * π * I * k * w + π * I * k ^ 2 * τ / N) *
          jacobiTheta₂ ((N : ℂ) * w + k * τ) ((N : ℂ) * τ) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hτdiv : 0 < (τ / (N : ℂ)).im := by
    rw [← Complex.ofReal_natCast N, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
      Complex.im_ofReal_mul]
    exact mul_pos (inv_pos.mpr (by exact_mod_cast hN)) hτ
  have hs : Summable fun p : Fin N × ℤ ↦
      jacobiTheta₂_term ((equivIntFinProd N hN).symm p) w (τ / N) :=
    ((summable_jacobiTheta₂_term_iff w (τ / N)).mpr hτdiv).comp_injective
      (equivIntFinProd N hN).symm.injective
  have hterm : ∀ (k : ℕ) (q : ℤ),
      jacobiTheta₂_term ((N : ℤ) * q + (k : ℤ)) w (τ / N) =
        cexp (2 * π * I * k * w + π * I * k ^ 2 * τ / N) *
          jacobiTheta₂_term q ((N : ℂ) * w + k * τ) ((N : ℂ) * τ) := by
    intro k q
    rw [jacobiTheta₂_term, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hN0]
    ring
  rw [jacobiTheta₂, ← (equivIntFinProd N hN).symm.tsum_eq,
    hs.tsum_prod' (fun b ↦ hs.comp_injective (fun _ _ h ↦ (Prod.ext_iff.mp h).2)),
    tsum_fintype]
  have hfin : ∑ b : Fin N,
      ∑' c : ℤ, jacobiTheta₂_term ((equivIntFinProd N hN).symm (b, c)) w (τ / N) =
      ∑ b : Fin N,
        (cexp (2 * π * I * (b : ℕ) * w + π * I * (b : ℕ) ^ 2 * τ / N) *
          jacobiTheta₂ ((N : ℂ) * w + (b : ℕ) * τ) ((N : ℂ) * τ)) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [jacobiTheta₂, ← tsum_mul_left]
    refine tsum_congr fun q ↦ hterm b.1 q
  rw [hfin]
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    cexp (2 * π * I * k * w + π * I * k ^ 2 * τ / N) *
      jacobiTheta₂ ((N : ℂ) * w + k * τ) ((N : ℂ) * τ)) N

/-- General $S$-transformation of `thetaPlus` for $j \in \mathbb{Z}$ and $m = N / 2$
($N \in \mathbb{N}_+$):
$$\theta_{j, N/2}\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
\frac{(-i\tau)^{1/2}}{\sqrt{N}} e^{\frac{\pi i (N/2) z^2}{2\tau}}
\sum_{k=0}^{N-1} e^{-\frac{2\pi i j k}{N}} \theta_{k, N/2}(\tau, z).$$ -/
theorem thetaPlus_S_transform_int {N : ℕ} (hN : 0 < N) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    thetaPlus (j : ℝ) ((N : ℝ) / 2) (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
        cexp (π * I * ((N : ℝ) / 2 : ℂ) * z ^ 2 / (2 * τ)) *
        ∑ k ∈ Finset.range N,
          cexp (-2 * π * I * j * k / N) * thetaPlus (k : ℝ) ((N : ℝ) / 2) τ z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm_ne : ((N : ℝ) / 2 : ℝ) ≠ 0 := by positivity
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hre : 0 < (-I * τ).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact hτ
  have hS_τ : -((N : ℂ) / τ) = -1 / (τ / N) := by field_simp [hN0, hτ0]
  have hS_w : ((N : ℂ) / 2) * (z / τ) + j * (-1 / τ) = (z / 2 - j / N) / (τ / N) := by
    field_simp [hN0, hτ0]; ring
  rw [thetaPlus_eq_mul_jacobiTheta₂ _ hm_ne]
  push_cast
  rw [show 2 * ((N : ℂ) / 2) * (-1 / τ) = -((N : ℂ) / τ) by ring, hS_τ, hS_w]
  rw [jacobiTheta₂_S_inv (z / 2 - j / N) (τ / N) (cpow_half_div_ne_zero hτ hN),
    jacobiTheta₂_div_nat hN (z / 2 - j / N) hτ,
    show -I * (τ / (N : ℂ)) = (-I * τ) / N by ring, cpow_half_div_natCast hre hN]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [thetaPlus_eq_mul_jacobiTheta₂ _ hm_ne]
  push_cast
  have harg_j : (N : ℂ) * (z / 2 - j / N) + k * τ = ((N : ℂ) / 2 * z + k * τ) + (-j : ℤ) := by
    field_simp [hN0]; push_cast; ring
  rw [harg_j, jacobiTheta₂_add_int, show 2 * ((N : ℂ) / 2) * τ = (N : ℂ) * τ by ring]
  have hmul : cexp (π * I * (j : ℂ) ^ 2 / (2 * ((N : ℂ) / 2)) * (-1 / τ) + π * I * j * (z / τ)) *
      cexp (π * I * (z / 2 - j / N) ^ 2 / (τ / N)) *
      cexp (2 * π * I * k * (z / 2 - j / N) + π * I * k ^ 2 * τ / N) =
      cexp (π * I * ((N : ℂ) / 2) * z ^ 2 / (2 * τ)) *
      cexp (-2 * π * I * j * k / N) *
      cexp (π * I * k ^ 2 / (2 * ((N : ℂ) / 2)) * τ + π * I * k * z) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp [hN0, hτ0]
    ring
  calc
    cexp (π * I * (j : ℂ) ^ 2 / (2 * ((N : ℂ) / 2)) * (-1 / τ) + π * I * j * (z / τ)) *
        (((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ)) *
          cexp (π * I * (z / 2 - j / N) ^ 2 / (τ / N)) *
          (cexp (2 * π * I * k * (z / 2 - j / N) + π * I * k ^ 2 * τ / N) *
            jacobiTheta₂ ((N : ℂ) / 2 * z + k * τ) ((N : ℂ) * τ)))
      = ((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
          jacobiTheta₂ ((N : ℂ) / 2 * z + k * τ) ((N : ℂ) * τ)) *
        (cexp (π * I * (j : ℂ) ^ 2 / (2 * ((N : ℂ) / 2)) * (-1 / τ) + π * I * j * (z / τ)) *
          cexp (π * I * (z / 2 - j / N) ^ 2 / (τ / N)) *
          cexp (2 * π * I * k * (z / 2 - j / N) + π * I * k ^ 2 * τ / N)) := by ring
    _ = ((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
          jacobiTheta₂ ((N : ℂ) / 2 * z + k * τ) ((N : ℂ) * τ)) *
        (cexp (π * I * ((N : ℂ) / 2) * z ^ 2 / (2 * τ)) *
          cexp (-2 * π * I * j * k / N) *
          cexp (π * I * k ^ 2 / (2 * ((N : ℂ) / 2)) * τ + π * I * k * z)) := by rw [hmul]
    _ = _ := by ring

private lemma thetaPlus_neg_sum_reindex {N : ℕ} (hN : 0 < N) (j : ℤ) (τ z : ℂ) :
    ∑ k ∈ Finset.range N, cexp (2 * π * I * j * k / N) * thetaPlus (k : ℝ) ((N : ℝ) / 2) τ z =
      ∑ k ∈ Finset.range N,
        cexp (-2 * π * I * j * k / N) * thetaPlus (-k : ℝ) ((N : ℝ) / 2) τ z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm_ne : ((N : ℝ) / 2 : ℝ) ≠ 0 := by positivity
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hN, Finset.sum_eq_sum_Ico_succ_bot hN]
  congr 1
  · simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, one_mul, neg_zero]
  · refine Finset.sum_bij (fun k _ ↦ N - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_Ico] at hk
      exact ⟨N - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hkN : k ≤ N := hk.2.le
      have hsh : thetaPlus (-((N - k : ℕ) : ℝ)) ((N : ℝ) / 2) τ z =
          thetaPlus (k : ℝ) ((N : ℝ) / 2) τ z := by
        rw [show (-((N - k : ℕ) : ℝ)) = (k : ℝ) + 2 * ((-1 : ℤ) : ℝ) * ((N : ℝ) / 2) by
          rw [Nat.cast_sub hkN]; push_cast; ring]
        exact thetaPlus_shift_index (k : ℝ) hm_ne (-1) τ z
      rw [hsh]
      congr 1
      refine cexp_eq_cexp_of_add_int j ?_
      rw [Nat.cast_sub hkN]
      field_simp [hN0]
      ring

/-- Symmetric $S$-transformation of $[\theta_{j, N/2} + \theta_{-j, N/2}](-1/\tau, z/\tau)$ for
$j \in \mathbb{Z}$ and $N \in \mathbb{N}_+$. -/
theorem thetaPlus_symm_S_transform {N : ℕ} (hN : 0 < N) (j : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    thetaPlus (j : ℝ) ((N : ℝ) / 2) (-1 / τ) (z / τ) +
        thetaPlus (-j : ℝ) ((N : ℝ) / 2) (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
        cexp (π * I * ((N : ℝ) / 2 : ℂ) * z ^ 2 / (2 * τ)) *
        ∑ k ∈ Finset.range N,
          cexp (-2 * π * I * j * k / N) *
            (thetaPlus (k : ℝ) ((N : ℝ) / 2) τ z + thetaPlus (-k : ℝ) ((N : ℝ) / 2) τ z) := by
  have h1 := thetaPlus_S_transform_int hN j hτ z
  have h2 := thetaPlus_S_transform_int hN (-j) hτ z
  push_cast at h1 h2 ⊢
  have h2' : ∑ k ∈ Finset.range N,
      cexp (-2 * π * I * (-j : ℂ) * k / N) * thetaPlus (k : ℝ) ((N : ℝ) / 2) τ z =
      ∑ k ∈ Finset.range N,
        cexp (-2 * π * I * j * k / N) * thetaPlus (-k : ℝ) ((N : ℝ) / 2) τ z := by
    rw [← thetaPlus_neg_sum_reindex hN j τ z]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    ring
  rw [h2'] at h2
  rw [h1, h2, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### Note 8.1 and Note 9.1 -/

/-- **Note 8.1, 2(i)**: for $m \in \mathbb{N}$ and $p \in \mathbb{Z}$,
$$[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}]\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big)
= \frac{(-i\tau)^{1/2}}{\sqrt{2m+1}} e^{\frac{\pi i}{2\tau}(m+\frac12)z^2}
\sum_{p'=0}^{2m} e^{-\frac{2\pi i}{2m+1}pp'}
[\theta_{p', m+\frac12} + \theta_{-p', m+\frac12}](\tau, z).$$ -/
theorem thetaPlus_half_symm_S_transform (m : ℕ) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaPlus (p : ℝ) ((m : ℝ) + 1 / 2) (-1 / τ) (z / τ) +
        thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * ((m : ℝ) + 1 / 2 : ℂ) * z ^ 2 / (2 * τ)) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          cexp (-2 * π * I * p * p' / (2 * m + 1)) *
            (thetaPlus (p' : ℝ) ((m : ℝ) + 1 / 2) τ z +
              thetaPlus (-p' : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
  have h := thetaPlus_symm_S_transform (N := 2 * m + 1) (by omega) p hτ z
  have hm_eq : (((2 * m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 / 2 := by push_cast; ring
  have hN_R : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hm_eq, hN_R] at h
  push_cast at h ⊢
  rw [show (2 * (m : ℂ) + 1) / 2 = (m : ℂ) + 1 / 2 by ring] at h
  exact h

/-- **Note 8.1, 2(i) (positive-sign variant)**: the same sum with
$e^{+\frac{2\pi i}{2m+1} p p'}$. -/
theorem thetaPlus_half_symm_S_transform_pos (m : ℕ) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaPlus (p : ℝ) ((m : ℝ) + 1 / 2) (-1 / τ) (z / τ) +
        thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        cexp (π * I * ((m : ℝ) + 1 / 2 : ℂ) * z ^ 2 / (2 * τ)) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          cexp (2 * π * I * p * p' / (2 * m + 1)) *
            (thetaPlus (p' : ℝ) ((m : ℝ) + 1 / 2) τ z +
              thetaPlus (-p' : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
  have h := thetaPlus_half_symm_S_transform m (-p) hτ z
  push_cast at h
  rw [neg_neg, add_comm] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [show -2 * π * I * -(p : ℂ) * p' / (2 * m + 1) = 2 * π * I * p * p' / (2 * m + 1) by ring]

/-- **Note 8.1, 1(i)**: for $m \in \mathbb{N}$ and $p \in \mathbb{Z}$,
$$\theta_{p-m-\frac12, m+\frac12}^{(-)}\Big(-\frac{1}{\tau}, 0\Big) =
-i (-1)^{m+p} \frac{(-i\tau)^{1/2}}{\sqrt{2m+1}} \sum_{p'=0}^{2m} (-1)^{p'}
e^{-\frac{2\pi i}{2m+1} p p'} \theta_{p'-m-\frac12, m+\frac12}^{(-)}(\tau, 0).$$ -/
theorem thetaMinus_half_S_transform (m : ℕ) (p : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) (-1 / τ) 0 =
      -I * (-1 : ℂ) ^ (m + p : ℤ) * (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m + 1) : ℂ) *
        ∑ p' ∈ Finset.range (2 * m + 1),
          (-1 : ℂ) ^ p' * cexp (-2 * π * I * p * p' / (2 * m + 1)) *
            thetaMinus (p' - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 := by
  let N : ℕ := 2 * m + 1
  have hN : 0 < N := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm_ne : ((m : ℝ) + 1 / 2 : ℝ) ≠ 0 := by positivity
  have hτ0 : τ ≠ 0 := UpperHalfPlane.ne_zero ⟨τ, hτ⟩
  have hre : 0 < (-I * τ).re := by
    rw [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
    exact hτ
  let j₀ : ℝ := p - (m : ℝ) - 1 / 2
  have h2m1_c : 2 * ((m : ℂ) + 1 / 2) = (N : ℂ) := by dsimp [N]; push_cast; ring
  have hj₀_eq : (j₀ : ℂ) = p - m - 1 / 2 := by dsimp [j₀]; push_cast; ring
  change thetaMinus j₀ ((m : ℝ) + 1 / 2) (-1 / τ) 0 = _
  rw [thetaMinus_eq_mul_jacobiTheta₂ _ hm_ne]
  push_cast
  simp only [mul_zero, zero_add, add_zero]
  have hw_eq : (j₀ : ℂ) * (-1 / τ) + 1 / 2 = (-(j₀ : ℂ) / N + τ / (2 * N)) / (τ / N) := by
    field_simp [hN0, hτ0]
  rw [h2m1_c, show (N : ℂ) * (-1 / τ) = -1 / (τ / N) by field_simp [hN0, hτ0], hw_eq]
  rw [jacobiTheta₂_S_inv (-(j₀ : ℂ) / N + τ / (2 * N)) (τ / N) (cpow_half_div_ne_zero hτ hN),
    jacobiTheta₂_div_nat hN (-(j₀ : ℂ) / N + τ / (2 * N)) hτ,
    show -I * (τ / (N : ℂ)) = (-I * τ) / N by ring, cpow_half_div_natCast hre hN]
  simp only [Finset.mul_sum]
  have hmod1 : ∀ x < 2 * m + 1,
      (x + m) % (2 * m + 1) = if x ≤ m then x + m else x - (m + 1) := fun x hx ↦ by
    by_cases h : x ≤ m
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      rw [show x + m = (x - (m + 1)) + (2 * m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hmod2 : ∀ x < 2 * m + 1,
      (x + m + 1) % (2 * m + 1) = if x < m then x + m + 1 else x - m := fun x hx ↦ by
    by_cases h : x < m
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      rw [show x + m + 1 = (x - m) + (2 * m + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hreidx : ∑ k ∈ Finset.range N,
      cexp (π * I * (j₀ : ℂ) ^ 2 / N * (-1 / τ)) *
        (((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ)) *
          cexp (π * I * (-(j₀ : ℂ) / N + τ / (2 * N)) ^ 2 / (τ / N)) *
          (cexp (2 * π * I * k * (-(j₀ : ℂ) / N + τ / (2 * N)) + π * I * k ^ 2 * τ / N) *
            jacobiTheta₂ ((N : ℂ) * (-(j₀ : ℂ) / N + τ / (2 * N)) + k * τ) ((N : ℂ) * τ))) =
      ∑ p' ∈ Finset.range N,
        cexp (π * I * (j₀ : ℂ) ^ 2 / N * (-1 / τ)) *
          (((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ)) *
            cexp (π * I * (-(j₀ : ℂ) / N + τ / (2 * N)) ^ 2 / (τ / N)) *
            (cexp (2 * π * I * ((p' + m) % N : ℕ) * (-(j₀ : ℂ) / N + τ / (2 * N)) +
                π * I * ((p' + m) % N : ℕ) ^ 2 * τ / N) *
              jacobiTheta₂ ((N : ℂ) * (-(j₀ : ℂ) / N + τ / (2 * N)) +
                ((p' + m) % N : ℕ) * τ) ((N : ℂ) * τ))) := by
    refine (Finset.sum_bij (fun p' _ ↦ (p' + m) % N) ?_ ?_ ?_ ?_).symm
    · intro p' _; exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
    · intro a ha b hb heq
      rw [Finset.mem_range] at ha hb
      change (a + m) % (2 * m + 1) = (b + m) % (2 * m + 1) at heq
      rw [hmod1 a ha, hmod1 b hb] at heq
      split_ifs at heq <;> omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨(k + m + 1) % N, Finset.mem_range.mpr (Nat.mod_lt _ hN), ?_⟩
      change ((k + m + 1) % (2 * m + 1) + m) % (2 * m + 1) = k
      rw [hmod1 _ (Nat.mod_lt _ (by omega)), hmod2 k hk]
      split_ifs <;> omega
    · intro _ _; rfl
  rw [hreidx, show Real.sqrt (2 * (m : ℝ) + 1) = Real.sqrt N by dsimp [N]; push_cast; ring]
  refine Finset.sum_congr rfl fun p' hp' ↦ ?_
  have hp'_lt : p' < N := Finset.mem_range.mp hp'
  let k : ℕ := (p' + m) % N
  let q : ℤ := if p' ≤ m then 1 else 0
  have hk_eq : (k : ℤ) = (p' : ℤ) - m - 1 + q * N := by
    have hk_nat : (p' + m) % (2 * m + 1) = if p' ≤ m then p' + m else p' - (m + 1) :=
      hmod1 p' hp'_lt
    change (((p' + m) % (2 * m + 1) : ℕ) : ℤ) = (p' : ℤ) - m - 1 + q * N
    rw [hk_nat]
    dsimp [q, N]
    split_ifs <;> omega
  have harg_k : (N : ℂ) * (-(j₀ : ℂ) / N + τ / (2 * N)) + (k : ℂ) * τ =
      ((k : ℂ) + 1 / 2) * τ + 1 / 2 + (m - p : ℤ) := by
    rw [hj₀_eq]; field_simp [hN0]; push_cast; ring
  rw [harg_k, jacobiTheta₂_add_int]
  have hth_k : thetaMinus ((k : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      cexp (π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ) *
        jacobiTheta₂ (((k : ℂ) + 1 / 2) * τ + 1 / 2) ((N : ℂ) * τ) := by
    rw [thetaMinus_eq_mul_jacobiTheta₂ _ hm_ne]
    simp only [mul_zero, add_zero, zero_add]
    push_cast
    rw [h2m1_c]
  have hth_p' : thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      (-1 : ℂ) ^ (-q) * thetaMinus ((k : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 := by
    have hidx : ((p' : ℝ) - m - 1 / 2 : ℝ) =
        ((k : ℝ) + 1 / 2) + 2 * (-q : ℤ) * ((m : ℝ) + 1 / 2) := by
      have hk_R : (k : ℝ) = (p' : ℝ) - m - 1 + q * (2 * m + 1) := by exact_mod_cast hk_eq
      rw [hk_R]; push_cast; ring
    rw [hidx]
    exact thetaMinus_shift_index ((k : ℝ) + 1 / 2) hm_ne (-q) τ 0
  have hth_inv : thetaMinus ((k : ℝ) + 1 / 2) ((m : ℝ) + 1 / 2) τ 0 =
      (-1 : ℂ) ^ q * thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0 := by
    rw [hth_p', ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero,
      one_mul]
  have hjac_k : jacobiTheta₂ (((k : ℂ) + 1 / 2) * τ + 1 / 2) ((N : ℂ) * τ) =
      cexp (-(π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ)) *
        ((-1 : ℂ) ^ q * thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) := by
    have hmul := congrArg (cexp (-(π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ)) * ·)
      (hth_k.symm.trans hth_inv)
    rwa [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul
  rw [hjac_k]
  have hphase : cexp (π * I * (j₀ : ℂ) ^ 2 / N * (-1 / τ)) *
      cexp (π * I * (-(j₀ : ℂ) / N + τ / (2 * N)) ^ 2 / (τ / N)) *
      cexp (2 * π * I * k * (-(j₀ : ℂ) / N + τ / (2 * N)) + π * I * k ^ 2 * τ / N) *
      cexp (-(π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ)) * (-1 : ℂ) ^ q =
      -I * (-1 : ℂ) ^ (m + p : ℤ) * (-1 : ℂ) ^ p' *
        cexp (-2 * π * I * p * p' / (2 * m + 1)) := by
    have hq_exp : (-1 : ℂ) ^ q = cexp (π * I * q) := by
      rcases le_or_gt p' m with hpm | hpm
      · simp [q, hpm, Complex.exp_pi_mul_I]
      · simp [q, not_le.mpr hpm]
    have hm1 : (-1 : ℂ) ^ (m + p : ℤ) = cexp (π * I * (m + p : ℤ)) := by
      rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hp1 : (-1 : ℂ) ^ p' = cexp (π * I * (p' : ℂ)) := by
      rw [mul_comm, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    have hi : -I = cexp (-(π / 2 * I)) := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    rw [hq_exp, hm1, hp1, hi]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine cexp_eq_cexp_of_add_int (q * (m + 1 - p) - m) ?_
    have hk_C : (k : ℂ) = p' - m - 1 + q * N := by exact_mod_cast hk_eq
    have hN_C : (N : ℂ) = 2 * m + 1 := by dsimp [N]; push_cast; ring
    rw [hj₀_eq, hk_C, show -2 * π * I * p * p' / (2 * m + 1) = -2 * π * I * p * p' / N by
      rw [hN_C]]
    field_simp [hN0, hτ0]
    rw [hN_C]
    push_cast
    ring
  calc
    cexp (π * I * (j₀ : ℂ) ^ 2 / N * (-1 / τ)) *
        (((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ)) *
          cexp (π * I * (-(j₀ : ℂ) / N + τ / (2 * N)) ^ 2 / (τ / N)) *
          (cexp (2 * π * I * k * (-(j₀ : ℂ) / N + τ / (2 * N)) + π * I * k ^ 2 * τ / N) *
            (cexp (-(π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ)) *
              ((-1 : ℂ) ^ q * thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0))))
      = ((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
          thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) *
        (cexp (π * I * (j₀ : ℂ) ^ 2 / N * (-1 / τ)) *
          cexp (π * I * (-(j₀ : ℂ) / N + τ / (2 * N)) ^ 2 / (τ / N)) *
          cexp (2 * π * I * k * (-(j₀ : ℂ) / N + τ / (2 * N)) + π * I * k ^ 2 * τ / N) *
          cexp (-(π * I * ((k : ℂ) + 1 / 2) ^ 2 / N * τ)) * (-1 : ℂ) ^ q) := by ring
    _ = ((-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt N : ℂ) *
          thetaMinus ((p' : ℝ) - m - 1 / 2) ((m : ℝ) + 1 / 2) τ 0) *
        (-I * (-1 : ℂ) ^ (m + p : ℤ) * (-1 : ℂ) ^ p' *
          cexp (-2 * π * I * p * p' / (2 * m + 1))) := by rw [hphase]
    _ = _ := by ring

/-- **Note 8.1, 1(ii)**: for $m \in \mathbb{N}$ and
$p \in \mathbb{Z}$,
$$\theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau+1, z) =
(-1)^p e^{\frac{\pi i}{2}(m+\frac12)} e^{\frac{\pi i}{2m+1} p^2}
\theta_{p-m-\frac12, m+\frac12}^{(-)}(\tau, z).$$ -/
theorem thetaMinus_half_add_one_tau (m : ℕ) (p : ℤ) (τ z : ℂ) :
    thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) (τ + 1) z =
      (-1 : ℂ) ^ p * cexp (π * I / 2 * ((m : ℝ) + 1 / 2)) *
        cexp (π * I / (2 * m + 1) * p ^ 2) *
        thetaMinus (p - (m : ℝ) - 1 / 2) ((m : ℝ) + 1 / 2) τ z := by
  have h2m1_ne : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : (2 * (m : ℂ) + 1) = (((2 * m + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [thetaMinus_def, thetaMinus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaMinusTerm_def, thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def]
  have hp1 : (-1 : ℂ) ^ p = cexp (π * I * (p : ℤ)) := by
    rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  have hm_even : (n ^ 2 - n : ℤ) = 2 * ((n ^ 2 - n) / 2) := by
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
    have h2k : n ^ 2 - n = 2 * k := by linarith
    omega
  have hm_C : ((n : ℂ) ^ 2 - n) = 2 * (((((n ^ 2 - n) / 2) : ℤ) : ℂ)) := by
    exact_mod_cast hm_even
  have heq : cexp (2 * π * I * (τ + 1) * ((m : ℝ) + 1 / 2) *
      (n + ((p - (m : ℝ) - 1 / 2) : ℝ) / (2 * ((m : ℝ) + 1 / 2))) ^ 2 +
      2 * π * I * ((m : ℝ) + 1 / 2) *
        (n + ((p - (m : ℝ) - 1 / 2) : ℝ) / (2 * ((m : ℝ) + 1 / 2))) * z) =
      ((-1 : ℂ) ^ p * cexp (π * I / 2 * ((m : ℝ) + 1 / 2)) *
        cexp (π * I / (2 * m + 1) * p ^ 2)) *
        cexp (2 * π * I * τ * ((m : ℝ) + 1 / 2) *
          (n + ((p - (m : ℝ) - 1 / 2) : ℝ) / (2 * ((m : ℝ) + 1 / 2))) ^ 2 +
          2 * π * I * ((m : ℝ) + 1 / 2) *
            (n + ((p - (m : ℝ) - 1 / 2) : ℝ) / (2 * ((m : ℝ) + 1 / 2))) * z) := by
    rw [hp1, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    refine cexp_eq_cexp_of_add_int (m * (n ^ 2 - n) + (n ^ 2 - n) / 2 + n * p - p) ?_
    push_cast
    rw [← sub_eq_zero]
    trans (π * I * (((n : ℂ) ^ 2 - n) - 2 * (((((n ^ 2 - n) / 2) : ℤ) : ℂ))))
    · field_simp [h2m1_ne]; ring
    · rw [hm_C, sub_self, mul_zero]
  push_cast at heq ⊢
  rw [heq]; ring

/-- **Note 8.1, 2(ii)**: for $m \in \mathbb{N}$ and
$p \in \mathbb{Z}$,
$$[\theta_{p, m+\frac12} + \theta_{-p, m+\frac12}](\tau + 1, z)
= e^{\frac{\pi i}{2m+1} p^2}
[\theta_{p, m+\frac12}^{(-)} + \theta_{-p, m+\frac12}^{(-)}](\tau, z).$$ -/
theorem thetaPlus_half_symm_add_one_tau (m : ℕ) (p : ℤ) (τ z : ℂ) :
    thetaPlus (p : ℝ) ((m : ℝ) + 1 / 2) (τ + 1) z +
        thetaPlus (-p : ℝ) ((m : ℝ) + 1 / 2) (τ + 1) z =
      cexp (π * I / (2 * m + 1) * p ^ 2) *
        (thetaMinus (p : ℝ) ((m : ℝ) + 1 / 2) τ z +
          thetaMinus (-p : ℝ) ((m : ℝ) + 1 / 2) τ z) := by
  have h2m1_ne : (2 * (m : ℂ) + 1) ≠ 0 := by
    have : (2 * (m : ℂ) + 1) = (((2 * m + 1 : ℝ) : ℂ)) := by push_cast; ring
    rw [this]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hterm : ∀ q : ℤ,
      thetaPlus (q : ℝ) ((m : ℝ) + 1 / 2) (τ + 1) z =
        cexp (π * I / (2 * m + 1) * q ^ 2) * thetaMinus (q : ℝ) ((m : ℝ) + 1 / 2) τ z := by
    intro q
    rw [thetaPlus_def, thetaMinus_def, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [thetaMinusTerm_def, thetaPlusTerm_def, thetaPlusTerm_def, ← exp_pi_I_mul_int n,
      mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
    refine cexp_eq_cexp_of_add_int (m * n ^ 2 + (n ^ 2 - n) / 2 + n * q) ?_
    have hm_even : (n ^ 2 - n : ℤ) = 2 * ((n ^ 2 - n) / 2) := by
      obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
      have h2k : n ^ 2 - n = 2 * k := by linarith
      omega
    have hm_C : ((n : ℂ) ^ 2 - n) = 2 * (((((n ^ 2 - n) / 2) : ℤ) : ℂ)) := by
      exact_mod_cast hm_even
    push_cast
    rw [← sub_eq_zero]
    trans (π * I * (((n : ℂ) ^ 2 - n) - 2 * (((((n ^ 2 - n) / 2) : ℤ) : ℂ))))
    · field_simp [h2m1_ne]; ring
    · rw [hm_C, sub_self, mul_zero]
  have hp := hterm p
  have hnp := hterm (-p)
  push_cast at hp hnp
  rw [hp, hnp, show ((-p : ℂ) ^ 2) = (p : ℂ) ^ 2 by ring, mul_add]

/-- **Note 9.1, 1(i)**: for $m \in \mathbb{N}_+$ and
$k \in \mathbb{Z}$,
$$[\theta_{k,m} + \theta_{-k,m}]\Big(-\frac{1}{\tau}, \frac{z}{\tau}\Big) =
(-i\tau)^{1/2} \sqrt{\frac{2}{m}} e^{\frac{\pi i m}{2\tau} z^2}
\Big\{ \sum_{0 < j < m} \cos\frac{\pi j k}{m} [\theta_{j,m} + \theta_{-j,m}](\tau, z)
+ \theta_{0,m}(\tau, z) + (-1)^k \theta_{m,m}(\tau, z) \Big\}.$$ -/
theorem thetaPlus_nat_symm_S_transform {m : ℕ} (hm : 0 < m) (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im)
    (z : ℂ) :
    thetaPlus (k : ℝ) m (-1 / τ) (z / τ) + thetaPlus (-k : ℝ) m (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ j ∈ Finset.Ioo 0 m,
            Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := thetaPlus_symm_S_transform (N := 2 * m) (by omega) k hτ z
  have hm_r : (((2 * m : ℕ) : ℝ) / 2) = m := by push_cast; ring
  have hN_R : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
  rw [hm_r, hN_R] at h
  push_cast at h ⊢
  rw [h, show (2 * (m : ℂ) / 2) = m by ring]
  have hsqrt : (1 : ℂ) / (Real.sqrt (2 * m) : ℂ) * 2 = (Real.sqrt (2 / m) : ℂ) := by
    exact_mod_cast one_div_sqrt_two_mul_mul_two hm
  have hsum : ∑ j ∈ Finset.range (2 * m),
      cexp (-2 * π * I * k * j / (2 * m)) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) =
      2 * ((∑ j ∈ Finset.Ioo 0 m,
          Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
        thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z) := by
    have hsplit : Finset.range (2 * m) =
        insert 0 (insert m (Finset.Ioo 0 m ∪ Finset.Ioo m (2 * m))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
      omega
    have hd0 : 0 ∉ insert m (Finset.Ioo 0 m ∪ Finset.Ioo m (2 * m)) := by
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo, not_or, not_and]
      exact ⟨hm.ne, by omega, by omega⟩
    have hdm : m ∉ Finset.Ioo 0 m ∪ Finset.Ioo m (2 * m) := by simp
    have hdI : Disjoint (Finset.Ioo 0 m) (Finset.Ioo m (2 * m)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2; rw [Finset.mem_Ioo] at hj1 hj2; omega
    rw [hsplit, Finset.sum_insert hd0, Finset.sum_insert hdm, Finset.sum_union hdI]
    simp only [Nat.cast_zero]
    have h0 : cexp (-2 * π * I * k * 0 / (2 * m)) * (thetaPlus 0 m τ z + thetaPlus (-0) m τ z) =
        2 * thetaPlus 0 m τ z := by
      rw [mul_zero, zero_div, Complex.exp_zero, one_mul, neg_zero]; ring
    have hm_term : cexp (-2 * π * I * k * m / (2 * m)) *
        (thetaPlus m m τ z + thetaPlus (-m) m τ z) = 2 * ((-1 : ℂ) ^ k * thetaPlus m m τ z) := by
      have hexp : cexp (-2 * π * I * k * m / (2 * m)) = (-1 : ℂ) ^ k := by
        rw [show -2 * π * I * k * m / (2 * m) = -(k * (π * I)) by field_simp [hm_C],
          Complex.exp_neg, Complex.exp_int_mul, Complex.exp_pi_mul_I, ← inv_zpow, inv_neg, inv_one]
      have hneg : thetaPlus (-m : ℝ) m τ z = thetaPlus m m τ z := by
        rw [show (-m : ℝ) = m + 2 * ((-1 : ℤ) : ℝ) * m by push_cast; ring]
        exact thetaPlus_shift_index m hm_ne (-1) τ z
      rw [hexp, hneg]; ring
    have hhigh : ∑ j ∈ Finset.Ioo m (2 * m),
        cexp (-2 * π * I * k * j / (2 * m)) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) =
        ∑ j ∈ Finset.Ioo 0 m,
          cexp (2 * π * I * k * j / (2 * m)) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) := by
      refine Finset.sum_bij (fun j _ ↦ 2 * m - j) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ioo] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ioo] at hj₁ hj₂; omega
      · intro j hj; rw [Finset.mem_Ioo] at hj
        exact ⟨2 * m - j, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        rw [Finset.mem_Ioo] at hj
        have hjm : j ≤ 2 * m := hj.2.le
        have hs1 : thetaPlus ((2 * m - j : ℕ) : ℝ) m τ z = thetaPlus (-j : ℝ) m τ z := by
          rw [show ((2 * m - j : ℕ) : ℝ) = (-j : ℝ) + 2 * ((1 : ℤ) : ℝ) * m by
            rw [Nat.cast_sub hjm]; push_cast; ring]
          exact thetaPlus_shift_index (-j : ℝ) hm_ne 1 τ z
        have hs2 : thetaPlus (-((2 * m - j : ℕ) : ℝ)) m τ z = thetaPlus j m τ z := by
          rw [show -((2 * m - j : ℕ) : ℝ) = (j : ℝ) + 2 * ((-1 : ℤ) : ℝ) * m by
            rw [Nat.cast_sub hjm]; push_cast; ring]
          exact thetaPlus_shift_index (j : ℝ) hm_ne (-1) τ z
        rw [hs1, hs2, add_comm (thetaPlus (-j : ℝ) m τ z)]
        congr 1
        refine cexp_eq_cexp_of_add_int (-k) ?_
        rw [Nat.cast_sub hjm]; push_cast; field_simp [hm_C]; ring
    rw [h0, hm_term, hhigh, ← Finset.sum_add_distrib]
    have hcos : ∑ j ∈ Finset.Ioo 0 m,
        (cexp (-2 * π * I * k * j / (2 * m)) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) +
          cexp (2 * π * I * k * j / (2 * m)) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) =
        2 * ∑ j ∈ Finset.Ioo 0 m,
          Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.cos,
        show π * j * k / m * I = 2 * π * I * k * j / (2 * m) by field_simp [hm_C],
        show -(π * j * k / m) * I = -2 * π * I * k * j / (2 * m) by field_simp [hm_C]]
      field_simp; ring
    rw [hcos]; ring
  rw [hsum]
  calc
    (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
        (2 * ((∑ j ∈ Finset.Ioo 0 m,
            Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z))
      = (-I * τ) ^ (1 / 2 : ℂ) * ((1 : ℂ) / (Real.sqrt (2 * m) : ℂ) * 2) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ((∑ j ∈ Finset.Ioo 0 m,
              Complex.cos (π * j * k / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + (-1 : ℂ) ^ k * thetaPlus m m τ z) := by ring
    _ = _ := by rw [hsqrt]

/-- **Note 9.1, 1(ii)**: $S$-transformation of
$\theta_{0,m}(\tau, z)$. -/
theorem thetaPlus_nat_zero_S_transform {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaPlus 0 m (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + thetaPlus m m τ z) := by
  have h := thetaPlus_nat_symm_S_transform hm 0 hτ z
  simp only [Int.cast_zero, neg_zero, mul_zero, zero_div, Complex.cos_zero, one_mul, zpow_zero] at h
  have hsqrt : (Real.sqrt (2 / (m : ℝ)) : ℂ) / 2 = 1 / (Real.sqrt (2 * m) : ℂ) := by
    exact_mod_cast sqrt_two_div_div_two hm
  have hhalf : thetaPlus 0 m (-1 / τ) (z / τ) =
      (thetaPlus 0 m (-1 / τ) (z / τ) + thetaPlus 0 m (-1 / τ) (z / τ)) / 2 := by ring
  rw [hhalf, h]
  calc
    (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + thetaPlus m m τ z) / 2
      = (-I * τ) ^ (1 / 2 : ℂ) * ((Real.sqrt (2 / m) : ℂ) / 2) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ((∑ j ∈ Finset.Ioo 0 m, (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + thetaPlus m m τ z) := by ring
    _ = _ := by rw [hsqrt]; ring

/-- **Note 9.1, 1(iii)**: $S$-transformation of
$\theta_{m,m}(\tau, z)$. -/
theorem thetaPlus_nat_self_S_transform {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    thetaPlus m m (-1 / τ) (z / τ) =
      (-I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt (2 * m) : ℂ) *
        cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := thetaPlus_nat_symm_S_transform hm m hτ z
  have hneg_m : thetaPlus (-(m : ℝ)) m (-1 / τ) (z / τ) = thetaPlus m m (-1 / τ) (z / τ) := by
    rw [show (-(m : ℝ)) = m + 2 * ((-1 : ℤ) : ℝ) * m by push_cast; ring]
    exact thetaPlus_shift_index m hm_ne (-1) _ _
  push_cast at h ⊢
  rw [hneg_m] at h
  have hsqrt : (Real.sqrt (2 / (m : ℝ)) : ℂ) / 2 = 1 / (Real.sqrt (2 * m) : ℂ) := by
    exact_mod_cast sqrt_two_div_div_two hm
  have hsum : ∑ j ∈ Finset.Ioo 0 m,
      Complex.cos (π * j * m / m) * (thetaPlus j m τ z + thetaPlus (-j) m τ z) =
      ∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (π : ℂ) * j * m / m = ((j : ℝ) * π : ℝ) by push_cast; field_simp [hm_C],
      ← Complex.ofReal_cos, Real.cos_nat_mul_pi]
    push_cast; rfl
  rw [hsum, zpow_natCast] at h
  have hhalf : thetaPlus m m (-1 / τ) (z / τ) =
      (thetaPlus m m (-1 / τ) (z / τ) + thetaPlus m m (-1 / τ) (z / τ)) / 2 := by ring
  rw [hhalf, h]
  calc
    (-I * τ) ^ (1 / 2 : ℂ) * (Real.sqrt (2 / m) : ℂ) * cexp (π * I * m * z ^ 2 / (2 * τ)) *
        ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
          thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z) / 2
      = (-I * τ) ^ (1 / 2 : ℂ) * ((Real.sqrt (2 / m) : ℂ) / 2) *
          cexp (π * I * m * z ^ 2 / (2 * τ)) *
          ((∑ j ∈ Finset.Ioo 0 m, (-1 : ℂ) ^ j * (thetaPlus j m τ z + thetaPlus (-j) m τ z)) +
            thetaPlus 0 m τ z + (-1 : ℂ) ^ m * thetaPlus m m τ z) := by ring
    _ = _ := by rw [hsqrt]; ring

/-- $T$-transformation of `thetaPlus j m` for $j \in \mathbb{Z}$ and $m \in \mathbb{N}_+$. -/
theorem thetaPlus_nat_add_one_tau {m : ℕ} (hm : 0 < m) (j : ℤ) (τ z : ℂ) :
    thetaPlus (j : ℝ) m (τ + 1) z = cexp (π * I * j ^ 2 / (2 * m)) * thetaPlus (j : ℝ) m τ z := by
  have hm_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [thetaPlus_def, thetaPlus_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [thetaPlusTerm_def, thetaPlusTerm_def, ← Complex.exp_add]
  refine cexp_eq_cexp_of_add_int (m * n ^ 2 + j * n) ?_
  push_cast
  field_simp [hm_C]
  ring

/-- **Note 9.1, 2(i)**: $T$-transformation of
$[\theta_{k,m} + \theta_{-k,m}](\tau+1, z)$. -/
theorem thetaPlus_nat_symm_add_one_tau {m : ℕ} (hm : 0 < m) (k : ℤ) (τ z : ℂ) :
    thetaPlus (k : ℝ) m (τ + 1) z + thetaPlus (-k : ℝ) m (τ + 1) z =
      cexp (π * I / (2 * m) * k ^ 2) * (thetaPlus k m τ z + thetaPlus (-k) m τ z) := by
  have h1 := thetaPlus_nat_add_one_tau hm k τ z
  have h2 := thetaPlus_nat_add_one_tau hm (-k) τ z
  push_cast at h1 h2 ⊢
  rw [h1, h2, show ((-k : ℂ) ^ 2) = (k : ℂ) ^ 2 by ring,
    show π * I * (k : ℂ) ^ 2 / (2 * m) = π * I / (2 * m) * (k : ℂ) ^ 2 by ring]
  ring

/-- **Note 9.1, 2(ii)**:
$\theta_{0,m}(\tau+1, z) = \theta_{0,m}(\tau, z)$. -/
theorem thetaPlus_nat_zero_add_one_tau {m : ℕ} (hm : 0 < m) (τ z : ℂ) :
    thetaPlus 0 m (τ + 1) z = thetaPlus 0 m τ z := by
  have h := thetaPlus_nat_add_one_tau hm 0 τ z
  simpa using h

/-- **Note 9.1, 2(iii)**:
$\theta_{m,m}(\tau+1, z) = e^{\pi i m / 2} \theta_{m,m}(\tau, z)$. -/
theorem thetaPlus_nat_self_add_one_tau {m : ℕ} (hm : 0 < m) (τ z : ℂ) :
    thetaPlus m m (τ + 1) z = cexp (π * I * m / 2) * thetaPlus m m τ z := by
  have hm_C : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h := thetaPlus_nat_add_one_tau hm m τ z
  push_cast at h ⊢
  rw [h]
  congr 2
  field_simp [hm_C]

end Papers.arxiv_2210_02280
