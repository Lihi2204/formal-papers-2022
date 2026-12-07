module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Ju, Xiao Li, Zhonghua Qiao,
   "Stabilized Exponential-SAV Schemes Preserving Energy Dissipation Law and Maximum Bound
   Principle for The Allen–Cahn Type Equations", arXiv:2203.06829 (arXiv:2203.06829v1),
   https://arxiv.org/abs/2203.06829, DOI: https://doi.org/10.1007/s10915-022-01921-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06829.SecondOrderScheme

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Erratum Disproof for the Unamended 1D CFL Condition of `sESAV2`

Explicit counterexample under standard Lean axioms disproving the unamended 1D CFL condition
`τ ≤ (κ G^* / 2 + ε² / h²)⁻¹` on the two-dimensional five-point
periodic mesh (`ZMod 3 × ZMod 3`) for a smooth $L$-periodic cubic double-well initial datum
(`not_sESAV2_mbp_under_unamended_cfl`), complementing the repaired 2D MBP theorem
in `Papers/arxiv_2203_06829/SecondOrderScheme.lean`.

## Main declarations

* `not_sESAV2_mbp_under_unamended_cfl`.

## Source correspondence

* `sESAV_MBP_rev1.tex`:
  * Theorem 3.5, Eq. (3.36) (lines 1402, 1424):
    `not_sESAV2_mbp_under_unamended_cfl`.

## Formalization Notes

In `sESAV_MBP_rev1.tex` line 1402, the CFL-type time-step condition for
the discrete maximum bound principle is stated with the 1D coefficient `τ ≤ (κ G^* / 2 + ε² / h²)⁻¹`
and line 1424 asserts `‖(2/τ - κ g) I + ε² Δ_h‖_∞ = 2/τ - κ g` under `2/τ - κ g ≥ 2 ε² / h²`.
On the two-dimensional periodic five-point mesh (`ZMod M × ZMod M`), diagonal entries of `Δ_h` are
`-4 / h²`, so nonnegativity of `c I + ε² Δ_h` requires `c ≥ 4 ε² / h²`, i.e.
`τ ≤ (κ G^* / 2 + 2 ε² / h²)⁻¹` (`sESAV2TimeStepBound`).
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2203_06829

/-! ### 1. Disproof of the Unamended 1D CFL Condition on the 2D Periodic Mesh -/

section UnamendedCFLErratum
private noncomputable def erratumPsi (L t : ℝ) : ℝ :=
  (1 + 2 * Real.cos (2 * Real.pi * t / L)) / 3

private noncomputable def erratumInit (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 - 2 * (erratumPsi L p.1) ^ 2 * (erratumPsi L p.2) ^ 2

private lemma erratumPsi_periodic (L t : ℝ) (hL : L ≠ 0) :
    erratumPsi L (t + L) = erratumPsi L t := by
  have hper : 2 * Real.pi * (t + L) / L = 2 * Real.pi * t / L + 2 * Real.pi := by
    field_simp [hL]
  simp only [erratumPsi, hper, Real.cos_add_two_pi]

private lemma erratumInit_abs_le_one (L : ℝ) (p : ℝ × ℝ) : |erratumInit L p| ≤ 1 := by
  have hpsi : ∀ t : ℝ, (erratumPsi L t) ^ 2 ≤ 1 := fun t ↦ by
    have hcos := Real.abs_cos_le_one (2 * Real.pi * t / L)
    rw [abs_le] at hcos
    have hbd : |erratumPsi L t| ≤ 1 := abs_le.mpr ⟨by dsimp [erratumPsi]; linarith,
      by dsimp [erratumPsi]; linarith⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hprod0 : 0 ≤ (erratumPsi L p.1) ^ 2 * (erratumPsi L p.2) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hprod1 : (erratumPsi L p.1) ^ 2 * (erratumPsi L p.2) ^ 2 ≤ 1 := by
    have h1 := hpsi p.1
    have h2 := hpsi p.2
    nlinarith [sq_nonneg (erratumPsi L p.1), sq_nonneg (erratumPsi L p.2)]
  rw [erratumInit, abs_le]
  constructor <;> linarith

private lemma erratumPsi_derivs (L : ℝ) :
    let k : ℝ := 2 * Real.pi / L
    (∀ t : ℝ, HasDerivAt (fun x ↦ erratumPsi L x) (-(2 / 3) * k * Real.sin (k * t)) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ -(2 / 3) * k * Real.sin (k * x))
      (-(2 / 3) * k ^ 2 * Real.cos (k * t)) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ -(2 / 3) * k ^ 2 * Real.cos (k * x))
      ((2 / 3) * k ^ 3 * Real.sin (k * t)) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ (2 / 3) * k ^ 3 * Real.sin (k * x))
      ((2 / 3) * k ^ 4 * Real.cos (k * t)) t) := by
  intro k
  have hk_arg : ∀ x : ℝ, 2 * Real.pi * x / L = k * x := fun x ↦ by dsimp [k]; ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have h : (fun x ↦ erratumPsi L x) = fun x ↦ (1 / 3 : ℝ) + (2 / 3 : ℝ) * Real.cos (k * x) := by
      ext x; simp only [erratumPsi, hk_arg]; ring
    rw [h]
    have hd := ((((hasDerivAt_id t).const_mul k).cos).const_mul (2 / 3 : ℝ)).const_add (1 / 3 : ℝ)
    exact hd.congr_deriv (by dsimp; ring)
  · have hd := (((hasDerivAt_id t).const_mul k).sin).const_mul (-(2 / 3) * k)
    exact hd.congr_deriv (by dsimp; ring)
  · have hd := (((hasDerivAt_id t).const_mul k).cos).const_mul (-(2 / 3) * k ^ 2)
    exact hd.congr_deriv (by dsimp; ring)
  · have hd := (((hasDerivAt_id t).const_mul k).sin).const_mul ((2 / 3) * k ^ 3)
    exact hd.congr_deriv (by dsimp; ring)

private lemma erratumInit_slice_derivs (L : ℝ) (hL : 0 < L) :
    let k : ℝ := 2 * Real.pi / L
    let g : ℝ → ℝ := erratumPsi L
    let g₁ : ℝ → ℝ := fun t ↦ -(2 / 3) * k * Real.sin (k * t)
    let g₂ : ℝ → ℝ := fun t ↦ -(2 / 3) * k ^ 2 * Real.cos (k * t)
    let g₃ : ℝ → ℝ := fun t ↦ (2 / 3) * k ^ 3 * Real.sin (k * t)
    let g₄ : ℝ → ℝ := fun t ↦ (2 / 3) * k ^ 4 * Real.cos (k * t)
    (∀ t : ℝ, |g t| ≤ 1) ∧ (∀ t : ℝ, |g₁ t| ≤ k) ∧ (∀ t : ℝ, |g₂ t| ≤ k ^ 2) ∧
    (∀ t : ℝ, |g₃ t| ≤ k ^ 3) ∧ (∀ t : ℝ, |g₄ t| ≤ k ^ 4) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ g x ^ 2) (2 * g t * g₁ t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ 2 * g x * g₁ x) (2 * g₁ t ^ 2 + 2 * g t * g₂ t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ 2 * g₁ x ^ 2 + 2 * g x * g₂ x)
      (6 * g₁ t * g₂ t + 2 * g t * g₃ t) t) ∧
    (∀ t : ℝ, HasDerivAt (fun x ↦ 6 * g₁ x * g₂ x + 2 * g x * g₃ x)
      (6 * g₂ t ^ 2 + 8 * g₁ t * g₃ t + 2 * g t * g₄ t) t) := by
  intro k g g₁ g₂ g₃ g₄
  have hk_pos : 0 < k := by dsimp [k]; positivity
  obtain ⟨hd1, hd2, hd3, hd4⟩ := erratumPsi_derivs L
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t ↦ ((hd1 t).pow 2).congr_deriv (by dsimp; ring), fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hcos := Real.abs_cos_le_one (2 * Real.pi * t / L)
    rw [abs_le] at hcos
    exact abs_le.mpr ⟨by dsimp [g, erratumPsi]; linarith, by dsimp [g, erratumPsi]; linarith⟩
  · rw [show g₁ t = -(2 / 3) * k * Real.sin (k * t) from rfl, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos hk_pos]
    nlinarith [Real.abs_sin_le_one (k * t), hk_pos]
  · rw [show g₂ t = -(2 / 3) * k ^ 2 * Real.cos (k * t) from rfl, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos (sq_pos_of_pos hk_pos)]
    nlinarith [Real.abs_cos_le_one (k * t), sq_pos_of_pos hk_pos]
  · rw [show g₃ t = (2 / 3) * k ^ 3 * Real.sin (k * t) from rfl, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos (pow_pos hk_pos 3)]
    nlinarith [Real.abs_sin_le_one (k * t), pow_pos hk_pos 3]
  · rw [show g₄ t = (2 / 3) * k ^ 4 * Real.cos (k * t) from rfl, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_pos (pow_pos hk_pos 4)]
    nlinarith [Real.abs_cos_le_one (k * t), pow_pos hk_pos 4]
  · exact ((((hd1 t).const_mul 2).mul (hd2 t))).congr_deriv (by dsimp [g, g₁, g₂]; ring)
  · exact (((((hd2 t).pow 2).const_mul 2).add
      (((hd1 t).const_mul 2).mul (hd3 t)))).congr_deriv (by dsimp [g, g₁, g₂, g₃]; ring)
  · exact (((((hd2 t).const_mul 6).mul (hd3 t)).add
      (((hd1 t).const_mul 2).mul (hd4 t)))).congr_deriv (by dsimp [g, g₁, g₂, g₃, g₄]; ring)

private lemma erratumInit_grad_pt_le {L : ℝ} (hL : 0 < L) :
    let k : ℝ := 2 * Real.pi / L
    let g := erratumPsi L
    let g₁ := fun t ↦ -(2 / 3) * k * Real.sin (k * t)
    (∀ p : ℝ × ℝ, |-2 * g p.2 ^ 2 * (2 * g p.1 * g₁ p.1)| ≤ 4 * k) ∧
    (∀ p : ℝ × ℝ, |-2 * g p.1 ^ 2 * (2 * g p.2 * g₁ p.2)| ≤ 4 * k) := by
  intro k g g₁
  obtain ⟨hg0, hg1, _, _, _, _, _, _, _⟩ := erratumInit_slice_derivs L hL
  have hgsq : ∀ t : ℝ, g t ^ 2 ≤ 1 := fun t ↦ by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg0 t) 2
  have hterm : ∀ x y : ℝ, |-2 * g y ^ 2 * (2 * g x * g₁ x)| ≤ 4 * k := fun x y ↦ by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _),
      abs_mul, abs_mul, abs_of_pos zero_lt_two]
    have hxy := mul_le_mul (hg0 x) (hg1 x) (abs_nonneg _) zero_le_one
    have h2 : 2 * (|g x| * |g₁ x|) ≤ 2 * k := by linarith
    have hy2 : 2 * g y ^ 2 ≤ 2 := by linarith [hgsq y]
    have hm := mul_le_mul hy2 h2 (by positivity) (by norm_num)
    linarith
  exact ⟨fun p ↦ hterm p.1 p.2, fun p ↦ hterm p.2 p.1⟩

private lemma erratumInit_satisfiesInitMeshApprox (M : ℕ) [NeZero M] :
    SatisfiesInitMeshApprox 100000 (1 / 10000) M (fun u ↦ (1 / 10 ^ 24 : ℝ) * (u ^ 2 - 1) ^ 2 / 4)
      (erratumInit 100000) := by
  let L : ℝ := 100000
  let ε : ℝ := 1 / 10000
  let F : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u ^ 2 - 1) ^ 2 / 4
  let uInit : ℝ × ℝ → ℝ := erratumInit 100000
  have hL : (0 : ℝ) < L := by norm_num [L]
  have hL_ne : L ≠ 0 := hL.ne'
  let k : ℝ := 2 * Real.pi / L
  have hk_pos : 0 < k := by dsimp [k]; positivity
  have hk_lt : k < 1 / 10000 := by
    have hpi : Real.pi < 4 := Real.pi_lt_four
    dsimp [k, L]; linarith
  obtain ⟨hg0, hg1, hg2, hg3, hg4, hsq1, hsq2, hsq3, hsq4⟩ := erratumInit_slice_derivs L hL
  obtain ⟨hφx_bd, hφy_bd⟩ := erratumInit_grad_pt_le hL
  let g : ℝ → ℝ := erratumPsi L
  let g₁ : ℝ → ℝ := fun t ↦ -(2 / 3) * k * Real.sin (k * t)
  let g₂ : ℝ → ℝ := fun t ↦ -(2 / 3) * k ^ 2 * Real.cos (k * t)
  let g₃ : ℝ → ℝ := fun t ↦ (2 / 3) * k ^ 3 * Real.sin (k * t)
  let g₄ : ℝ → ℝ := fun t ↦ (2 / 3) * k ^ 4 * Real.cos (k * t)
  have hper : ∀ x y : ℝ, uInit (x + L, y) = uInit (x, y) ∧ uInit (x, y + L) = uInit (x, y) :=
    fun x y ↦ ⟨by dsimp [uInit, erratumInit]; rw [erratumPsi_periodic L x hL_ne],
      by dsimp [uInit, erratumInit]; rw [erratumPsi_periodic L y hL_ne]⟩
  let φx : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.2 ^ 2 * (2 * g p.1 * g₁ p.1)
  let φxx : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.2 ^ 2 * (2 * g₁ p.1 ^ 2 + 2 * g p.1 * g₂ p.1)
  let φxxx : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.2 ^ 2 * (6 * g₁ p.1 * g₂ p.1 + 2 * g p.1 * g₃ p.1)
  let φxxxx : ℝ × ℝ → ℝ := fun p ↦
    -2 * g p.2 ^ 2 * (6 * g₂ p.1 ^ 2 + 8 * g₁ p.1 * g₃ p.1 + 2 * g p.1 * g₄ p.1)
  let φy : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.1 ^ 2 * (2 * g p.2 * g₁ p.2)
  let φyy : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.1 ^ 2 * (2 * g₁ p.2 ^ 2 + 2 * g p.2 * g₂ p.2)
  let φyyy : ℝ × ℝ → ℝ := fun p ↦ -2 * g p.1 ^ 2 * (6 * g₁ p.2 * g₂ p.2 + 2 * g p.2 * g₃ p.2)
  let φyyyy : ℝ × ℝ → ℝ := fun p ↦
    -2 * g p.1 ^ 2 * (6 * g₂ p.2 ^ 2 + 8 * g₁ p.2 * g₃ p.2 + 2 * g p.2 * g₄ p.2)
  have hux1 : ∀ x y, HasDerivAt (fun t ↦ uInit (t, y)) (φx (x, y)) x := fun x y ↦ by
    have hfun : (fun t ↦ uInit (t, y)) = fun t ↦ 1 + (-2 * g y ^ 2) * g t ^ 2 := by
      ext t; simp [uInit, erratumInit, g]; ring
    rw [hfun]; exact ((hsq1 x).const_mul (-2 * g y ^ 2)).const_add 1
  have hux2 : ∀ x y, HasDerivAt (fun t ↦ φx (t, y)) (φxx (x, y)) x := fun x y ↦
    (hsq2 x).const_mul (-2 * g y ^ 2)
  have hux3 : ∀ x y, HasDerivAt (fun t ↦ φxx (t, y)) (φxxx (x, y)) x := fun x y ↦
    (hsq3 x).const_mul (-2 * g y ^ 2)
  have hux4 : ∀ x y, HasDerivAt (fun t ↦ φxxx (t, y)) (φxxxx (x, y)) x := fun x y ↦
    (hsq4 x).const_mul (-2 * g y ^ 2)
  have huy1 : ∀ x y, HasDerivAt (fun t ↦ uInit (x, t)) (φy (x, y)) y := fun x y ↦ by
    have hfun : (fun t ↦ uInit (x, t)) = fun t ↦ 1 + (-2 * g x ^ 2) * g t ^ 2 := by
      ext t; simp [uInit, erratumInit, g]; ring
    rw [hfun]; exact ((hsq1 y).const_mul (-2 * g x ^ 2)).const_add 1
  have huy2 : ∀ x y, HasDerivAt (fun t ↦ φy (x, t)) (φyy (x, y)) y := fun x y ↦
    (hsq2 y).const_mul (-2 * g x ^ 2)
  have huy3 : ∀ x y, HasDerivAt (fun t ↦ φyy (x, t)) (φyyy (x, y)) y := fun x y ↦
    (hsq3 y).const_mul (-2 * g x ^ 2)
  have huy4 : ∀ x y, HasDerivAt (fun t ↦ φyyy (x, t)) (φyyyy (x, y)) y := fun x y ↦
    (hsq4 y).const_mul (-2 * g x ^ 2)
  have hgsq : ∀ t : ℝ, g t ^ 2 ≤ 1 := fun t ↦ by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg0 t) 2
  have hbd2 : ∀ t : ℝ, |2 * g₁ t ^ 2 + 2 * g t * g₂ t| ≤ 4 * k ^ 2 := fun t ↦ by
    have h1 : |g₁ t ^ 2| ≤ k ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg1 t) 2
    have h2 : |g t * g₂ t| ≤ k ^ 2 := by
      rw [abs_mul]; simpa only [one_mul] using
        mul_le_mul (hg0 t) (hg2 t) (abs_nonneg _) zero_le_one
    calc |2 * g₁ t ^ 2 + 2 * g t * g₂ t| ≤ |2 * g₁ t ^ 2| + |2 * g t * g₂ t| := abs_add_le _ _
      _ = 2 * |g₁ t ^ 2| + 2 * |g t * g₂ t| := by
          rw [mul_assoc 2 (g t), abs_mul, abs_mul, abs_of_pos zero_lt_two]
      _ ≤ 2 * k ^ 2 + 2 * k ^ 2 := by linarith
      _ = 4 * k ^ 2 := by ring
  have hbd4 : ∀ t : ℝ, |6 * g₂ t ^ 2 + 8 * g₁ t * g₃ t + 2 * g t * g₄ t| ≤ 16 * k ^ 4 := fun t ↦ by
    have h1 : |g₂ t ^ 2| ≤ k ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      calc g₂ t ^ 2 = |g₂ t| ^ 2 := (sq_abs _).symm
        _ ≤ (k ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg2 t) 2
        _ = k ^ 4 := by ring
    have h2 : |g₁ t * g₃ t| ≤ k ^ 4 := by
      rw [abs_mul]
      calc |g₁ t| * |g₃ t| ≤ k * k ^ 3 :=
            mul_le_mul (hg1 t) (hg3 t) (abs_nonneg _) hk_pos.le
        _ = k ^ 4 := by ring
    have h3 : |g t * g₄ t| ≤ k ^ 4 := by
      rw [abs_mul]; simpa only [one_mul] using
        mul_le_mul (hg0 t) (hg4 t) (abs_nonneg _) zero_le_one
    have h12 : |6 * g₂ t ^ 2 + 8 * g₁ t * g₃ t| ≤ |6 * g₂ t ^ 2| + |8 * g₁ t * g₃ t| :=
      abs_add_le _ _
    have htri4 : |6 * g₂ t ^ 2 + 8 * g₁ t * g₃ t + 2 * g t * g₄ t| ≤
        |6 * g₂ t ^ 2 + 8 * g₁ t * g₃ t| + |2 * g t * g₄ t| := abs_add_le _ _
    have h6 : |6 * g₂ t ^ 2| = 6 * |g₂ t ^ 2| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have h8 : |8 * g₁ t * g₃ t| = 8 * |g₁ t * g₃ t| := by
      rw [mul_assoc 8, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have h2' : |2 * g t * g₄ t| = 2 * |g t * g₄ t| := by
      rw [mul_assoc 2, abs_mul, abs_of_pos zero_lt_two]
    linarith
  have hBxx : ∀ p : ℝ × ℝ, |φxx p| ≤ 8 * k ^ 2 := fun p ↦ by
    dsimp only [φxx]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _)]
    calc 2 * g p.2 ^ 2 * |2 * g₁ p.1 ^ 2 + 2 * g p.1 * g₂ p.1|
        ≤ 2 * 1 * (4 * k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hgsq p.2) zero_le_two) (hbd2 p.1)
            (abs_nonneg _) (by norm_num)
      _ = 8 * k ^ 2 := by ring
  have hByy : ∀ p : ℝ × ℝ, |φyy p| ≤ 8 * k ^ 2 := fun p ↦ by
    dsimp only [φyy]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _)]
    calc 2 * g p.1 ^ 2 * |2 * g₁ p.2 ^ 2 + 2 * g p.2 * g₂ p.2|
        ≤ 2 * 1 * (4 * k ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hgsq p.1) zero_le_two) (hbd2 p.2)
            (abs_nonneg _) (by norm_num)
      _ = 8 * k ^ 2 := by ring
  have hBxxxx : ∀ x y : ℝ, |φxxxx (x, y)| ≤ 32 * k ^ 4 := fun x y ↦ by
    dsimp only [φxxxx]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _)]
    calc 2 * g y ^ 2 * |6 * g₂ x ^ 2 + 8 * g₁ x * g₃ x + 2 * g x * g₄ x|
        ≤ 2 * 1 * (16 * k ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hgsq y) zero_le_two) (hbd4 x)
            (abs_nonneg _) (by norm_num)
      _ = 32 * k ^ 4 := by ring
  have hByyyy : ∀ x y : ℝ, |φyyyy (x, y)| ≤ 32 * k ^ 4 := fun x y ↦ by
    dsimp only [φyyyy]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_nonneg (sq_nonneg _)]
    calc 2 * g x ^ 2 * |6 * g₂ y ^ 2 + 8 * g₁ y * g₃ y + 2 * g y * g₄ y|
        ≤ 2 * 1 * (16 * k ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hgsq x) zero_le_two) (hbd4 y)
            (abs_nonneg _) (by norm_num)
      _ = 32 * k ^ 4 := by ring
  have hh_le_L : meshStep L M ≤ L := by
    rw [meshStep_def]
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (NeZero.one_le : 1 ≤ M)
    exact div_le_self hL.le hM1
  have hgrad_norm : ‖discreteGrad L M (gridRestrict L M uInit)‖ ≤ 4 * k + 4 * k ^ 2 * L := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
    have hdx_err := norm_discreteGrad_gridRestrict_sub_le (L := L) (M := M) (B := 8 * k ^ 2)
      hL hper hux1 hux2 huy1 huy2 (fun x y ↦ hBxx (x, y)) (fun x y ↦ hByy (x, y))
    have hdiff := norm_le_pi_norm (discreteGrad L M (gridRestrict L M uInit) -
      fun q ↦ (φx (gridPoint L M q), φy (gridPoint L M q))) p
    have htri := norm_add_le
      ((discreteGrad L M (gridRestrict L M uInit) -
        fun q ↦ (φx (gridPoint L M q), φy (gridPoint L M q))) p)
      (φx (gridPoint L M p), φy (gridPoint L M p))
    have hsub_add : (discreteGrad L M (gridRestrict L M uInit) -
        fun q ↦ (φx (gridPoint L M q), φy (gridPoint L M q))) p +
        (φx (gridPoint L M p), φy (gridPoint L M p)) =
        discreteGrad L M (gridRestrict L M uInit) p := by simp
    rw [hsub_add] at htri
    have hpt_norm : ‖(φx (gridPoint L M p), φy (gridPoint L M p))‖ ≤ 4 * k := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hφx_bd _) (hφy_bd _)
    have herr_bd : 8 * k ^ 2 * meshStep L M / 2 ≤ 4 * k ^ 2 * L := by
      nlinarith [sq_nonneg k]
    linarith [hdiff.trans (hdx_err.trans herr_bd)]
  have hlap_norm : ‖discreteLaplacian L M (gridRestrict L M uInit)‖ ≤
      16 * k ^ 2 + 16 / 3 * k ^ 4 * L ^ 2 := by
    refine norm_grid_le_iff.mpr fun p ↦ ?_
    have hlap_err := norm_discreteLaplacian_gridRestrict_sub_le (L := L) (M := M)
      (B := 32 * k ^ 4) hL hper hux1 hux2 hux3 hux4 huy1 huy2 huy3 huy4 hBxxxx hByyyy
    have hdiff := abs_apply_le_norm (discreteLaplacian L M (gridRestrict L M uInit) -
      gridRestrict L M (fun z ↦ φxx z + φyy z)) p
    have hpt_bd : |gridRestrict L M (fun z ↦ φxx z + φyy z) p| ≤ 16 * k ^ 2 := by
      rw [gridRestrict_apply]
      exact (abs_add_le _ _).trans (by linarith [hBxx (gridPoint L M p), hByy (gridPoint L M p)])
    have herr_bd : 32 * k ^ 4 * (meshStep L M) ^ 2 / 6 ≤ 16 / 3 * k ^ 4 * L ^ 2 := by
      have hh2 : (meshStep L M) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (meshStep_nonneg hL.le) hh_le_L 2
      linarith [mul_le_mul_of_nonneg_left hh2 (by positivity : 0 ≤ 32 * k ^ 4 / 6)]
    rw [Pi.sub_apply] at hdiff
    have htri := abs_add_le (discreteLaplacian L M (gridRestrict L M uInit) p -
      gridRestrict L M (fun z ↦ φxx z + φyy z) p)
      (gridRestrict L M (fun z ↦ φxx z + φyy z) p)
    rw [sub_add_cancel] at htri
    linarith [hdiff.trans (hlap_err.trans herr_bd)]
  have hgrad_bd : 4 * k + 4 * k ^ 2 * L ≤ 1 / 100 := by
    have hk2 : k ^ 2 ≤ (1 / 10000) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt.le 2
    dsimp [L] at hk2 ⊢; linarith
  have hlap_bd : 16 * k ^ 2 + 16 / 3 * k ^ 4 * L ^ 2 ≤ 1 / L := by
    have hk2 : k ^ 2 ≤ 1 / 100000000 := by
      calc k ^ 2 ≤ (1 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hk_pos.le hk_lt.le 2
        _ = 1 / 100000000 := by norm_num
    have hk4 : k ^ 4 ≤ 1 / 10000000000000000 := by
      calc k ^ 4 = (k ^ 2) ^ 2 := by ring
        _ ≤ (1 / 100000000 : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg k) hk2 2
        _ = 1 / 10000000000000000 := by norm_num
    have hL2 : L ^ 2 = 10000000000 := by norm_num [L]
    have h1L : (1 / L : ℝ) = 1 / 100000 := by norm_num [L]
    have h163 : 16 / 3 * k ^ 4 * L ^ 2 ≤ 16 / 3 * (1 / 10000000000000000) * 10000000000 := by
      rw [hL2]; gcongr
    have h16 : 16 * k ^ 2 ≤ 16 / 100000000 := by
      calc 16 * k ^ 2 ≤ 16 * (1 / 100000000 : ℝ) := mul_le_mul_of_nonneg_left hk2 (by norm_num)
        _ = 16 / 100000000 := by norm_num
    have hsum : 16 * k ^ 2 + 16 / 3 * k ^ 4 * L ^ 2 ≤
        16 / 100000000 + 16 / 3 * (1 / 10000000000000000) * 10000000000 :=
      add_le_add h16 h163
    have hnum : (16 / 100000000 +
        16 / 3 * (1 / 10000000000000000) * 10000000000 : ℝ) ≤ 1 / 100000 := by norm_num
    rw [h1L]; exact hsum.trans hnum
  rw [satisfiesInitMeshApprox_def]
  constructor
  · have hE_nonneg : 0 ≤ allenCahnEnergy L ε F uInit := by
      rw [allenCahnEnergy_def, allenCahnPotentialEnergy_def, boxIntegral_def]
      refine add_nonneg (mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg hL.le fun x _ ↦
          intervalIntegral.integral_nonneg hL.le fun y _ ↦
            add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (intervalIntegral.integral_nonneg hL.le fun x _ ↦
          intervalIntegral.integral_nonneg hL.le fun y _ ↦ by dsimp [F]; positivity)
    have hdir_le : (ε ^ 2 / 2) *
        (discreteVecL2Norm L M (discreteGrad L M (gridRestrict L M uInit))) ^ 2 ≤ 1 / 2 := by
      have hvec := (discreteVecL2Norm_le_sqrt_two_mul_norm hL.le
        (discreteGrad L M (gridRestrict L M uInit))).trans
        (mul_le_mul_of_nonneg_left (hgrad_norm.trans hgrad_bd) (by positivity))
      have hsq : (discreteVecL2Norm L M (discreteGrad L M (gridRestrict L M uInit))) ^ 2 ≤
          (Real.sqrt 2 * L * (1 / 100)) ^ 2 :=
        pow_le_pow_left₀ (discreteVecL2Norm_nonneg L M _) hvec 2
      have hcalc : (Real.sqrt 2 * L * (1 / 100)) ^ 2 = 2 * L ^ 2 / 10000 := by
        calc (Real.sqrt 2 * L * (1 / 100)) ^ 2 = (Real.sqrt 2) ^ 2 * L ^ 2 * (1 / 10000) := by ring
          _ = 2 * L ^ 2 / 10000 := by rw [Real.sq_sqrt zero_le_two]; ring
      rw [hcalc] at hsq
      have hmul : (ε ^ 2 / 2) *
          (discreteVecL2Norm L M (discreteGrad L M (gridRestrict L M uInit))) ^ 2 ≤
          (ε ^ 2 / 2) * (2 * L ^ 2 / 10000) :=
        mul_le_mul_of_nonneg_left hsq (div_nonneg (sq_nonneg ε) zero_le_two)
      have hval : (ε ^ 2 / 2) * (2 * L ^ 2 / 10000) = 1 / 100 := by
        dsimp only [ε, L]; norm_num
      exact (hmul.trans_eq hval).trans (by norm_num)
    have hpot_le : discretePotentialEnergy L M F (gridRestrict L M uInit) ≤ 1 / 2 := by
      have hF_le : ∀ p : ZMod M × ZMod M, F (gridRestrict L M uInit p) ≤ 1 / 10 ^ 24 := fun p ↦ by
        have habs := erratumInit_abs_le_one L (gridPoint L M p)
        have hsq : (gridRestrict L M uInit p) ^ 2 ≤ 1 := by
          rw [gridRestrict_apply]
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hu2 : (gridRestrict L M uInit p ^ 2 - 1) ^ 2 ≤ 1 := by
          have h0 : -1 ≤ gridRestrict L M uInit p ^ 2 - 1 := by
            linarith [sq_nonneg (gridRestrict L M uInit p)]
          have h1 : gridRestrict L M uInit p ^ 2 - 1 ≤ 0 := by linarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 24 / 4)
        have heqF : F (gridRestrict L M uInit p) =
            1 / 10 ^ 24 / 4 * (gridRestrict L M uInit p ^ 2 - 1) ^ 2 := by
          dsimp [F]; ring
        rw [heqF]; linarith
      have hsum : discretePotentialEnergy L M F (gridRestrict L M uInit) ≤
          L ^ 2 * (1 / 10 ^ 24) := by
        rw [discretePotentialEnergy_def, discreteInner_def]
        have hs : ∑ p : ZMod M × ZMod M, F (gridRestrict L M uInit p) * 1 ≤
            ∑ _p : ZMod M × ZMod M, (1 / 10 ^ 24 : ℝ) :=
          Finset.sum_le_sum fun p _ ↦ by simpa only [mul_one] using hF_le p
        refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        calc (meshStep L M) ^ 2 * ((M * M : ℕ) * (1 / 10 ^ 24 : ℝ))
            = ((M : ℝ) ^ 2 * (meshStep L M) ^ 2) * (1 / 10 ^ 24 : ℝ) := by push_cast; ring
          _ = L ^ 2 * (1 / 10 ^ 24 : ℝ) := by rw [sq_mul_meshStep_sq]
      have hL2 : L ^ 2 * (1 / 10 ^ 24 : ℝ) ≤ 1 / 2 := by norm_num [L]
      linarith
    have hsum_dis : discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit) ≤ 1 := by
      rw [discreteAllenCahnEnergy_def]; linarith
    have hfin : discreteAllenCahnEnergy L M ε F (gridRestrict L M uInit) ≤
        allenCahnEnergy L ε F uInit + 1 := by linarith
    exact hfin
  · have hnorm_le : discreteL2Norm L M (discreteLaplacian L M (gridRestrict L M uInit)) ≤ 1 :=
      (discreteL2Norm_le_mul_norm hL.le _).trans
        ((mul_le_mul_of_nonneg_left (hlap_norm.trans hlap_bd) hL.le).trans_eq
          (by rw [one_div, mul_inv_cancel₀ hL_ne]))
    linarith [continuousL2Norm_nonneg L (continuousLaplacian uInit)]

private lemma erratumInit_gridRestrict_three (p : ZMod 3 × ZMod 3) :
    gridRestrict 100000 3 (erratumInit 100000) p = if p = 0 then -1 else 1 := by
  have hcos_zmod : ∀ i : ZMod 3,
      Real.cos (2 * Real.pi * ((i.val : ℝ) * meshStep 100000 3) / 100000) =
        if i = 0 then 1 else -(1 / 2) := by
    intro i
    fin_cases i
    · change Real.cos (2 * Real.pi * ((ZMod.val (0 : ZMod 3) : ℝ) *
          meshStep 100000 3) / 100000) = 1
      simp
    · change Real.cos (2 * Real.pi * ((ZMod.val (1 : ZMod 3) : ℝ) *
          meshStep 100000 3) / 100000) = -(1 / 2)
      have harg : 2 * Real.pi * ((ZMod.val (1 : ZMod 3) : ℝ) * meshStep 100000 3) / 100000 =
          Real.pi - Real.pi / 3 := by
        rw [show (1 : ZMod 3).val = 1 from rfl, meshStep_def]; push_cast; ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    · change Real.cos (2 * Real.pi * ((ZMod.val (2 : ZMod 3) : ℝ) *
          meshStep 100000 3) / 100000) = -(1 / 2)
      have harg : 2 * Real.pi * ((ZMod.val (2 : ZMod 3) : ℝ) * meshStep 100000 3) / 100000 =
          Real.pi / 3 + Real.pi := by
        rw [show (2 : ZMod 3).val = 2 from rfl, meshStep_def]; push_cast; ring
      rw [harg, Real.cos_add_pi, Real.cos_pi_div_three]
  rw [gridRestrict_apply, erratumInit, gridPoint_def, erratumPsi, erratumPsi, hcos_zmod p.1,
    hcos_zmod p.2]
  by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;>
    simp [Prod.ext_iff, hp1, hp2]; norm_num

private lemma sESAV2_erratum_step_bounds :
    let L : ℝ := 100000
    let ε : ℝ := 1 / 10000
    let β : ℝ := 1
    let F : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u ^ 2 - 1) ^ 2 / 4
    let f : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u - u ^ 3)
    let κ : ℝ := derivSupNorm β f
    let uInit : ℝ × ℝ → ℝ := erratumInit L
    let u0 : ZMod 3 × ZMod 3 → ℝ := gridRestrict L 3 uInit
    let τ : ℝ := (κ * savWeightUpperBound L ε β F uInit / 2 + ε ^ 2 / (meshStep L 3) ^ 2)⁻¹
    0 < τ ∧ 1 < (sESAV2Seq L ε κ τ 3 F f u0 1).1 (0, 0) := by
  let L : ℝ := 100000
  let ε : ℝ := 1 / 10000
  let β : ℝ := 1
  let F : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u ^ 2 - 1) ^ 2 / 4
  let f : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u - u ^ 3)
  let κ : ℝ := derivSupNorm β f
  let uInit : ℝ × ℝ → ℝ := erratumInit L
  let u0 : ZMod 3 × ZMod 3 → ℝ := gridRestrict L 3 uInit
  have hL : (0 : ℝ) < L := by norm_num [L]
  have hF_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 2 F x := fun _ _ ↦ by
    dsimp [F]; fun_prop
  have hf_reg : ∀ x ∈ Set.Icc (-β) β, ContDiffAt ℝ 1 f x := fun _ _ ↦ by
    dsimp [f]; fun_prop
  have hκ_eq : κ = 2 / 10 ^ 24 := by
    dsimp only [κ, f, β]
    have hderiv : ∀ u : ℝ, deriv (fun z : ℝ ↦ (1 / 10 ^ 24 : ℝ) * (z - z ^ 3)) u =
        (1 / 10 ^ 24 : ℝ) * (1 - 3 * u ^ 2) := fun u ↦
      ((((hasDerivAt_id u).sub (hasDerivAt_pow 3 u)).const_mul
        (1 / 10 ^ 24 : ℝ)).congr_deriv (by ring)).deriv
    apply le_antisymm
    · rw [derivSupNorm_def]
      refine csSup_le ⟨|(deriv f 0)|, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      rw [hderiv u]
      exact abs_le.mpr ⟨by nlinarith [hu.1, hu.2], by nlinarith [sq_nonneg u]⟩
    · have hle := abs_deriv_le_derivSupNorm hf_reg (ξ := 1) ⟨by norm_num, by norm_num⟩
      rw [hderiv 1] at hle
      simpa only [f] using hle.trans_eq' (by norm_num)
  have hG_le : savWeightUpperBound L ε β F uInit ≤ 7 / 2 := by
    have hE_le : allenCahnEnergy L ε F uInit ≤ 1 / 4 := by
      obtain ⟨hφx_bd, hφy_bd⟩ := erratumInit_grad_pt_le hL
      let k : ℝ := 2 * Real.pi / L
      let g := erratumPsi L
      let g₁ := fun t ↦ -(2 / 3) * k * Real.sin (k * t)
      have hgrad_pt : ∀ p : ℝ × ℝ, (partialX uInit p) ^ 2 + (partialY uInit p) ^ 2 ≤ 32 * k ^ 2 :=
        fun p ↦ by
          have hx : partialX uInit p = -2 * g p.2 ^ 2 * (2 * g p.1 * g₁ p.1) := by
            rw [partialX_def]
            have hfun : (fun t ↦ uInit (t, p.2)) = fun t ↦ 1 + (-2 * g p.2 ^ 2) * g t ^ 2 := by
              ext t; simp [uInit, erratumInit, g]; ring
            have h1 := ((erratumPsi_derivs L).1 p.1).pow 2
            rw [hfun]
            exact (((h1.const_mul (-2 * g p.2 ^ 2)).const_add 1).congr_deriv
              (by dsimp [g, g₁]; ring)).deriv
          have hy : partialY uInit p = -2 * g p.1 ^ 2 * (2 * g p.2 * g₁ p.2) := by
            rw [partialY_def]
            have hfun : (fun t ↦ uInit (p.1, t)) = fun t ↦ 1 + (-2 * g p.1 ^ 2) * g t ^ 2 := by
              ext t; simp [uInit, erratumInit, g]; ring
            have h1 := ((erratumPsi_derivs L).1 p.2).pow 2
            rw [hfun]
            exact (((h1.const_mul (-2 * g p.1 ^ 2)).const_add 1).congr_deriv
              (by dsimp [g, g₁]; ring)).deriv
          have hx2 : (partialX uInit p) ^ 2 ≤ 16 * k ^ 2 := by
            have hax : |partialX uInit p| ≤ 4 * k := by rw [hx]; exact hφx_bd p
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hax 2
            rw [sq_abs, mul_pow] at hsq
            exact hsq.trans_eq (by ring)
          have hy2 : (partialY uInit p) ^ 2 ≤ 16 * k ^ 2 := by
            have hay : |partialY uInit p| ≤ 4 * k := by rw [hy]; exact hφy_bd p
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hay 2
            rw [sq_abs, mul_pow] at hsq
            exact hsq.trans_eq (by ring)
          linarith
      have huInit_c2 : ContDiff ℝ 2 uInit := by
        have heq : uInit = fun p : ℝ × ℝ ↦
            1 - 2 * ((1 + 2 * Real.cos (k * p.1)) / 3) ^ 2 *
              ((1 + 2 * Real.cos (k * p.2)) / 3) ^ 2 := by
          ext p; simp only [uInit, erratumInit, erratumPsi, k]; ring_nf
        rw [heq]; fun_prop
      have hgrad_cont : Continuous (fun p ↦ (partialX uInit p) ^ 2 + (partialY uInit p) ^ 2) :=
        ((Continuous.partialX_of_contDiff (huInit_c2.of_le (by norm_cast))).pow 2).add
          ((Continuous.partialY_of_contDiff (huInit_c2.of_le (by norm_cast))).pow 2)
      have hdir_box := boxIntegral_mono hL.le hgrad_cont continuous_const
        fun p _ ↦ hgrad_pt p
      rw [boxIntegral_const] at hdir_box
      have hF_pt : ∀ p : ℝ × ℝ, F (uInit p) ≤ 1 / 10 ^ 24 := fun p ↦ by
        have habs := erratumInit_abs_le_one L p
        have hsq : (uInit p) ^ 2 ≤ 1 := by
          simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hu2 : (uInit p ^ 2 - 1) ^ 2 ≤ 1 := by
          have h0 : -1 ≤ uInit p ^ 2 - 1 := by linarith [sq_nonneg (uInit p)]
          have h1 : uInit p ^ 2 - 1 ≤ 0 := by linarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hu2 (by norm_num : (0 : ℝ) ≤ 1 / 10 ^ 24 / 4)
        have heqF : F (uInit p) = 1 / 10 ^ 24 / 4 * (uInit p ^ 2 - 1) ^ 2 := by dsimp [F]; ring
        rw [heqF]; linarith
      have hpot_box := boxIntegral_mono hL.le
        ((contDiff_comp_of_contDiffAt_Icc huInit_c2 (erratumInit_abs_le_one L) hF_reg).continuous)
        continuous_const fun p _ ↦ hF_pt p
      rw [boxIntegral_const] at hpot_box
      have hpi : Real.pi < 4 := Real.pi_lt_four
      have hk_bd : k ^ 2 ≤ 64 / 10000000000 := by
        have hk1 : k ≤ 8 / 100000 := by dsimp [k, L]; linarith
        calc k ^ 2 ≤ (8 / 100000 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hk1 2
          _ = 64 / 10000000000 := by norm_num
      rw [allenCahnEnergy_def, allenCahnPotentialEnergy_def]
      have hdir_mul := mul_le_mul_of_nonneg_left hdir_box (by positivity : 0 ≤ ε ^ 2 / 2)
      have hL2 : L ^ 2 * (32 * k ^ 2) ≤ 32 * 64 := by
        have : L ^ 2 = 10000000000 := by norm_num [L]
        nlinarith
      have hdir_num : (ε ^ 2 / 2) * (L ^ 2 * (32 * k ^ 2)) ≤ 1 / 5 := by
        have h1 : ε ^ 2 / 2 * (L ^ 2 * (32 * k ^ 2)) ≤ (1 / 200000000 : ℝ) * (32 * 64) := by
          have hε : ε ^ 2 / 2 = 1 / 200000000 := by norm_num [ε]
          rw [hε]; exact mul_le_mul_of_nonneg_left hL2 (by norm_num)
        linarith
      have hpot_num : L ^ 2 * (1 / 10 ^ 24 : ℝ) ≤ 1 / 50 := by norm_num [L]
      have hsum_dir : ε ^ 2 / 2 * boxIntegral L
            (fun p ↦ partialX uInit p ^ 2 + partialY uInit p ^ 2) ≤ 1 / 5 :=
        hdir_mul.trans hdir_num
      exact (add_le_add hsum_dir (hpot_box.trans hpot_num)).trans (by norm_num)
    have hCstar : potentialLowerBound L β F = 0 := by
      rw [potentialLowerBound_def]
      have hnonpos : sSup ((fun x ↦ -F x) '' Set.Icc (-β) β) ≤ 0 := by
        refine Real.sSup_nonpos ?_
        rintro _ ⟨x, _, rfl⟩
        dsimp [F]; norm_num [div_nonneg, sq_nonneg]
      rw [max_eq_left hnonpos, mul_zero]
    rw [savWeightUpperBound_def, hCstar, add_zero]
    calc Real.exp (allenCahnEnergy L ε F uInit + 1)
        ≤ Real.exp (1 + 1 / 4) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * Real.exp (1 / 4) := Real.exp_add 1 (1 / 4)
      _ ≤ 7 / 2 := by
          have hexp1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          have hexp14 : Real.exp (1 / 4 : ℝ) < 1.285 := by
            have hb := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by norm_num)
            have h1 : |Real.exp (1 / 4) - (1 + 1 / 4 + (1 / 4) ^ 2 / 2)| ≤
                (1 / 4 : ℝ) ^ 3 * (4 / (6 * 3)) := by
              simpa [Finset.sum_range_succ, Nat.factorial] using hb
            linarith [(abs_le.mp h1).2]
          nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 4 : ℝ)]
  let τ : ℝ := (κ * savWeightUpperBound L ε β F uInit / 2 + ε ^ 2 / (meshStep L 3) ^ 2)⁻¹
  have hh3 : meshStep L 3 = 100000 / 3 := by norm_num [meshStep_def, L]
  have hα_val : ε ^ 2 / (meshStep L 3) ^ 2 = 9 / 1000000000000000000 := by
    rw [hh3]; norm_num [ε]
  let α : ℝ := ε ^ 2 / (meshStep L 3) ^ 2
  have hα_pos : 0 < α := by
    change 0 < ε ^ 2 / (meshStep L 3) ^ 2
    rw [hα_val]; norm_num
  have hτ_pos : 0 < τ := by
    dsimp [τ]
    exact inv_pos.mpr (add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (derivSupNorm_nonneg β f)
        (savWeightUpperBound_pos L ε β F uInit).le) (by norm_num)) hα_pos)
  have hFu0 : ∀ p : ZMod 3 × ZMod 3, F (u0 p) = 0 ∧ f (u0 p) = 0 := fun p ↦ by
    have hval := erratumInit_gridRestrict_three p
    change u0 p = if p = 0 then -1 else 1 at hval
    rw [hval]
    split_ifs <;> norm_num [F, f]
  have hs0 : discretePotentialEnergy L 3 F u0 = 0 := by
    rw [discretePotentialEnergy_def, discreteInner_def]
    simp only [fun p ↦ (hFu0 p).1, zero_mul, Finset.sum_const_zero, mul_zero]
  have hg0 : savWeight L 3 F u0 (discretePotentialEnergy L 3 F u0) = 1 :=
    savWeight_discretePotentialEnergy L 3 F u0
  have hpred_eq := sESAV1Step_spec (L := L) (ε := ε) (κ := κ) (τ := τ / 2) (M := 3)
    F f u0 (discretePotentialEnergy L 3 F u0) hL (derivSupNorm_nonneg β f) (half_pos hτ_pos)
  let uHat := (sESAV1Step L ε κ (τ / 2) 3 F f u0 (discretePotentialEnergy L 3 F u0)).1
  let sHat := (sESAV1Step L ε κ (τ / 2) 3 F f u0 (discretePotentialEnergy L 3 F u0)).2
  have hsHat : sHat = 0 := by
    rw [show sHat = (sESAV1Step L ε κ (τ / 2) 3 F f u0
        (discretePotentialEnergy L 3 F u0)).2 from rfl, sESAV1Step_snd, hs0,
      show (fun p : ZMod 3 × ZMod 3 ↦ f (u0 p)) = 0 from funext fun p ↦ (hFu0 p).2,
      discreteInner_zero_left, mul_zero, sub_zero]
  have hmbp_f : SatisfiesMBPCondition 1 f := by
    rw [satisfiesMBPCondition_def]; norm_num [f]
  have huHat_mbp : ‖uHat‖ ≤ 1 := norm_uNext_le_of_isSESAV1Step hL (half_pos hτ_pos) hmbp_f
    hf_reg (le_refl κ) (norm_gridRestrict_le fun p ↦ erratumInit_abs_le_one L (gridPoint L 3 p))
    hpred_eq
  have hgHat_pos : 0 < savWeight L 3 F uHat sHat := savWeight_pos L 3 F uHat sHat
  have hgHat_le : savWeight L 3 F uHat sHat ≤ 3 := by
    have hpot_ge : 0 ≤ discretePotentialEnergy L 3 F uHat := by
      rw [discretePotentialEnergy_def, discreteInner_def]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun p _ ↦ by dsimp [F]; positivity)
    rw [savWeight_eq_exp_sub, hsHat, zero_sub]
    exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpot_ge)).trans (by norm_num)
  let gHat := savWeight L 3 F uHat sHat
  let η : ℝ := κ * gHat
  have hη_nn : 0 ≤ η := mul_nonneg (derivSupNorm_nonneg β f) hgHat_pos.le
  have hη_le : η ≤ 6 / 10 ^ 24 := by
    dsimp [η]; rw [hκ_eq]
    linarith [mul_le_mul_of_nonneg_left hgHat_le (by norm_num : (0 : ℝ) ≤ 2 / 10 ^ 24)]
  let d : ℝ := 2 / τ - 2 * α
  have h2τ_eq : 2 / τ = κ * savWeightUpperBound L ε β F uInit + 2 * α := by
    have hinv : τ⁻¹ = κ * savWeightUpperBound L ε β F uInit / 2 + α := by
      dsimp only [τ, α]; rw [inv_inv]
    linarith [show 2 / τ = 2 * τ⁻¹ from by ring]
  have hd_nn : 0 ≤ d := by
    dsimp [d]; rw [h2τ_eq, add_sub_cancel_right]
    exact mul_nonneg (derivSupNorm_nonneg β f) (savWeightUpperBound_pos L ε β F uInit).le
  have hd_le : d ≤ 7 / 10 ^ 24 := by
    dsimp [d]; rw [h2τ_eq, add_sub_cancel_right, hκ_eq]
    linarith [mul_le_mul_of_nonneg_left hG_le (by norm_num : (0 : ℝ) ≤ 2 / 10 ^ 24)]
  have hf_hat : ∀ p : ZMod 3 × ZMod 3, |f (uHat p) + κ * uHat p| ≤ κ := fun p ↦ by
    have h1 := abs_reaction_add_smul_le hmbp_f
      hf_reg (le_refl κ) (abs_le.mp ((abs_apply_le_norm uHat p).trans huHat_mbp))
    simpa only [β, mul_one] using h1
  let u1 := (sESAV2Seq L ε κ τ 3 F f u0 1).1
  have hstep0 := (isSESAV2Rollout_sESAV2Seq (L := L) (ε := ε) (κ := κ) (τ := τ) (M := 3)
    F f u0 hL (derivSupNorm_nonneg β f) hτ_pos).step 0
  obtain ⟨_, hu1_eq, _⟩ := (isSESAV2Step_iff_var hτ_pos).mp hstep0
  change _ = _ at hu1_eq
  have hpred_eq0 : ((fun n ↦ (sESAV2HatSeq L ε κ τ 3 F f u0 n).1) 0,
      (fun n ↦ (sESAV2HatSeq L ε κ τ 3 F f u0 n).2) 0) = (uHat, sHat) := by
    simp [sESAV2HatSeq_def, uHat, sHat, hs0]
  have huHat_eq0 : (sESAV2HatSeq L ε κ τ 3 F f u0 0).1 = uHat := congrArg Prod.fst hpred_eq0
  have hsHat_eq0 : (sESAV2HatSeq L ε κ τ 3 F f u0 0).2 = sHat := congrArg Prod.snd hpred_eq0
  rw [huHat_eq0, hsHat_eq0] at hu1_eq
  let v0 : ZMod 3 × ZMod 3 → ℝ := fun p ↦
    if p = 0 then 7 / 5 else if p.1 = 0 ∨ p.2 = 0 then 3 / 5 else 4 / 5
  let A : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ :=
    (2 / τ + η) • (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) -
      ε ^ 2 • discreteLaplacianMatrix L 3
  have hA_mul : ∀ w : ZMod 3 × ZMod 3 → ℝ, ∀ p : ZMod 3 × ZMod 3,
      (A *ᵥ w) p = (2 * α + d + η) * w p - α *
        (w (p.1 + 1, p.2) + w (p.1 - 1, p.2) + w (p.1, p.2 + 1) + w (p.1, p.2 - 1) - 4 * w p) :=
    fun w ⟨i, j⟩ ↦ by
      change (((2 / τ + η) • (1 : Matrix _ _ ℝ) -
        ε ^ 2 • discreteLaplacianMatrix L 3) *ᵥ w) (i, j) = _
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        ← discreteLaplacian_def, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, discreteLaplacian_apply]
      have h2τ : 2 / τ = 2 * α + d := by dsimp [d]; ring
      rw [h2τ]
      simp only [α, div_eq_mul_inv]; ring
  have hB_mul : ∀ p : ZMod 3 × ZMod 3,
      (((2 / τ - η) • (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) +
        ε ^ 2 • discreteLaplacianMatrix L 3) *ᵥ u0) p =
      (2 * α + d - η) * u0 p + α *
        (u0 (p.1 + 1, p.2) + u0 (p.1 - 1, p.2) + u0 (p.1, p.2 + 1) + u0 (p.1, p.2 - 1) -
          4 * u0 p) := fun ⟨i, j⟩ ↦ by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← discreteLaplacian_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, discreteLaplacian_apply]
    have h2τ : 2 / τ = 2 * α + d := by dsimp [d]; ring
    rw [h2τ]
    simp only [α, div_eq_mul_inv]; ring
  let r : ZMod 3 × ZMod 3 → ℝ := A *ᵥ (u1 - v0)
  have hu1_sol : A *ᵥ u1 = (((2 / τ - η) • (1 : Matrix (ZMod 3 × ZMod 3) (ZMod 3 × ZMod 3) ℝ) +
      ε ^ 2 • discreteLaplacianMatrix L 3) *ᵥ u0) +
      (2 * gHat) • (fun p ↦ f (uHat p) + κ * uHat p) := by
    simpa only [A, η, gHat, u1, sESAV2Seq_zero] using hu1_eq
  have hr_bd : ‖r‖ ≤ 100 / 10 ^ 24 := by
    refine norm_grid_le_iff.mpr fun p ↦ ?_
    have hrp : r p = (A *ᵥ u1) p - (A *ᵥ v0) p := by
      dsimp only [r]; rw [Matrix.mulVec_sub, Pi.sub_apply]
    have hdiff_v0 : (A *ᵥ v0) p = (2 * α * v0 p - α *
          (v0 (p.1 + 1, p.2) + v0 (p.1 - 1, p.2) + v0 (p.1, p.2 + 1) + v0 (p.1, p.2 - 1) -
            4 * v0 p)) + (d + η) * v0 p := by
      rw [hA_mul v0 p]; ring
    have hBu0 : (((2 / τ - η) • (1 : Matrix _ _ ℝ) + ε ^ 2 • discreteLaplacianMatrix L 3) *ᵥ
        u0) p = (2 * α * u0 p + α *
          (u0 (p.1 + 1, p.2) + u0 (p.1 - 1, p.2) + u0 (p.1, p.2 + 1) + u0 (p.1, p.2 - 1) -
            4 * u0 p)) + (d - η) * u0 p := by
      rw [hB_mul p]; ring
    have hexact : 2 * α * v0 p - α *
          (v0 (p.1 + 1, p.2) + v0 (p.1 - 1, p.2) + v0 (p.1, p.2 + 1) + v0 (p.1, p.2 - 1) -
            4 * v0 p) =
        2 * α * u0 p + α *
          (u0 (p.1 + 1, p.2) + u0 (p.1 - 1, p.2) + u0 (p.1, p.2 + 1) + u0 (p.1, p.2 - 1) -
            4 * u0 p) := by
      have hu0_val : ∀ q : ZMod 3 × ZMod 3, u0 q = if q = 0 then -1 else 1 :=
        erratumInit_gridRestrict_three
      have hz0 : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := fun z ↦ by
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hn1 : (1 : ZMod 3) ≠ 0 := by decide
      have hn2 : (2 : ZMod 3) ≠ 0 := by decide
      have ha0 : (0 : ZMod 3) + 1 = 1 ∧ (0 : ZMod 3) - 1 = 2 := by decide
      have ha1 : (1 : ZMod 3) + 1 = 2 ∧ (1 : ZMod 3) - 1 = 0 := by decide
      have ha2 : (2 : ZMod 3) + 1 = 0 ∧ (2 : ZMod 3) - 1 = 1 := by decide
      have hv_val : ∀ a b : ZMod 3, v0 (a, b) =
          if a = 0 then (if b = 0 then 7 / 5 else 3 / 5) else (if b = 0 then 3 / 5 else 4 / 5) :=
        fun a b ↦ by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
            simp [v0, Prod.ext_iff, ha, hb]
      have hu_val : ∀ a b : ZMod 3, u0 (a, b) =
          if a = 0 then (if b = 0 then -1 else 1) else 1 :=
        fun a b ↦ by
          by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
            simp [hu0_val, Prod.ext_iff, ha, hb]
      rcases p with ⟨i, j⟩
      rcases hz0 i with rfl | rfl | rfl <;> rcases hz0 j with rfl | rfl | rfl <;>
        simp [hv_val, hu_val, ha0, ha1, ha2, hn1, hn2] <;> ring
    have hu1_p := congrFun hu1_sol p
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu1_p
    rw [hrp, hu1_p, hBu0, hdiff_v0, hexact]
    have hdiff_eq : (2 * α * u0 p + α *
          (u0 (p.1 + 1, p.2) + u0 (p.1 - 1, p.2) + u0 (p.1, p.2 + 1) + u0 (p.1, p.2 - 1) -
            4 * u0 p)) + (d - η) * u0 p + 2 * gHat * (f (uHat p) + κ * uHat p) -
        ((2 * α * u0 p + α *
          (u0 (p.1 + 1, p.2) + u0 (p.1 - 1, p.2) + u0 (p.1, p.2 + 1) + u0 (p.1, p.2 - 1) -
            4 * u0 p)) + (d + η) * v0 p) =
        (d - η) * u0 p - (d + η) * v0 p + 2 * gHat * (f (uHat p) + κ * uHat p) := by ring
    rw [hdiff_eq]
    have hu0_abs : |u0 p| ≤ 1 := by
      rw [show u0 p = if p = 0 then -1 else 1 from erratumInit_gridRestrict_three p]
      split_ifs <;> norm_num
    have hv0_abs : |v0 p| ≤ 7 / 5 := by
      dsimp only [v0]; split_ifs <;> norm_num
    have h1 : |(d - η) * u0 p| ≤ 7 / 10 ^ 24 := by
      rw [abs_mul]
      have hdn : |d - η| ≤ 7 / 10 ^ 24 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |d - η| * |u0 p| ≤ (7 / 10 ^ 24) * 1 :=
            mul_le_mul hdn hu0_abs (abs_nonneg _) (by norm_num)
        _ = 7 / 10 ^ 24 := mul_one _
    have h2 : |(d + η) * v0 p| ≤ 13 / 10 ^ 24 * (7 / 5) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hd_nn hη_nn)]
      exact mul_le_mul (by linarith) hv0_abs (abs_nonneg _) (by norm_num)
    have h3 : |2 * gHat * (f (uHat p) + κ * uHat p)| ≤ 12 / 10 ^ 24 := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hgHat_pos]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hgHat_le zero_le_two) (hf_hat p)
        (abs_nonneg _) (by norm_num)
      have hrhs : 2 * 3 * κ = 12 / 10 ^ 24 := by rw [hκ_eq]; norm_num
      linarith
    have hsub12 : |(d - η) * u0 p - (d + η) * v0 p| ≤ |(d - η) * u0 p| + |(d + η) * v0 p| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((d - η) * u0 p) (-((d + η) * v0 p))
    have htri := (abs_add_le ((d - η) * u0 p - (d + η) * v0 p)
      (2 * gHat * (f (uHat p) + κ * uHat p))).trans
      (add_le_add hsub12 (le_refl _))
    linarith
  have ha_pos : 0 < 2 / τ + η := add_pos_of_pos_of_nonneg (div_pos zero_lt_two hτ_pos) hη_nn
  have ha_ge : 2 * α ≤ 2 / τ + η := by
    have h2τ : 2 / τ = 2 * α + d := by dsimp [d]; ring
    linarith
  have hdiff_norm : ‖u1 - v0‖ ≤ (2 * α)⁻¹ * (100 / 10 ^ 24) := by
    have hinv_eq : u1 - v0 = A⁻¹ *ᵥ r := by
      have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp
        (isUnit_smul_one_sub_smul_discreteLaplacianMatrix hL ha_pos (sq_nonneg ε))
      change u1 - v0 = A⁻¹ *ᵥ (A *ᵥ (u1 - v0))
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAdet, Matrix.one_mulVec]
    rw [hinv_eq]
    have hle := (norm_inv_smul_one_sub_smul_discreteLaplacianMatrix_mulVec_le hL ha_pos
      (sq_nonneg ε) r).trans (mul_le_mul_of_nonneg_left hr_bd (inv_nonneg.mpr ha_pos.le))
    have hinv_le : (2 / τ + η)⁻¹ ≤ (2 * α)⁻¹ := inv_anti₀ (by positivity) ha_ge
    exact hle.trans (mul_le_mul_of_nonneg_right hinv_le (by norm_num))
  have hsmall : (2 * α)⁻¹ * (100 / 10 ^ 24) < 1 / 5 := by
    change (2 * (ε ^ 2 / (meshStep L 3) ^ 2))⁻¹ * (100 / 10 ^ 24) < 1 / 5
    rw [hα_val]; norm_num
  have h00_diff : |u1 (0, 0) - v0 (0, 0)| < 1 / 5 :=
    ((abs_apply_le_norm (u1 - v0) (0, 0)).trans hdiff_norm).trans_lt hsmall
  have hv0_00 : v0 (0, 0) = 7 / 5 := by simp [v0]
  rw [hv0_00, abs_lt] at h00_diff
  have hu1_gt : 1 < u1 (0, 0) := by linarith
  exact ⟨hτ_pos, hu1_gt⟩

/-- **Compiling Lean disproof of the unamended 1D CFL condition on the
2D periodic mesh**: there exist `L > 0`, `ε > 0`, `β > 0`, `κ ≥ 0`, `M : ℕ` (`[NeZero M]`),
cubic double-well potential `F` and reaction `f`, smooth $L$-periodic initial datum `uInit`, and
time step `τ > 0` satisfying every hypothesis of the unamended theorem (including
`meshStep L M ≤ initMeshThreshold L ε F uInit`, `κ = derivSupNorm β f`, and the unamended
Eq. `(3.36)` bound `τ ≤ (κ * savWeightUpperBound ... / 2 + ε² / h²)⁻¹`), yet for the `sESAV2`
rollout starting from `gridRestrict L M uInit`, `β < ‖u 1‖` (specifically `1 < u 1 (0, 0)`). -/
theorem not_sESAV2_mbp_under_unamended_cfl :
    ∃ (L ε β κ : ℝ) (M : ℕ) (_ : NeZero M) (F f : ℝ → ℝ) (uInit : ℝ × ℝ → ℝ) (τ : ℝ),
      0 < L ∧ 0 < ε ∧ 0 < β ∧ 0 ≤ κ ∧ 0 < τ ∧
      ContDiff ℝ 4 uInit ∧ IsPeriodic2D L uInit ∧ (∀ p : ℝ × ℝ, |uInit p| ≤ β) ∧
      ContDiff ℝ 2 F ∧ ContDiff ℝ 1 f ∧ (∀ x : ℝ, HasDerivAt F (-f x) x) ∧
      SatisfiesMBPCondition β f ∧ derivSupNorm β f ≤ κ ∧
      meshStep L M ≤ initMeshThreshold L ε F uInit ∧
      τ ≤ (κ * savWeightUpperBound L ε β F uInit / 2 + ε ^ 2 / (meshStep L M) ^ 2)⁻¹ ∧
      ∀ (u : ℕ → ZMod M × ZMod M → ℝ) (s : ℕ → ℝ)
        (uHat : ℕ → ZMod M × ZMod M → ℝ) (sHat : ℕ → ℝ),
        IsSESAV2Rollout L ε κ τ M F f (gridRestrict L M uInit) u s uHat sHat →
        β < ‖u 1‖ := by
  let L : ℝ := 100000
  let ε : ℝ := 1 / 10000
  let β : ℝ := 1
  let F : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u ^ 2 - 1) ^ 2 / 4
  let f : ℝ → ℝ := fun u ↦ (1 / 10 ^ 24 : ℝ) * (u - u ^ 3)
  let κ : ℝ := derivSupNorm β f
  let uInit : ℝ × ℝ → ℝ := erratumInit L
  let τ : ℝ := (κ * savWeightUpperBound L ε β F uInit / 2 + ε ^ 2 / (meshStep L 3) ^ 2)⁻¹
  have hL : (0 : ℝ) < L := by norm_num [L]
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  have hβ : (0 : ℝ) < β := by norm_num [β]
  have hκ0 : 0 ≤ κ := derivSupNorm_nonneg β f
  obtain ⟨hτ_pos, hu1_gt⟩ := sESAV2_erratum_step_bounds
  have huInit_c4 : ContDiff ℝ 4 uInit := by
    let k : ℝ := 2 * Real.pi / L
    have heq : uInit = fun p : ℝ × ℝ ↦
        1 - 2 * ((1 + 2 * Real.cos (k * p.1)) / 3) ^ 2 *
          ((1 + 2 * Real.cos (k * p.2)) / 3) ^ 2 := by
      ext p; simp only [uInit, erratumInit, erratumPsi, k]; ring_nf
    rw [heq]; fun_prop
  have hper : IsPeriodic2D L uInit := fun x y ↦
    ⟨by dsimp [uInit, erratumInit]; rw [erratumPsi_periodic L x hL.ne'],
      by dsimp [uInit, erratumInit]; rw [erratumPsi_periodic L y hL.ne']⟩
  have hmesh_le : meshStep L 3 ≤ initMeshThreshold L ε F uInit := by
    have hhalf := half_div_le_initMeshThreshold_of_forall hL.le erratumInit_satisfiesInitMeshApprox
    have hstep : meshStep L 3 ≤ L / 2 := by norm_num [meshStep_def, L]
    exact hstep.trans hhalf
  refine ⟨L, ε, β, κ, 3, inferInstance, F, f, uInit, τ, hL, hε, hβ, hκ0, hτ_pos, huInit_c4,
    hper, erratumInit_abs_le_one L, by dsimp [F]; fun_prop, by dsimp [f]; fun_prop,
    fun x ↦ ?_, by rw [satisfiesMBPCondition_def]; norm_num [f, β], le_refl κ, hmesh_le,
    le_refl τ, fun u s uHat sHat hroll ↦ ?_⟩
  · have h1 : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - 1) ^ 2)
        ((2 : ℕ) * (x ^ 2 - 1) ^ (2 - 1) * ((2 : ℕ) * x ^ (2 - 1))) x :=
      ((hasDerivAt_pow 2 x).sub_const 1).pow 2
    exact ((h1.const_mul (1 / 10 ^ 24 : ℝ)).div_const 4).congr_deriv (by dsimp [f]; ring)
  · have heq := (isSESAV2Rollout_eq hL hκ0 hτ_pos hroll 1).1
    have hu1_eq : u 1 (0, 0) = (sESAV2Seq L ε κ τ 3 F f (gridRestrict L 3 uInit) 1).1 (0, 0) :=
      congrArg (fun q ↦ q.1 (0, 0)) heq
    rw [← hu1_eq] at hu1_gt
    exact hu1_gt.trans_le ((le_abs_self _).trans (abs_apply_le_norm (u 1) (0, 0)))

end UnamendedCFLErratum

end Papers.arxiv_2203_06829
