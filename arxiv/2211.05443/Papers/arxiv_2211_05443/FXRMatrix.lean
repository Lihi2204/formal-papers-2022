module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.InnerWalk
public import Papers.arxiv_2211_05443.ParameterExistence

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# 2-Dimensional Fixed-Axis-Rotation (FXR) Exact Quantum Search

This module formalizes the 2-dimensional `SU(2)` FXR exact search analysis of Section 3.3
(Eqs. (8)–(11) and (27)–(33)) from Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm
for the promised element distinctness problem* (`arXiv:2211.05443`).

## Main definitions

* `Papers.arxiv_2211_05443.targetRatio`: target proportion `λ = r(r - 1) / (N(N - 1))`.
* `Papers.arxiv_2211_05443.fxrPhi0`, `Papers.arxiv_2211_05443.outerIterCount`: outer-loop
  rotation parameter `φ₀` and iteration count `t₁ = ⌈π / φ₀⌉` (Eq. (8), `eq:outer_iter1`).
* `Papers.arxiv_2211_05443.fxrSo`, `Papers.arxiv_2211_05443.fxrSr`,
  `Papers.arxiv_2211_05443.fxrG`, `Papers.arxiv_2211_05443.fxrF`: generalized Grover and FXR
  operators on the 2-dimensional subspace `ℋ₁ = span{|R⟩, |T⟩}` (Eqs. (27)–(28)).

## Main results

* `Papers.arxiv_2211_05443.two_mul_rParam_le` and
  `Papers.arxiv_2211_05443.targetRatio_bounds`: `2 * rParam N ≤ N` and `0 < λ < 1/4` for
  all `N ≥ 5`.
* `Papers.arxiv_2211_05443.fxr_exact_angles`: for any `λ ∈ (0, 1/4)`, `γ ∈ ℝ` with
  `sin(γ / 2) ≠ 0`, and `k ≥ 2` with `π / k ≤ |4 arcsin(√λ sin(γ / 2))|`, there exist phases
  `α₁, α₂ ∈ ℝ` and a unit-modulus scalar `ζ : ℂ` such that `F_{xr}(α₁, α₂)^k |ψ₀⟩ = ζ |T⟩`.
-/

public section

namespace Papers.arxiv_2211_05443

open scoped Matrix

/-! ### Target Proportion and Outer-Loop Parameters (Eq. (8)) -/

/-- Target overlap squared `λ = r (r - 1) / (N (N - 1))` from Eq. (15) and Section 3.3. -/
@[expose] noncomputable def targetRatio (N r : ℕ) : ℝ :=
  ((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1))

/-- Explicit quotient formula for `targetRatio`. -/
theorem targetRatio_eq_div (N r : ℕ) :
    targetRatio N r = ((r : ℝ) * ((r : ℝ) - 1)) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  simp [targetRatio]

/-- The FXR rotation parameter `φ₀ = |4 arcsin(√λ sin(γ / 2)) mod [-π/2, π/2]|` (Section 2.2 /
Section 3.3), valid for `0 < λ < 1/4` where `|4 arcsin(√λ sin(γ / 2))| < 2π/3 < π`. -/
@[expose] noncomputable def fxrPhi0 (lam γ : ℝ) : ℝ :=
  let a := |4 * Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))|
  min a (Real.pi - a)

/-- Upper bound `fxrPhi0 lam γ ≤ π / 2`. -/
theorem fxrPhi0_le_pi_div_two (lam γ : ℝ) : fxrPhi0 lam γ ≤ Real.pi / 2 := by
  dsimp only [fxrPhi0]
  set a := |4 * Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))|
  rcases le_total a (Real.pi / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- The outer-loop iteration count `t₁ = ⌈π / φ₀⌉` from Eq. (8) (`eq:outer_iter1`). -/
noncomputable def outerIterCount (N : ℕ) (γ : ℝ) : ℕ :=
  ⌈Real.pi / fxrPhi0 (targetRatio N (rParam N)) γ⌉₊

/-- Lower bound `π / φ₀ ≤ outerIterCount N γ`. -/
theorem le_outerIterCount (N : ℕ) (γ : ℝ) :
    Real.pi / fxrPhi0 (targetRatio N (rParam N)) γ ≤ (outerIterCount N γ : ℝ) :=
  Nat.le_ceil _

/-- Upper bound `outerIterCount N γ < π / φ₀ + 1` when `0 < φ₀`. -/
theorem outerIterCount_lt_add_one {N : ℕ} {γ : ℝ}
    (hpos : 0 < fxrPhi0 (targetRatio N (rParam N)) γ) :
    (outerIterCount N γ : ℝ) < Real.pi / fxrPhi0 (targetRatio N (rParam N)) γ + 1 :=
  Nat.ceil_lt_add_one (div_nonneg Real.pi_pos.le hpos.le)

/-- Helper: `arcsin (1 / 2) = π / 6`. -/
theorem arcsin_one_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- For `N ≥ 5`, `2 * rParam N ≤ N`. -/
theorem two_mul_rParam_le {N : ℕ} (hN : 5 ≤ N) : 2 * rParam N ≤ N := by
  have h5 : N = 5 ∨ N = 6 ∨ N = 7 ∨ 8 ≤ N := by omega
  rcases h5 with rfl | rfl | rfl | h8
  · rw [rParam_five]; decide
  · rw [rParam_six]
  · rw [rParam_seven]; decide
  · have hfl : (rParam N : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := rParam_le N
    have hcube : ((rParam N : ℝ)) ^ (3 : ℕ) ≤ ((N : ℝ)) ^ (2 : ℕ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 3
      have h2 : ((N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = ((N : ℝ)) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      rwa [h2] at h1
    have hcubeN : rParam N ^ 3 ≤ N ^ 2 := by exact_mod_cast hcube
    by_contra hlt
    push Not at hlt
    have h1 : N + 1 ≤ 2 * rParam N := hlt
    have h2 : (N + 1) ^ 3 ≤ (2 * rParam N) ^ 3 := Nat.pow_le_pow_left h1 3
    have h3 : (2 * rParam N) ^ 3 = 8 * rParam N ^ 3 := by ring
    have h4 : 8 * N ^ 2 ≤ N ^ 3 := by nlinarith
    nlinarith

/-- For `2 ≤ r` and `2 * r ≤ N`, the target ratio `λ = r(r - 1)/(N(N - 1))` lies in `(0, 1/4)`. -/
theorem targetRatio_bounds {N r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ N) :
    0 < targetRatio N r ∧ targetRatio N r < 1 / 4 := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h2rR : (2 : ℝ) * r ≤ N := by exact_mod_cast h2r
  have hden : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hnum : 0 < (r : ℝ) * ((r : ℝ) - 1) := by nlinarith
  refine ⟨div_pos hnum hden, ?_⟩
  rw [targetRatio, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
  nlinarith

/-! ### 2-Dimensional FXR Operators on `ℋ₁ = span{|R⟩, |T⟩}` (Eqs. (27)–(28)) -/

/-- Oracle phase operator `S_o(α) = I - (1 - e^{i α}) |T⟩⟨T|` on `ℋ₁` in basis `{|R⟩, |T⟩}`. -/
@[expose] noncomputable def fxrSo (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * α)]

/-- Diffusion phase operator `S_r(γ) = I - (1 - e^{i γ}) |ψ₀⟩⟨ψ₀|` on `ℋ₁` in basis `{|R⟩, |T⟩}`,
where `|ψ₀⟩ = √(1 - λ) |R⟩ + √λ |T⟩`. -/
@[expose] noncomputable def fxrSr (lam γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a : ℂ := ((Real.sqrt (1 - lam) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt lam : ℝ) : ℂ)
  1 - (1 - Complex.exp (Complex.I * γ)) • !![a * a, a * b; a * b, b * b]

/-- Generalized Grover operator `G(α, γ) = S_r(γ) S_o(α)` on `ℋ₁`. -/
@[expose] noncomputable def fxrG (lam γ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fxrSr lam γ * fxrSo α

/-- One FXR outer-loop operator `F_{xr}(α₁, α₂) = G(α₂, γ) G(α₁, γ)` on `ℋ₁`. -/
@[expose] noncomputable def fxrF (lam γ α₁ α₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fxrG lam γ α₂ * fxrG lam γ α₁

/-- Coordinate action of `fxrSo α` on a vector `v : Fin 2 → ℂ`. -/
theorem fxrSo_mulVec (α : ℝ) (v : Fin 2 → ℂ) :
    fxrSo α *ᵥ v = ![v 0, Complex.exp (Complex.I * α) * v 1] := by
  ext i
  fin_cases i <;> simp [fxrSo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Coordinate 0 of `fxrSr lam γ *ᵥ v`. -/
theorem fxrSr_mulVec_zero (lam γ : ℝ) (v : Fin 2 → ℂ) :
    (fxrSr lam γ *ᵥ v) 0 =
      v 0 - (1 - Complex.exp (Complex.I * γ)) *
        (((Real.sqrt (1 - lam) : ℝ) : ℂ) *
          (((Real.sqrt (1 - lam) : ℝ) : ℂ) * v 0 + ((Real.sqrt lam : ℝ) : ℂ) * v 1)) := by
  dsimp only [fxrSr]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Coordinate 1 of `fxrSr lam γ *ᵥ v`. -/
theorem fxrSr_mulVec_one (lam γ : ℝ) (v : Fin 2 → ℂ) :
    (fxrSr lam γ *ᵥ v) 1 =
      v 1 - (1 - Complex.exp (Complex.I * γ)) *
        (((Real.sqrt lam : ℝ) : ℂ) *
          (((Real.sqrt (1 - lam) : ℝ) : ℂ) * v 0 + ((Real.sqrt lam : ℝ) : ℂ) * v 1)) := by
  dsimp only [fxrSr]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Action of `fxrG lam γ α` as `fxrSr lam γ` after `fxrSo α`. -/
theorem fxrG_mulVec (lam γ α : ℝ) (v : Fin 2 → ℂ) :
    fxrG lam γ α *ᵥ v = fxrSr lam γ *ᵥ (fxrSo α *ᵥ v) := by
  simp [fxrG, Matrix.mulVec_mulVec]

/-- Action of `fxrF lam γ α₁ α₂` as `fxrG lam γ α₂` after `fxrG lam γ α₁`. -/
theorem fxrF_mulVec (lam γ α₁ α₂ : ℝ) (v : Fin 2 → ℂ) :
    fxrF lam γ α₁ α₂ *ᵥ v = fxrG lam γ α₂ *ᵥ (fxrG lam γ α₁ *ᵥ v) := by
  simp [fxrF, Matrix.mulVec_mulVec]

/-- Unimodular `SU(2)` rescaling of `G(2u, γ)` parameterized directly by `(cs, sn) = (cos u, sin u)`
so that every entry is polynomial in `(cs, sn)` with zero branch cuts. -/
private noncomputable def fxrG1CS (lam γ cs sn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c2 : ℂ := (Real.cos (γ / 2) : ℝ)
  let s2 : ℂ := (Real.sin (γ / 2) : ℝ)
  let a : ℂ := (Real.sqrt (1 - lam) : ℝ)
  let b : ℂ := (Real.sqrt lam : ℝ)
  let z : ℂ := (cs : ℂ) + Complex.I * (sn : ℂ)
  let zb : ℂ := (cs : ℂ) - Complex.I * (sn : ℂ)
  let d : ℂ := c2 + Complex.I * ((1 - 2 * lam : ℝ) : ℂ) * s2
  let db : ℂ := c2 - Complex.I * ((1 - 2 * lam : ℝ) : ℂ) * s2
  let off : ℂ := 2 * Complex.I * s2 * a * b
  !![d * zb, off * z; off * zb, db * z]

private theorem fxrG1CS_eq_smul_fxrG {lam : ℝ} (γ : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (u : ℝ) :
    fxrG1CS lam γ (Real.cos u) (Real.sin u) =
      Complex.exp (-(Complex.I * ((u + γ / 2 : ℝ) : ℂ))) • fxrG lam γ (2 * u) := by
  set z : ℂ := Complex.exp ((u : ℂ) * Complex.I)
  set zb : ℂ := Complex.exp (((-u : ℝ) : ℂ) * Complex.I)
  set w : ℂ := Complex.exp (((γ / 2 : ℝ) : ℂ) * Complex.I)
  set wb : ℂ := Complex.exp (((-(γ / 2) : ℝ) : ℂ) * Complex.I)
  have hz_mul : z * zb = 1 := by
    dsimp only [z, zb]; rw [← Complex.exp_add]; push_cast; simp
  have hw_mul : w * wb = 1 := by
    dsimp only [w, wb]; rw [← Complex.exp_add]; push_cast; simp
  have hzu : (Real.cos u : ℂ) + Complex.I * (Real.sin u : ℂ) = z := by
    dsimp only [z]; rw [Complex.exp_ofReal_mul_I]; ring
  have hzbu : (Real.cos u : ℂ) - Complex.I * (Real.sin u : ℂ) = zb := by
    dsimp only [zb]; rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hw_eq : (Real.cos (γ / 2) : ℂ) + Complex.I * (Real.sin (γ / 2) : ℂ) = w := by
    dsimp only [w]; rw [Complex.exp_ofReal_mul_I]; ring
  have hwb_eq : (Real.cos (γ / 2) : ℂ) - Complex.I * (Real.sin (γ / 2) : ℂ) = wb := by
    dsimp only [wb]; rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hc2 : (Real.cos (γ / 2) : ℂ) = (w + wb) / 2 := by linear_combination (hw_eq + hwb_eq) / 2
  have hs2 : Complex.I * (Real.sin (γ / 2) : ℂ) = (w - wb) / 2 := by
    linear_combination (hw_eq - hwb_eq) / 2
  have hphase : Complex.exp (-(Complex.I * ((u + γ / 2 : ℝ) : ℂ))) = zb * wb := by
    dsimp only [zb, wb]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexpγ : Complex.exp (Complex.I * (γ : ℂ)) = w * w := by
    dsimp only [w]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2u : Complex.exp (Complex.I * ((2 * u : ℝ) : ℂ)) = z * z := by
    dsimp only [z]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have ha2 : ((Real.sqrt (1 - lam) : ℝ) : ℂ) * ((Real.sqrt (1 - lam) : ℝ) : ℂ) =
      ((1 - lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hb2 : ((Real.sqrt lam : ℝ) : ℂ) * ((Real.sqrt lam : ℝ) : ℂ) = (lam : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
  have hd_eq : (Real.cos (γ / 2) : ℂ) + Complex.I * ((1 - 2 * lam : ℝ) : ℂ) *
      (Real.sin (γ / 2) : ℂ) = (1 - (lam : ℂ)) * w + (lam : ℂ) * wb := by
    have : Complex.I * ((1 - 2 * lam : ℝ) : ℂ) * (Real.sin (γ / 2) : ℂ) =
        ((1 - 2 * lam : ℝ) : ℂ) * (Complex.I * (Real.sin (γ / 2) : ℂ)) := by ring
    rw [this, hc2, hs2]; push_cast; ring
  have hdb_eq : (Real.cos (γ / 2) : ℂ) - Complex.I * ((1 - 2 * lam : ℝ) : ℂ) *
      (Real.sin (γ / 2) : ℂ) = (lam : ℂ) * w + (1 - (lam : ℂ)) * wb := by
    have : Complex.I * ((1 - 2 * lam : ℝ) : ℂ) * (Real.sin (γ / 2) : ℂ) =
        ((1 - 2 * lam : ℝ) : ℂ) * (Complex.I * (Real.sin (γ / 2) : ℂ)) := by ring
    rw [this, hc2, hs2]; push_cast; ring
  have hoff_eq : 2 * Complex.I * (Real.sin (γ / 2) : ℂ) = w - wb := by
    linear_combination 2 * hs2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fxrG1CS, fxrG, fxrSr, fxrSo, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_zero, add_zero, zero_add,
      mul_one, ha2, hb2, hphase, hexpγ, hexp2u, hzu, hzbu, hd_eq, hdb_eq]
  · push_cast; linear_combination -(1 - (lam : ℂ)) * zb * w * hw_mul
  · have : 2 * Complex.I * (Real.sin (γ / 2) : ℂ) * (Real.sqrt (1 - lam) : ℂ) *
        (Real.sqrt lam : ℂ) * z =
        (w - wb) * (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt lam : ℂ) * z := by rw [hoff_eq]
    rw [this]
    linear_combination (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt lam : ℂ) *
      ((wb - w) * z * hz_mul - w * z * z * zb * hw_mul)
  · have : 2 * Complex.I * (Real.sin (γ / 2) : ℂ) * (Real.sqrt (1 - lam) : ℂ) *
        (Real.sqrt lam : ℂ) * zb =
        (w - wb) * (Real.sqrt (1 - lam) : ℂ) * (Real.sqrt lam : ℂ) * zb := by rw [hoff_eq]
    rw [this]
    linear_combination -(Real.sqrt (1 - lam) : ℂ) * (Real.sqrt lam : ℂ) * w * zb * hw_mul
  · linear_combination -((1 - (lam : ℂ)) * wb + (lam : ℂ) * w) * z * hz_mul -
      (lam : ℂ) * w * z * z * zb * hw_mul

private theorem fxrG1CS_det {lam : ℝ} (γ : ℝ) {cs sn : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hunit : cs ^ 2 + sn ^ 2 = 1) :
    (fxrG1CS lam γ cs sn).det = 1 := by
  have ha2 : ((Real.sqrt (1 - lam) : ℝ) : ℂ) ^ 2 = ((1 - lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have hb2 : ((Real.sqrt lam : ℝ) : ℂ) ^ 2 = (lam : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  have hγC : (Real.cos (γ / 2) : ℂ) ^ 2 + (Real.sin (γ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (γ / 2)
  rw [Matrix.det_fin_two]
  simp only [fxrG1CS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hz : ((cs : ℂ) + Complex.I * sn) * ((cs : ℂ) - Complex.I * sn) = 1 := by
    linear_combination hcsC - (sn : ℂ) ^ 2 * Complex.I_sq
  have hab : (Real.sqrt (1 - lam) : ℂ) ^ 2 * (Real.sqrt lam : ℂ) ^ 2 =
      (1 - (lam : ℂ)) * (lam : ℂ) := by
    rw [ha2, hb2]; push_cast; ring
  linear_combination
    ((Real.cos (γ / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 *
      (Real.sin (γ / 2) : ℂ) ^ 2 -
      4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 *
        (Real.sqrt (1 - lam) : ℂ) ^ 2 * (Real.sqrt lam : ℂ) ^ 2) * hz +
    hγC -
    4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 * hab -
    (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 * Complex.I_sq -
    4 * (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - (lam : ℂ)) * (lam : ℂ) * Complex.I_sq

private theorem fxrG1CS_trace (lam γ cs sn : ℝ) :
    (fxrG1CS lam γ cs sn).trace =
      2 * ((Real.cos (γ / 2) * cs + (1 - 2 * lam) * Real.sin (γ / 2) * sn : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [fxrG1CS, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -2 * (1 - 2 * (lam : ℂ)) * (Real.sin (γ / 2) : ℂ) * (sn : ℂ) * Complex.I_sq

private theorem fxrG1CS_conjTranspose_mul {lam : ℝ} (γ : ℝ) {cs sn : ℝ} (h0 : 0 ≤ lam)
    (h1 : lam ≤ 1) (hunit : cs ^ 2 + sn ^ 2 = 1) :
    (fxrG1CS lam γ cs sn)ᴴ * fxrG1CS lam γ cs sn = 1 := by
  have ha2 : ((Real.sqrt (1 - lam) : ℝ) : ℂ) ^ 2 = ((1 - lam : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  have hb2 : ((Real.sqrt lam : ℝ) : ℂ) ^ 2 = (lam : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h0]
  have hcsC : (cs : ℂ) ^ 2 + (sn : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  have hγC : (Real.cos (γ / 2) : ℂ) ^ 2 + (Real.sin (γ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (γ / 2)
  have hab : (Real.sqrt (1 - lam) : ℂ) ^ 2 * (Real.sqrt lam : ℂ) ^ 2 =
      (1 - (lam : ℂ)) * (lam : ℂ) := by
    rw [ha2, hb2]; push_cast; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [fxrG1CS, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      ↓reduceIte, Fin.reduceEq, Complex.star_def, map_mul, map_add, map_sub, map_one, map_ofNat,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
  · linear_combination
      ((Real.cos (γ / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 *
        (Real.sin (γ / 2) : ℂ) ^ 2 -
        4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 *
          (Real.sqrt (1 - lam) : ℂ) ^ 2 * (Real.sqrt lam : ℂ) ^ 2) *
        (hcsC - (sn : ℂ) ^ 2 * Complex.I_sq) +
      hγC -
      4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 * hab -
      (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 * Complex.I_sq -
      4 * (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - (lam : ℂ)) * (lam : ℂ) * Complex.I_sq
  · ring
  · ring
  · linear_combination
      ((Real.cos (γ / 2) : ℂ) ^ 2 - Complex.I ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 *
        (Real.sin (γ / 2) : ℂ) ^ 2 -
        4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 *
          (Real.sqrt (1 - lam) : ℂ) ^ 2 * (Real.sqrt lam : ℂ) ^ 2) *
        (hcsC - (sn : ℂ) ^ 2 * Complex.I_sq) +
      hγC -
      4 * Complex.I ^ 2 * (Real.sin (γ / 2) : ℂ) ^ 2 * hab -
      (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - 2 * (lam : ℂ)) ^ 2 * Complex.I_sq -
      4 * (Real.sin (γ / 2) : ℂ) ^ 2 * (1 - (lam : ℂ)) * (lam : ℂ) * Complex.I_sq

/-- Auxiliary functions `P(t) = (1 - 2λ) cos(γ - t) + 2λ cos t` and `Q(t) = sin(γ - t)` whose
normalized pair `(P(t)/R(t), Q(t)/R(t))` enforces `Im ⟨R | M(t) | ψ₀⟩ = 0` identically. -/
private noncomputable def fxrP (lam γ t : ℝ) : ℝ :=
  (1 - 2 * lam) * Real.cos (γ - t) + 2 * lam * Real.cos t

private noncomputable def fxrQ (γ t : ℝ) : ℝ :=
  Real.sin (γ - t)

private noncomputable def fxrR (lam γ t : ℝ) : ℝ :=
  Real.sqrt (fxrP lam γ t ^ 2 + fxrQ γ t ^ 2)

private theorem fxrR_pos {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) (t : ℝ) :
    0 < fxrR lam γ t := by
  refine Real.sqrt_pos.mpr ?_
  by_cases hq : fxrQ γ t = 0
  · have hsin0 : Real.sin (γ - t) = 0 := hq
    have hcos_sq : Real.cos (γ - t) ^ 2 = 1 := by
      have := Real.cos_sq_add_sin_sq (γ - t); rw [hsin0] at this; linarith
    have habs : |Real.cos (γ - t)| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, hcos_sq, Real.sqrt_one]
    have hPne : fxrP lam γ t ≠ 0 := by
      intro hP
      have h1 : (1 - 2 * lam) * |Real.cos (γ - t)| ≤ 2 * lam * |Real.cos t| := by
        have heq : (1 - 2 * lam) * Real.cos (γ - t) = -(2 * lam * Real.cos t) := by
          dsimp only [fxrP] at hP; linarith
        have := congrArg abs heq
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 1 - 2 * lam),
          abs_of_pos (by linarith : 0 < 2 * lam)] at this
        linarith
      rw [habs, mul_one] at h1
      have hct : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
      nlinarith
    have hPpos : 0 < fxrP lam γ t ^ 2 := sq_pos_of_ne_zero hPne
    linarith [sq_nonneg (fxrQ γ t)]
  · have hQpos : 0 < fxrQ γ t ^ 2 := sq_pos_of_ne_zero hq
    linarith [sq_nonneg (fxrP lam γ t)]

private theorem fxrPQ_unit {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) (t : ℝ) :
    (fxrP lam γ t / fxrR lam γ t) ^ 2 + (fxrQ γ t / fxrR lam γ t) ^ 2 = 1 := by
  have hR := fxrR_pos γ h0 h4 t
  have hRsq : fxrR lam γ t ^ 2 = fxrP lam γ t ^ 2 + fxrQ γ t ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [div_pow, div_pow, ← add_div, ← hRsq, div_self (sq_pos_of_pos hR).ne']

/-- The continuous `SU(2)` FXR product `M(t) = G₁(s(t)) G₁(t)` along the `Im = 0` curve. -/
private noncomputable def fxrM (lam γ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fxrG1CS lam γ (fxrP lam γ t / fxrR lam γ t) (fxrQ γ t / fxrR lam γ t) *
    fxrG1CS lam γ (Real.cos t) (Real.sin t)

/-- Key algebraic identity: `Im ⟨R | G₁(cs, sn) G₁(cos t, sin t) | ψ₀⟩ =
√(1 - λ) (Q(t) cs - P(t) sn)`. -/
private theorem fxr_im_zero_formula {lam : ℝ} (γ cs sn t : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ((fxrG1CS lam γ cs sn * fxrG1CS lam γ (Real.cos t) (Real.sin t)) *ᵥ
      ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)] <| 0).im =
      Real.sqrt (1 - lam) * (fxrQ γ t * cs - fxrP lam γ t * sn) := by
  have ha2 : Real.sqrt (1 - lam) ^ 2 = 1 - lam := Real.sq_sqrt (by linarith)
  have hb2 : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt h0
  have hγ : Real.cos (γ / 2) ^ 2 + Real.sin (γ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (γ / 2)
  have hcos_sub : Real.cos (γ - t) =
      (Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2) * Real.cos t +
        2 * Real.cos (γ / 2) * Real.sin (γ / 2) * Real.sin t := by
    rw [Real.cos_sub, show γ = 2 * (γ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
    ring
  have hsin_sub : Real.sin (γ - t) =
      2 * Real.cos (γ / 2) * Real.sin (γ / 2) * Real.cos t -
        (Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2) * Real.sin t := by
    rw [Real.sin_sub, show γ = 2 * (γ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
    ring
  simp only [fxrG1CS, fxrP, fxrQ, hcos_sub, hsin_sub, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Complex.add_im, Complex.mul_im,
    Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  linear_combination
    (4 * Real.sqrt (1 - lam) ^ 3 * cs * Real.sin (γ / 2) ^ 2 * Real.sin t -
      4 * Real.sqrt (1 - lam) ^ 3 * Real.cos t * Real.sin (γ / 2) ^ 2 * sn +
      4 * Real.sqrt (1 - lam) * Real.cos (γ / 2) * cs * Real.cos t * Real.sin (γ / 2) -
      8 * Real.sqrt (1 - lam) * Real.cos t * lam * Real.sin (γ / 2) ^ 2 * sn +
      4 * Real.sqrt (1 - lam) * Real.cos t * Real.sin (γ / 2) ^ 2 * sn) * hb2 +
    (4 * Real.sqrt (1 - lam) * cs * lam * Real.sin (γ / 2) ^ 2 * Real.sin t -
      4 * Real.sqrt (1 - lam) * Real.cos t * lam * Real.sin (γ / 2) ^ 2 * sn) * ha2 -
    2 * Real.sqrt (1 - lam) * Real.cos t * lam * sn * hγ

/-- The trace of `fxrG1CS cs₁ sn₁ * fxrG1CS cs₂ sn₂` is purely real. -/
private theorem fxrG1CS_mul_trace_im (lam γ cs₁ sn₁ cs₂ sn₂ : ℝ) :
    (fxrG1CS lam γ cs₁ sn₁ * fxrG1CS lam γ cs₂ sn₂).trace.im = 0 := by
  rw [Matrix.trace_fin_two]
  simp only [fxrG1CS, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two, Fin.isValue, Complex.add_im,
    Complex.mul_im, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- Half-trace `c(t) = Re(tr M(t)) / 2` along the `Im = 0` curve. -/
private noncomputable def fxrHalfTrace (lam γ t : ℝ) : ℝ :=
  (fxrM lam γ t).trace.re / 2

private theorem fxrM_trace_eq (lam γ t : ℝ) :
    (fxrM lam γ t).trace = 2 * (fxrHalfTrace lam γ t : ℂ) := by
  have him : (fxrM lam γ t).trace.im = 0 := fxrG1CS_mul_trace_im lam γ _ _ _ _
  apply Complex.ext
  · simp [fxrHalfTrace]; ring
  · simp [him]

private theorem fxrM_det {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) (t : ℝ) :
    (fxrM lam γ t).det = 1 := by
  rw [fxrM, Matrix.det_mul,
    fxrG1CS_det γ h0.le (by linarith) (fxrPQ_unit γ h0 h4 t),
    fxrG1CS_det γ h0.le (by linarith) (Real.cos_sq_add_sin_sq t), mul_one]

private theorem fxrM_conjTranspose_mul {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4)
    (t : ℝ) :
    (fxrM lam γ t)ᴴ * fxrM lam γ t = 1 := by
  set A := fxrG1CS lam γ (fxrP lam γ t / fxrR lam γ t) (fxrQ γ t / fxrR lam γ t)
  set B := fxrG1CS lam γ (Real.cos t) (Real.sin t)
  calc (A * B)ᴴ * (A * B)
      = Bᴴ * (Aᴴ * A) * B := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Bᴴ * 1 * B := by rw [fxrG1CS_conjTranspose_mul γ h0.le (by linarith) (fxrPQ_unit γ h0 h4 t)]
    _ = Bᴴ * B := by rw [Matrix.mul_one]
    _ = 1 := fxrG1CS_conjTranspose_mul γ h0.le (by linarith) (Real.cos_sq_add_sin_sq t)

/-- Cayley–Hamilton recurrence `M(t)² = 2 c(t) M(t) - I`. -/
private theorem fxrM_sq {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) (t : ℝ) :
    fxrM lam γ t ^ 2 = (2 * (fxrHalfTrace lam γ t : ℂ)) • fxrM lam γ t - 1 := by
  have hdet := fxrM_det γ h0 h4 t
  have htr := fxrM_trace_eq lam γ t
  rw [Matrix.det_fin_two] at hdet
  rw [Matrix.trace_fin_two] at htr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.reduceEq]
  · linear_combination -hdet + fxrM lam γ t 0 0 * htr
  · linear_combination fxrM lam γ t 0 1 * htr
  · linear_combination fxrM lam γ t 1 0 * htr
  · linear_combination -hdet + fxrM lam γ t 1 1 * htr

/-- For EVERY `k : ℕ` and `t : ℝ`, `Im ⟨R | M(t)^k | ψ₀⟩ = 0` along the `Im = 0` curve. -/
private theorem fxrM_pow_im_zero {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) (t : ℝ) :
    ∀ k : ℕ, ((fxrM lam γ t ^ k) *ᵥ
      ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)] <| 0).im = 0 := by
  let v : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
  suffices h : ∀ k : ℕ, ((fxrM lam γ t ^ k) *ᵥ v <| 0).im = 0 ∧
      ((fxrM lam γ t ^ (k + 1)) *ᵥ v <| 0).im = 0 from fun k ↦ (h k).1
  intro k
  induction k with
  | zero =>
    constructor
    · simp [v]
    · rw [pow_one, fxrM, fxr_im_zero_formula γ _ _ t h0.le (by linarith)]
      have h0eq : fxrQ γ t * (fxrP lam γ t / fxrR lam γ t) -
          fxrP lam γ t * (fxrQ γ t / fxrR lam γ t) = 0 := by ring
      rw [h0eq, mul_zero]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hpow : fxrM lam γ t ^ (k + 2) =
        (2 * (fxrHalfTrace lam γ t : ℂ)) • fxrM lam γ t ^ (k + 1) - fxrM lam γ t ^ k := by
      calc fxrM lam γ t ^ (k + 2)
          = fxrM lam γ t ^ 2 * fxrM lam γ t ^ k := by rw [← pow_add, add_comm]
        _ = ((2 * (fxrHalfTrace lam γ t : ℂ)) • fxrM lam γ t - 1) * fxrM lam γ t ^ k := by
            rw [fxrM_sq γ h0 h4 t]
        _ = (2 * (fxrHalfTrace lam γ t : ℂ)) • fxrM lam γ t ^ (k + 1) - fxrM lam γ t ^ k := by
            rw [sub_mul, smul_mul_assoc, one_mul, pow_succ']
    rw [hpow, Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.sub_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, ih.1, ih.2]
    ring

/-- At `t₀` chosen with `(cos t₀, sin t₀) ∝ (-(1 - 2λ) sin(γ/2), cos(γ/2))`, `M(t₀) = 1`. -/
private theorem exists_fxrM_eq_one {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) :
    ∃ t₀ : ℝ, fxrM lam γ t₀ = 1 := by
  let A : ℝ := Real.cos (γ / 2)
  let B : ℝ := (1 - 2 * lam) * Real.sin (γ / 2)
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
    have h12 : (1 / 4 : ℝ) ≤ (1 - 2 * lam) ^ 2 := by nlinarith
    have hγ := Real.cos_sq_add_sin_sq (γ / 2)
    have hB2 : (1 / 4 : ℝ) * Real.sin (γ / 2) ^ 2 ≤ B ^ 2 := by
      dsimp only [B]; rw [mul_pow]; exact mul_le_mul_of_nonneg_right h12 (sq_nonneg _)
    nlinarith [sq_nonneg (Real.cos (γ / 2))]
  let R₀ : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr hAB_pos
  have hR₀_sq : R₀ ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt hAB_pos.le
  let z₀ : ℂ := ⟨-B / R₀, A / R₀⟩
  have hz₀_norm : ‖z₀‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : (-B / R₀) * (-B / R₀) + (A / R₀) * (A / R₀) = 1 := by
      rw [← sq, ← sq, div_pow, div_pow, neg_sq, ← add_div, add_comm, ← hR₀_sq,
        div_self (sq_pos_of_pos hR₀_pos).ne']
    simp [z₀, hsq]
  let t₀ : ℝ := z₀.arg
  have hexp : Complex.exp ((t₀ : ℂ) * Complex.I) = z₀ := by
    have h := Complex.norm_mul_exp_arg_mul_I z₀
    rw [hz₀_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hcos : Real.cos t₀ = -B / R₀ := by
    have := congrArg Complex.re hexp
    rwa [Complex.exp_ofReal_mul_I_re] at this
  have hsin : Real.sin t₀ = A / R₀ := by
    have := congrArg Complex.im hexp
    rwa [Complex.exp_ofReal_mul_I_im] at this
  let sscale : ℝ := 1 - 4 * lam * Real.sin (γ / 2) ^ 2
  have hsscale_pos : 0 < sscale := by
    have hsin2 : Real.sin (γ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one (γ / 2)
    dsimp only [sscale]; nlinarith
  have hcos_sub : Real.cos (γ - t₀) =
      (Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2) * Real.cos t₀ +
        2 * Real.cos (γ / 2) * Real.sin (γ / 2) * Real.sin t₀ := by
    rw [Real.cos_sub, show γ = 2 * (γ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
    ring
  have hsin_sub : Real.sin (γ - t₀) =
      2 * Real.cos (γ / 2) * Real.sin (γ / 2) * Real.cos t₀ -
        (Real.cos (γ / 2) ^ 2 - Real.sin (γ / 2) ^ 2) * Real.sin t₀ := by
    rw [Real.sin_sub, show γ = 2 * (γ / 2) by ring, Real.cos_two_mul', Real.sin_two_mul]
    ring
  have hγ : Real.cos (γ / 2) ^ 2 + Real.sin (γ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (γ / 2)
  have hP0 : fxrP lam γ t₀ = sscale * (-Real.cos t₀) := by
    dsimp only [fxrP, sscale]
    rw [hcos_sub, hcos, hsin]
    dsimp only [A, B]
    field_simp [hR₀_pos.ne']
    linear_combination (1 + 2 * lam) * (1 - 2 * lam) * Real.sin (γ / 2) * hγ
  have hQ0 : fxrQ γ t₀ = sscale * (-Real.sin t₀) := by
    dsimp only [fxrQ, sscale]
    rw [hsin_sub, hcos, hsin]
    dsimp only [A, B]
    field_simp [hR₀_pos.ne']
    linear_combination -Real.cos (γ / 2) * hγ
  have hR0 : fxrR lam γ t₀ = sscale := by
    dsimp only [fxrR]
    rw [hP0, hQ0]
    have hsq : (sscale * -Real.cos t₀) ^ 2 + (sscale * -Real.sin t₀) ^ 2 = sscale ^ 2 := by
      have hc := Real.cos_sq_add_sin_sq t₀
      linear_combination sscale ^ 2 * hc
    rw [hsq, Real.sqrt_sq hsscale_pos.le]
  have hGneg : fxrG1CS lam γ (fxrP lam γ t₀ / fxrR lam γ t₀) (fxrQ γ t₀ / fxrR lam γ t₀) =
      -fxrG1CS lam γ (Real.cos t₀) (Real.sin t₀) := by
    rw [hP0, hQ0, hR0, mul_div_cancel_left₀ _ hsscale_pos.ne',
      mul_div_cancel_left₀ _ hsscale_pos.ne']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [fxrG1CS] <;> ring
  have htr0 : (fxrG1CS lam γ (Real.cos t₀) (Real.sin t₀)).trace = 0 := by
    rw [fxrG1CS_trace, hcos, hsin]
    have hzero :
        Real.cos (γ / 2) * (-B / R₀) + (1 - 2 * lam) * Real.sin (γ / 2) * (A / R₀) = 0 := by
      dsimp only [A, B]; ring
    rw [hzero, Complex.ofReal_zero, mul_zero]
  have hsqG : fxrG1CS lam γ (Real.cos t₀) (Real.sin t₀) ^ 2 = -1 := by
    have h := su2_sq_eq (R := fxrG1CS lam γ (Real.cos t₀) (Real.sin t₀)) (φ := Real.pi / 2)
      (fxrG1CS_det γ h0.le (by linarith) (Real.cos_sq_add_sin_sq t₀))
      (by rw [htr0, Real.cos_pi_div_two, Complex.ofReal_zero, mul_zero])
    simpa [Real.cos_pi_div_two] using h
  refine ⟨t₀, ?_⟩
  rw [fxrM, hGneg, neg_mul, ← sq, hsqG, neg_neg]

/-- At `t₁ = γ / 2`, the half-trace equals `cos(4 arcsin(√λ sin(γ / 2)))`. -/
private theorem fxrHalfTrace_half_gamma {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4) :
    fxrHalfTrace lam γ (γ / 2) =
      Real.cos (4 * Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))) := by
  have hsub : γ - γ / 2 = γ / 2 := by ring
  have hP : fxrP lam γ (γ / 2) = Real.cos (γ / 2) := by
    dsimp only [fxrP]; rw [hsub]; ring
  have hQ : fxrQ γ (γ / 2) = Real.sin (γ / 2) := by
    dsimp only [fxrQ]; rw [hsub]
  have hR : fxrR lam γ (γ / 2) = 1 := by
    dsimp only [fxrR]; rw [hP, hQ, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hM : fxrM lam γ (γ / 2) = fxrG1CS lam γ (Real.cos (γ / 2)) (Real.sin (γ / 2)) ^ 2 := by
    rw [fxrM, hP, hQ, hR, div_one, div_one, sq]
  let G := fxrG1CS lam γ (Real.cos (γ / 2)) (Real.sin (γ / 2))
  let θ₀ := Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))
  have hu_le : |Real.sqrt lam * Real.sin (γ / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt lam ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    calc Real.sqrt lam * |Real.sin (γ / 2)| ≤ 1 * 1 :=
          mul_le_mul hsq (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hsinθ : Real.sin θ₀ = Real.sqrt lam * Real.sin (γ / 2) :=
    Real.sin_arcsin (abs_le.mp hu_le).1 (abs_le.mp hu_le).2
  have hcos2θ : Real.cos (2 * θ₀) = 1 - 2 * lam * Real.sin (γ / 2) ^ 2 := by
    rw [Real.cos_two_mul', hsinθ, mul_pow, Real.sq_sqrt h0.le]
    have hcs := Real.cos_sq_add_sin_sq θ₀
    rw [hsinθ, mul_pow, Real.sq_sqrt h0.le] at hcs
    linarith
  have htrG : G.trace = 2 * (Real.cos (2 * θ₀) : ℂ) := by
    dsimp only [G]
    rw [fxrG1CS_trace, hcos2θ]
    congr 2
    have hγ := Real.cos_sq_add_sin_sq (γ / 2)
    linear_combination hγ
  have hGsq : G ^ 2 = (2 * (Real.cos (2 * θ₀) : ℂ)) • G - 1 :=
    su2_sq_eq (fxrG1CS_det γ h0.le (by linarith) (Real.cos_sq_add_sin_sq (γ / 2))) htrG
  have htrM : (fxrM lam γ (γ / 2)).trace = 2 * (Real.cos (4 * θ₀) : ℂ) := by
    rw [hM, hGsq, Matrix.trace_sub, Matrix.trace_smul, htrG, Matrix.trace_one, Fintype.card_fin]
    have hcos4 : Real.cos (4 * θ₀) = 2 * Real.cos (2 * θ₀) ^ 2 - 1 := by
      rw [show 4 * θ₀ = 2 * (2 * θ₀) by ring, Real.cos_two_mul]
    rw [hcos4, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have hre := congrArg Complex.re htrM
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  dsimp only [fxrHalfTrace]
  rw [hre]; ring

/-- Continuity of `fxrM` in `t`, hence of `fxrHalfTrace` and `Re ⟨R | M(t)^k | ψ₀⟩`. -/
private theorem continuous_fxrM_entry {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4)
    (i j : Fin 2) : Continuous fun t ↦ fxrM lam γ t i j := by
  have hP : Continuous (fxrP lam γ) := by
    unfold fxrP; fun_prop
  have hQ : Continuous (fxrQ γ) := by
    unfold fxrQ; fun_prop
  have hR : Continuous (fxrR lam γ) := by
    unfold fxrR; exact ((hP.pow 2).add (hQ.pow 2)).sqrt
  have hcs : Continuous fun t ↦ fxrP lam γ t / fxrR lam γ t :=
    hP.div hR fun t ↦ (fxrR_pos γ h0 h4 t).ne'
  have hsn : Continuous fun t ↦ fxrQ γ t / fxrR lam γ t :=
    hQ.div hR fun t ↦ (fxrR_pos γ h0 h4 t).ne'
  have hG_cont : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      ∀ a b : Fin 2, Continuous fun t ↦ fxrG1CS lam γ (f t) (g t) a b := by
    intro f g hf hg a b
    fin_cases a <;> fin_cases b <;> simp only [fxrG1CS, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one] <;> fun_prop
  have h1 := hG_cont hcs hsn
  have h2 := hG_cont Real.continuous_cos Real.continuous_sin
  simp only [fxrM, Matrix.mul_apply, Fin.sum_univ_two]
  exact ((h1 i 0).mul (h2 0 j)).add ((h1 i 1).mul (h2 1 j))

private theorem continuous_fxrM_pow_entry {lam : ℝ} (γ : ℝ) (h0 : 0 < lam) (h4 : lam < 1 / 4)
    (k : ℕ) (i j : Fin 2) : Continuous fun t ↦ (fxrM lam γ t ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    simp only [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    exact ((ih i 0).mul (continuous_fxrM_entry γ h0 h4 0 j)).add
      ((ih i 1).mul (continuous_fxrM_entry γ h0 h4 1 j))

private theorem exists_eq_of_continuous_of_le_of_le {f : ℝ → ℝ} (hf : Continuous f)
    {a b y : ℝ} (h1 : f a ≤ y) (h2 : y ≤ f b) : ∃ t : ℝ, f t = y := by
  rcases le_total a b with hab | hba
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hf.continuousOn ⟨h1, h2⟩
    exact ⟨t, ht⟩
  · obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hba hf.continuousOn ⟨h1, h2⟩
    exact ⟨t, ht⟩

/-- **FXR Exact Quantum Search Theorem (Section 3.3 / Theorem 2 of Li & Li 2022)**:
For any target proportion `λ ∈ (0, 1/4)`, fixed diffusion phase `γ ∈ ℝ` with `sin(γ / 2) ≠ 0`,
and integer `k ≥ 2` satisfying `π / k ≤ |4 arcsin(√λ sin(γ / 2))|`, there exist oracle angles
`α₁, α₂ ∈ ℝ` and a unit-modulus phase `ζ : ℂ` (`‖ζ‖ = 1`) such that
`F_{xr}(α₁, α₂)^k |ψ₀⟩ = ζ |T⟩`. -/
theorem fxr_exact_angles {lam γ : ℝ} (h0 : 0 < lam) (h4 : lam < 1 / 4)
    (_hsin : Real.sin (γ / 2) ≠ 0) {k : ℕ} (hk2 : 2 ≤ k)
    (hk : Real.pi / (k : ℝ) ≤ |4 * Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))|) :
    ∃ α₁ α₂ : ℝ, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
      (fxrF lam γ α₁ α₂ ^ k) *ᵥ
        ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)] =
        ζ • ![0, 1] := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let θ₀ : ℝ := Real.arcsin (Real.sqrt lam * Real.sin (γ / 2))
  have hθ_bound : |4 * θ₀| < Real.pi := by
    have hsqrt_lt : Real.sqrt lam < 1 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num; exact h4
    have hu_lt : |Real.sqrt lam * Real.sin (γ / 2)| < 1 / 2 := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt lam * |Real.sin (γ / 2)|
          ≤ Real.sqrt lam * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
            (Real.sqrt_nonneg _)
        _ < 1 / 2 := by linarith
    have hu_mem : Real.sqrt lam * Real.sin (γ / 2) ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hu_lt).1], by linarith [(abs_lt.mp hu_lt).2]⟩
    have hθ_lt : |θ₀| < Real.pi / 6 := by
      dsimp only [θ₀]
      rw [abs_lt]
      constructor
      · have h := Real.strictMonoOn_arcsin (by norm_num : -(1 / 2 : ℝ) ∈ Set.Icc (-1) 1) hu_mem
          (by linarith [(abs_lt.mp hu_lt).1])
        rwa [Real.arcsin_neg, arcsin_one_half] at h
      · have h := Real.strictMonoOn_arcsin hu_mem (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (-1) 1)
          (by linarith [(abs_lt.mp hu_lt).2])
        rwa [arcsin_one_half] at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [Real.pi_pos]
  obtain ⟨t₀, ht₀⟩ := exists_fxrM_eq_one γ h0 h4
  have hc_t₀ : fxrHalfTrace lam γ t₀ = 1 := by
    dsimp only [fxrHalfTrace]
    rw [ht₀, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hc_t₁ : fxrHalfTrace lam γ (γ / 2) ≤ Real.cos (Real.pi / k) := by
    rw [fxrHalfTrace_half_gamma γ h0 h4, ← Real.cos_abs (4 * θ₀)]
    refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ hk
    · refine ⟨(div_pos Real.pi_pos hk_pos).le, ?_⟩
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      exact div_le_self Real.pi_pos.le hk1
    · exact ⟨abs_nonneg _, hθ_bound.le⟩
  have hcos_le1 : Real.cos (Real.pi / k) ≤ fxrHalfTrace lam γ t₀ := by
    rw [hc_t₀]; exact Real.cos_le_one _
  have hc_cont : Continuous (fxrHalfTrace lam γ) := by
    unfold fxrHalfTrace
    have h00 := Complex.continuous_re.comp (continuous_fxrM_entry γ h0 h4 0 0)
    have h11 := Complex.continuous_re.comp (continuous_fxrM_entry γ h0 h4 1 1)
    have htr : (fun t ↦ (fxrM lam γ t).trace.re / 2) =
        fun t ↦ ((fxrM lam γ t 0 0).re + (fxrM lam γ t 1 1).re) / 2 := by
      ext t; rw [Matrix.trace_fin_two, Complex.add_re]
    rw [htr]
    exact (h00.add h11).div_const 2
  obtain ⟨t_star, ht_star⟩ := exists_eq_of_continuous_of_le_of_le hc_cont hc_t₁ hcos_le1
  have hM_star_pow : fxrM lam γ t_star ^ k = -1 := by
    have htr_star : (fxrM lam γ t_star).trace = 2 * (Real.cos (Real.pi / k) : ℂ) := by
      rw [fxrM_trace_eq, ht_star]
    have hcheb := su2_sin_mul_pow (fxrM_det γ h0 h4 t_star) htr_star k
    have hk_pi : (k : ℝ) * (Real.pi / k) = Real.pi := mul_div_cancel₀ Real.pi hk_pos.ne'
    have hk1_pi : ((k : ℝ) - 1) * (Real.pi / k) = Real.pi - Real.pi / k := by
      rw [sub_mul, hk_pi, one_mul]
    rw [hk_pi, hk1_pi, Real.sin_pi, Real.sin_pi_sub, Complex.ofReal_zero, zero_smul, zero_sub]
      at hcheb
    have hsin_ne : ((Real.sin (Real.pi / k) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Real.sin (Real.pi / k) := by
        refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hk_pos) ?_
        have hkgt : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
        rw [div_lt_iff₀ hk_pos]; nlinarith [Real.pi_pos]
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    have hneg : ((Real.sin (Real.pi / k) : ℝ) : ℂ) • fxrM lam γ t_star ^ k =
        ((Real.sin (Real.pi / k) : ℝ) : ℂ) • (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simpa [smul_neg] using hcheb
    exact smul_right_injective _ hsin_ne hneg
  let v₀ : Fin 2 → ℂ := ![((Real.sqrt (1 - lam) : ℝ) : ℂ), ((Real.sqrt lam : ℝ) : ℂ)]
  let g : ℝ → ℝ := fun t ↦ ((fxrM lam γ t ^ k) *ᵥ v₀ <| 0).re
  have hg_cont : Continuous g := by
    have heq : g = fun t ↦
        (((fxrM lam γ t ^ k) 0 0) * v₀ 0 + ((fxrM lam γ t ^ k) 0 1) * v₀ 1).re := by
      ext t; simp [g, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [heq]
    exact Complex.continuous_re.comp
      (((continuous_fxrM_pow_entry γ h0 h4 k 0 0).mul continuous_const).add
        ((continuous_fxrM_pow_entry γ h0 h4 k 0 1).mul continuous_const))
  have ha_pos : 0 < Real.sqrt (1 - lam) := Real.sqrt_pos.mpr (by linarith)
  have hg_t0 : g t₀ = Real.sqrt (1 - lam) := by
    dsimp only [g]
    rw [ht₀, one_pow, Matrix.one_mulVec]
    simp [v₀]
  have hg_star : g t_star = -Real.sqrt (1 - lam) := by
    dsimp only [g]
    rw [hM_star_pow, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Complex.neg_re]
    simp [v₀]
  obtain ⟨t_sol, ht_sol⟩ := exists_eq_of_continuous_of_le_of_le hg_cont
    (by rw [hg_star]; linarith : g t_star ≤ 0)
    (by rw [hg_t0]; linarith : 0 ≤ g t₀)
  have hv0_zero : ((fxrM lam γ t_sol ^ k) *ᵥ v₀) 0 = 0 := by
    apply Complex.ext
    · exact ht_sol
    · exact fxrM_pow_im_zero γ h0 h4 t_sol k
  have hMpow_unitary : ∀ n : ℕ, (fxrM lam γ t_sol ^ n)ᴴ * fxrM lam γ t_sol ^ n = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (fxrM lam γ t_sol ^ n)ᴴ, ih, Matrix.one_mul,
        fxrM_conjTranspose_mul γ h0 h4 t_sol]
  have hnorm_sq : ‖((fxrM lam γ t_sol ^ k) *ᵥ v₀) 1‖ ^ 2 = 1 := by
    have hdot : star ((fxrM lam γ t_sol ^ k) *ᵥ v₀) ⬝ᵥ ((fxrM lam γ t_sol ^ k) *ᵥ v₀) =
        star v₀ ⬝ᵥ v₀ := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hMpow_unitary k, Matrix.vecMul_one]
    have hlhs : star ((fxrM lam γ t_sol ^ k) *ᵥ v₀) ⬝ᵥ ((fxrM lam γ t_sol ^ k) *ᵥ v₀) =
        ((‖((fxrM lam γ t_sol ^ k) *ᵥ v₀) 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Fin.sum_univ_two]
      simp only [Pi.star_apply, hv0_zero, star_zero, zero_mul, zero_add, Complex.star_def,
        Complex.conj_mul', Complex.ofReal_pow]
    have hrhs : star v₀ ⬝ᵥ v₀ = 1 := by
      rw [dotProduct, Fin.sum_univ_two]
      simp only [v₀, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by linarith : 0 ≤ 1 - lam), Real.mul_self_sqrt h0.le]
      push_cast; ring
    rw [hlhs, hrhs] at hdot
    exact_mod_cast hdot
  have hnorm1 : ‖((fxrM lam γ t_sol ^ k) *ᵥ v₀) 1‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hnorm_sq)
  let zs : ℂ := ⟨fxrP lam γ t_sol / fxrR lam γ t_sol, fxrQ γ t_sol / fxrR lam γ t_sol⟩
  have hzs_norm : ‖zs‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hu := fxrPQ_unit γ h0 h4 t_sol
    have hsq : zs.re * zs.re + zs.im * zs.im = 1 := by
      dsimp only [zs]; linarith [sq (fxrP lam γ t_sol / fxrR lam γ t_sol),
        sq (fxrQ γ t_sol / fxrR lam γ t_sol)]
    simp [hsq]
  let s_sol : ℝ := zs.arg
  have hexps : Complex.exp ((s_sol : ℂ) * Complex.I) = zs := by
    have h := Complex.norm_mul_exp_arg_mul_I zs
    rw [hzs_norm, Complex.ofReal_one, one_mul] at h
    exact h
  have hcoss : Real.cos s_sol = fxrP lam γ t_sol / fxrR lam γ t_sol := by
    have := congrArg Complex.re hexps
    rwa [Complex.exp_ofReal_mul_I_re] at this
  have hsins : Real.sin s_sol = fxrQ γ t_sol / fxrR lam γ t_sol := by
    have := congrArg Complex.im hexps
    rwa [Complex.exp_ofReal_mul_I_im] at this
  have hM_eq_F : fxrM lam γ t_sol =
      Complex.exp (-(Complex.I * ((s_sol + t_sol + γ : ℝ) : ℂ))) •
        fxrF lam γ (2 * t_sol) (2 * s_sol) := by
    rw [fxrM, ← hcoss, ← hsins,
      fxrG1CS_eq_smul_fxrG γ h0.le (by linarith) s_sol,
      fxrG1CS_eq_smul_fxrG γ h0.le (by linarith) t_sol,
      smul_mul_smul_comm, ← Complex.exp_add]
    congr 1
    congr 1; push_cast; ring
  let ph : ℂ := Complex.exp (Complex.I * ((k : ℝ) * (s_sol + t_sol + γ : ℝ) : ℝ))
  have hF_pow : fxrF lam γ (2 * t_sol) (2 * s_sol) ^ k = ph • fxrM lam γ t_sol ^ k := by
    rw [hM_eq_F, smul_pow, smul_smul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have hzero : Complex.I * ((k : ℝ) * (s_sol + t_sol + γ : ℝ) : ℝ) +
        (k : ℕ) * -(Complex.I * ((s_sol + t_sol + γ : ℝ) : ℂ)) = 0 := by
      push_cast; ring
    rw [hzero, Complex.exp_zero, one_smul]
  refine ⟨2 * t_sol, 2 * s_sol, ph * ((fxrM lam γ t_sol ^ k) *ᵥ v₀) 1, ?_, ?_⟩
  · rw [norm_mul, hnorm1, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  · rw [hF_pow, Matrix.smul_mulVec]
    ext i
    fin_cases i
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        mul_zero]
      change ph * ((fxrM lam γ t_sol ^ k) *ᵥ v₀) 0 = 0
      rw [hv0_zero, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_one]
      rfl

end Papers.arxiv_2211_05443
