module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Klyuev, Sanjay Raman,
   "Multiplication Kernels for the Analytic Langlands Program in Genus Zero", arXiv:2212.06932,
   https://arxiv.org/abs/2212.06932. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2212_06932.GaudinDefs
public import Papers.arxiv_2212_06932.GaudinSymmetry
public import Papers.arxiv_2212_06932.GaudinTraces

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Main Intertwining Theorem for the Gaiotto Multiplication Kernel

This module establishes the main intertwining theorem for the complex Gaiotto multiplication kernel
`K_3(x, y, z; t) = |det A|⁻¹` and its real counterpart `K_3^ℝ(x, y, z; t) = |det A|^(-1/2)` from
Daniil Klyuev and Sanjay Raman, *Multiplication Kernels for the Analytic Langlands Program in Genus
Zero* (`arXiv:2212.06932`).

## Main results

* `gaiottoKernel` and `realGaiottoKernel`: definitions of the complex and real Gaiotto kernels
  together with their `S_3`-invariance under permutations of `(x, y, z)` and reality of `K_3`.
* `gaiotto_main_holo_noConst`, `gaiotto_main_holo`, and `gaiotto_main_antiHolo`: the complex
  intertwining identities `G_r^x K_3 = G_r^y K_3 = G_r^z K_3` and
  `\bar{G}_r^x K_3 = \bar{G}_r^y K_3 = \bar{G}_r^z K_3` on the invertible locus `det A ≠ 0`
  for distinct marked points `t`.
* `gaiotto_main_real_noConst` and `gaiotto_main_real`: the real intertwining identities for
  `K_3^ℝ` with respect to the real Gaudin differential operators.
* `gaiotto_main_witness_n3`, `gaiotto_main_witness_n4`, and `gaiotto_main_real_witness_n3`:
  explicit non-degenerate witnesses inhabiting all hypotheses for `n = 3` and `n = 4`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2212_06932

public section

/-! ## Section 1: Gaiotto Kernels and Symmetry API -/

/-- The complex Gaiotto multiplication kernel `K_3(x, y, z; t) = |det A(x, y, z; t)|⁻¹`, viewed as
a complex-valued function on `Fin n → ℂ`. -/
noncomputable def gaiottoKernel {n : ℕ} (x y z t : Fin n → ℂ) : ℂ :=
  ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹

/-- Definitional equation for `gaiottoKernel`. -/
theorem gaiottoKernel_def {n : ℕ} (x y z t : Fin n → ℂ) :
    gaiottoKernel x y z t = ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ)⁻¹ := by rfl

/-- Swapping `x` and `y` leaves `gaiottoKernel` invariant. -/
theorem gaiottoKernel_swap_xy {n : ℕ} (x y z t : Fin n → ℂ) :
    gaiottoKernel y x z t = gaiottoKernel x y z t := by
  rw [gaiottoKernel_def, gaiottoKernel_def, gaiottoMatrix_swap_xy]

/-- Swapping `y` and `z` leaves `gaiottoKernel` invariant. -/
theorem gaiottoKernel_swap_yz {n : ℕ} (x y z t : Fin n → ℂ) :
    gaiottoKernel x z y t = gaiottoKernel x y z t := by
  rw [gaiottoKernel_def, gaiottoKernel_def, gaiottoMatrix_swap_yz]

/-- Swapping `x` and `z` leaves `gaiottoKernel` invariant. -/
theorem gaiottoKernel_swap_xz {n : ℕ} (x y z t : Fin n → ℂ) :
    gaiottoKernel z y x t = gaiottoKernel x y z t := by
  rw [gaiottoKernel_def, gaiottoKernel_def, gaiottoMatrix_swap_xz]

/-- The complex Gaiotto kernel `gaiottoKernel` is real-valued, hence invariant under complex
conjugation. -/
@[simp]
theorem gaiottoKernel_conj {n : ℕ} (x y z t : Fin n → ℂ) :
    starRingEnd ℂ (gaiottoKernel x y z t) = gaiottoKernel x y z t := by
  rw [gaiottoKernel_def, map_inv₀, Complex.conj_ofReal]

/-- On the invertible locus `det A ≠ 0`, the complex Gaiotto kernel is nonzero. -/
theorem gaiottoKernel_ne_zero {n : ℕ} {x y z t : Fin n → ℂ}
    (hdet : (gaiottoMatrix x y z t).det ≠ 0) :
    gaiottoKernel x y z t ≠ 0 := by
  rw [gaiottoKernel_def]
  exact inv_ne_zero (by exact_mod_cast (norm_pos_iff.mpr hdet).ne')

/-- The real Gaiotto multiplication kernel `K_3^ℝ(x, y, z; t) = |det A(x, y, z; t)|^(-1/2)`. -/
noncomputable def realGaiottoKernel {n : ℕ} (x y z t : Fin n → ℝ) : ℝ :=
  |(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ))

/-- Definitional equation for `realGaiottoKernel`. -/
theorem realGaiottoKernel_def {n : ℕ} (x y z t : Fin n → ℝ) :
    realGaiottoKernel x y z t = |(gaiottoMatrix x y z t).det| ^ (-(1 / 2 : ℝ)) := by rfl

/-- Swapping `x` and `y` leaves `realGaiottoKernel` invariant. -/
theorem realGaiottoKernel_swap_xy {n : ℕ} (x y z t : Fin n → ℝ) :
    realGaiottoKernel y x z t = realGaiottoKernel x y z t := by
  rw [realGaiottoKernel_def, realGaiottoKernel_def, gaiottoMatrix_swap_xy]

/-- Swapping `y` and `z` leaves `realGaiottoKernel` invariant. -/
theorem realGaiottoKernel_swap_yz {n : ℕ} (x y z t : Fin n → ℝ) :
    realGaiottoKernel x z y t = realGaiottoKernel x y z t := by
  rw [realGaiottoKernel_def, realGaiottoKernel_def, gaiottoMatrix_swap_yz]

/-- Swapping `x` and `z` leaves `realGaiottoKernel` invariant. -/
theorem realGaiottoKernel_swap_xz {n : ℕ} (x y z t : Fin n → ℝ) :
    realGaiottoKernel z y x t = realGaiottoKernel x y z t := by
  rw [realGaiottoKernel_def, realGaiottoKernel_def, gaiottoMatrix_swap_xz]

/-- On the invertible locus `det A ≠ 0`, the real Gaiotto kernel is strictly positive. -/
theorem realGaiottoKernel_pos {n : ℕ} {x y z t : Fin n → ℝ}
    (hdet : (gaiottoMatrix x y z t).det ≠ 0) :
    0 < realGaiottoKernel x y z t := by
  rw [realGaiottoKernel_def]
  exact Real.rpow_pos_of_pos (abs_pos.mpr hdet) _

/-- On the invertible locus `det A ≠ 0`, the real Gaiotto kernel is nonzero. -/
theorem realGaiottoKernel_ne_zero {n : ℕ} {x y z t : Fin n → ℝ}
    (hdet : (gaiottoMatrix x y z t).det ≠ 0) :
    realGaiottoKernel x y z t ≠ 0 :=
  (realGaiottoKernel_pos hdet).ne'

/-! ## Section 2: Complex Gaiotto Intertwining Theorem -/

/-- Intertwining of the constant-free holomorphic Gaudin operator in the `y` and `z` variables:
`G_r^y K_3 = G_r^z K_3`. -/
theorem holoGaudinOpNoConst_gaiottoKernel_eq_yz {n : ℕ} (x y z t : Fin n → ℂ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    holoGaudinOpNoConst t r (fun y' ↦ gaiottoKernel x y' z t) y =
      holoGaudinOpNoConst t r (fun z' ↦ gaiottoKernel x y z' t) z := by
  have hdet_yz : (gaiottoMatrix x z y t).det ≠ 0 := by rwa [gaiottoMatrix_swap_yz]
  have hy : ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
        holoGaudinOpNoConst t r (fun y' ↦ gaiottoKernel x y' z t) y =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
    simpa only [gaiottoKernel_def] using lemOmega_complex x y z t hdet r
  have hz : ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) *
        holoGaudinOpNoConst t r (fun z' ↦ gaiottoKernel x y z' t) z =
      omegaR x z y t (gaiottoMatrix x z y t)⁻¹ r := by
    have hfun : (fun z' ↦ gaiottoKernel x y z' t) =
        fun z' ↦ ((‖(gaiottoMatrix x z' y t).det‖ : ℝ) : ℂ)⁻¹ :=
      funext fun z' ↦ by rw [← gaiottoKernel_def, gaiottoKernel_swap_yz]
    rw [hfun, ← gaiottoMatrix_swap_yz x y z t]
    exact lemOmega_complex x z y t hdet_yz r
  have hsymm : omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r =
      omegaR x z y t (gaiottoMatrix x z y t)⁻¹ r :=
    omegaR_symm_yz_inv (by norm_num : (2 : ℂ) ≠ 0) ht (isUnit_iff_ne_zero.mpr hdet) r
  have hnorm_ne : ((‖(gaiottoMatrix x y z t).det‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.mpr hdet).ne'
  exact mul_left_cancel₀ hnorm_ne (hy.trans (hsymm.trans hz.symm))

/-- Main complex intertwining theorem for the constant-free holomorphic Gaudin operators:
`G_r^x K_3 = G_r^y K_3 = G_r^z K_3`. -/
theorem gaiotto_main_holo_noConst {n : ℕ} (x y z t : Fin n → ℂ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    holoGaudinOpNoConst t r (fun x' ↦ gaiottoKernel x' y z t) x =
        holoGaudinOpNoConst t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
      holoGaudinOpNoConst t r (fun y' ↦ gaiottoKernel x y' z t) y =
        holoGaudinOpNoConst t r (fun z' ↦ gaiottoKernel x y z' t) z := by
  refine ⟨?_, holoGaudinOpNoConst_gaiottoKernel_eq_yz x y z t ht hdet r⟩
  have hdet_zxy : (gaiottoMatrix z x y t).det ≠ 0 := by
    rwa [gaiottoMatrix_swap_xy, gaiottoMatrix_swap_yz]
  have hxy := holoGaudinOpNoConst_gaiottoKernel_eq_yz z x y t ht hdet_zxy r
  have hfun_x : (fun x' ↦ gaiottoKernel z x' y t) = fun x' ↦ gaiottoKernel x' y z t :=
    funext fun x' ↦ by rw [gaiottoKernel_swap_xy, gaiottoKernel_swap_yz]
  have hfun_y : (fun y' ↦ gaiottoKernel z x y' t) = fun y' ↦ gaiottoKernel x y' z t :=
    funext fun y' ↦ by rw [gaiottoKernel_swap_xy, gaiottoKernel_swap_yz]
  rwa [hfun_x, hfun_y] at hxy

/-- Main complex intertwining theorem for the full holomorphic Gaudin operators (including the
constant `+ 1/2` term and `(t_s - t_r)⁻¹` sign convention):
`G_r^x K_3 = G_r^y K_3 = G_r^z K_3`. -/
theorem gaiotto_main_holo {n : ℕ} (x y z t : Fin n → ℂ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    holoGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
        holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
      holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
        holoGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z := by
  obtain ⟨hxy, hyz⟩ := gaiotto_main_holo_noConst x y z t ht hdet r
  rw [holoGaudinOp_eq_noConst_add_const, holoGaudinOp_eq_noConst_add_const,
    holoGaudinOp_eq_noConst_add_const]
  exact ⟨by rw [hxy], by rw [hyz]⟩

/-- Main complex intertwining theorem for the full antiholomorphic Gaudin operators:
`\bar{G}_r^x K_3 = \bar{G}_r^y K_3 = \bar{G}_r^z K_3`. -/
theorem gaiotto_main_antiHolo {n : ℕ} (x y z t : Fin n → ℂ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    antiHoloGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
        antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
      antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
        antiHoloGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z := by
  obtain ⟨hxy, hyz⟩ := gaiotto_main_holo x y z t ht hdet r
  have hx : antiHoloGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
      starRingEnd ℂ (holoGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x) := by
    simpa only [gaiottoKernel_conj] using
      antiHoloGaudinOp_conj t r (fun x' ↦ gaiottoKernel x' y z t) x
  have hy : antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
      starRingEnd ℂ (holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y) := by
    simpa only [gaiottoKernel_conj] using
      antiHoloGaudinOp_conj t r (fun y' ↦ gaiottoKernel x y' z t) y
  have hz : antiHoloGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z =
      starRingEnd ℂ (holoGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z) := by
    simpa only [gaiottoKernel_conj] using
      antiHoloGaudinOp_conj t r (fun z' ↦ gaiottoKernel x y z' t) z
  rw [hx, hy, hz]
  exact ⟨congrArg (starRingEnd ℂ) hxy, congrArg (starRingEnd ℂ) hyz⟩

/-! ## Section 3: Real Gaiotto Kernel Intertwining Theorem -/

/-- Intertwining of the constant-free real Gaudin operator in the `y` and `z` variables:
`G_r^y K_3^ℝ = G_r^z K_3^ℝ`. -/
theorem realGaudinOpNoConst_realGaiottoKernel_eq_yz {n : ℕ} (x y z t : Fin n → ℝ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    realGaudinOpNoConst t r (fun y' ↦ realGaiottoKernel x y' z t) y =
      realGaudinOpNoConst t r (fun z' ↦ realGaiottoKernel x y z' t) z := by
  have hdet_yz : (gaiottoMatrix x z y t).det ≠ 0 := by rwa [gaiottoMatrix_swap_yz]
  have hy : |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
        realGaudinOpNoConst t r (fun y' ↦ realGaiottoKernel x y' z t) y =
      omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r := by
    simpa only [realGaiottoKernel_def] using lemOmega_real x y z t hdet r
  have hz : |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) *
        realGaudinOpNoConst t r (fun z' ↦ realGaiottoKernel x y z' t) z =
      omegaR x z y t (gaiottoMatrix x z y t)⁻¹ r := by
    have hfun : (fun z' ↦ realGaiottoKernel x y z' t) =
        fun z' ↦ |(gaiottoMatrix x z' y t).det| ^ (-(1 / 2 : ℝ)) :=
      funext fun z' ↦ by rw [← realGaiottoKernel_def, realGaiottoKernel_swap_yz]
    rw [hfun, ← gaiottoMatrix_swap_yz x y z t]
    exact lemOmega_real x z y t hdet_yz r
  have hsymm : omegaR x y z t (gaiottoMatrix x y z t)⁻¹ r =
      omegaR x z y t (gaiottoMatrix x z y t)⁻¹ r :=
    omegaR_symm_yz_inv (by norm_num : (2 : ℝ) ≠ 0) ht (isUnit_iff_ne_zero.mpr hdet) r
  have hpow_ne : |(gaiottoMatrix x y z t).det| ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (abs_pos.mpr hdet) _).ne'
  exact mul_left_cancel₀ hpow_ne (hy.trans (hsymm.trans hz.symm))

/-- Real intertwining theorem for the constant-free real Gaudin operators:
`G_r^x K_3^ℝ = G_r^y K_3^ℝ = G_r^z K_3^ℝ`. -/
theorem gaiotto_main_real_noConst {n : ℕ} (x y z t : Fin n → ℝ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    realGaudinOpNoConst t r (fun x' ↦ realGaiottoKernel x' y z t) x =
        realGaudinOpNoConst t r (fun y' ↦ realGaiottoKernel x y' z t) y ∧
      realGaudinOpNoConst t r (fun y' ↦ realGaiottoKernel x y' z t) y =
        realGaudinOpNoConst t r (fun z' ↦ realGaiottoKernel x y z' t) z := by
  refine ⟨?_, realGaudinOpNoConst_realGaiottoKernel_eq_yz x y z t ht hdet r⟩
  have hdet_zxy : (gaiottoMatrix z x y t).det ≠ 0 := by
    rwa [gaiottoMatrix_swap_xy, gaiottoMatrix_swap_yz]
  have hxy := realGaudinOpNoConst_realGaiottoKernel_eq_yz z x y t ht hdet_zxy r
  have hfun_x : (fun x' ↦ realGaiottoKernel z x' y t) = fun x' ↦ realGaiottoKernel x' y z t :=
    funext fun x' ↦ by rw [realGaiottoKernel_swap_xy, realGaiottoKernel_swap_yz]
  have hfun_y : (fun y' ↦ realGaiottoKernel z x y' t) = fun y' ↦ realGaiottoKernel x y' z t :=
    funext fun y' ↦ by rw [realGaiottoKernel_swap_xy, realGaiottoKernel_swap_yz]
  rwa [hfun_x, hfun_y] at hxy

/-- Real intertwining theorem for the full real Gaudin operators (including the `+ 1/2` constant
term and `(t_s - t_r)⁻¹` sign convention): `G_r^x K_3^ℝ = G_r^y K_3^ℝ = G_r^z K_3^ℝ`. -/
theorem gaiotto_main_real {n : ℕ} (x y z t : Fin n → ℝ)
    (ht : Function.Injective t) (hdet : (gaiottoMatrix x y z t).det ≠ 0) (r : Fin n) :
    realGaudinOp t r (fun x' ↦ realGaiottoKernel x' y z t) x =
        realGaudinOp t r (fun y' ↦ realGaiottoKernel x y' z t) y ∧
      realGaudinOp t r (fun y' ↦ realGaiottoKernel x y' z t) y =
        realGaudinOp t r (fun z' ↦ realGaiottoKernel x y z' t) z := by
  obtain ⟨hxy, hyz⟩ := gaiotto_main_real_noConst x y z t ht hdet r
  rw [realGaudinOp_eq_noConst_add_const, realGaudinOp_eq_noConst_add_const,
    realGaudinOp_eq_noConst_add_const]
  exact ⟨by rw [hxy], by rw [hyz]⟩

/-! ## Section 4: Non-Vacuity Witnesses -/

/-- Explicit non-degenerate complex witness for `n = 3` (four marked points `{t₀, t₁, t₂, ∞}`),
with pairwise distinct `(x, y, z)`, non-real entries, injective `t`, `det A = -12 - 36i ≠ 0`, and
both holomorphic and antiholomorphic intertwining identities verified at every index `r`. -/
theorem gaiotto_main_witness_n3 :
    ∃ x y z t : Fin 3 → ℂ,
      Function.Injective t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (gaiottoMatrix x y z t).det ≠ 0 ∧ gaiottoKernel x y z t ≠ 0 ∧
      ∀ r : Fin 3,
        (holoGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
            holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
          holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
            holoGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z) ∧
        (antiHoloGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
            antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
          antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
            antiHoloGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z) := by
  let x : Fin 3 → ℂ := ![0, 1, 2]
  let y : Fin 3 → ℂ := ![0, Complex.I, 3]
  let z : Fin 3 → ℂ := ![0, 2, 1]
  let t : Fin 3 → ℂ := ![0, 1, 2]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hxy : x ≠ y := fun h ↦ by
    have h1 := congrArg Complex.im (congrFun h 1)
    norm_num [x, y] at h1
  have hyz : y ≠ z := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [y, z] at h2
  have hxz : x ≠ z := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [x, z] at h1
  have hA : gaiottoMatrix x y z t =
      !![(0 : ℂ), 2 * Complex.I, 3; 2 * Complex.I, 0, Complex.I - 3; 3, Complex.I - 3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [x, y, z, t] <;> ring
  have hdet_val : (gaiottoMatrix x y z t).det = -12 - 36 * Complex.I := by
    rw [hA, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.cons_val]
    calc
      0 * 0 * 0 - 0 * (Complex.I - 3) * (Complex.I - 3) - 2 * Complex.I * (2 * Complex.I) * 0 +
          2 * Complex.I * (Complex.I - 3) * 3 + 3 * (2 * Complex.I) * (Complex.I - 3) -
          3 * 0 * 3
          = 12 * Complex.I ^ 2 - 36 * Complex.I := by ring
      _ = -12 - 36 * Complex.I := by rw [Complex.I_sq]; ring
  have hdet : (gaiottoMatrix x y z t).det ≠ 0 := by
    rw [hdet_val]
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  exact ⟨x, y, z, t, ht, hxy, hyz, hxz, hdet, gaiottoKernel_ne_zero hdet, fun r ↦
    ⟨gaiotto_main_holo x y z t ht hdet r, gaiotto_main_antiHolo x y z t ht hdet r⟩⟩

/-- Explicit non-degenerate complex witness for `n = 4` (five marked points
`{t₀, t₁, t₂, t₃, ∞}`), with pairwise distinct `(x, y, z)`, injective `t`, `det A = 400 ≠ 0`, and
both holomorphic and antiholomorphic intertwining identities verified at every index `r`. -/
theorem gaiotto_main_witness_n4 :
    ∃ x y z t : Fin 4 → ℂ,
      Function.Injective t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (gaiottoMatrix x y z t).det ≠ 0 ∧ gaiottoKernel x y z t ≠ 0 ∧
      ∀ r : Fin 4,
        (holoGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
            holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
          holoGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
            holoGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z) ∧
        (antiHoloGaudinOp t r (fun x' ↦ gaiottoKernel x' y z t) x =
            antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y ∧
          antiHoloGaudinOp t r (fun y' ↦ gaiottoKernel x y' z t) y =
            antiHoloGaudinOp t r (fun z' ↦ gaiottoKernel x y z' t) z) := by
  let x : Fin 4 → ℂ := ![0, 1, 2, 3]
  let y : Fin 4 → ℂ := ![0, 1, 3, 2]
  let z : Fin 4 → ℂ := ![0, 2, 1, 4]
  let t : Fin 4 → ℂ := ![0, 1, 2, 3]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hxy : x ≠ y := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [x, y] at h2
  have hyz : y ≠ z := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [y, z] at h1
  have hxz : x ≠ z := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [x, z] at h1
  have hA : gaiottoMatrix x y z t =
      !![(0 : ℂ), 2, 3, 8; 2, 0, -2, 2; 3, -2, 0, -3; 8, 2, -3, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gaiottoMatrix_apply, x, y, z, t]
  have hdet_val : (gaiottoMatrix x y z t).det = 400 := by
    rw [hA, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]
    norm_num
  have hdet : (gaiottoMatrix x y z t).det ≠ 0 := by rw [hdet_val]; norm_num
  exact ⟨x, y, z, t, ht, hxy, hyz, hxz, hdet, gaiottoKernel_ne_zero hdet, fun r ↦
    ⟨gaiotto_main_holo x y z t ht hdet r, gaiotto_main_antiHolo x y z t ht hdet r⟩⟩

/-- Explicit non-degenerate real witness for `n = 3` with pairwise distinct `(x, y, z)`, injective
`t`, negative determinant `det A = -24 ≠ 0`, strictly positive `realGaiottoKernel`, and the real
intertwining identity verified at every index `r`. -/
theorem gaiotto_main_real_witness_n3 :
    ∃ x y z t : Fin 3 → ℝ,
      Function.Injective t ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      (gaiottoMatrix x y z t).det ≠ 0 ∧ 0 < realGaiottoKernel x y z t ∧
      ∀ r : Fin 3,
        realGaudinOp t r (fun x' ↦ realGaiottoKernel x' y z t) x =
            realGaudinOp t r (fun y' ↦ realGaiottoKernel x y' z t) y ∧
          realGaudinOp t r (fun y' ↦ realGaiottoKernel x y' z t) y =
            realGaudinOp t r (fun z' ↦ realGaiottoKernel x y z' t) z := by
  let x : Fin 3 → ℝ := ![0, 1, 2]
  let y : Fin 3 → ℝ := ![0, 1, 3]
  let z : Fin 3 → ℝ := ![0, 2, 1]
  let t : Fin 3 → ℝ := ![0, 1, 2]
  have ht : Function.Injective t := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hxy : x ≠ y := fun h ↦ by
    have h2 := congrFun h 2
    norm_num [x, y] at h2
  have hyz : y ≠ z := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [y, z] at h1
  have hxz : x ≠ z := fun h ↦ by
    have h1 := congrFun h 1
    norm_num [x, z] at h1
  have hA : gaiottoMatrix x y z t = !![(0 : ℝ), 2, 3; 2, 0, -2; 3, -2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [gaiottoMatrix_apply, x, y, z, t]
  have hdet_val : (gaiottoMatrix x y z t).det = -24 := by
    rw [hA, Matrix.det_fin_three]
    norm_num
  have hdet : (gaiottoMatrix x y z t).det ≠ 0 := by rw [hdet_val]; norm_num
  exact ⟨x, y, z, t, ht, hxy, hyz, hxz, hdet, realGaiottoKernel_pos hdet,
    gaiotto_main_real x y z t ht hdet⟩

end

end Papers.arxiv_2212_06932
