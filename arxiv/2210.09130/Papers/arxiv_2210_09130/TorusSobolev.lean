module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2210_09130.TorusFourier

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Product
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Periodic Sobolev Hilbert Spaces on the Two-Dimensional Torus

Periodic Sobolev Hilbert spaces `H_p^s(𝕋²)` (`TorusSobolev2 s`), orthonormal Fourier modes `ψ_k`,
Sobolev inclusions and density, isometric duality `H_p^{-s}(𝕋²) ≃ (H_p^s(𝕋²))'`, partial Fourier
sums, zero-mean subspaces, coordinate-swap isometries, and the isometric bridge to `L²(𝕋²)` under
standard Lean axioms, formalizing Section 2.2 of `arXiv:2210.09130`.

## Main declarations

* Periodic Sobolev spaces: `Papers.arxiv_2210_09130.sobolevWeight`,
  `Papers.arxiv_2210_09130.TorusSobolev2`, `Papers.arxiv_2210_09130.toℓ2ₗᵢ`,
  `Papers.arxiv_2210_09130.psiMode`, `Papers.arxiv_2210_09130.constSobolev`.
* Inclusions, duality & subspaces: `Papers.arxiv_2210_09130.inclusion`,
  `Papers.arxiv_2210_09130.dualityEquiv`, `Papers.arxiv_2210_09130.fourierPartialSum`,
  `Papers.arxiv_2210_09130.zeroMeanSubspace`, `Papers.arxiv_2210_09130.swapSobolev`.
* `L²(𝕋²)` bridge: `Papers.arxiv_2210_09130.torusPsiBasis`,
  `Papers.arxiv_2210_09130.toL2Equiv`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 2.2
  (`\label{preliminares}`, `\eqref{orto}`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

/-! ### 1. Periodic Sobolev Hilbert Spaces `H_p^s(𝕋²)` (`TorusSobolev2 s`) -/

/-- Weighted Sobolev Fourier factor `2π (1 + |k|)^s` at mode `k ∈ ℤ²`. -/
def sobolevWeight (s : ℝ) (k : ℤ × ℤ) : ℝ := 2 * Real.pi * (1 + freqNorm k) ^ s

theorem sobolevWeight_def (s : ℝ) (k : ℤ × ℤ) :
    sobolevWeight s k = 2 * Real.pi * (1 + freqNorm k) ^ s := by rfl

theorem sobolevWeight_pos (s : ℝ) (k : ℤ × ℤ) : 0 < sobolevWeight s k :=
  mul_pos Real.two_pi_pos
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_one_add_freqNorm k)) s)

theorem sobolevWeight_nonneg (s : ℝ) (k : ℤ × ℤ) : 0 ≤ sobolevWeight s k :=
  (sobolevWeight_pos s k).le

@[simp, grind =] theorem abs_sobolevWeight (s : ℝ) (k : ℤ × ℤ) :
    |sobolevWeight s k| = sobolevWeight s k := abs_of_nonneg (sobolevWeight_nonneg s k)

theorem norm_sobolevWeight (s : ℝ) (k : ℤ × ℤ) :
    ‖sobolevWeight s k‖ = sobolevWeight s k := Real.norm_of_nonneg (sobolevWeight_nonneg s k)
@[simp, grind =] theorem sobolevWeight_zero_left (k : ℤ × ℤ) :
    sobolevWeight 0 k = 2 * Real.pi := by simp [sobolevWeight_def]
@[simp, grind =] theorem sobolevWeight_zero_right (s : ℝ) :
    sobolevWeight s 0 = 2 * Real.pi := by simp [sobolevWeight_def]
@[simp, grind =] theorem sobolevWeight_neg_right (s : ℝ) (k : ℤ × ℤ) :
    sobolevWeight s (-k) = sobolevWeight s k := by simp [sobolevWeight_def]
@[simp, grind =] theorem sobolevWeight_swap (s : ℝ) (k : ℤ × ℤ) :
    sobolevWeight s k.swap = sobolevWeight s k := by simp [sobolevWeight_def]

theorem sobolevWeight_sq (s : ℝ) (k : ℤ × ℤ) :
    sobolevWeight s k ^ 2 = (2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ (2 * s) := by
  rw [sobolevWeight_def, mul_pow, ← Real.rpow_natCast ((1 + freqNorm k) ^ s) 2,
    ← Real.rpow_mul (zero_le_one.trans (one_le_one_add_freqNorm k))]; congr 2; ring

theorem sobolevWeight_le_of_le {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (k : ℤ × ℤ) :
    sobolevWeight s₂ k ≤ sobolevWeight s₁ k :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_freqNorm k) h)
    Real.two_pi_pos.le

theorem sobolevWeight_add_le (s : ℝ) (k m : ℤ × ℤ) :
    sobolevWeight s (k + m) ≤ (1 + freqNorm m) ^ |s| * sobolevWeight s k := by
  rw [sobolevWeight_def, sobolevWeight_def, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (peetre_ineq s k m) Real.two_pi_pos.le

/-- Periodic Sobolev Hilbert space `H_p^s(𝕋²)` of order `s : ℝ` on the 2-torus. -/
@[ext] structure TorusSobolev2 (s : ℝ) where
  /-- The `k`-th 2D Fourier coefficient `û(k)`. -/
  coeff : ℤ × ℤ → ℂ
  /-- Square-summability of the weighted Fourier coefficients `2π (1 + |k|)^s û(k)`. -/
  memℓp : Memℓp (fun k ↦ sobolevWeight s k • coeff k) 2

section SobolevBasic
variable {s t : ℝ}

theorem coeff_injective : Function.Injective (TorusSobolev2.coeff (s := s)) :=
  fun _ _ ↦ TorusSobolev2.ext

/-- Zero element of `TorusSobolev2 s`. -/
instance instZeroTorusSobolev2 : Zero (TorusSobolev2 s) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩

/-- Addition on `TorusSobolev2 s`. -/
instance instAddTorusSobolev2 : Add (TorusSobolev2 s) := ⟨fun u v ↦ ⟨u.coeff + v.coeff, by
  convert u.memℓp.add v.memℓp using 1; ext k; simp [smul_add]⟩⟩

/-- Negation on `TorusSobolev2 s`. -/
instance instNegTorusSobolev2 : Neg (TorusSobolev2 s) := ⟨fun u ↦ ⟨-u.coeff, by
  convert u.memℓp.neg using 1; ext k; simp⟩⟩

/-- Subtraction on `TorusSobolev2 s`. -/
instance instSubTorusSobolev2 : Sub (TorusSobolev2 s) := ⟨fun u v ↦ ⟨u.coeff - v.coeff, by
  convert u.memℓp.sub v.memℓp using 1; ext k; simp [smul_sub]⟩⟩

/-- Complex scalar multiplication on `TorusSobolev2 s`. -/
instance instSMulComplexTorusSobolev2 : SMul ℂ (TorusSobolev2 s) := ⟨fun c u ↦ ⟨c • u.coeff, by
  convert u.memℓp.const_smul c using 1; ext k
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring⟩⟩

/-- Natural-number scalar multiplication on `TorusSobolev2 s`. -/
instance instSMulNatTorusSobolev2 : SMul ℕ (TorusSobolev2 s) := ⟨fun n u ↦ (n : ℂ) • u⟩

/-- Integer scalar multiplication on `TorusSobolev2 s`. -/
instance instSMulIntTorusSobolev2 : SMul ℤ (TorusSobolev2 s) := ⟨fun n u ↦ (n : ℂ) • u⟩

@[simp, grind =] theorem zero_coeff (k : ℤ × ℤ) : (0 : TorusSobolev2 s).coeff k = 0 := by rfl
@[simp, grind =] theorem add_coeff (u v : TorusSobolev2 s) (k : ℤ × ℤ) :
    (u + v).coeff k = u.coeff k + v.coeff k := by rfl
@[simp, grind =] theorem neg_coeff (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (-u).coeff k = -u.coeff k := by rfl
@[simp, grind =] theorem sub_coeff (u v : TorusSobolev2 s) (k : ℤ × ℤ) :
    (u - v).coeff k = u.coeff k - v.coeff k := by rfl
@[simp, grind =] theorem smul_coeff (c : ℂ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (c • u).coeff k = c * u.coeff k := by rfl

/-- Additive commutative group structure on `TorusSobolev2 s`. -/
instance instAddCommGroupTorusSobolev2 : AddCommGroup (TorusSobolev2 s) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)

/-- Complex vector space structure on `TorusSobolev2 s`. -/
instance instModuleComplexTorusSobolev2 : Module ℂ (TorusSobolev2 s) :=
  coeff_injective.module ℂ ⟨⟨TorusSobolev2.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

@[simp, grind =] theorem real_smul_coeff (r : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (r • u).coeff k = (r : ℂ) * u.coeff k := by rw [← Complex.coe_smul, smul_coeff]

private def coeffLinearMap : TorusSobolev2 s →ₗ[ℂ] (ℤ × ℤ) → ℂ :=
  { toFun := TorusSobolev2.coeff, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem sum_coeff {ι : Type*} (S : Finset ι) (u : ι → TorusSobolev2 s)
    (k : ℤ × ℤ) : (∑ i ∈ S, u i).coeff k = ∑ i ∈ S, (u i).coeff k := by
  simpa only [coeffLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply] using
    congrFun (map_sum (coeffLinearMap (s := s)) u S) k

/-- Weighted Fourier sequence map `TorusSobolev2 s → ℓ²(ℤ², ℂ)`. -/
def toℓ2 (u : TorusSobolev2 s) : lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  ⟨fun k ↦ sobolevWeight s k • u.coeff k, u.memℓp⟩

theorem toℓ2_def (u : TorusSobolev2 s) :
    toℓ2 u = ⟨fun k ↦ sobolevWeight s k • u.coeff k, u.memℓp⟩ := by rfl

@[simp, grind =] theorem toℓ2_apply (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    toℓ2 u k = (sobolevWeight s k : ℂ) * u.coeff k := by simp [toℓ2_def, Complex.real_smul]

/-- Inverse weighted Fourier sequence map `ℓ²(ℤ², ℂ) → TorusSobolev2 s`. -/
def ofℓ2 (x : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) : TorusSobolev2 s :=
  ⟨fun k ↦ (sobolevWeight s k)⁻¹ • x k, by
    convert lp.memℓp x using 1; ext k; simp only [Complex.real_smul, Complex.ofReal_inv,
      ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (sobolevWeight_pos s k).ne'), one_mul]⟩

theorem ofℓ2_def (x : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    (ofℓ2 (s := s) x).coeff = fun k ↦ (sobolevWeight s k)⁻¹ • x k := by rfl

@[simp, grind =] theorem ofℓ2_coeff (x : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) (k : ℤ × ℤ) :
    (ofℓ2 (s := s) x).coeff k = ((sobolevWeight s k)⁻¹ : ℂ) * x k := by
  simp [ofℓ2_def, Complex.real_smul]

/-- Linear equivalence between `TorusSobolev2 s` and `ℓ²(ℤ², ℂ)`. -/
def toℓ2Equiv : TorusSobolev2 s ≃ₗ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 where
  toFun := toℓ2; invFun := ofℓ2
  map_add' u v := by ext k; simp [mul_add]
  map_smul' c u := by ext k; simp [mul_left_comm]
  left_inv u := by
    ext k; rw [ofℓ2_coeff, toℓ2_apply, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (sobolevWeight_pos s k).ne'), one_mul]
  right_inv x := by
    ext k; rw [toℓ2_apply, ofℓ2_coeff, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (sobolevWeight_pos s k).ne'), one_mul]

@[simp, grind =] theorem toℓ2Equiv_apply (u : TorusSobolev2 s) : toℓ2Equiv u = toℓ2 u := by rfl
@[simp, grind =] theorem toℓ2Equiv_symm_apply (x : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    (toℓ2Equiv (s := s)).symm x = ofℓ2 x := by rfl

/-- Normed additive group structure on `TorusSobolev2 s` induced by `toℓ2Equiv`. -/
instance instNormedAddCommGroupTorusSobolev2 : NormedAddCommGroup (TorusSobolev2 s) :=
  NormedAddCommGroup.induced _ _ (toℓ2Equiv : TorusSobolev2 s ≃ₗ[ℂ] _) toℓ2Equiv.injective

/-- Complex normed space structure on `TorusSobolev2 s`. -/
instance instNormedSpaceComplexTorusSobolev2 : NormedSpace ℂ (TorusSobolev2 s) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : TorusSobolev2 s ≃ₗ[ℂ] _)

/-- Complex inner product space structure on `TorusSobolev2 s`. -/
instance instInnerProductSpaceTorusSobolev2 : InnerProductSpace ℂ (TorusSobolev2 s) :=
  InnerProductSpace.induced (toℓ2Equiv : TorusSobolev2 s ≃ₗ[ℂ] _)

@[simp, grind =] theorem norm_toℓ2 (u : TorusSobolev2 s) : ‖toℓ2 u‖ = ‖u‖ := by rfl
@[simp, grind =] theorem inner_toℓ2 (u v : TorusSobolev2 s) : ⟪toℓ2 u, toℓ2 v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rfl

/-- Linear isometric equivalence between `TorusSobolev2 s` and `ℓ²(ℤ², ℂ)`. -/
def toℓ2ₗᵢ : TorusSobolev2 s ≃ₗᵢ[ℂ] lp (fun _ : ℤ × ℤ ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := norm_toℓ2 }

@[simp, grind =] theorem toℓ2ₗᵢ_apply (u : TorusSobolev2 s) : toℓ2ₗᵢ u = toℓ2 u := by rfl
@[simp, grind =] theorem toℓ2ₗᵢ_symm_apply (x : lp (fun _ : ℤ × ℤ ↦ ℂ) 2) :
    (toℓ2ₗᵢ (s := s)).symm x = ofℓ2 x := by rfl

/-- Completeness of `TorusSobolev2 s` transferred from `ℓ²(ℤ², ℂ)`. -/
instance instCompleteSpaceTorusSobolev2 : CompleteSpace (TorusSobolev2 s) :=
  (toℓ2ₗᵢ (s := s)).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Unconditional summability of `(sobolevWeight s k * ‖û(k)‖)²` to `‖u‖²`. -/
theorem hasSum_sq_sobolevWeight_mul_norm_coeff (u : TorusSobolev2 s) :
    HasSum (fun k ↦ (sobolevWeight s k * ‖u.coeff k‖) ^ 2) (‖u‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2_apply, norm_mul, Complex.norm_real,
    norm_sobolevWeight, norm_toℓ2] using lp.hasSum_norm (p := 2) (by norm_num) (toℓ2 u)

/-- Parseval series representation `(2π)² ∑_k (1 + |k|)^{2s} ‖û(k)‖² = ‖u‖²`. -/
theorem hasSum_norm_sq (u : TorusSobolev2 s) :
    HasSum (fun k ↦ (2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ (2 * s) * ‖u.coeff k‖ ^ 2) (‖u‖ ^ 2) :=
  by simpa only [mul_pow, sobolevWeight_sq] using hasSum_sq_sobolevWeight_mul_norm_coeff u

theorem norm_sq_eq_tsum (u : TorusSobolev2 s) :
    ‖u‖ ^ 2 = (2 * Real.pi) ^ 2 * ∑' k : ℤ × ℤ, (1 + freqNorm k) ^ (2 * s) * ‖u.coeff k‖ ^ 2 := by
  rw [← (hasSum_norm_sq u).tsum_eq, ← tsum_mul_left]; congr 1; ext k; ring

/-- Fourier series expansion of the `H_p^s(𝕋²)` inner product. -/
theorem hasSum_inner (u v : TorusSobolev2 s) :
    HasSum (fun k : ℤ × ℤ ↦ (((2 * Real.pi) ^ 2 * (1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) *
      starRingEnd ℂ (u.coeff k) * v.coeff k) ⟪u, v⟫_ℂ := by
  rw [← inner_toℓ2 u v]; convert lp.hasSum_inner (toℓ2 u) (toℓ2 v) using 1; ext k
  rw [toℓ2_apply, toℓ2_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    ← sobolevWeight_sq, Complex.ofReal_pow]; ring

theorem inner_eq_tsum (u v : TorusSobolev2 s) :
    ⟪u, v⟫_ℂ = ((2 * Real.pi) ^ 2 : ℂ) * ∑' k : ℤ × ℤ,
      (((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) * starRingEnd ℂ (u.coeff k) * v.coeff k := by
  rw [← (hasSum_inner u v).tsum_eq, ← tsum_mul_left]; congr 1; ext k; push_cast; ring

/-- Single-mode Fourier bound `2π (1 + |k|)^s ‖û(k)‖ ≤ ‖u‖`. -/
theorem norm_coeff_le (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    sobolevWeight s k * ‖u.coeff k‖ ≤ ‖u‖ := by
  simpa only [toℓ2_apply, norm_mul, Complex.norm_real, norm_sobolevWeight, norm_toℓ2] using
    lp.norm_apply_le_norm (by norm_num) (toℓ2 u) k

/-- Every Sobolev element `u ∈ H_p^s(𝕋²)` has Fourier coefficients of slow growth `𝒢'(ℤ²)`. -/
theorem isSlowGrowthSeq_coeff (u : TorusSobolev2 s) : IsSlowGrowthSeq u.coeff := by
  rw [isSlowGrowthSeq_iff]
  refine ⟨⌈max 0 (-s)⌉₊, ‖u‖ / (2 * Real.pi), by positivity, fun k ↦ ?_⟩
  have h1 : 1 ≤ 1 + freqNorm k := one_le_one_add_freqNorm k
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le h1
  have hrp : (1 + freqNorm k) ^ (-s) ≤ (1 + freqNorm k) ^ ⌈max 0 (-s)⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 ((le_max_right 0 (-s)).trans (Nat.le_ceil _))
  have hc := mul_le_mul_of_nonneg_left (norm_coeff_le u k)
    (div_nonneg (Real.rpow_nonneg hpos.le (-s)) Real.two_pi_pos.le)
  have hleft : (1 + freqNorm k) ^ (-s) / (2 * Real.pi) * (sobolevWeight s k * ‖u.coeff k‖) =
      ‖u.coeff k‖ := by
    rw [sobolevWeight_def]
    have hmul : (1 + freqNorm k) ^ (-s) * (1 + freqNorm k) ^ s = 1 := by
      rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc (1 + freqNorm k) ^ (-s) / (2 * Real.pi) *
          (2 * Real.pi * (1 + freqNorm k) ^ s * ‖u.coeff k‖)
        = ((1 + freqNorm k) ^ (-s) * (1 + freqNorm k) ^ s) * ‖u.coeff k‖ := by
          field_simp [Real.two_pi_pos.ne']
      _ = ‖u.coeff k‖ := by rw [hmul, one_mul]
  rw [hleft] at hc
  exact hc.trans ((by ring :
    (1 + freqNorm k) ^ (-s) / (2 * Real.pi) * ‖u‖ =
      ‖u‖ / (2 * Real.pi) * (1 + freqNorm k) ^ (-s)).trans_le
    (mul_le_mul_of_nonneg_left hrp (by positivity)))

/-- Continuous evaluation of the `k`-th Fourier coefficient on `TorusSobolev2 s`. -/
def coeffCLM (s : ℝ) (k : ℤ × ℤ) : TorusSobolev2 s →L[ℂ] ℂ :=
  (LinearMap.proj k ∘ₗ coeffLinearMap).mkContinuous (sobolevWeight s k)⁻¹ fun u ↦ by
    change ‖u.coeff k‖ ≤ (sobolevWeight s k)⁻¹ * ‖u‖
    rw [le_inv_mul_iff₀ (sobolevWeight_pos s k)]; exact norm_coeff_le u k

theorem coeffCLM_def (s : ℝ) (k : ℤ × ℤ) :
    ⇑(coeffCLM s k) = fun u : TorusSobolev2 s ↦ u.coeff k := by rfl

@[simp, grind =] theorem coeffCLM_apply (s : ℝ) (k : ℤ × ℤ) (u : TorusSobolev2 s) :
    coeffCLM s k u = u.coeff k := by rfl

/-- Dominated modewise convergence implies norm convergence in `TorusSobolev2 s`. -/
theorem tendsto_of_tendsto_coeff {α : Type*} {l : Filter α} {u : α → TorusSobolev2 s}
    {v : TorusSobolev2 s} {bound : ℤ × ℤ → ℝ} (hbound : Summable bound)
    (hcoeff : ∀ k, Tendsto (fun x ↦ (u x).coeff k) l (𝓝 (v.coeff k)))
    (hle : ∀ᶠ x in l, ∀ k, (sobolevWeight s k * ‖(u x).coeff k - v.coeff k‖) ^ 2 ≤ bound k) :
    Tendsto u l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun x ↦ ∑' k : ℤ × ℤ, (sobolevWeight s k * ‖(u x).coeff k - v.coeff k‖) ^ 2)
      l (𝓝 0) := by
    have h0 := tendsto_tsum_of_dominated_convergence hbound (fun k ↦ by
      have hk := ((hcoeff k).sub_const (v.coeff k)).norm; rw [sub_self, norm_zero] at hk
      simpa using (hk.const_mul (sobolevWeight s k)).pow 2)
      (hle.mono fun x hx k ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hx k)
    rwa [tsum_zero] at h0
  have hsq : Tendsto (fun x ↦ ‖u x - v‖ ^ 2) l (𝓝 0) :=
    h.congr fun x ↦ by
      simpa only [sub_coeff] using (hasSum_sq_sobolevWeight_mul_norm_coeff (u x - v)).tsum_eq
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Pointwise weighted coefficient bounds imply the corresponding Sobolev norm bound. -/
theorem norm_le_of_forall_le {u : TorusSobolev2 s} {v : TorusSobolev2 t} {C : ℝ}
    (hC : 0 ≤ C)
    (h : ∀ k, sobolevWeight t k * ‖v.coeff k‖ ≤ C * (sobolevWeight s k * ‖u.coeff k‖)) :
    ‖v‖ ≤ C * ‖u‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]; refine hasSum_le (fun k ↦ ?_) (hasSum_sq_sobolevWeight_mul_norm_coeff v)
    ((hasSum_sq_sobolevWeight_mul_norm_coeff u).mul_left (C ^ 2))
  rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity [sobolevWeight_nonneg t k]) (h k) 2

/-- Pointwise weighted coefficient bounds transfer `Memℓp · 2` from `TorusSobolev2 s`. -/
theorem memℓp_of_forall_le {u : TorusSobolev2 s} {c : ℤ × ℤ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, sobolevWeight t k * ‖c k‖ ≤ C * (sobolevWeight s k * ‖u.coeff k‖)) :
    Memℓp (fun k ↦ sobolevWeight t k • c k) 2 :=
  (u.memℓp.const_smul C).mono' fun k ↦ by
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, norm_sobolevWeight, norm_sobolevWeight,
      Real.norm_of_nonneg hC]; exact h k

/-! ### 2. Basis Modes `psiMode`, Constant Embedding, Inclusions, Duality, and Zero-Mean Space -/

private theorem sobolevWeight_smul_piSingle (s : ℝ) (k m : ℤ × ℤ) (c : ℂ) :
    sobolevWeight s m • Pi.single (M := fun _ : ℤ × ℤ ↦ ℂ) k c m =
      lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 k (sobolevWeight s k • c) m := by
  rcases eq_or_ne m k with rfl | hm <;> simp [*]

/-- Single-mode Fourier element in `TorusSobolev2 s` with coefficient `c` at frequency `k`. -/
def single (s : ℝ) (k : ℤ × ℤ) (c : ℂ) : TorusSobolev2 s :=
  ⟨Pi.single k c, by
    convert lp.memℓp (lp.single (E := fun _ : ℤ × ℤ ↦ ℂ) 2 k (sobolevWeight s k • c)) using 1
    exact funext fun m ↦ sobolevWeight_smul_piSingle s k m c⟩

theorem single_def (s : ℝ) (k : ℤ × ℤ) (c : ℂ) : (single s k c).coeff = Pi.single k c := by rfl

@[simp, grind =] theorem single_coeff (s : ℝ) (k j : ℤ × ℤ) (c : ℂ) :
    (single s k c).coeff j = if j = k then c else 0 := by simp [single_def, Pi.single_apply]

@[simp, grind =] theorem toℓ2_single (s : ℝ) (k : ℤ × ℤ) (c : ℂ) :
    toℓ2 (single s k c) = lp.single 2 k (sobolevWeight s k • c) :=
  lp.ext (funext fun m ↦ sobolevWeight_smul_piSingle s k m c)

@[simp, grind =] theorem norm_single (s : ℝ) (k : ℤ × ℤ) (c : ℂ) :
    ‖single s k c‖ = sobolevWeight s k * ‖c‖ := by
  rw [← norm_toℓ2, toℓ2_single, lp.norm_single (by norm_num), norm_smul, norm_sobolevWeight]

theorem single_smul_eq (s : ℝ) (k : ℤ × ℤ) (a c : ℂ) :
    a • single s k c = single s k (a * c) := by ext j; by_cases h : j = k <;> simp [h]

/-- Unconditional Fourier series expansion of `u : TorusSobolev2 s` in single-mode elements. -/
theorem hasSum_single (u : TorusSobolev2 s) :
    HasSum (fun k : ℤ × ℤ ↦ single s k (u.coeff k)) u := by
  convert (lp.hasSum_single (p := 2) (by norm_num) (toℓ2 u)).mapL
    ((toℓ2ₗᵢ (s := s)).symm.toContinuousLinearEquiv : _ →L[ℂ] TorusSobolev2 s) using 1
  · funext k; apply toℓ2Equiv.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_symm_apply, toℓ2Equiv_apply, toℓ2_single]
    rw [← toℓ2Equiv_apply, ← toℓ2Equiv_symm_apply, LinearEquiv.apply_symm_apply]
    simp [Complex.real_smul]
  · exact (toℓ2Equiv.symm_apply_apply u).symm

/-- Two continuous linear maps out of `TorusSobolev2 s` are equal if they agree on `single`. -/
theorem continuousLinearMap_ext_single {F : Type*} [AddCommMonoid F] [Module ℂ F]
    [TopologicalSpace F] [T2Space F] {L₁ L₂ : TorusSobolev2 s →L[ℂ] F}
    (h : ∀ k c, L₁ (single s k c) = L₂ (single s k c)) : L₁ = L₂ :=
  ContinuousLinearMap.ext fun u ↦
    ((hasSum_single u).mapL L₁).unique (by simpa only [h] using (hasSum_single u).mapL L₂)

/-- The `L²`-normalized Fourier basis mode `ψ_k(x) = (2π)⁻¹ e^{i k · x}` in `TorusSobolev2 s`. -/
def psiMode (s : ℝ) (k : ℤ × ℤ) : TorusSobolev2 s := single s k (1 / (2 * Real.pi) : ℂ)

theorem psiMode_def (s : ℝ) (k : ℤ × ℤ) :
    psiMode s k = single s k (1 / (2 * Real.pi) : ℂ) := by rfl

@[simp, grind =] theorem psiMode_coeff (s : ℝ) (k j : ℤ × ℤ) :
    (psiMode s k).coeff j = if j = k then (1 / (2 * Real.pi) : ℂ) else 0 := by simp [psiMode_def]

@[simp, grind =] theorem norm_psiMode (s : ℝ) (k : ℤ × ℤ) :
    ‖psiMode s k‖ = (1 + freqNorm k) ^ s := by
  rw [psiMode_def, norm_single, sobolevWeight_def, one_div, norm_inv, Complex.norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  field_simp [Real.two_pi_pos.ne']

private theorem two_pi_smul_inv_two_pi : (2 * Real.pi : ℝ) • (1 / (2 * Real.pi) : ℂ) = 1 := by
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_one_div_cancel (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne'))]

@[simp, grind =] theorem inner_psiMode (s : ℝ) (j k : ℤ × ℤ) :
    ⟪psiMode s j, psiMode s k⟫_ℂ =
      if j = k then (((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) else 0 := by
  rw [inner_eq_tsum, tsum_eq_single k fun m hm ↦ by simp [hm]]
  by_cases hjk : j = k
  · subst hjk
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    simp only [psiMode_coeff, ↓reduceIte, one_div, map_inv₀, map_mul, map_ofNat,
      Complex.conj_ofReal]
    field_simp
  · simp [Ne.symm hjk, hjk]

theorem inner_psiMode_zero (j k : ℤ × ℤ) :
    ⟪psiMode 0 j, psiMode 0 k⟫_ℂ = if j = k then 1 else 0 := by simp

/-- Orthonormality of `{ψ_k}_{k ∈ ℤ²}` in `TorusSobolev2 0`. -/
theorem orthonormal_psiMode_zero : Orthonormal ℂ (psiMode 0) :=
  orthonormal_iff_ite.2 inner_psiMode_zero

@[simp, grind =] theorem inner_psiMode_zero_left (k : ℤ × ℤ) (u : TorusSobolev2 0) :
    ⟪psiMode 0 k, u⟫_ℂ = (2 * Real.pi : ℂ) * u.coeff k := by
  rw [← inner_toℓ2, psiMode_def, toℓ2_single, sobolevWeight_zero_left, two_pi_smul_inv_two_pi,
    lp.inner_single_left, toℓ2_apply, sobolevWeight_zero_left]; simp

theorem inner_psiMode_zero_right (u : TorusSobolev2 0) (k : ℤ × ℤ) :
    ⟪u, psiMode 0 k⟫_ℂ = (2 * Real.pi : ℂ) * starRingEnd ℂ (u.coeff k) := by
  rw [← inner_conj_symm, inner_psiMode_zero_left, map_mul, map_mul, map_ofNat, Complex.conj_ofReal]

/-- Expansion `u = ∑_k (2π û(k)) ψ_k` in `TorusSobolev2 s`. -/
theorem hasSum_psiMode (s : ℝ) (u : TorusSobolev2 s) :
    HasSum (fun k : ℤ × ℤ ↦ ((2 * Real.pi : ℂ) * u.coeff k) • psiMode s k) u := by
  convert hasSum_single u using 2 with k; rw [psiMode_def, single_smul_eq]; congr 1
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  field_simp

/-- Constant mode embedding `c ↦ c` into `TorusSobolev2 s`, placing `c` at frequency `(0, 0)`. -/
def constSobolev (s : ℝ) (c : ℂ) : TorusSobolev2 s := single s (0, 0) c

theorem constSobolev_def (s : ℝ) (c : ℂ) : constSobolev s c = single s (0, 0) c := by rfl

@[simp, grind =] theorem constSobolev_coeff (s : ℝ) (c : ℂ) (k : ℤ × ℤ) :
    (constSobolev s c).coeff k = if k = (0, 0) then c else 0 := by simp [constSobolev_def]

@[simp, grind =] theorem norm_constSobolev (s : ℝ) (c : ℂ) :
    ‖constSobolev s c‖ = 2 * Real.pi * ‖c‖ := by
  rw [constSobolev_def, norm_single]
  change sobolevWeight s 0 * ‖c‖ = 2 * Real.pi * ‖c‖; rw [sobolevWeight_zero_right]

@[simp, grind =] theorem constSobolev_zero (s : ℝ) : constSobolev s 0 = 0 := by ext k; simp

/-- Every `TorusSobolev2 s` is nontrivial. -/
instance instNontrivialTorusSobolev2 : Nontrivial (TorusSobolev2 s) := ⟨⟨constSobolev s 1, 0,
  fun h ↦ by have h0 := congrArg (fun u : TorusSobolev2 s ↦ u.coeff (0, 0)) h; simp at h0⟩⟩

private theorem sobolevWeight_mul_norm_le_of_le {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁)
    (k : ℤ × ℤ) : sobolevWeight s₂ k * ‖u.coeff k‖ ≤ 1 * (sobolevWeight s₁ k * ‖u.coeff k‖) := by
  rw [one_mul]; exact mul_le_mul_of_nonneg_right (sobolevWeight_le_of_le h k) (norm_nonneg _)

/-- Continuous Sobolev embedding `H_p^{s₁}(𝕋²) →L[ℂ] H_p^{s₂}(𝕋²)` for `s₂ ≤ s₁`. -/
def inclusion {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) : TorusSobolev2 s₁ →L[ℂ] TorusSobolev2 s₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨u.coeff,
        memℓp_of_forall_le zero_le_one (sobolevWeight_mul_norm_le_of_le h u)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun u ↦ norm_le_of_forall_le zero_le_one (sobolevWeight_mul_norm_le_of_le h u)

theorem inclusion_def {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁) :
    (inclusion h u).coeff = u.coeff := by rfl

@[simp, grind =] theorem inclusion_coeff {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁)
    (k : ℤ × ℤ) : (inclusion h u).coeff k = u.coeff k := by rfl

theorem norm_inclusion_le {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁) :
    ‖inclusion h u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := inclusion h u) zero_le_one
    (sobolevWeight_mul_norm_le_of_le h u)

theorem inclusion_injective {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) : Function.Injective (inclusion h) :=
  fun _ _ huv ↦ TorusSobolev2.ext <| funext fun k ↦ by
    simpa only [inclusion_coeff] using congrArg (fun w : TorusSobolev2 s₂ ↦ w.coeff k) huv

@[simp, grind =] theorem inclusion_refl (u : TorusSobolev2 s) : inclusion le_rfl u = u := by
  ext k; simp
@[simp, grind =] theorem inclusion_comp {s₃ s₂ s₁ : ℝ} (h₁ : s₃ ≤ s₂) (h₂ : s₂ ≤ s₁)
    (u : TorusSobolev2 s₁) : inclusion h₁ (inclusion h₂ u) = inclusion (h₁.trans h₂) u := by
  ext k; simp
@[simp, grind =] theorem inclusion_single {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (k : ℤ × ℤ) (c : ℂ) :
    inclusion h (single s₁ k c) = single s₂ k c := by ext j; simp
@[simp, grind =] theorem inclusion_psiMode {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (k : ℤ × ℤ) :
    inclusion h (psiMode s₁ k) = psiMode s₂ k := by ext j; simp
@[simp, grind =] theorem inclusion_constSobolev {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (c : ℂ) :
    inclusion h (constSobolev s₁ c) = constSobolev s₂ c := by ext j; simp

/-- Density of `H_p^{s₁}(𝕋²)` in `H_p^{s₂}(𝕋²)` for `s₂ ≤ s₁`. -/
theorem denseRange_inclusion {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) : DenseRange (inclusion h) := fun u ↦
  mem_closure_of_tendsto (hasSum_single u) (Filter.Eventually.of_forall fun S ↦
    ⟨∑ k ∈ S, single s₁ k (u.coeff k), by simp [map_sum]⟩)

/-- Isometric order-shifting isomorphism `(1 + |D|)^{s - t} : H_p^s(𝕋²) ≃ₗᵢ[ℂ] H_p^t(𝕋²)`. -/
def weightShiftEquiv (s t : ℝ) : TorusSobolev2 s ≃ₗᵢ[ℂ] TorusSobolev2 t :=
  (toℓ2ₗᵢ (s := s)).trans (toℓ2ₗᵢ (s := t)).symm

theorem weightShiftEquiv_def (s t : ℝ) :
    weightShiftEquiv s t = (toℓ2ₗᵢ (s := s)).trans (toℓ2ₗᵢ (s := t)).symm := by rfl

@[simp, grind =] theorem weightShiftEquiv_coeff (s t : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (weightShiftEquiv s t u).coeff k = (((1 + freqNorm k) ^ (s - t) : ℝ) : ℂ) * u.coeff k := by
  simp only [weightShiftEquiv_def, LinearIsometryEquiv.trans_apply, toℓ2ₗᵢ_apply,
    toℓ2ₗᵢ_symm_apply, ofℓ2_coeff, toℓ2_apply, ← mul_assoc]; congr 1
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  rw [sobolevWeight_def, sobolevWeight_def, sub_eq_add_neg, Real.rpow_add hpos,
    Real.rpow_neg hpos.le]; push_cast
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hrp : (((1 + freqNorm k) ^ t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hpos t).ne'
  field_simp

/-- Isometric conjugate-linear identification `H_p^{-s}(𝕋²) ≃ₗᵢ⋆[ℂ] StrongDual ℂ (H_p^s(𝕋²))`. -/
def dualityEquiv (s : ℝ) : TorusSobolev2 (-s) ≃ₗᵢ⋆[ℂ] StrongDual ℂ (TorusSobolev2 s) :=
  (weightShiftEquiv (-s) s).trans (InnerProductSpace.toDual ℂ (TorusSobolev2 s))

theorem dualityEquiv_def (s : ℝ) : dualityEquiv s =
    (weightShiftEquiv (-s) s).trans (InnerProductSpace.toDual ℂ (TorusSobolev2 s)) := by rfl

/-- Explicit Fourier series formula `(2π)² ∑_k conj(û(k)) v̂(k)` for `dualityEquiv s u v`. -/
theorem dualityEquiv_apply (s : ℝ) (u : TorusSobolev2 (-s)) (v : TorusSobolev2 s) :
    dualityEquiv s u v =
      ((2 * Real.pi) ^ 2 : ℂ) * ∑' k : ℤ × ℤ, starRingEnd ℂ (u.coeff k) * v.coeff k := by
  rw [dualityEquiv_def, LinearIsometryEquiv.trans_apply, InnerProductSpace.toDual_apply_apply,
    inner_eq_tsum]; congr 1; refine tsum_congr fun k ↦ ?_
  rw [weightShiftEquiv_coeff, map_mul, Complex.conj_ofReal]
  have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
  have hc : ((1 + freqNorm k) ^ (2 * s) : ℝ) * (1 + freqNorm k) ^ (-s - s) = 1 := by
    rw [← Real.rpow_add hpos, show 2 * s + (-s - s) = 0 by ring, Real.rpow_zero]
  rw [show (((1 + freqNorm k) ^ (2 * s) : ℝ) : ℂ) *
    ((((1 + freqNorm k) ^ (-s - s) : ℝ) : ℂ) * starRingEnd ℂ (u.coeff k)) * v.coeff k =
    (((((1 + freqNorm k) ^ (2 * s) : ℝ) * (1 + freqNorm k) ^ (-s - s) : ℝ)) : ℂ) *
      starRingEnd ℂ (u.coeff k) * v.coeff k by push_cast; ring, hc]; simp

/-- Partial Fourier sum `S_l(u)` truncating `u : TorusSobolev2 s` to frequencies `|k| ≤ l`. -/
def fourierPartialSum (s : ℝ) (l : ℝ) (u : TorusSobolev2 s) : TorusSobolev2 s :=
  ⟨fun k ↦ if freqNorm k ≤ l then u.coeff k else 0,
    memℓp_of_forall_le (s := s) (t := s) zero_le_one fun k ↦ by
      rw [one_mul]; split_ifs
      · exact le_rfl
      · rw [norm_zero, mul_zero]; positivity [sobolevWeight_nonneg s k]⟩

theorem fourierPartialSum_def (s : ℝ) (l : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (fourierPartialSum s l u).coeff k = if freqNorm k ≤ l then u.coeff k else 0 := by rfl

@[simp, grind =] theorem fourierPartialSum_coeff (s : ℝ) (l : ℝ) (u : TorusSobolev2 s)
    (k : ℤ × ℤ) : (fourierPartialSum s l u).coeff k = if freqNorm k ≤ l then u.coeff k else 0 := by
  rfl

theorem norm_fourierPartialSum_le (s : ℝ) (l : ℝ) (u : TorusSobolev2 s) :
    ‖fourierPartialSum s l u‖ ≤ ‖u‖ := by
  simpa using norm_le_of_forall_le (u := u) (v := fourierPartialSum s l u) zero_le_one fun k ↦ by
    rw [one_mul, fourierPartialSum_coeff]; split_ifs
    · exact le_rfl
    · rw [norm_zero, mul_zero]; positivity [sobolevWeight_nonneg s k]

/-- Norm convergence `S_N(u) → u` in `H_p^s(𝕋²)` as `N → ∞`. -/
theorem tendsto_fourierPartialSum (s : ℝ) (u : TorusSobolev2 s) :
    Tendsto (fun N : ℕ ↦ fourierPartialSum s (N : ℝ) u) atTop (𝓝 u) := by
  refine tendsto_of_tendsto_coeff (hasSum_sq_sobolevWeight_mul_norm_coeff u).summable
    (fun k ↦ tendsto_nhds_of_eventually_eq ?_) (Filter.Eventually.of_forall fun N k ↦ ?_)
  · filter_upwards [Filter.eventually_ge_atTop ⌈freqNorm k⌉₊] with N hN
    simp [(Nat.le_ceil (freqNorm k)).trans (by exact_mod_cast hN : (⌈freqNorm k⌉₊ : ℝ) ≤ N)]
  · rw [fourierPartialSum_coeff]; split_ifs
    · rw [sub_self, norm_zero, mul_zero, sq, mul_zero]; exact sq_nonneg _
    · simp

/-- Closed subspace `{u ∈ H_p^s(𝕋²) | û(0, 0) = 0}` of zero-mean Sobolev elements. -/
def zeroMeanSubspace (s : ℝ) : Submodule ℂ (TorusSobolev2 s) where
  carrier := {u | u.coeff (0, 0) = 0}; zero_mem' := rfl
  add_mem' {a b} ha hb := by rw [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  smul_mem' c u hu := by rw [Set.mem_ofPred_eq] at hu ⊢; simp [hu]

theorem zeroMeanSubspace_def (s : ℝ) :
    (zeroMeanSubspace s : Set (TorusSobolev2 s)) = {u | u.coeff (0, 0) = 0} := by rfl

@[simp, grind =] theorem mem_zeroMeanSubspace {u : TorusSobolev2 s} :
    u ∈ zeroMeanSubspace s ↔ u.coeff (0, 0) = 0 := by rfl

theorem zeroMeanSubspace_eq_ker (s : ℝ) :
    zeroMeanSubspace s = LinearMap.ker (coeffCLM s (0, 0)).toLinearMap := by ext u; rfl

theorem isClosed_zeroMeanSubspace (s : ℝ) :
    IsClosed (zeroMeanSubspace s : Set (TorusSobolev2 s)) := by
  rw [zeroMeanSubspace_eq_ker]; exact (coeffCLM s (0, 0)).isClosed_ker

/-- Completeness of `zeroMeanSubspace s` as a closed subspace of `TorusSobolev2 s`. -/
instance instCompleteSpaceZeroMeanSubspace (s : ℝ) : CompleteSpace (zeroMeanSubspace s) :=
  (isClosed_zeroMeanSubspace s).completeSpace_coe

/-- Orthogonal projection onto `zeroMeanSubspace s`. -/
instance instHasOrthogonalProjectionZeroMeanSubspace (s : ℝ) :
    (zeroMeanSubspace s).HasOrthogonalProjection := inferInstance

theorem constSobolev_mem_orthogonal_zeroMeanSubspace (s : ℝ) (c : ℂ) :
    constSobolev s c ∈ (zeroMeanSubspace s)ᗮ := by
  rw [Submodule.mem_orthogonal]; intro u hu; rw [mem_zeroMeanSubspace] at hu
  rw [inner_eq_tsum, tsum_eq_single (0, 0) fun k hk ↦ by simp [hk]]; simp [hu]

/-- The orthogonal complement of `zeroMeanSubspace s` is spanned by `constSobolev s 1`. -/
theorem orthogonal_zeroMeanSubspace (s : ℝ) :
    (zeroMeanSubspace s)ᗮ = Submodule.span ℂ {constSobolev s 1} := by
  refine le_antisymm (fun v hv ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (constSobolev_mem_orthogonal_zeroMeanSubspace s 1))
  have hvanish (k : ℤ × ℤ) (hk : k ≠ (0, 0)) : v.coeff k = 0 := by
    have horth := (Submodule.mem_orthogonal _ _).1 hv (psiMode s k) (by simp [Ne.symm hk])
    rw [inner_eq_tsum, tsum_eq_single k fun j hj ↦ by simp [hj]] at horth
    simp only [psiMode_coeff, ↓reduceIte, one_div, map_inv₀, map_mul, map_ofNat,
      Complex.conj_ofReal, ← mul_assoc] at horth
    have hpos : 0 < 1 + freqNorm k := zero_lt_one.trans_le (one_le_one_add_freqNorm k)
    exact (mul_eq_zero.1 horth).resolve_left (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne'))
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hpos (2 * s)).ne'))
      (inv_ne_zero (by exact_mod_cast Real.two_pi_pos.ne')))
  have hv_eq : v = v.coeff (0, 0) • constSobolev s 1 := by
    ext k; by_cases hk : k = (0, 0)
    · subst hk; simp
    · simp [hk, hvanish k hk]
  rw [hv_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

@[simp, grind =] theorem starProjection_zeroMeanSubspace (s : ℝ) (u : TorusSobolev2 s) :
    (zeroMeanSubspace s).starProjection u = u - constSobolev s (u.coeff (0, 0)) :=
  Submodule.eq_starProjection_of_mem_orthogonal' (by simp)
    (constSobolev_mem_orthogonal_zeroMeanSubspace s (u.coeff (0, 0))) (sub_add_cancel _ _).symm

theorem starProjection_orthogonal_zeroMeanSubspace (s : ℝ) (u : TorusSobolev2 s) :
    (zeroMeanSubspace s)ᗮ.starProjection u = constSobolev s (u.coeff (0, 0)) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_zeroMeanSubspace, sub_sub_cancel]

/-- Coordinate swap involution `(k₁, k₂) ↦ (k₂, k₁)` as a linear isometry of `TorusSobolev2 s`. -/
def swapSobolev (s : ℝ) : TorusSobolev2 s ≃ₗᵢ[ℂ] TorusSobolev2 s where
  toFun u := ⟨fun k ↦ u.coeff k.swap, by
    have hu := u.memℓp; rw [memℓp_gen_iff (by norm_num)] at hu ⊢
    exact ((Equiv.prodComm ℤ ℤ).summable_iff.2 hu).congr fun k ↦ by
      dsimp only [Function.comp_def, Equiv.prodComm_apply]; rw [sobolevWeight_swap]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun u := ⟨fun k ↦ u.coeff k.swap, by
    have hu := u.memℓp; rw [memℓp_gen_iff (by norm_num)] at hu ⊢
    exact ((Equiv.prodComm ℤ ℤ).summable_iff.2 hu).congr fun k ↦ by
      dsimp only [Function.comp_def, Equiv.prodComm_apply]; rw [sobolevWeight_swap]⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 <|
    (hasSum_sq_sobolevWeight_mul_norm_coeff _).unique <|
      ((Equiv.prodComm ℤ ℤ).hasSum_iff.2 (hasSum_sq_sobolevWeight_mul_norm_coeff u)).congr_fun
        fun k ↦ by
          dsimp only [Function.comp_def, Equiv.prodComm_apply]
          rw [sobolevWeight_swap]; rfl

theorem swapSobolev_def (s : ℝ) (u : TorusSobolev2 s) :
    (swapSobolev s u).coeff = fun k ↦ u.coeff k.swap := by rfl

@[simp, grind =] theorem swapSobolev_coeff (s : ℝ) (u : TorusSobolev2 s) (k : ℤ × ℤ) :
    (swapSobolev s u).coeff k = u.coeff k.swap := by rfl
@[simp, grind =] theorem swapSobolev_symm (s : ℝ) : (swapSobolev s).symm = swapSobolev s := by rfl
@[simp, grind =] theorem swapSobolev_involutive (s : ℝ) (u : TorusSobolev2 s) :
    swapSobolev s (swapSobolev s u) = u := by ext; rfl
@[simp, grind =] theorem swapSobolev_single (s : ℝ) (k : ℤ × ℤ) (c : ℂ) :
    swapSobolev s (single s k c) = single s k.swap c := by
  ext j; simp only [swapSobolev_coeff, single_coeff]
  by_cases h : j = k.swap
  · subst h; simp
  · have h' : j.swap ≠ k := fun hk ↦ h (by rw [← hk]; rfl)
    simp [h, h']
@[simp, grind =] theorem swapSobolev_psiMode (s : ℝ) (k : ℤ × ℤ) :
    swapSobolev s (psiMode s k) = psiMode s k.swap := by simp [psiMode_def]
@[simp, grind =] theorem swapSobolev_constSobolev (s : ℝ) (c : ℂ) :
    swapSobolev s (constSobolev s c) = constSobolev s c := by simp [constSobolev_def]
@[simp, grind =] theorem inclusion_swapSobolev {s₂ s₁ : ℝ} (h : s₂ ≤ s₁) (u : TorusSobolev2 s₁) :
    inclusion h (swapSobolev s₁ u) = swapSobolev s₂ (inclusion h u) := by ext; rfl

end SobolevBasic

/-! ### 3. Isometric Bridge `TorusSobolev2 0 ≃ₗᵢ[ℂ] L²(𝕋²)` -/

section L2Bridge

private abbrev haarTorusMeasure : Measure Torus2 :=
  (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos).prod
    (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos)

private theorem torusLebesgueMeasure_eq_withDensity : torusLebesgueMeasure =
    haarTorusMeasure.withDensity (fun _ ↦ ENNReal.ofReal ((2 * Real.pi) ^ 2)) := by
  rw [torusLebesgueMeasure_eq_smul_haar_prod, withDensity_const]

private def haarToTorusL2 : Lp ℂ 2 haarTorusMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 torusLebesgueMeasure :=
  (TauCeti.weightL2Isometry ℂ haarTorusMeasure (fun _ ↦ (2 * Real.pi) ^ 2)
    (ae_of_all _ fun _ ↦ by positivity) aemeasurable_const).symm.trans
    (TauCeti.castLpₗᵢ torusLebesgueMeasure_eq_withDensity.symm)

private theorem coeFn_haarToTorusL2 (g : Lp ℂ 2 haarTorusMeasure) :
    (haarToTorusL2 g : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ (1 / (2 * Real.pi) : ℂ) * g z := by
  have h0 := TauCeti.coeFn_weightL2Isometry_symm ℂ haarTorusMeasure
    (fun _ ↦ (2 * Real.pi) ^ 2) (ae_of_all _ fun _ ↦ by positivity) aemeasurable_const g
  filter_upwards [h0.filter_mono (torusLebesgueMeasure_eq_smul_haar_prod ▸
    Measure.ae_smul_measure_le _)] with z hz
  rw [haarToTorusL2, LinearIsometryEquiv.trans_apply, TauCeti.coeFn_castLpₗᵢ, hz,
    Real.sqrt_sq Real.two_pi_pos.le, Complex.real_smul, Complex.ofReal_inv, one_div]; push_cast; rfl

/-- Hilbert basis `{ψ_k}_{k ∈ ℤ²}` of `L²(𝕋², torusLebesgueMeasure)`. -/
def torusPsiBasis : HilbertBasis (ℤ × ℤ) ℂ (Lp ℂ 2 torusLebesgueMeasure) :=
  (HilbertBasis.prod (@fourierBasis (2 * Real.pi) instFactTwoPiPos)
    (@fourierBasis (2 * Real.pi) instFactTwoPiPos)).mapₗᵢ haarToTorusL2

private theorem coeFn_torusPsiBasis (k : ℤ × ℤ) :
    (torusPsiBasis k : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ (1 / (2 * Real.pi) : ℂ) * torusChar k z := by
  rw [torusPsiBasis, HilbertBasis.mapₗᵢ_apply]
  have hp := HilbertBasis.coeFn_prod (@fourierBasis (2 * Real.pi) instFactTwoPiPos)
    (@fourierBasis (2 * Real.pi) instFactTwoPiPos) k
  have h1 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos) (fourier k.1)
  have h2 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (@AddCircle.haarAddCircle (2 * Real.pi) instFactTwoPiPos) (fourier k.2)
  have hp' : (((HilbertBasis.prod (@fourierBasis (2 * Real.pi) instFactTwoPiPos)
      (@fourierBasis (2 * Real.pi) instFactTwoPiPos)) k : Lp ℂ 2 haarTorusMeasure) : Torus2 → ℂ)
      =ᵐ[haarTorusMeasure] fun z ↦ torusChar k z := by
    filter_upwards [hp, Measure.quasiMeasurePreserving_fst.ae_eq_comp h1,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp h2] with z hz hz1 hz2
    dsimp only [Function.comp_def] at hz hz1 hz2
    rw [hz, coe_fourierBasis, fourierLp, fourierLp, hz1, hz2, torusChar_apply]
  filter_upwards [coeFn_haarToTorusL2 _,
    hp'.filter_mono (torusLebesgueMeasure_eq_smul_haar_prod ▸ Measure.ae_smul_measure_le _)]
    with z hz1 hz2; rw [hz1, hz2]

theorem torusPsiBasis_repr_apply (f : Lp ℂ 2 torusLebesgueMeasure) (k : ℤ × ℤ) :
    torusPsiBasis.repr f k = (2 * Real.pi : ℂ) * torusFourierCoeff f k := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def, torusFourierCoeff_def, ← mul_assoc]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [show (2 * (Real.pi : ℂ)) * (1 / (2 * (Real.pi : ℂ)) ^ 2) = 1 / (2 * Real.pi) by field_simp,
    ← integral_const_mul]; refine integral_congr_ae ?_
  filter_upwards [coeFn_torusPsiBasis k] with z hz
  rw [RCLike.inner_apply, hz, map_mul, show starRingEnd ℂ (1 / (2 * Real.pi) : ℂ) =
    (1 / (2 * Real.pi) : ℂ) by rw [one_div, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal]]
  ring

/-- Linear isometric isomorphism `TorusSobolev2 0 ≃ₗᵢ[ℂ] Lp ℂ 2 torusLebesgueMeasure`. -/
def toL2Equiv : TorusSobolev2 0 ≃ₗᵢ[ℂ] Lp ℂ 2 torusLebesgueMeasure :=
  (toℓ2ₗᵢ (s := 0)).trans torusPsiBasis.repr.symm

theorem toL2Equiv_def : toL2Equiv = (toℓ2ₗᵢ (s := 0)).trans torusPsiBasis.repr.symm := by rfl

@[simp, grind =] theorem toL2Equiv_symm_coeff (f : Lp ℂ 2 torusLebesgueMeasure) (k : ℤ × ℤ) :
    (toL2Equiv.symm f).coeff k = torusFourierCoeff f k := by
  have hsymm : toL2Equiv.symm f = (toℓ2ₗᵢ (s := 0)).symm (torusPsiBasis.repr f) := rfl
  rw [hsymm, toℓ2ₗᵢ_symm_apply, ofℓ2_coeff, sobolevWeight_zero_left, torusPsiBasis_repr_apply]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp

@[simp, grind =] theorem torusFourierCoeff_toL2Equiv (u : TorusSobolev2 0) (k : ℤ × ℤ) :
    torusFourierCoeff (toL2Equiv u) k = u.coeff k := by
  rw [← toL2Equiv_symm_coeff, LinearIsometryEquiv.symm_apply_apply]

/-- Integral of `toL2Equiv u` over `𝕋²` equals `(2π)² û(0, 0)`. -/
theorem integral_toL2Equiv (u : TorusSobolev2 0) :
    ∫ z : Torus2, (toL2Equiv u : Torus2 → ℂ) z ∂torusLebesgueMeasure =
      ((2 * Real.pi) ^ 2 : ℂ) * u.coeff (0, 0) := by
  have h := torusFourierCoeff_toL2Equiv u (0, 0)
  rw [torusFourierCoeff_def] at h
  have h2pi : ((2 * (Real.pi : ℂ)) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne')
  have hint : ∫ z : Torus2, conj (torusChar (0, 0) z) * (toL2Equiv u : Torus2 → ℂ) z
      ∂torusLebesgueMeasure = ∫ z : Torus2, (toL2Equiv u : Torus2 → ℂ) z ∂torusLebesgueMeasure :=
    integral_congr_ae (ae_of_all _ fun z ↦ by
      change conj (torusChar 0 z) * _ = _; simp)
  rw [hint, one_div] at h
  exact (inv_mul_eq_iff_eq_mul₀ h2pi).1 h

/-- `toL2Equiv` maps `psiMode 0 k` to `(2π)⁻¹ e^{i k · z}` a.e. on `Torus2`. -/
theorem toL2Equiv_psiMode_ae (k : ℤ × ℤ) :
    (toL2Equiv (psiMode 0 k) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ (1 / (2 * Real.pi) : ℂ) * torusChar k z := by
  have heq : toL2Equiv (psiMode 0 k) = torusPsiBasis k := torusPsiBasis.repr.injective <| by
    rw [toL2Equiv_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
      HilbertBasis.repr_self, toℓ2ₗᵢ_apply, psiMode_def, toℓ2_single, sobolevWeight_zero_left,
      two_pi_smul_inv_two_pi]
  rw [heq]; exact coeFn_torusPsiBasis k

/-- `toL2Equiv` maps `single 0 k c` to `c e^{i k · z}` a.e. on `Torus2`. -/
theorem toL2Equiv_single_ae (k : ℤ × ℤ) (c : ℂ) :
    (toL2Equiv (single 0 k c) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ c * torusChar k z := by
  have h2pi : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  rw [show single 0 k c = ((2 * Real.pi : ℂ) * c) • psiMode 0 k by
    rw [psiMode_def, single_smul_eq]; congr 1; field_simp, map_smul]
  filter_upwards [Lp.coeFn_smul ((2 * Real.pi : ℂ) * c) (toL2Equiv (psiMode 0 k)),
    toL2Equiv_psiMode_ae k] with z hz1 hz2
  rw [hz1, Pi.smul_apply, smul_eq_mul, hz2]; field_simp

/-- `toL2Equiv` maps `constSobolev 0 c` to the constant function `z ↦ c` a.e. on `Torus2`. -/
theorem toL2Equiv_constSobolev_ae (c : ℂ) :
    (toL2Equiv (constSobolev 0 c) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure] fun _ ↦ c := by
  filter_upwards [toL2Equiv_single_ae (0, 0) c] with z hz
  change (toL2Equiv (single 0 (0, 0) c) : Torus2 → ℂ) z = c
  rw [hz]; change c * torusChar 0 z = c; simp

/-- Completeness of Fourier modes: two `L²(𝕋²)` functions with identical Fourier coefficients
coincide in `Lp ℂ 2 torusLebesgueMeasure`. -/
theorem eq_of_forall_torusFourierCoeff_eq {f g : Lp ℂ 2 torusLebesgueMeasure}
    (h : ∀ k : ℤ × ℤ, torusFourierCoeff f k = torusFourierCoeff g k) : f = g :=
  torusPsiBasis.repr.injective <| lp.ext <| funext fun k ↦ by
    rw [torusPsiBasis_repr_apply, torusPsiBasis_repr_apply, h k]

/-- On `s = 0`, `swapSobolev 0` acts on `L²(𝕋²)` by swapping coordinates `(x, y) ↦ (y, x)` a.e. -/
theorem toL2Equiv_swapSobolev_ae (u : TorusSobolev2 0) :
    (toL2Equiv (swapSobolev 0 u) : Torus2 → ℂ) =ᵐ[torusLebesgueMeasure]
      fun z ↦ (toL2Equiv u : Torus2 → ℂ) z.swap := by
  have hmp : MeasurePreserving Prod.swap torusLebesgueMeasure torusLebesgueMeasure := by
    rw [torusLebesgueMeasure_def]; exact Measure.measurePreserving_swap
  let fSwap : Lp ℂ 2 torusLebesgueMeasure := Lp.compMeasurePreserving Prod.swap hmp (toL2Equiv u)
  have hf_ae := Lp.coeFn_compMeasurePreserving (toL2Equiv u) hmp
  suffices h : toL2Equiv (swapSobolev 0 u) = fSwap by rw [h]; exact hf_ae
  apply toL2Equiv.symm.injective; ext k
  rw [LinearIsometryEquiv.symm_apply_apply, toL2Equiv_symm_coeff, swapSobolev_coeff]
  let fu : Torus2 → ℂ := toL2Equiv u
  have hfc : torusFourierCoeff fSwap k = torusFourierCoeff (fun z ↦ fu z.swap) k := by
    rw [torusFourierCoeff_def, torusFourierCoeff_def]; congr 1
    exact integral_congr_ae (hf_ae.mono fun z hz ↦ by
      dsimp only [fu, Function.comp_def] at hz ⊢; rw [hz])
  rw [hfc, torusFourierCoeff_def, ← torusFourierCoeff_toL2Equiv u k.swap, torusFourierCoeff_def]
  change (1 / (2 * Real.pi) ^ 2 : ℂ) *
      ∫ z : Torus2, conj (torusChar k.swap z) * fu z ∂torusLebesgueMeasure =
    (1 / (2 * Real.pi) ^ 2 : ℂ) *
      ∫ z : Torus2, conj (torusChar k z) * fu z.swap ∂torusLebesgueMeasure
  congr 1; rw [torusLebesgueMeasure_def, ← integral_prod_swap]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by
    dsimp only; rw [torusChar_apply, torusChar_apply]; simp [mul_comm])

end L2Bridge
end Papers.arxiv_2210_09130
