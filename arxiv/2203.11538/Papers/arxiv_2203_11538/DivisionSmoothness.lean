module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Kanduc, "Isoparametric singularity
   extraction technique for 3D potential problems in BEM", arXiv:2203.11538,
   https://arxiv.org/abs/2203.11538, DOI: https://doi.org/10.1016/j.cma.2022.115271. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Area
public import PaperLib.NumericalAnalysis.BoundaryElement.Kernel3D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_11538.Defs
public import Papers.arxiv_2203_11538.KernelExpansions
public import Papers.arxiv_2203_11538.KernelSeries
public import Papers.arxiv_2203_11538.KernelSmoothness
public import Papers.arxiv_2203_11538.Regularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Smoothness of Division-Regularized Kernels (Section 2.5, Part 2)

Formalization of Section 2.5 (`sec:Kregularity`, Part 2) of Kanduč (`arXiv:2203.11538`,
`BEM3D_singExtraction.tex`, lines 1293–1369): quantitative derivative bounds for the
homogeneous denominator polynomial `truncDenomPoly K n` and its reciprocal, Theorem 7
(`theorem7_divRegularized_smooth`) proving `C^{n-1}` regularity and vanishing derivatives of
orders `1 ≤ k ≤ n - 1` at `0`, applications to the 3D single-layer and double-layer kernels,
and joint non-vacuity on the curved analytic witness surface, using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2203_11538

open scoped Topology ContDiff

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Denominator Derivative Bounds and Reciprocal Estimates -/

/-- Upper bound `‖iteratedFDeriv ℝ k (eval (truncDenomPoly K n)) z‖ ≤ C * ‖z‖ ^ (d₀ - k)` on
the punctured unit ball `z ≠ 0`, `‖z‖ ≤ 1`. -/
lemma truncDenomPoly_iteratedFDeriv_bound (K : SingularKernelSeries) {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
    ∃ C > 0, ∀ z : ℝ², z ≠ 0 → ‖z‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k
        (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (truncDenomPoly K n)) z‖ ≤
        C * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) := by
  intro d₀
  let Pℓ : ℕ → MvPolynomial (Fin 2) ℝ := fun ℓ ↦ formPoly K.Q ^ (n - ℓ) * K.poly ℓ
  let dℓ : ℕ → ℕ := fun ℓ ↦ 2 * (n - ℓ) + K.polyDeg ℓ
  have hd₀_coe : (d₀ : ℤ) = 2 * (n : ℤ) + K.m₂ + 1 :=
    Int.toNat_of_nonneg (by linarith [K.hm₂])
  obtain ⟨C0, hC0, KQ, hKQ, hbd0⟩ := norm_iteratedFDeriv_polyTerm_le K.hQ k
  let A_fn : ℕ → ℝ := fun ℓ ↦
    C0 * KQ ^ (|(0 : ℤ) - 2 * (k : ℤ)|).toNat *
      (|(0 : ℝ)| + (dℓ ℓ : ℝ) + 2 * (k : ℝ) + 1) ^ k * (Pℓ ℓ).l1Norm
  let C : ℝ := 1 + ∑ ℓ ∈ Finset.Icc 1 n, A_fn ℓ
  have hA_nn : ∀ ℓ, 0 ≤ A_fn ℓ := fun ℓ ↦ by
    have hKQ0 : 0 ≤ KQ := by linarith
    have hlin0 : 0 ≤ |(0 : ℝ)| + (dℓ ℓ : ℝ) + 2 * (k : ℝ) + 1 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0.le (pow_nonneg hKQ0 _))
      (pow_nonneg hlin0 _)) (Pℓ ℓ).l1Norm_nonneg
  have hC : 0 < C := by
    have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 n, A_fn ℓ :=
      Finset.sum_nonneg fun ℓ _ ↦ hA_nn ℓ
    linarith
  refine ⟨C, hC, fun z hzn hz1 ↦ ?_⟩
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzn
  have hfn_eq : (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (truncDenomPoly K n)) =
      fun w : ℝ² ↦ ∑ ℓ ∈ Finset.Icc 1 n, MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ) := by
    ext w; rw [truncDenomPoly_def, map_sum]
  rw [hfn_eq,
    iteratedFDeriv_fun_sum_apply fun ℓ _ ↦ ((poly_eval_contDiff (Pℓ ℓ)).contDiffAt.of_le le_top)]
  have hterm : ∀ ℓ ∈ Finset.Icc 1 n,
      ‖iteratedFDeriv ℝ k (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ)) z‖ ≤
        A_fn ℓ * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) := fun ℓ hℓ ↦ by
    have hℓ_mem := Finset.mem_Icc.mp hℓ
    have hhom : (Pℓ ℓ).IsHomogeneous (dℓ ℓ) :=
      ((isHomogeneous_formPoly K.Q).pow (n - ℓ)).mul (K.poly_isHomogeneous hℓ_mem.1)
    have hpt : (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ)) = polyTerm K.Q 0 (Pℓ ℓ) := by
      ext w; simp [polyTerm_def]
    have hbd := hbd0 0 (dℓ ℓ) (Pℓ ℓ) hhom z hzn
    rw [← hpt] at hbd
    have hd_ge : d₀ ≤ dℓ ℓ := by
      have hdeg := K.polyDeg_coe (ℓ := ℓ) hℓ_mem.1
      dsimp [dℓ]; omega
    have hzpow : ‖z‖ ^ ((0 : ℤ) + (dℓ ℓ : ℤ) - (k : ℤ)) ≤ ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) := by
      rw [show (0 : ℤ) + (dℓ ℓ : ℤ) - (k : ℤ) =
          ((d₀ : ℤ) - (k : ℤ)) + ((dℓ ℓ - d₀ : ℕ) : ℤ) by omega,
        zpow_add₀ hnorm_pos.ne', zpow_natCast]
      exact mul_le_of_le_one_right (zpow_nonneg hnorm_pos.le _)
        (pow_le_one₀ hnorm_pos.le hz1)
    calc ‖iteratedFDeriv ℝ k (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ)) z‖
        ≤ A_fn ℓ * ‖z‖ ^ ((0 : ℤ) + (dℓ ℓ : ℤ) - (k : ℤ)) := by simpa [A_fn] using hbd
      _ ≤ A_fn ℓ * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) :=
          mul_le_mul_of_nonneg_left hzpow (hA_nn ℓ)
  calc ‖∑ ℓ ∈ Finset.Icc 1 n,
          iteratedFDeriv ℝ k (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ)) z‖
      ≤ ∑ ℓ ∈ Finset.Icc 1 n,
          ‖iteratedFDeriv ℝ k (fun w : ℝ² ↦ MvPolynomial.eval (fun i ↦ w i) (Pℓ ℓ)) z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ℓ ∈ Finset.Icc 1 n, A_fn ℓ * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) :=
        Finset.sum_le_sum hterm
    _ = (∑ ℓ ∈ Finset.Icc 1 n, A_fn ℓ) * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) := by rw [Finset.sum_mul]
    _ ≤ C * ‖z‖ ^ ((d₀ : ℤ) - (k : ℤ)) := by
        gcongr; dsimp [C]; linarith

/-- Quantitative bounds on all iterated Fréchet derivatives of `z ↦ (eval (truncDenomPoly K n) z)⁻¹`
on a punctured ball `Metric.ball 0 ε' \ {0}` when `P^{[1]} ≠ 0` on `D_ε`. -/
lemma inv_truncDenomPoly_iteratedFDeriv_bound (K : SingularKernelSeries) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0) :
    let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
    let H : ℝ² → ℝ := fun z ↦ MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n)
    let g : ℝ² → ℝ := fun z ↦ (H z)⁻¹
    ∃ ε' > 0, ε' ≤ 1 ∧
      (∀ z ∈ Metric.ball (0 : ℝ²) ε' \ {0}, H z ≠ 0) ∧
      (∀ M : ℕ, ContDiffOn ℝ M g (Metric.ball (0 : ℝ²) ε' \ {0})) ∧
      (∀ k : ℕ, ∃ B > 0, ∀ z ∈ Metric.ball (0 : ℝ²) ε' \ {0},
        ‖iteratedFDeriv ℝ k g z‖ ≤ B * ‖z‖ ^ (-(d₀ : ℤ) - (k : ℤ))) := by
  intro d₀ H g
  obtain ⟨ε₁, hε₁, c, hc, hlow⟩ := truncDenomPoly_lower_bound K hn hε hne
  let ε' : ℝ := min ε₁ 1
  have hε' : 0 < ε' := lt_min hε₁ one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  let s : Set ℝ² := Metric.ball (0 : ℝ²) ε' \ {0}
  have hs_open : IsOpen s := Metric.isOpen_ball.sdiff isClosed_singleton
  have hs_uniq : UniqueDiffOn ℝ s := hs_open.uniqueDiffOn
  have hmem_pd : ∀ z ∈ s, z ∈ puncturedDisk ε₁ ∧ ‖z‖ ≤ 1 ∧ z ≠ 0 := fun z hz ↦ by
    have hzb := Metric.mem_ball.mp hz.1
    rw [dist_zero_right] at hzb
    have hzn : z ≠ 0 := by simpa using hz.2
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzn
    refine ⟨mem_puncturedDisk.mpr ⟨hnorm_pos, hzb.le.trans (min_le_left _ _)⟩,
      hzb.le.trans hε'1, hzn⟩
  have hH_ne : ∀ z ∈ s, H z ≠ 0 := fun z hz ↦ by
    have hz1 := hmem_pd z hz
    have hbd := hlow z hz1.1
    have hpos : 0 < c * ‖z‖ ^ d₀ := mul_pos hc (pow_pos (norm_pos_iff.mpr hz1.2.2) d₀)
    exact abs_pos.mp (lt_of_lt_of_le hpos hbd)
  have hH_cd : ContDiff ℝ (ω : ℕ∞ω) H := poly_eval_contDiff (truncDenomPoly K n)
  have hg_cd : ∀ M : ℕ, ContDiffOn ℝ M g s := fun M ↦
    (hH_cd.contDiffOn.of_le le_top).inv hH_ne
  choose C_fn hC_pos hC_bd using fun m : ℕ ↦ truncDenomPoly_iteratedFDeriv_bound K hn m
  have hg_fderiv : ∀ w ∈ s, fderiv ℝ g w = -((g w * g w) • fderiv ℝ H w) := fun w hw ↦ by
    have hHw := (hH_cd.differentiable (by simp) w).hasFDerivAt
    have hinv := (hasDerivAt_inv (hH_ne w hw)).comp_hasFDerivAt w hHw
    have heq : ((-(H w ^ 2)⁻¹) • fderiv ℝ H w) = -((g w * g w) • fderiv ℝ H w) := by
      dsimp only [g]
      rw [← neg_smul]
      congr 1
      have hne0 := hH_ne w hw
      field_simp [hne0]
    rw [← heq]
    exact hinv.fderiv
  refine ⟨ε', hε', hε'1, hH_ne, hg_cd, fun k ↦ ?_⟩
  induction k using Nat.case_strong_induction_on with
  | zero =>
    refine ⟨c⁻¹, inv_pos.mpr hc, fun z hz ↦ ?_⟩
    have hz1 := hmem_pd z hz
    have hbd := hlow z hz1.1
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz1.2.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, sub_zero]
    dsimp only [g]
    rw [abs_inv, zpow_neg, zpow_natCast]
    calc |H z|⁻¹ ≤ (c * ‖z‖ ^ d₀)⁻¹ := inv_anti₀ (mul_pos hc (pow_pos hnorm_pos d₀)) hbd
      _ = c⁻¹ * (‖z‖ ^ d₀)⁻¹ := mul_inv c (‖z‖ ^ d₀)
  | succ k ih =>
    choose B_fn hB_pos hB_bd using fun m : Fin (k + 1) ↦ ih m (Nat.le_of_lt_succ m.isLt)
    let B' : ℕ → ℝ := fun m ↦ if hm : m ≤ k then B_fn ⟨m, Nat.lt_succ_of_le hm⟩ else 1
    have hB'_nn : ∀ m, 0 ≤ B' m := fun m ↦ by
      dsimp only [B']; split_ifs
      · exact (hB_pos _).le
      · exact zero_le_one
    have hB'_bd : ∀ m ≤ k, ∀ z ∈ s,
        ‖iteratedFDeriv ℝ m g z‖ ≤ B' m * ‖z‖ ^ (-(d₀ : ℤ) - (m : ℤ)) := fun m hm z hz ↦ by
      dsimp only [B']; split_ifs
      exact hB_bd ⟨m, Nat.lt_succ_of_le hm⟩ z hz
    let B_succ : ℝ := 1 + ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) *
        (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
          C_fn (k - i + 1)
    have hB_succ : 0 < B_succ := by
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) *
            (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
              C_fn (k - i + 1) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB'_nn j))
            (hB'_nn (i - j)))) (hC_pos _).le
      linarith
    refine ⟨B_succ, hB_succ, fun z hz ↦ ?_⟩
    have hz1 := hmem_pd z hz
    have hzn : z ≠ 0 := hz1.2.2
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzn
    have hfd_H_cd : ContDiffOn ℝ (k : ℕ∞ω) (fderiv ℝ H) s :=
      hH_cd.contDiffOn.fderiv_of_isOpen hs_open (m := (k : ℕ∞ω)) (by simp)
    have hgg_cd : ContDiffOn ℝ k (fun y ↦ g y * g y) s := (hg_cd k).mul (hg_cd k)
    have hsmul_le := norm_iteratedFDerivWithin_smul_le hgg_cd hfd_H_cd hs_uniq hz le_rfl
    have hstep : ‖iteratedFDeriv ℝ (k + 1) g z‖ ≤
        ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖ := by
      rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map,
        ← iteratedFDerivWithin_of_isOpen k hs_open hz,
        iteratedFDerivWithin_congr (fun w hw ↦ hg_fderiv w hw) hz,
        show (fun w : ℝ² ↦ -((g w * g w) • fderiv ℝ H w)) =
          -(fun w : ℝ² ↦ (g w * g w) • fderiv ℝ H w) from rfl,
        iteratedFDerivWithin_neg_apply hs_uniq hz]
      exact (norm_neg _).trans_le hsmul_le
    have hterm_le : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖ ≤
        ((k.choose i : ℝ) *
          (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
            C_fn (k - i + 1)) * ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) := fun i hi ↦ by
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmul_le := norm_iteratedFDerivWithin_mul_le (hg_cd k) (hg_cd k) hs_uniq hz
        (by exact_mod_cast hik)
      have hmul_bd : ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖ ≤
          (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
            ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) := by
        calc ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖
            ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
                ‖iteratedFDerivWithin ℝ j g s z‖ * ‖iteratedFDerivWithin ℝ (i - j) g s z‖ :=
              hmul_le
          _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j) *
                ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [iteratedFDerivWithin_of_isOpen j hs_open hz,
                iteratedFDerivWithin_of_isOpen (i - j) hs_open hz]
              have h1 := hB'_bd j (hji.trans hik) z hz
              have h2 := hB'_bd (i - j) (Nat.sub_le_of_le_add (by omega)) z hz
              have hz_comb : ‖z‖ ^ (-(d₀ : ℤ) - (j : ℤ)) * ‖z‖ ^ (-(d₀ : ℤ) - ((i - j : ℕ) : ℤ)) =
                  ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) := by
                rw [← zpow_add₀ hnorm_pos.ne']
                congr 1; omega
              calc (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j g z‖ * ‖iteratedFDeriv ℝ (i - j) g z‖
                  ≤ (i.choose j : ℝ) * (B' j * ‖z‖ ^ (-(d₀ : ℤ) - (j : ℤ))) *
                      (B' (i - j) * ‖z‖ ^ (-(d₀ : ℤ) - ((i - j : ℕ) : ℤ))) := by
                    gcongr
                    exact mul_nonneg (Nat.cast_nonneg _)
                      (mul_nonneg (hB'_nn j) (zpow_nonneg hnorm_pos.le _))
                _ = (i.choose j : ℝ) * B' j * B' (i - j) *
                      (‖z‖ ^ (-(d₀ : ℤ) - (j : ℤ)) *
                        ‖z‖ ^ (-(d₀ : ℤ) - ((i - j : ℕ) : ℤ))) := by ring
                _ = (i.choose j : ℝ) * B' j * B' (i - j) * ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) := by
                    rw [hz_comb]
          _ = (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) := by rw [Finset.sum_mul]
      have hH_eq : ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖ =
          ‖iteratedFDeriv ℝ (k - i + 1) H z‖ := by
        rw [iteratedFDerivWithin_of_isOpen (k - i) hs_open hz]
        symm
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
      have hH_bd : ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖ ≤
          C_fn (k - i + 1) * ‖z‖ ^ ((d₀ : ℤ) - ((k - i + 1 : ℕ) : ℤ)) := by
        rw [hH_eq]
        exact hC_bd (k - i + 1) z hzn hz1.2.1
      have hz_prod : ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) *
          ‖z‖ ^ ((d₀ : ℤ) - ((k - i + 1 : ℕ) : ℤ)) =
          ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ hnorm_pos.ne']
        congr 1; omega
      calc (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖ *
            ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖
          ≤ (k.choose i : ℝ) *
              ((∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                ‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ))) *
              (C_fn (k - i + 1) * ‖z‖ ^ ((d₀ : ℤ) - ((k - i + 1 : ℕ) : ℤ))) := by
            gcongr
            refine mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Finset.sum_nonneg fun j _ ↦ ?_)
              (zpow_nonneg hnorm_pos.le _))
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB'_nn j)) (hB'_nn _)
        _ = ((k.choose i : ℝ) *
              (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                C_fn (k - i + 1)) *
              (‖z‖ ^ (-2 * (d₀ : ℤ) - (i : ℤ)) *
                ‖z‖ ^ ((d₀ : ℤ) - ((k - i + 1 : ℕ) : ℤ))) := by ring
        _ = ((k.choose i : ℝ) *
              (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                C_fn (k - i + 1)) * ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
            rw [hz_prod]
    calc ‖iteratedFDeriv ℝ (k + 1) g z‖
        ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
            ‖iteratedFDerivWithin ℝ i (fun y ↦ g y * g y) s z‖ *
              ‖iteratedFDerivWithin ℝ (k - i) (fderiv ℝ H) s z‖ := hstep
      _ ≤ ∑ i ∈ Finset.range (k + 1),
            ((k.choose i : ℝ) *
              (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                C_fn (k - i + 1)) * ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) *
              (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * B' j * B' (i - j)) *
                C_fn (k - i + 1)) * ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
          rw [Finset.sum_mul]
      _ ≤ B_succ * ‖z‖ ^ (-(d₀ : ℤ) - ((k + 1 : ℕ) : ℤ)) := by
          gcongr; dsimp [B_succ]; linarith

/-! ### 2. Theorem 7 (Division Regularization) -/

/-- **Theorem 7** (`BEM3D_singExtraction.tex:1293`): if `K.HasExpGrowth`, `1 ≤ n`, and
`P^{[1]}(z) ≠ 0` on some punctured disk `D_ε`, then `ρ = K.divRegularized n` is `C^{n - 1}` on a
neighborhood `Metric.ball 0 ε'` of `0`, with `ρ(0) = 1` and all Fréchet and iterated partial
derivatives of orders `1 ≤ k ≤ n - 1` vanishing at `0`. -/
theorem theorem7_divRegularized_smooth {K : SingularKernelSeries} (hExp : K.HasExpGrowth)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0) :
    ∃ ε' > 0, ContDiffOn ℝ (n - 1 : ℕ) (K.divRegularized n) (Metric.ball (0 : ℝ²) ε') ∧
      ContDiffAt ℝ (n - 1 : ℕ) (K.divRegularized n) 0 ∧
      K.divRegularized n 0 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k (K.divRegularized n) 0 = 0) ∧
      (∀ dirs : List (Fin 2), 1 ≤ dirs.length → dirs.length ≤ n - 1 →
        iterPartial dirs (K.divRegularized n) 0 = 0) := by
  let d₀ : ℕ := (2 * (n : ℤ) + K.m₂ + 1).toNat
  have hd₀_coe : (d₀ : ℤ) = 2 * (n : ℤ) + K.m₂ + 1 :=
    Int.toNat_of_nonneg (by linarith [K.hm₂])
  let z₀ : ℤ := (d₀ : ℤ) + (n : ℤ)
  have hzeta : ∀ j : ℕ, ((-2 : ℤ) - 2 * (j : ℤ)) + (K.polyDeg (n + 1 + j) : ℤ) = z₀ + (j : ℤ) :=
    fun j ↦ by
      have hdeg := K.polyDeg_coe (ℓ := n + 1 + j) (by omega)
      dsimp [z₀]; rw [hdeg, hd₀_coe]; push_cast; ring
  have hz₀ : ((n - 1 : ℕ) : ℤ) + 1 ≤ z₀ := by dsimp [z₀]; omega
  obtain ⟨ε₁, hε₁, _, B₁, hB₁, hN_cd, _, _, hN_sum, hN_bd⟩ :=
    polyTerm_series_bounds hExp n (n - 1) (-2) z₀ hzeta hz₀
  let N_fun : ℝ² → ℝ := fun z ↦ ∑' j : ℕ, polyTerm K.Q (-2 - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z
  obtain ⟨ε₀, hε₀, _, hH_ne, hg_cd, hg_ex⟩ :=
    inv_truncDenomPoly_iteratedFDeriv_bound K hn hε hne
  let H : ℝ² → ℝ := fun z ↦ MvPolynomial.eval (fun i ↦ z i) (truncDenomPoly K n)
  let g : ℝ² → ℝ := fun z ↦ (H z)⁻¹
  choose B_fn hB_pos hB_bd using hg_ex
  let ε' : ℝ := min ε₁ ε₀
  have hε' : 0 < ε' := lt_min hε₁ hε₀
  let U : Set ℝ² := Metric.ball (0 : ℝ²) ε'
  let U₀ : Set ℝ² := U \ {0}
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_uniq : UniqueDiffOn ℝ U := hU_open.uniqueDiffOn
  have hU₀_open : IsOpen U₀ := hU_open.sdiff isClosed_singleton
  have hU₀_uniq : UniqueDiffOn ℝ U₀ := hU₀_open.uniqueDiffOn
  have hU_sub₁ : U ⊆ Metric.ball (0 : ℝ²) ε₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hU₀_sub₀ : U₀ ⊆ Metric.ball (0 : ℝ²) ε₀ \ {0} :=
    Set.sdiff_subset_sdiff_left (Metric.ball_subset_ball (min_le_right _ _))
  have hN_cd_U : ContDiffOn ℝ (n - 1 : ℕ) N_fun U := hN_cd.mono hU_sub₁
  have hN_cd_U₀ : ContDiffOn ℝ (n - 1 : ℕ) N_fun U₀ := hN_cd_U.mono Set.sdiff_subset
  have hg_cd_U₀ : ContDiffOn ℝ (n - 1 : ℕ) g U₀ := (hg_cd (n - 1)).mono hU₀_sub₀
  have hprod_cd_U₀ : ContDiffOn ℝ (n - 1 : ℕ) (fun w ↦ N_fun w * g w) U₀ :=
    hN_cd_U₀.mul hg_cd_U₀
  let ψ : ℝ² → ℝ := fun z ↦ if z = 0 then 0 else N_fun z * g z
  have hdiv_eq : ∀ z ∈ U, K.divRegularized n z = 1 + ψ z := fun z hz ↦ by
    by_cases hzn : z = 0
    · subst hzn; simp [SingularKernelSeries.divRegularized_zero, ψ]
    · have hzU₀ : z ∈ U₀ := ⟨hz, by simpa using hzn⟩
      have hz₁ : z ∈ Metric.ball (0 : ℝ²) ε₁ := hU_sub₁ hz
      have hz₀' : z ∈ Metric.ball (0 : ℝ²) ε₀ \ {0} := hU₀_sub₀ hzU₀
      have hR_ne : quadR K.Q z ^ (-2 * ((n : ℤ) + (K.m₁ : ℤ)) + 1) ≠ 0 :=
        zpow_ne_zero _ (K.hQ.quadR_ne_zero hzn)
      have hterm_eq : ∀ j : ℕ, K.term (n + 1 + j) z =
          quadR K.Q z ^ (-2 * ((n : ℤ) + (K.m₁ : ℤ)) + 1) *
            polyTerm K.Q (-2 - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z := fun j ↦ by
        rw [SingularKernelSeries.term_def, polyTerm_def, ← mul_assoc,
          ← zpow_add₀ (K.hQ.quadR_ne_zero hzn)]
        congr 2; push_cast; ring
      have hsum_tail : Summable fun j : ℕ ↦ K.term (n + 1 + j) z := by
        have heq_fn : (fun j : ℕ ↦ K.term (n + 1 + j) z) = fun j : ℕ ↦
            quadR K.Q z ^ (-2 * ((n : ℤ) + (K.m₁ : ℤ)) + 1) *
              polyTerm K.Q (-2 - 2 * (j : ℤ)) (K.poly (n + 1 + j)) z := funext hterm_eq
        rw [heq_fn]
        exact (hN_sum z hz₁).mul_left _
      have hsum_full : Summable fun k : ℕ ↦ K.term (k + 1) z := by
        rw [← summable_nat_add_iff n]; convert hsum_tail using 1; ext j; congr 1; omega
      have htrunc_eq := truncKernel_eq_factorized K n hzn
      have htrunc_ne : K.truncKernel n z ≠ 0 := by
        rw [htrunc_eq]; exact mul_ne_zero hR_ne (hH_ne z hz₀')
      rw [K.divRegularized_eq_one_add_tailKernel_div n hzn htrunc_ne hsum_full]
      have htail_eq : K.tailKernel n z =
          quadR K.Q z ^ (-2 * ((n : ℤ) + (K.m₁ : ℤ)) + 1) * N_fun z := by
        rw [SingularKernelSeries.tailKernel_def, ite_eq_right hzn]
        simp_rw [hterm_eq, tsum_mul_left]; rfl
      rw [htail_eq, htrunc_eq]
      dsimp only [ψ, g, H]
      rw [ite_eq_right hzn]
      have hHz := hH_ne z hz₀'
      field_simp [hR_ne, hHz]
  let p : ℝ² → FormalMultilinearSeries ℝ ℝ² ℝ := fun z k ↦
    if z = 0 then 0 else iteratedFDeriv ℝ k (fun w ↦ N_fun w * g w) z
  let M_fn : ℕ → ℝ := fun m ↦
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (2 * B₁) * B_fn (m - i)
  have hp_bd : ∀ m ≤ n - 1, ∀ z ∈ U, ‖p z m‖ ≤ M_fn m * ‖z‖ ^ (n - m) := fun m hm z hz ↦ by
    by_cases hzn : z = 0
    · subst hzn
      have hM_nn : 0 ≤ M_fn m := Finset.sum_nonneg fun i _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (hB_pos _).le
      simp only [p, ↓reduceIte, norm_zero]
      exact mul_nonneg hM_nn (pow_nonneg le_rfl _)
    · have hzU₀ : z ∈ U₀ := ⟨hz, by simpa using hzn⟩
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzn
      have hz₁ : z ∈ Metric.ball (0 : ℝ²) ε₁ := hU_sub₁ hz
      have hz₀' : z ∈ Metric.ball (0 : ℝ²) ε₀ \ {0} := hU₀_sub₀ hzU₀
      dsimp only [p]
      rw [ite_eq_right hzn, ← iteratedFDerivWithin_of_isOpen m hU₀_open hzU₀]
      have hprod_le := norm_iteratedFDerivWithin_mul_le hN_cd_U₀ hg_cd_U₀ hU₀_uniq hzU₀
        (by exact_mod_cast hm)
      refine hprod_le.trans ?_
      dsimp only [M_fn]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [iteratedFDerivWithin_of_isOpen i hU₀_open hzU₀,
        iteratedFDerivWithin_of_isOpen (m - i) hU₀_open hzU₀]
      have hN_i := hN_bd i (him.trans hm) z hz₁
      have hg_mi := hB_bd (m - i) z hz₀'
      have hz_split : ‖z‖ ^ (z₀ - (i : ℤ)).toNat * ‖z‖ ^ (-(d₀ : ℤ) - ((m - i : ℕ) : ℤ)) =
          ‖z‖ ^ (n - m) := by
        have htoNat : ((z₀ - (i : ℤ)).toNat : ℤ) = z₀ - (i : ℤ) := by
          apply Int.toNat_of_nonneg; dsimp [z₀]; omega
        rw [← zpow_natCast, htoNat, ← zpow_add₀ hnorm_pos.ne', ← zpow_natCast]
        congr 1; dsimp [z₀]; omega
      calc (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i N_fun z‖ * ‖iteratedFDeriv ℝ (m - i) g z‖
          ≤ (m.choose i : ℝ) * ((2 * B₁) * ‖z‖ ^ (z₀ - (i : ℤ)).toNat) *
              (B_fn (m - i) * ‖z‖ ^ (-(d₀ : ℤ) - ((m - i : ℕ) : ℤ))) := by
            gcongr
        _ = ((m.choose i : ℝ) * (2 * B₁) * B_fn (m - i)) *
              (‖z‖ ^ (z₀ - (i : ℤ)).toNat * ‖z‖ ^ (-(d₀ : ℤ) - ((m - i : ℕ) : ℤ))) := by ring
        _ = ((m.choose i : ℝ) * (2 * B₁) * B_fn (m - i)) * ‖z‖ ^ (n - m) := by rw [hz_split]
  have htaylor : HasFTaylorSeriesUpToOn ((n - 1 : ℕ) : ℕ∞) ψ p U := by
    refine ⟨?_, ?_, ?_⟩
    · intro z _
      by_cases hzn : z = 0
      · subst hzn; simp [p, ψ]
      · dsimp only [p, ψ]; rw [ite_eq_right hzn, ite_eq_right hzn]
        exact iteratedFDeriv_zero_apply _
    · intro m hm z hz
      have hm_lt : m < n - 1 := by exact_mod_cast hm
      by_cases hzn : z = 0
      · subst hzn
        have hcur0 : (p 0 m.succ).curryLeft = 0 := by
          dsimp only [p]; rw [ite_eq_left rfl]
          exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ ℝ²) ℝ).map_zero
        rw [hcur0]
        have h1 : HasFDerivAt (fun w : ℝ² ↦ p w m) (0 : ℝ² →L[ℝ] ℝ² [×m]→L[ℝ] ℝ) 0 := by
          rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
          intro c hc
          have hk_exp : 1 ≤ n - m - 1 := by omega
          have hlim : Filter.Tendsto (fun w : ℝ² ↦ M_fn m * ‖w‖ ^ (n - m - 1)) (𝓝 0) (𝓝 0) := by
            have ht := Filter.Tendsto.const_mul (M_fn m)
              (((continuous_norm (E := ℝ²)).continuousAt (x := 0)).tendsto.pow (n - m - 1))
            simpa [zero_pow (by omega : n - m - 1 ≠ 0)] using ht
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ²) hε',
            (Metric.tendsto_nhds.mp hlim) c hc] with w hwU hwc
          rw [Real.dist_eq, sub_zero] at hwc
          have hpw := hp_bd m hm_lt.le w hwU
          have hpow_split : ‖w‖ ^ (n - m) = ‖w‖ ^ (n - m - 1) * ‖w‖ := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - m), pow_succ]
          have hp0 : p 0 m = 0 := by simp [p]
          rw [zero_add, hp0, sub_zero, zero_apply, sub_zero]
          calc ‖p w m‖ ≤ M_fn m * ‖w‖ ^ (n - m) := hpw
            _ = (M_fn m * ‖w‖ ^ (n - m - 1)) * ‖w‖ := by rw [hpow_split]; ring
            _ ≤ |M_fn m * ‖w‖ ^ (n - m - 1)| * ‖w‖ :=
                mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
            _ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right hwc.le (norm_nonneg _)
        exact h1.hasFDerivWithinAt
      · have hzU₀ : z ∈ U₀ := ⟨hz, by simpa using hzn⟩
        have hprod_at : ContDiffAt ℝ (n - 1 : ℕ) (fun w ↦ N_fun w * g w) z :=
          hprod_cd_U₀.contDiffAt (hU₀_open.mem_nhds hzU₀)
        have hdiff_at : DifferentiableAt ℝ (iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w)) z :=
          hprod_at.differentiableAt_iteratedFDeriv (by exact_mod_cast hm_lt)
        have hcur : (p z m.succ).curryLeft =
            fderiv ℝ (iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w)) z := by
          dsimp only [p]
          rw [ite_eq_right hzn]
          change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ ℝ²) ℝ)
            (iteratedFDeriv ℝ (m + 1) (fun w ↦ N_fun w * g w) z) =
            fderiv ℝ (iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w)) z
          rw [iteratedFDeriv_succ_eq_comp_left]
          simp
        rw [hcur]
        have hev : (fun w ↦ p w m) =ᶠ[𝓝 z] iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w) :=
          Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw ↦ by
            dsimp only [p]; exact ite_eq_right (Set.mem_sdiff_singleton.mp hw).2
        exact (hdiff_at.hasFDerivAt.congr_of_eventuallyEq hev).hasFDerivWithinAt
    · intro m hm z hz
      have hm_le : m ≤ n - 1 := by exact_mod_cast hm
      by_cases hzn : z = 0
      · subst hzn
        have h1 : ContinuousAt (fun w : ℝ² ↦ p w m) 0 := by
          rw [Metric.continuousAt_iff]
          intro δ hδ
          have hlim : Filter.Tendsto (fun w : ℝ² ↦ M_fn m * ‖w‖ ^ (n - m)) (𝓝 0) (𝓝 0) := by
            have ht := Filter.Tendsto.const_mul (M_fn m)
              (((continuous_norm (E := ℝ²)).continuousAt (x := 0)).tendsto.pow (n - m))
            simpa [zero_pow (by omega : n - m ≠ 0)] using ht
          obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
            (Filter.inter_mem (Metric.ball_mem_nhds (0 : ℝ²) hε')
              ((Metric.tendsto_nhds.mp hlim) δ hδ))
          refine ⟨r, hr, fun {w} hw ↦ ?_⟩
          have hmem := hball hw
          have hwU : w ∈ U := hmem.1
          have hw_lim : |M_fn m * ‖w‖ ^ (n - m)| < δ := by simpa [Real.dist_eq] using hmem.2
          have hpw := hp_bd m hm_le w hwU
          rw [dist_eq_norm]
          dsimp only [p] at hpw ⊢
          rw [ite_eq_left rfl, sub_zero]
          exact hpw.trans_lt (lt_of_le_of_lt (le_abs_self _) hw_lim)
        exact h1.continuousWithinAt
      · have hzU₀ : z ∈ U₀ := ⟨hz, by simpa using hzn⟩
        have hcont_U₀ : ContinuousOn (iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w)) U₀ := by
          have hc_w :=
            hprod_cd_U₀.continuousOn_iteratedFDerivWithin (by exact_mod_cast hm_le) hU₀_uniq
          exact hc_w.congr fun w hw ↦ (iteratedFDerivWithin_of_isOpen m hU₀_open hw).symm
        have hcont_at : ContinuousAt (iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w)) z :=
          hcont_U₀.continuousAt (hU₀_open.mem_nhds hzU₀)
        have hev : (fun w ↦ p w m) =ᶠ[𝓝 z] iteratedFDeriv ℝ m (fun w ↦ N_fun w * g w) :=
          Filter.eventuallyEq_of_mem (hU₀_open.mem_nhds hzU₀) fun w hw ↦ by
            dsimp only [p]; exact ite_eq_right (Set.mem_sdiff_singleton.mp hw).2
        exact (hcont_at.congr hev.symm).continuousWithinAt
  have hψ_cd : ContDiffOn ℝ (n - 1 : ℕ) ψ U := htaylor.contDiffOn
  have hψ_zero : ∀ k ≤ n - 1, iteratedFDeriv ℝ k ψ 0 = 0 := fun k hk ↦ by
    rw [← iteratedFDerivWithin_of_isOpen k hU_open (Metric.mem_ball_self hε'),
      ← htaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hU_uniq
        (Metric.mem_ball_self hε')]
    simp [p]
  have hdiv_cd : ContDiffOn ℝ (n - 1 : ℕ) (K.divRegularized n) U :=
    (contDiffOn_const.add hψ_cd).congr fun z hz ↦ hdiv_eq z hz
  have hloc : K.divRegularized n =ᶠ[𝓝 (0 : ℝ²)] fun z ↦ 1 + ψ z :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds (Metric.mem_ball_self hε')) hdiv_eq
  have hdiv_zero : ∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k (K.divRegularized n) 0 = 0 :=
    fun k hk1 hk2 ↦ by
      rw [(hloc.iteratedFDeriv ℝ k).eq_of_nhds,
        show (fun z : ℝ² ↦ 1 + ψ z) = (fun _ ↦ (1 : ℝ)) + ψ from rfl,
        iteratedFDeriv_add_apply contDiffAt_const ((hψ_cd.contDiffAt (hU_open.mem_nhds
          (Metric.mem_ball_self hε'))).of_le (by exact_mod_cast hk2)),
        iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, hψ_zero k hk2, add_zero]
  refine ⟨ε', hε', hdiv_cd, hdiv_cd.contDiffAt (hU_open.mem_nhds (Metric.mem_ball_self hε')),
    K.divRegularized_zero n, hdiv_zero, fun dirs hlo hhi ↦ ?_⟩
  exact iterPartial_eq_zero_of_iteratedFDeriv hU_open (Metric.mem_ball_self hε')
    hdiv_cd hdiv_zero dirs hlo hhi

private lemma theorem7_surfaceKernel_smooth (K : SingularKernelSeries) (hExp : K.HasExpGrowth)
    (f : ℝ² → ℝ) (hconv : ∃ ε₁ > 0, ∀ z ∈ puncturedDisk ε₁, f z = K.fullKernel z)
    {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0) :
    ∃ ε' > 0,
      ContDiffOn ℝ (n - 1 : ℕ) (fun z ↦ if z = 0 then 1 else f z / K.truncKernel n z)
        (Metric.ball (0 : ℝ²) ε') ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 →
        iteratedFDeriv ℝ k (fun z ↦ if z = 0 then 1 else f z / K.truncKernel n z) 0 = 0) ∧
      (∀ dirs : List (Fin 2), 1 ≤ dirs.length → dirs.length ≤ n - 1 →
        iterPartial dirs (fun z ↦ if z = 0 then 1 else f z / K.truncKernel n z) 0 = 0) := by
  let ρ : ℝ² → ℝ := fun z ↦ if z = 0 then 1 else f z / K.truncKernel n z
  obtain ⟨ε₁, hε₁, hcv⟩ := hconv
  obtain ⟨ε₂, hε₂, hcd, _, _, hifd, _⟩ := theorem7_divRegularized_smooth hExp hn hε hne
  let ε' : ℝ := min ε₁ ε₂
  have hε' : 0 < ε' := lt_min hε₁ hε₂
  have heq : ∀ z ∈ Metric.ball (0 : ℝ²) ε', ρ z = K.divRegularized n z := fun z hz ↦ by
    by_cases hzn : z = 0
    · subst hzn; simp [ρ, K.divRegularized_zero]
    · have hz_pd : z ∈ puncturedDisk ε₁ := mem_puncturedDisk.mpr ⟨norm_pos_iff.mpr hzn,
        by simpa [Metric.mem_ball, dist_zero_right] using
          (Metric.mem_ball.mp hz).le.trans (min_le_left _ _)⟩
      dsimp only [ρ]
      rw [ite_eq_right hzn, hcv z hz_pd, SingularKernelSeries.divRegularized_def, ite_eq_right hzn]
  have hcd' : ContDiffOn ℝ (n - 1 : ℕ) ρ (Metric.ball (0 : ℝ²) ε') :=
    (hcd.mono (Metric.ball_subset_ball (min_le_right _ _))).congr heq
  have hev : ρ =ᶠ[𝓝 (0 : ℝ²)] K.divRegularized n :=
    Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ²) hε') heq
  have hzero' : ∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k ρ 0 = 0 := fun k hk1 hk2 ↦ by
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, hifd k hk1 hk2]
  exact ⟨ε', hε', hcd', hzero', fun dirs hlo hhi ↦
    iterPartial_eq_zero_of_iteratedFDeriv Metric.isOpen_ball (Metric.mem_ball_self hε')
      hcd' hzero' dirs hlo hhi⟩

/-- Theorem 7 applied to the 3D single-layer surface kernel `4π 𝒢_s(s, s - z)`. Here
`(singleLayerKernelSeries F s hreg).poly 1 = 1 ≠ 0` everywhere, so no extra nonvanishing
assumption is needed. -/
theorem theorem7_singleLayer_smooth {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s)
    (hreg : ParametricSurface.normalCross F s ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let K := singleLayerKernelSeries F s hreg
    let ρ : ℝ² → ℝ := fun z ↦
      if z = 0 then 1 else 4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)) / K.truncKernel n z
    ∃ ε' > 0, ContDiffOn ℝ (n - 1 : ℕ) ρ (Metric.ball (0 : ℝ²) ε') ∧
      ContDiffAt ℝ (n - 1 : ℕ) ρ 0 ∧ ρ 0 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k ρ 0 = 0) ∧
      (∀ dirs : List (Fin 2), 1 ≤ dirs.length → dirs.length ≤ n - 1 →
        iterPartial dirs ρ 0 = 0) := by
  intro K ρ
  obtain ⟨ε', hε', hcd, hifd, hip⟩ := theorem7_surfaceKernel_smooth K
    (singleLayerKernelSeries_hasExpGrowth hF hreg)
    (fun z ↦ 4 * Real.pi * singleLayerKernel3D (F s) (F (s - z)))
    (singleLayerKernelSeries_converges hF hreg) hn zero_lt_one fun z _ ↦ by
      have hp1 : K.poly 1 = 1 := by
        simp [K, singleLayerKernelSeries_poly, binomialHomogPoly_def, cTailPowerPoly_zero_zero]
      rw [hp1, map_one]; exact one_ne_zero
  exact ⟨ε', hε', hcd, hcd.contDiffAt (Metric.ball_mem_nhds (0 : ℝ²) hε'), by simp [ρ], hifd, hip⟩

/-- Theorem 7 applied to the 3D double-layer surface kernel `4π ℋ̄_s(s, s - z)` whenever the
leading curvature polynomial `dPoly F s 2` does not vanish on `D_ε`. -/
theorem theorem7_doubleLayer_smooth {F : ℝ² → ℝ³} {s : ℝ²} (hF : AnalyticAt ℝ F s)
    (hreg : ParametricSurface.normalCross F s ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ z ∈ puncturedDisk ε, MvPolynomial.eval (fun i ↦ z i) (dPoly F s 2) ≠ 0) :
    let K := doubleLayerKernelSeries F s hreg
    let ρ : ℝ² → ℝ := fun z ↦
      if z = 0 then 1 else 4 * Real.pi * weightedDoubleLayerKernel F s (s - z) / K.truncKernel n z
    ∃ ε' > 0, ContDiffOn ℝ (n - 1 : ℕ) ρ (Metric.ball (0 : ℝ²) ε') ∧
      ContDiffAt ℝ (n - 1 : ℕ) ρ 0 ∧ ρ 0 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k ρ 0 = 0) ∧
      (∀ dirs : List (Fin 2), 1 ≤ dirs.length → dirs.length ≤ n - 1 →
        iterPartial dirs ρ 0 = 0) := by
  intro K ρ
  obtain ⟨ε', hε', hcd, hifd, hip⟩ := theorem7_surfaceKernel_smooth K
    (doubleLayerKernelSeries_hasExpGrowth hF hreg)
    (fun z ↦ 4 * Real.pi * weightedDoubleLayerKernel F s (s - z))
    (doubleLayerKernelSeries_converges hF hreg) hn hε fun z hz ↦ by
      have hp1 : K.poly 1 = dPoly F s 2 := by
        simp [K, doubleLayerKernelSeries_poly, binomialHomogPoly_def, cTailPowerPoly_zero_zero]
      rw [hp1]; exact hne z hz
  exact ⟨ε', hε', hcd, hcd.contDiffAt (Metric.ball_mem_nhds (0 : ℝ²) hε'), by simp [ρ], hifd, hip⟩

/-! ### 3. Joint Non-Vacuity on the Curved Analytic Surface Witness -/

/-- Joint non-vacuity witness: on the curved analytic regular surface
`curvedWitnessSurface(x, y) = (x, y, x² + x y + y²)` at `curvedWitnessPoint = (1/2, 1/3)`,
both subtraction regularization (Theorem 3, order `C^{n - 2}` for `n ≥ 2`) and division
regularization (Theorem 7, order `C^{n - 1}` for `n ≥ 1`) hold simultaneously on
`K = singleLayer`. -/
theorem curvedWitness_sub_and_div_regularized_smooth (n : ℕ) (hn : 2 ≤ n) :
    let K := singleLayerKernelSeries curvedWitnessSurface curvedWitnessPoint
      curvedWitness_normalCross_ne_zero
    (∃ ε₁ > 0, ContDiffOn ℝ (n - 2 : ℕ) (K.subRegularized n) (Metric.ball (0 : ℝ²) ε₁) ∧
      (∀ k ≤ n - 2, iteratedFDeriv ℝ k (K.subRegularized n) 0 = 0)) ∧
    (∃ ε₂ > 0, ContDiffOn ℝ (n - 1 : ℕ) (K.divRegularized n) (Metric.ball (0 : ℝ²) ε₂) ∧
      K.divRegularized n 0 = 1 ∧
      (∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k (K.divRegularized n) 0 = 0)) := by
  intro K
  obtain ⟨ε₁, hε₁, hcd₁, _, hzero₁, _⟩ := theorem3_subRegularized_smooth
    curvedWitness_singleLayer_hasExpGrowth n
    (by rw [singleLayerKernelSeries_order]; omega)
  rw [show (K.order + (n : ℤ) - 1).toNat = n - 2 by
    rw [singleLayerKernelSeries_order]; omega] at hcd₁ hzero₁
  have hp1 : ∀ z ∈ puncturedDisk 1, MvPolynomial.eval (fun i ↦ z i) (K.poly 1) ≠ 0 := fun z _ ↦ by
    have h1 : K.poly 1 = 1 := by
      simp [K, singleLayerKernelSeries_poly, binomialHomogPoly_def, cTailPowerPoly_zero_zero]
    rw [h1, map_one]
    exact one_ne_zero
  obtain ⟨ε₂, hε₂, hcd₂, _, hdiv0, hzero₂, _⟩ := theorem7_divRegularized_smooth
    curvedWitness_singleLayer_hasExpGrowth (by omega : 1 ≤ n) zero_lt_one hp1
  exact ⟨⟨ε₁, hε₁, hcd₁, hzero₁⟩, ⟨ε₂, hε₂, hcd₂, hdiv0, hzero₂⟩⟩

/-- Joint non-vacuity witness for the 3D double-layer kernel `4π ℋ̄_s`: on
`curvedWitnessSurface` at `curvedWitnessPoint`, both `theorem3_doubleLayer_smooth` and
`theorem7_doubleLayer_smooth` hold simultaneously for every `n ≥ 2`. -/
theorem curvedWitness_doubleLayer_sub_and_div_smooth (n : ℕ) (hn : 2 ≤ n) :
    let K := doubleLayerKernelSeries curvedWitnessSurface curvedWitnessPoint
      curvedWitness_normalCross_ne_zero
    let ρsub : ℝ² → ℝ := fun z ↦
      if z = 0 then 0 else
        4 * Real.pi * weightedDoubleLayerKernel curvedWitnessSurface curvedWitnessPoint
          (curvedWitnessPoint - z) - K.truncKernel n z
    let ρdiv : ℝ² → ℝ := fun z ↦
      if z = 0 then 1 else
        4 * Real.pi * weightedDoubleLayerKernel curvedWitnessSurface curvedWitnessPoint
          (curvedWitnessPoint - z) / K.truncKernel n z
    (∃ ε₁ > 0, ContDiffOn ℝ (n - 2 : ℕ) ρsub (Metric.ball (0 : ℝ²) ε₁) ∧
      (∀ k ≤ n - 2, iteratedFDeriv ℝ k ρsub 0 = 0)) ∧
    (∃ ε₂ > 0, ContDiffOn ℝ (n - 1 : ℕ) ρdiv (Metric.ball (0 : ℝ²) ε₂) ∧
      ρdiv 0 = 1 ∧ (∀ k, 1 ≤ k → k ≤ n - 1 → iteratedFDeriv ℝ k ρdiv 0 = 0)) := by
  obtain ⟨ε₁, hε₁, hcd₁, hifd₁⟩ :=
    theorem3_doubleLayer_smooth curvedWitness_analyticAt curvedWitness_normalCross_ne_zero n hn
  have hne : ∀ z ∈ puncturedDisk (1 : ℝ),
      MvPolynomial.eval (fun i ↦ z i)
        (dPoly curvedWitnessSurface curvedWitnessPoint 2) ≠ 0 :=
    fun z hz ↦ (curvedWitness_dPoly_two_pos (ne_zero_of_mem_puncturedDisk hz)).ne'
  obtain ⟨ε₂, hε₂, hcd₂, _, hdiv0, hifd₂, _⟩ :=
    theorem7_doubleLayer_smooth curvedWitness_analyticAt curvedWitness_normalCross_ne_zero
      (by omega : 1 ≤ n) zero_lt_one hne
  exact ⟨⟨ε₁, hε₁, hcd₁, hifd₁⟩, ⟨ε₂, hε₂, hcd₂, hdiv0, hifd₂⟩⟩

end Papers.arxiv_2203_11538

end
