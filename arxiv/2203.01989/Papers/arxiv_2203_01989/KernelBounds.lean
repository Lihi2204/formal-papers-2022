module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.SegmentDecomposition

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Segment Difference Bounds and `a`-Uniform Kernel Estimates

This module proves half-step `L^p` difference bounds for `phiDiff` and constructs `a`-uniform
measurable majorants (`segMeasBound`, `measSegW`, `evenSegConst`) and 1D segment integral
bounds for the 36-rectangle decomposition (`SegmentDecomposition`).

## Main declarations

* `lpNorm2D_phiDiff_sub_fst_le`, `lpNorm2D_phiDiff_sub_snd_le`: half-step `L^p` difference
  bounds for `phiDiff`.
* `segArg`, `segRatioArg`, `segMeasBound`, `measSegW`, `evenSegConst`: `a`-uniform measurable
  majorants and segment integral bounds for `fullSegW` and modulus ratios.
* `integral_segMeasBound_le`, `integral_modulus_segMeasBound_le`,
  `integral_ratio_segMeasBound_le`: `a`-uniform 1D segment integral bounds.

## Source correspondence

Corresponds to Section 4 (eqs. (14)–(23), lines 639–1854) and Section 5 (Theorem 2, lines
1938–1959) of `arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Half-Step `L^p` Difference Bounds for `phiDiff` -/

/-- First-variable half-step `L^p` difference bound for `phiDiff`. -/
theorem lpNorm2D_phiDiff_sub_fst_le {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (t₁ t₂ h₁ : ℝ) :
    lpNorm2D (fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * ω₁ |h₁| := by
  have hfLp := (memGeneralizedHolder_def _ _ _ _).mp hf |>.1
  set A := holderModulusSeminorm f p ω₁ ω₂
  have heq : (fun z ↦ phiDiff f z (t₁ + h₁) t₂ - phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
        (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shift2D_apply, shiftDiff2D_apply]
    have hmk1 : mkT2 t₁ t₂ + mkT2 h₁ 0 = mkT2 (t₁ + h₁) t₂ := by
      rw [← mkT2_add, add_zero]
    have hmk2 : mkT2 t₁ (-t₂) + mkT2 h₁ 0 = mkT2 (t₁ + h₁) (-t₂) := by
      rw [← mkT2_add, add_zero]
    have hmk3 : mkT2 (-t₁ - h₁) t₂ + mkT2 h₁ 0 = mkT2 (-t₁) t₂ := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk4 : mkT2 (-t₁ - h₁) (-t₂) + mkT2 h₁ 0 = mkT2 (-t₁) (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk5 : mkT2 (-(t₁ + h₁)) t₂ = mkT2 (-t₁ - h₁) t₂ := by
      rw [show -(t₁ + h₁) = -t₁ - h₁ by ring]
    have hmk6 : mkT2 (-(t₁ + h₁)) (-t₂) = mkT2 (-t₁ - h₁) (-t₂) := by
      rw [show -(t₁ + h₁) = -t₁ - h₁ by ring]
    simp_rw [add_assoc]
    rw [hmk1, hmk2, hmk3, hmk4, hmk5, hmk6]
    ring
  have hbase : lpNorm2D (shiftDiff2D h₁ 0 f) p ≤ A * ω₁ |h₁| := by
    simpa using lpNorm2D_shiftDiff2D_le_of_mem_all hp hf h₁ 0
  have hshift (s₁ s₂ : ℝ) : lpNorm2D (shift2D s₁ s₂ (shiftDiff2D h₁ 0 f)) p ≤ A * ω₁ |h₁| := by
    rw [lpNorm2D_shift2D s₁ s₂ (memLp_shiftDiff2D h₁ 0 hfLp).aestronglyMeasurable]
    exact hbase
  have h12 : lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
      shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p ≤ 2 * A * ω₁ |h₁| := by
    calc
      lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f)) p +
            lpNorm2D (shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ t₂ (memLp_shiftDiff2D h₁ 0 hfLp))
          (memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp))
      _ ≤ A * ω₁ |h₁| + A * ω₁ |h₁| := add_le_add (hshift t₁ t₂) (hshift t₁ (-t₂))
      _ = 2 * A * ω₁ |h₁| := by ring
  have h34 : lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
      shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p ≤ 2 * A * ω₁ |h₁| := by
    calc
      lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p ≤
          lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f)) p +
            lpNorm2D (shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D (-t₁ - h₁) t₂ (memLp_shiftDiff2D h₁ 0 hfLp))
          (memLp_shift2D (-t₁ - h₁) (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp))
      _ ≤ A * ω₁ |h₁| + A * ω₁ |h₁| :=
        add_le_add (hshift (-t₁ - h₁) t₂) (hshift (-t₁ - h₁) (-t₂))
      _ = 2 * A * ω₁ |h₁| := by ring
  have hsum : lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
      shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
      (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
      shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p ≤ 4 * A * ω₁ |h₁| := by
    calc
      lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
          shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
          (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) +
            shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) p +
            lpNorm2D (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
            shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f)) p :=
        lpNorm2D_sub_le hp
          ((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D h₁ 0 hfLp)).add
            (memLp_shift2D t₁ (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp)))
          ((memLp_shift2D (-t₁ - h₁) t₂ (memLp_shiftDiff2D h₁ 0 hfLp)).add
            (memLp_shift2D (-t₁ - h₁) (-t₂) (memLp_shiftDiff2D h₁ 0 hfLp)))
      _ ≤ 2 * A * ω₁ |h₁| + 2 * A * ω₁ |h₁| := add_le_add h12 h34
      _ = 4 * A * ω₁ |h₁| := by ring
  rw [heq]
  have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
  have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
    ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
      (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
        shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) p
  rw [show (1 / 4 : ℝ) •
      ((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
        (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
          shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) =
      fun z ↦ (1 / 4 : ℝ) *
        (((shift2D t₁ t₂ (shiftDiff2D h₁ 0 f) + shift2D t₁ (-t₂) (shiftDiff2D h₁ 0 f)) -
          (shift2D (-t₁ - h₁) t₂ (shiftDiff2D h₁ 0 f) +
            shift2D (-t₁ - h₁) (-t₂) (shiftDiff2D h₁ 0 f))) z) from rfl, hcm, h14]
  linarith

/-- Second-variable half-step `L^p` difference bound for `phiDiff`. -/
theorem lpNorm2D_phiDiff_sub_snd_le {f : T2 → ℝ} {p : ℝ≥0∞} {ω₁ ω₂ : ModulusOfContinuity}
    (hp : 1 ≤ p) (hf : MemGeneralizedHolder f p ω₁ ω₂) (t₁ t₂ h₂ : ℝ) :
    lpNorm2D (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z t₁ t₂) p ≤
      holderModulusSeminorm f p ω₁ ω₂ * ω₂ |h₂| := by
  have hfLp := (memGeneralizedHolder_def _ _ _ _).mp hf |>.1
  set A := holderModulusSeminorm f p ω₁ ω₂
  have heq : (fun z ↦ phiDiff f z t₁ (t₂ + h₂) - phiDiff f z t₁ t₂) =
      (1 / 4 : ℝ) • ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
        (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) := by
    ext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, phiDiff_def, hSymm_def,
      shift2D_apply, shiftDiff2D_apply]
    have hmk1 : mkT2 t₁ t₂ + mkT2 0 h₂ = mkT2 t₁ (t₂ + h₂) := by
      rw [← mkT2_add, add_zero]
    have hmk2 : mkT2 (-t₁) t₂ + mkT2 0 h₂ = mkT2 (-t₁) (t₂ + h₂) := by
      rw [← mkT2_add, add_zero]
    have hmk3 : mkT2 t₁ (-t₂ - h₂) + mkT2 0 h₂ = mkT2 t₁ (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk4 : mkT2 (-t₁) (-t₂ - h₂) + mkT2 0 h₂ = mkT2 (-t₁) (-t₂) := by
      rw [← mkT2_add, add_zero, sub_add_cancel]
    have hmk5 : mkT2 t₁ (-(t₂ + h₂)) = mkT2 t₁ (-t₂ - h₂) := by
      rw [show -(t₂ + h₂) = -t₂ - h₂ by ring]
    have hmk6 : mkT2 (-t₁) (-(t₂ + h₂)) = mkT2 (-t₁) (-t₂ - h₂) := by
      rw [show -(t₂ + h₂) = -t₂ - h₂ by ring]
    simp_rw [add_assoc]
    rw [hmk1, hmk2, hmk3, hmk4, hmk5, hmk6]
    ring
  have hbase : lpNorm2D (shiftDiff2D 0 h₂ f) p ≤ A * ω₂ |h₂| := by
    simpa using lpNorm2D_shiftDiff2D_le_of_mem_all hp hf 0 h₂
  have hshift (s₁ s₂ : ℝ) : lpNorm2D (shift2D s₁ s₂ (shiftDiff2D 0 h₂ f)) p ≤ A * ω₂ |h₂| := by
    rw [lpNorm2D_shift2D s₁ s₂ (memLp_shiftDiff2D 0 h₂ hfLp).aestronglyMeasurable]
    exact hbase
  have h12 : lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p ≤ 2 * A * ω₂ |h₂| := by
    calc
      lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ t₂ (memLp_shiftDiff2D 0 h₂ hfLp))
          (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D 0 h₂ hfLp))
      _ ≤ A * ω₂ |h₂| + A * ω₂ |h₂| := add_le_add (hshift t₁ t₂) (hshift (-t₁) t₂)
      _ = 2 * A * ω₂ |h₂| := by ring
  have h34 : lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p ≤ 2 * A * ω₂ |h₂| := by
    calc
      lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p ≤
          lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_add_le hp (memLp_shift2D t₁ (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp))
          (memLp_shift2D (-t₁) (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp))
      _ ≤ A * ω₂ |h₂| + A * ω₂ |h₂| :=
        add_le_add (hshift t₁ (-t₂ - h₂)) (hshift (-t₁) (-t₂ - h₂))
      _ = 2 * A * ω₂ |h₂| := by ring
  have hsum : lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
      (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
      shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p ≤ 4 * A * ω₂ |h₂| := by
    calc
      lpNorm2D ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
          (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p ≤
          lpNorm2D (shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) p +
            lpNorm2D (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f)) p :=
        lpNorm2D_sub_le hp
          ((memLp_shift2D t₁ t₂ (memLp_shiftDiff2D 0 h₂ hfLp)).add
            (memLp_shift2D (-t₁) t₂ (memLp_shiftDiff2D 0 h₂ hfLp)))
          ((memLp_shift2D t₁ (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp)).add
            (memLp_shift2D (-t₁) (-t₂ - h₂) (memLp_shiftDiff2D 0 h₂ hfLp)))
      _ ≤ 2 * A * ω₂ |h₂| + 2 * A * ω₂ |h₂| := add_le_add h12 h34
      _ = 4 * A * ω₂ |h₂| := by ring
  rw [heq]
  have h14 : |(1 / 4 : ℝ)| = (1 / 4 : ℝ) := abs_of_pos (by norm_num)
  have hcm := lpNorm2D_const_mul (1 / 4 : ℝ)
    ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
      (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
        shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) p
  rw [show (1 / 4 : ℝ) •
      ((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
        (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
          shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) =
      fun z ↦ (1 / 4 : ℝ) *
        (((shift2D t₁ t₂ (shiftDiff2D 0 h₂ f) + shift2D (-t₁) t₂ (shiftDiff2D 0 h₂ f)) -
          (shift2D t₁ (-t₂ - h₂) (shiftDiff2D 0 h₂ f) +
            shift2D (-t₁) (-t₂ - h₂) (shiftDiff2D 0 h₂ f))) z) from rfl, hcm, h14]
  linarith

/-! ### 2. Measurable `a`-Uniform Segment Weights and 1D Integral Bounds -/

/-- Effective modulus argument `segArg h i t` associated with segment `i : Fin 6`. -/
def segArg (h : ℝ) : Fin 6 → ℝ → ℝ
  | 0 => fun t ↦ t
  | 1 => fun _ ↦ h
  | 2 => fun t ↦ t + h
  | 3 => fun t ↦ t + h
  | 4 => fun t ↦ t + h
  | 5 => fun t ↦ t

@[simp] theorem segArg_0 (h : ℝ) : segArg h 0 = fun t ↦ t := by unfold segArg; rfl
@[simp] theorem segArg_1 (h : ℝ) : segArg h 1 = fun _ ↦ h := by unfold segArg; rfl
@[simp] theorem segArg_2 (h : ℝ) : segArg h 2 = fun t ↦ t + h := by unfold segArg; rfl
@[simp] theorem segArg_3 (h : ℝ) : segArg h 3 = fun t ↦ t + h := by unfold segArg; rfl
@[simp] theorem segArg_4 (h : ℝ) : segArg h 4 = fun t ↦ t + h := by unfold segArg; rfl
@[simp] theorem segArg_5 (h : ℝ) : segArg h 5 = fun t ↦ t := by unfold segArg; rfl

/-- Ratio argument `segRatioArg ω v h i t` dominating `ω (segArg h i t) / v (segArg h i t)`
on segment `i : Fin 6`. -/
def segRatioArg (ω v : ModulusOfContinuity) (h : ℝ) : Fin 6 → ℝ → ℝ
  | 0 => fun t ↦ ω t / v t
  | 1 => fun _ ↦ ω h / v h
  | 2 => fun t ↦ ω (t + h) / v (t + h)
  | 3 => fun t ↦ ω (t + h) / v (t + h)
  | 4 => fun t ↦ ω (t + h) / v (t + h)
  | 5 => fun _ ↦ ω h / v h

@[simp] theorem segRatioArg_0 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 0 = fun t ↦ ω t / v t := by unfold segRatioArg; rfl
@[simp] theorem segRatioArg_1 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 1 = fun _ ↦ ω h / v h := by unfold segRatioArg; rfl
@[simp] theorem segRatioArg_2 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 2 = fun t ↦ ω (t + h) / v (t + h) := by unfold segRatioArg; rfl
@[simp] theorem segRatioArg_3 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 3 = fun t ↦ ω (t + h) / v (t + h) := by unfold segRatioArg; rfl
@[simp] theorem segRatioArg_4 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 4 = fun t ↦ ω (t + h) / v (t + h) := by unfold segRatioArg; rfl
@[simp] theorem segRatioArg_5 (ω v : ModulusOfContinuity) (h : ℝ) :
    segRatioArg ω v h 5 = fun _ ↦ ω h / v h := by unfold segRatioArg; rfl

/-- `a`-uniform integrable majorant of `|fullSegW m a i t|` on segment `i : Fin 6`. -/
def segMeasBound (m a : ℕ) : Fin 6 → ℝ → ℝ
  | 0 => fun _ ↦ Real.pi ^ 2 / 48
  | 1 => fun t ↦ (1 / 2 : ℝ) * (1 / t ^ 2)
  | 2 => fun t ↦ (3 * (Real.pi / m) / 2) * (1 / |t| ^ 3)
  | 3 => fun _ ↦ (m : ℝ) ^ 2 / Real.pi
  | 4 => fun _ ↦ 1 / (2 * Real.pi ^ 2)
  | 5 => fun t ↦
      if t ≤ Real.pi / ((a : ℝ) * m) then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
      else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)

@[simp] theorem segMeasBound_0 (m a : ℕ) :
    segMeasBound m a 0 = fun _ ↦ Real.pi ^ 2 / 48 := by unfold segMeasBound; rfl
@[simp] theorem segMeasBound_1 (m a : ℕ) :
    segMeasBound m a 1 = fun t ↦ (1 / 2 : ℝ) * (1 / t ^ 2) := by unfold segMeasBound; rfl
@[simp] theorem segMeasBound_2 (m a : ℕ) :
    segMeasBound m a 2 = fun t ↦ (3 * (Real.pi / m) / 2) * (1 / |t| ^ 3) := by
  unfold segMeasBound; rfl
@[simp] theorem segMeasBound_3 (m a : ℕ) :
    segMeasBound m a 3 = fun _ ↦ (m : ℝ) ^ 2 / Real.pi := by unfold segMeasBound; rfl
@[simp] theorem segMeasBound_4 (m a : ℕ) :
    segMeasBound m a 4 = fun _ ↦ 1 / (2 * Real.pi ^ 2) := by unfold segMeasBound; rfl
@[simp] theorem segMeasBound_5 (m a : ℕ) :
    segMeasBound m a 5 = fun t ↦
      if t ≤ Real.pi / ((a : ℝ) * m) then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
      else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2) := by unfold segMeasBound; rfl

/-- Universal `a`-uniform constant per 1D segment integral: `π^3 / 2 + π / 4 + 12`. -/
def evenSegConst : ℝ := Real.pi ^ 3 / 2 + Real.pi / 4 + 12

theorem evenSegConst_def : evenSegConst = Real.pi ^ 3 / 2 + Real.pi / 4 + 12 := by
  unfold evenSegConst; rfl

theorem evenSegConst_pos : 0 < evenSegConst := by
  have hpi := Real.pi_pos
  dsimp only [evenSegConst]
  positivity

lemma seg_step_facts {m : ℕ} (hm : 0 < m) :
    0 < Real.pi / m ∧ Real.pi / m ≤ Real.pi := by
  have hpi := Real.pi_pos
  exact ⟨div_pos hpi (Nat.cast_pos.mpr hm), div_le_self hpi.le (Nat.one_le_cast.mpr hm)⟩

lemma fin6_eq_num {i : Fin 6} :
    (i = 0) ∨ (i = 1) ∨ (i = 2) ∨ (i = 3) ∨ (i = 4) ∨ (i = 5) := by
  fin_cases i <;> simp

theorem measurable_segMeasBound (m a : ℕ) (i : Fin 6) : Measurable (segMeasBound m a i) := by
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [segMeasBound_0]; exact measurable_const
  · simp only [segMeasBound_1]; measurability
  · simp only [segMeasBound_2]; measurability
  · simp only [segMeasBound_3]; exact measurable_const
  · simp only [segMeasBound_4]; exact measurable_const
  · simp only [segMeasBound_5]
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    exact measurable_const.div (measurable_const.mul (measurable_id.pow_const 2))

theorem segMeasBound_nonneg (m a : ℕ) (i : Fin 6) (t : ℝ) : 0 ≤ segMeasBound m a i t := by
  have hpi := Real.pi_pos
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [segMeasBound_0]; positivity
  · simp only [segMeasBound_1]; positivity
  · simp only [segMeasBound_2]; positivity
  · simp only [segMeasBound_3]; positivity
  · simp only [segMeasBound_4]; positivity
  · simp only [segMeasBound_5]; split_ifs <;> positivity

theorem segMeasBound_integrableOn {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    IntegrableOn (segMeasBound m a i)
      (Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0, segMeasBound_0]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · simp only [fullSegA_1, fullSegB_1, segMeasBound_1]
    have hc : ContinuousOn (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 / t ^ 2)) (Icc h Real.pi) := by
      refine continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 2).continuousOn ?_)
      intro t ht; exact pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
    exact (hc.intervalIntegrable_of_Icc hh_le_pi).1
  · simp only [fullSegA_2, fullSegB_2, segMeasBound_2]
    have hc : ContinuousOn (fun t : ℝ ↦ (3 * h / 2) * (1 / t ^ 3)) (Icc h Real.pi) := by
      refine continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 3).continuousOn ?_)
      intro t ht; exact pow_ne_zero 3 (lt_of_lt_of_le hh_pos ht.1).ne'
    exact ((hc.intervalIntegrable_of_Icc hh_le_pi).1).congr_fun
      (fun t ht ↦ by dsimp only [h]; simp only [abs_of_pos (hh_pos.trans ht.1)]) measurableSet_Ioc
  · simp only [fullSegA_3, fullSegB_3, segMeasBound_3]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · simp only [fullSegA_4, fullSegB_4, segMeasBound_4]
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
  · simp only [fullSegA_5, fullSegB_5, segMeasBound_5]
    set δ := Real.pi / ((a : ℝ) * m)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_h : δ ≤ h := div_le_div_of_nonneg_left hpi.le hm_pos (by nlinarith)
    have h1 : IntegrableOn
        (fun t ↦ if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
          else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) (Ioc 0 δ) := by
      refine (integrableOn_const (C := (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2)
        (hs := measure_Ioc_lt_top.ne)).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [ht.2]
    have h2 : IntegrableOn
        (fun t ↦ if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
          else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) (Ioc δ h) := by
      have hc : ContinuousOn (fun t : ℝ ↦ Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) (Icc δ h) := by
        refine continuousOn_const.div (continuousOn_const.mul (continuous_id.pow 2).continuousOn) ?_
        intro t ht
        have ht_pos : 0 < t := lt_of_lt_of_le hδ_pos ht.1
        positivity
      refine ((hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro t ht; simp [not_le.mpr ht.1]
    rw [← Ioc_union_Ioc_eq_Ioc hδ_pos.le hδ_le_h]
    exact h1.union h2

theorem abs_fullSegW_le_segMeasBound {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6)
    {t : ℝ} (ht : t ∈ Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i)) :
    |fullSegW m a i t| ≤ segMeasBound m a i t := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0] at ht
    simp only [fullSegW_0, segMeasBound_0]
    exact (abs_K1D_sub_asymp_le ha m (hh_pos.trans ht.1) ht.2).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  · simp only [fullSegW_1, segMeasBound_1]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg t)]
    have h1 : |N1D m a t| / t ^ 2 ≤ 1 / t ^ 2 :=
      div_le_div_of_nonneg_right ((abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le))
        (sq_nonneg t)
    linarith
  · simp only [fullSegA_2, fullSegB_2] at ht
    simp only [fullSegW_2, segMeasBound_2]
    have ht_pos : 0 < t := hh_pos.trans ht.1
    have hth_pos : 0 < t + h := by linarith
    have hdiff_nn : 0 ≤ 1 / t ^ 2 - 1 / (t + h) ^ 2 :=
      sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos ht_pos) (by nlinarith))
    have hdiff_le : 1 / t ^ 2 - 1 / (t + h) ^ 2 ≤ 3 * h / t ^ 3 := by
      rw [div_sub_div _ _ (pow_ne_zero 2 ht_pos.ne') (pow_ne_zero 2 hth_pos.ne'),
        div_le_div_iff₀ (mul_pos (sq_pos_of_pos ht_pos) (sq_pos_of_pos hth_pos))
          (pow_pos ht_pos 3)]
      have hnum : 1 * (t + h) ^ 2 - t ^ 2 * 1 = h * (2 * t + h) := by ring
      rw [hnum]
      have h1 : h * (2 * t + h) ≤ 3 * h * t := by nlinarith [ht.1]
      have h2 : t ^ 4 ≤ t ^ 2 * (t + h) ^ 2 := by nlinarith [sq_nonneg t, sq_nonneg h]
      nlinarith [pow_pos ht_pos 3]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hdiff_nn, abs_of_pos ht_pos]
    have hN1 : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    calc
      (1 / 2 : ℝ) * |N1D m a t| * (1 / t ^ 2 - 1 / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * 1 * (3 * h / t ^ 3) := by gcongr
      _ = (3 * h / 2) * (1 / t ^ 3) := by ring
  · simp only [fullSegA_3, fullSegB_3] at ht
    simp only [fullSegW_3, segMeasBound_3]
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num), abs_div,
      abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 2 * (m : ℝ) * h := by
      have h1 := abs_N1D_le_linear ha m ht.1.le
      nlinarith [ht.2, mul_nonneg two_pos.le hm_pos.le]
    have hden : h ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * ((2 * (m : ℝ) * h) / h ^ 2) := by gcongr
      _ = (m : ℝ) ^ 2 / Real.pi := by dsimp only [h]; field_simp [hpi.ne', hm_pos.ne']
  · simp only [fullSegA_4, fullSegB_4] at ht
    simp only [fullSegW_4, segMeasBound_4]
    rw [abs_mul, abs_of_nonneg (by norm_num), abs_div, abs_of_nonneg (sq_nonneg (t + h))]
    have hN : |N1D m a t| ≤ 1 :=
      (abs_N1D_le_one ha m t).trans (div_le_one_of_le₀ ha1 ha_pos.le)
    have hden : Real.pi ^ 2 ≤ (t + h) ^ 2 := by nlinarith [ht.1]
    calc
      (1 / 2 : ℝ) * (|N1D m a t| / (t + h) ^ 2) ≤
          (1 / 2 : ℝ) * (1 / Real.pi ^ 2) := by gcongr
      _ = 1 / (2 * Real.pi ^ 2) := by ring
  · simp only [fullSegA_5, fullSegB_5] at ht
    simp only [fullSegW_5, segMeasBound_5]
    split_ifs
    · exact abs_K1D_le_small ha m ht.1 (ht.2.trans hh_le_pi)
    · exact abs_K1D_le_inv_sq ha m ht.1 (ht.2.trans hh_le_pi)

/-- Measurable representative of `fullSegW m a i` dominated pointwise by `segMeasBound m a i`. -/
def measSegW {m a : ℕ} (hm : 0 < m) (i : Fin 6) (t : ℝ) : ℝ :=
  let w₀ := (aestronglyMeasurable_fullSegW (a := a) hm i).mk (fullSegW m a i)
  if |w₀ t| ≤ segMeasBound m a i t then w₀ t else 0

theorem measurable_measSegW {m a : ℕ} (hm : 0 < m) (i : Fin 6) :
    Measurable (measSegW (a := a) hm i) := by
  have hw₀ : Measurable ((aestronglyMeasurable_fullSegW (a := a) hm i).mk (fullSegW m a i)) :=
    (aestronglyMeasurable_fullSegW hm i).measurable_mk
  exact Measurable.ite
    (measurableSet_le (continuous_abs.measurable.comp hw₀) (measurable_segMeasBound m a i))
    hw₀ measurable_const

theorem abs_measSegW_le {m a : ℕ} (hm : 0 < m) (i : Fin 6) (t : ℝ) :
    |measSegW (a := a) hm i t| ≤ segMeasBound m a i t := by
  dsimp only [measSegW]
  split_ifs with h
  · exact h
  · rw [abs_zero]; exact segMeasBound_nonneg m a i t

theorem fullSegW_ae_eq_measSegW {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    fullSegW m a i =ᵐ[volume.restrict (Ioc (fullSegA (Real.pi / m) i) (fullSegB (Real.pi / m) i))]
      measSegW (a := a) hm i := by
  have hae := aestronglyMeasurable_fullSegW (a := a) hm i
  filter_upwards [hae.ae_eq_mk, ae_restrict_mem measurableSet_Ioc] with t ht_eq ht_mem
  dsimp only [measSegW]
  rw [← ht_eq]
  simp only [abs_fullSegW_le_segMeasBound hm ha i ht_mem, ↓reduceIte]

theorem integral_segMeasBound_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (i : Fin 6) :
    ∫ t in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i, segMeasBound m a i t ≤
      evenSegConst * (m : ℝ) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0, segMeasBound_0, evenSegConst]
    calc
      ∫ _ in h..Real.pi, (Real.pi ^ 2 / 48) = (Real.pi - h) * (Real.pi ^ 2 / 48) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * (Real.pi ^ 2 / 48) := by gcongr; linarith
      _ = (Real.pi ^ 3 / 48) * 1 := by ring
      _ ≤ (Real.pi ^ 3 / 2 + Real.pi / 4 + 12) * (m : ℝ) := by
        gcongr; nlinarith [pow_pos hpi 3]
  · simp only [fullSegA_1, fullSegB_1, segMeasBound_1, evenSegConst]
    calc
      ∫ t in h..Real.pi, (1 / 2 : ℝ) * (1 / t ^ 2) =
          (1 / 2 : ℝ) * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (1 / 2 : ℝ) * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (1 / (2 * Real.pi)) * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (Real.pi ^ 3 / 2 + Real.pi / 4 + 12) * (m : ℝ) := by
        have h1 : 1 / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one Real.two_pi_pos]; linarith [Real.two_le_pi]
        gcongr; nlinarith [pow_pos hpi 3]
  · simp only [fullSegA_2, fullSegB_2, segMeasBound_2, evenSegConst]
    have heq : (∫ t in h..Real.pi, (3 * h / 2) * (1 / |t| ^ 3)) =
        ∫ t in h..Real.pi, (3 * h / 2) * (1 / t ^ 3) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hh_le_pi] at ht
      rw [abs_of_pos (hh_pos.trans ht.1)]
    rw [heq]
    calc
      ∫ t in h..Real.pi, (3 * h / 2) * (1 / t ^ 3) =
          (3 * h / 2) * ∫ t in h..Real.pi, (1 / t ^ 3) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (3 * h / 2) * (1 / (2 * h ^ 2)) := by
        gcongr; exact integral_inv_cube_le hh_pos hh_le_pi
      _ = (3 / (4 * Real.pi)) * (m : ℝ) := by dsimp only [h]; field_simp; norm_num
      _ ≤ (Real.pi ^ 3 / 2 + Real.pi / 4 + 12) * (m : ℝ) := by
        have h1 : 3 / (4 * Real.pi) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [Real.two_le_pi]
        gcongr; nlinarith [pow_pos hpi 3]
  · simp only [fullSegA_3, fullSegB_3, segMeasBound_3, evenSegConst]
    calc
      ∫ _ in (0)..h, (m : ℝ) ^ 2 / Real.pi = h * ((m : ℝ) ^ 2 / Real.pi) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = 1 * (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (Real.pi ^ 3 / 2 + Real.pi / 4 + 12) * (m : ℝ) := by
        gcongr; nlinarith [pow_pos hpi 3]
  · simp only [fullSegA_4, fullSegB_4, segMeasBound_4, evenSegConst]
    calc
      ∫ _ in (Real.pi - h)..Real.pi, 1 / (2 * Real.pi ^ 2) =
          h * (1 / (2 * Real.pi ^ 2)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (1 / (2 * Real.pi)) / (m : ℝ) := by dsimp only [h]; field_simp
      _ ≤ (Real.pi ^ 3 / 2 + Real.pi / 4 + 12) * (m : ℝ) := by
        have h1 : 1 / (2 * Real.pi) ≤ 1 := by
          rw [div_le_one Real.two_pi_pos]; linarith [Real.two_le_pi]
        have h2 : (1 / (2 * Real.pi)) / (m : ℝ) ≤ 1 / (2 * Real.pi) :=
          div_le_self (by positivity) hm1
        have h3 : (1 : ℝ) ≤ Real.pi ^ 3 / 2 + Real.pi / 4 + 12 := by nlinarith [pow_pos hpi 3]
        nlinarith
  · simp only [fullSegA_5, fullSegB_5, segMeasBound_5, evenSegConst]
    set δ := Real.pi / ((a : ℝ) * m)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le_h : δ ≤ h := div_le_div_of_nonneg_left hpi.le hm_pos (by nlinarith)
    have hI5 := segMeasBound_integrableOn hm ha 5
    simp only [fullSegA_5, fullSegB_5, segMeasBound_5] at hI5
    have hint1 : (∫ t in (0)..δ,
        if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
        else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) ≤ (Real.pi ^ 3 / 2) * (m : ℝ) := by
      have heq : (∫ t in (0)..δ,
          if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
          else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) =
          ∫ _ in (0)..δ, (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2 := by
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hδ_pos.le]
        exact Eventually.of_forall fun t ht ↦ by simp [ht.2]
      rw [heq]
      calc
        ∫ _ in (0)..δ, (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2 =
            δ * ((((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2) := by
          simp [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ = (((a : ℝ) + 1) / (a : ℝ)) * (Real.pi ^ 3 / 4) * (m : ℝ) := by
          dsimp only [δ]; field_simp
        _ ≤ 2 * (Real.pi ^ 3 / 4) * (m : ℝ) := by
          have hdiv : ((a : ℝ) + 1) / (a : ℝ) ≤ 2 := by rw [div_le_iff₀ ha_pos]; linarith
          gcongr
        _ = (Real.pi ^ 3 / 2) * (m : ℝ) := by ring
    have hint2 : (∫ t in δ..h,
        if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
        else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) ≤ (Real.pi / 4) * (m : ℝ) := by
      have heq : (∫ t in δ..h,
          if t ≤ δ then (((a : ℝ) + 1) * Real.pi ^ 2 / 4) * (m : ℝ) ^ 2
          else Real.pi ^ 2 / (4 * (a : ℝ) * t ^ 2)) =
          (Real.pi ^ 2 / (4 * (a : ℝ))) * ∫ t in δ..h, (1 / t ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hδ_le_h]
        refine Eventually.of_forall fun t ht ↦ ?_
        simp [not_le.mpr ht.1]
        ring
      rw [heq]
      calc
        (Real.pi ^ 2 / (4 * (a : ℝ))) * ∫ t in δ..h, (1 / t ^ 2) ≤
            (Real.pi ^ 2 / (4 * (a : ℝ))) * (1 / δ) := by
          gcongr; exact integral_inv_sq_le hδ_pos hδ_le_h
        _ = (Real.pi / 4) * (m : ℝ) := by dsimp only [δ]; field_simp
    have hadj := (intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mpr
        (hI5.mono_set (Ioc_subset_Ioc_right hδ_le_h)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_le_h).mpr
        (hI5.mono_set (Ioc_subset_Ioc_left hδ_pos.le)))).symm
    rw [hadj]
    nlinarith

theorem integral_modulus_segMeasBound_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    (ω : ModulusOfContinuity) (i : Fin 6) :
    ∫ t in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i,
      ω (segArg (Real.pi / m) i t) * segMeasBound m a i t ≤
      2 * evenSegConst * (m : ℝ) * ω (Real.pi / m) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  have hωh_nn : 0 ≤ ω h := ω.nonneg hh_pos.le
  have hcont_ω : ContinuousOn ω (Icc 0 (2 * Real.pi)) :=
    ω.continuousOn.mono (fun _ ht ↦ ht.1)
  have hpos_C := evenSegConst_pos
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0, segArg_0, segMeasBound_0]
    have hint : IntervalIntegrable (fun t ↦ ω t * (Real.pi ^ 2 / 48)) volume h Real.pi :=
      ((hcont_ω.mono (Icc_subset_Icc hh_pos.le (by linarith))).intervalIntegrable_of_Icc
        hh_le_pi).mul_const _
    calc
      ∫ t in h..Real.pi, ω t * (Real.pi ^ 2 / 48) ≤
          ∫ _ in h..Real.pi, (2 * (m : ℝ) * ω h) * (Real.pi ^ 2 / 48) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint
          (intervalIntegrable_const (c := (2 * (m : ℝ) * ω h) * (Real.pi ^ 2 / 48)))
          fun t ht ↦ ?_
        have hωt : ω t ≤ 2 * (m : ℝ) * ω h := by
          have h1 := subadditive_le_two_mul_div ω.map_zero ω.monotoneOn
            (fun a b ha hb ↦ ω.add_le ha hb) hh_pos ht.1
          have h2 : t / h ≤ (m : ℝ) := by
            rw [div_le_iff₀ hh_pos]; change t ≤ (m : ℝ) * (Real.pi / m); field_simp; exact ht.2
          calc
            ω t ≤ 2 * (t / h) * ω h := h1
            _ ≤ 2 * (m : ℝ) * ω h := by gcongr
        gcongr
      _ = (Real.pi - h) * ((2 * (m : ℝ) * ω h) * (Real.pi ^ 2 / 48)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * ((2 * (m : ℝ) * ω h) * (Real.pi ^ 2 / 48)) := by gcongr; linarith
      _ = 2 * (Real.pi ^ 3 / 48) * (m : ℝ) * ω h := by ring
      _ ≤ 2 * evenSegConst * (m : ℝ) * ω h := by
        have hle : Real.pi ^ 3 / 48 ≤ evenSegConst := by
          rw [evenSegConst_def]; nlinarith [pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_1, fullSegB_1, segArg_1, segMeasBound_1]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_segMeasBound_le hm ha 1
    simp only [fullSegA_1, fullSegB_1, segMeasBound_1] at h1
    have h2 : ω h * ∫ t in h..Real.pi, (1 / 2 : ℝ) * (1 / t ^ 2) ≤
        ω h * (evenSegConst * (m : ℝ)) := mul_le_mul_of_nonneg_left h1 hωh_nn
    have hnonneg : 0 ≤ ω h * (evenSegConst * (m : ℝ)) :=
      mul_nonneg hωh_nn (mul_nonneg hpos_C.le hm_pos.le)
    linarith
  · simp only [fullSegA_2, fullSegB_2, segArg_2, segMeasBound_2]
    have heq : (∫ t in h..Real.pi, ω (t + h) * ((3 * h / 2) * (1 / |t| ^ 3))) =
        ∫ t in h..Real.pi, ω (t + h) * ((3 * h / 2) * (1 / t ^ 3)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hh_le_pi] at ht
      rw [abs_of_pos (hh_pos.trans ht.1)]
    rw [heq]
    have hint : IntervalIntegrable
        (fun t ↦ ω (t + h) * ((3 * h / 2) * (1 / t ^ 3))) volume h Real.pi := by
      have hc : ContinuousOn (fun t : ℝ ↦ (3 * h / 2) * (1 / t ^ 3)) (uIcc h Real.pi) := by
        rw [uIcc_of_le hh_le_pi]
        refine continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 3).continuousOn ?_)
        intro t ht; exact pow_ne_zero 3 (lt_of_lt_of_le hh_pos ht.1).ne'
      refine IntervalIntegrable.mul_continuousOn ?_ hc
      refine (hcont_ω.comp (continuousOn_id.add continuousOn_const) ?_).intervalIntegrable_of_Icc
        hh_le_pi
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    have hdom_int : IntervalIntegrable (fun t ↦ 6 * ω h * (1 / t ^ 2)) volume h Real.pi := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hh_le_pi ?_).const_mul _
      exact continuousOn_const.div (continuous_id.pow 2).continuousOn fun t ht ↦
        pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
    calc
      ∫ t in h..Real.pi, ω (t + h) * ((3 * h / 2) * (1 / t ^ 3)) ≤
          ∫ t in h..Real.pi, 6 * ω h * (1 / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint hdom_int fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hh_pos ht.1
        have hωth : ω (t + h) ≤ 4 * (t / h) * ω h := by
          have h1 : ω (t + h) ≤ ω (2 * t) := ω.le_of_le (by linarith) (by linarith [ht.1])
          have h2 : ω (2 * t) ≤ 2 * ω t := ω.two_mul_le ht_pos.le
          have h3 := subadditive_le_two_mul_div ω.map_zero ω.monotoneOn
            (fun a b ha hb ↦ ω.add_le ha hb) hh_pos ht.1
          change ω t ≤ 2 * (t / h) * ω h at h3
          linarith
        calc
          ω (t + h) * ((3 * h / 2) * (1 / t ^ 3)) ≤
              (4 * (t / h) * ω h) * ((3 * h / 2) * (1 / t ^ 3)) := by gcongr
          _ = 6 * ω h * (1 / t ^ 2) := by
            have ht0 : t ≠ 0 := ht_pos.ne'
            have hh0 : h ≠ 0 := hh_pos.ne'
            field_simp
            ring
      _ = (6 * ω h) * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (6 * ω h) * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (6 / Real.pi) * (m : ℝ) * ω h := by dsimp only [h]; field_simp
      _ ≤ 2 * evenSegConst * (m : ℝ) * ω h := by
        have h1 : 6 / Real.pi ≤ 2 * evenSegConst := by
          rw [div_le_iff₀ hpi, evenSegConst_def]
          nlinarith [Real.two_le_pi, pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_3, fullSegB_3, segArg_3, segMeasBound_3]
    have hint : IntervalIntegrable (fun t ↦ ω (t + h) * ((m : ℝ) ^ 2 / Real.pi)) volume 0 h := by
      refine IntervalIntegrable.mul_const ?_ _
      refine (hcont_ω.comp (continuousOn_id.add continuousOn_const) ?_).intervalIntegrable_of_Icc
        hh_pos.le
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    calc
      ∫ t in (0)..h, ω (t + h) * ((m : ℝ) ^ 2 / Real.pi) ≤
          ∫ _ in (0)..h, (2 * ω h) * ((m : ℝ) ^ 2 / Real.pi) := by
        refine intervalIntegral.integral_mono_on hh_pos.le hint
          (intervalIntegrable_const (c := (2 * ω h) * ((m : ℝ) ^ 2 / Real.pi))) fun t ht ↦ ?_
        have hωth : ω (t + h) ≤ 2 * ω h :=
          (ω.le_of_le (by linarith [ht.1]) (by linarith [ht.2])).trans (ω.two_mul_le hh_pos.le)
        gcongr
      _ = h * ((2 * ω h) * ((m : ℝ) ^ 2 / Real.pi)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = 2 * 1 * (m : ℝ) * ω h := by dsimp only [h]; field_simp
      _ ≤ 2 * evenSegConst * (m : ℝ) * ω h := by
        have h1 : (1 : ℝ) ≤ evenSegConst := by
          rw [evenSegConst_def]; nlinarith [pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_4, fullSegB_4, segArg_4, segMeasBound_4]
    have hsub_le : Real.pi - h ≤ Real.pi := by linarith
    have hint : IntervalIntegrable
        (fun t ↦ ω (t + h) * (1 / (2 * Real.pi ^ 2))) volume (Real.pi - h) Real.pi := by
      refine IntervalIntegrable.mul_const ?_ _
      refine (hcont_ω.comp (continuousOn_id.add continuousOn_const) ?_).intervalIntegrable_of_Icc
        hsub_le
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    calc
      ∫ t in (Real.pi - h)..Real.pi, ω (t + h) * (1 / (2 * Real.pi ^ 2)) ≤
          ∫ _ in (Real.pi - h)..Real.pi, (4 * (m : ℝ) * ω h) * (1 / (2 * Real.pi ^ 2)) := by
        refine intervalIntegral.integral_mono_on hsub_le hint
          (intervalIntegrable_const (c := (4 * (m : ℝ) * ω h) * (1 / (2 * Real.pi ^ 2))))
          fun t ht ↦ ?_
        have hωth : ω (t + h) ≤ 4 * (m : ℝ) * ω h := by
          have h1 : ω (t + h) ≤ ω (2 * Real.pi) :=
            ω.le_of_le (by linarith [ht.1]) (by linarith [ht.2])
          have h2 := subadditive_le_two_mul_div ω.map_zero ω.monotoneOn
            (fun a b ha hb ↦ ω.add_le ha hb) hh_pos (by linarith : h ≤ 2 * Real.pi)
          have h3 : 2 * Real.pi / h = 2 * (m : ℝ) := by dsimp only [h]; field_simp
          rw [h3] at h2
          linarith
        gcongr
      _ = h * ((4 * (m : ℝ) * ω h) * (1 / (2 * Real.pi ^ 2))) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (2 / Real.pi) * ω h := by dsimp only [h]; field_simp; ring
      _ ≤ 2 * evenSegConst * (m : ℝ) * ω h := by
        have h1 : 2 / Real.pi ≤ 2 := by
          rw [div_le_iff₀ hpi]; linarith [Real.two_le_pi]
        have h2 : 2 ≤ 2 * evenSegConst * (m : ℝ) := by
          have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
          rw [evenSegConst_def]
          nlinarith [pow_pos hpi 3]
        nlinarith
  · simp only [fullSegA_5, fullSegB_5, segArg_5]
    have hI5 := segMeasBound_integrableOn hm ha 5
    simp only [fullSegA_5, fullSegB_5] at hI5
    have hint : IntervalIntegrable (fun t ↦ ω t * segMeasBound m a 5 t) volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le]
      have hmeas : AEStronglyMeasurable ω (volume.restrict (Ioc 0 h)) :=
        (hcont_ω.mono (Icc_subset_Icc le_rfl (by linarith))).aestronglyMeasurable
          measurableSet_Icc |>.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
      have hbdd : ∀ᵐ t ∂volume.restrict (Ioc 0 h), ‖ω t‖ ≤ ω h := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun t ht ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (ω.nonneg ht.1.le)]
          exact ω.le_of_le ht.1.le ht.2
      exact hI5.bdd_mul hmeas hbdd
    have hI5_ii : IntervalIntegrable (segMeasBound m a 5) volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hh_pos.le).mpr hI5
    have h5 := integral_segMeasBound_le hm ha 5
    simp only [fullSegA_5, fullSegB_5] at h5
    have hnonneg : 0 ≤ ω h * (evenSegConst * (m : ℝ)) :=
      mul_nonneg hωh_nn (mul_nonneg hpos_C.le hm_pos.le)
    calc
      ∫ t in (0)..h, ω t * segMeasBound m a 5 t ≤
          ∫ t in (0)..h, ω h * segMeasBound m a 5 t := by
        refine intervalIntegral.integral_mono_on hh_pos.le hint (hI5_ii.const_mul _) fun t ht ↦ ?_
        have hωt : ω t ≤ ω h := ω.le_of_le ht.1 ht.2
        have hb : 0 ≤ segMeasBound m a 5 t := segMeasBound_nonneg m a 5 t
        gcongr
      _ = ω h * ∫ t in (0)..h, segMeasBound m a 5 t := intervalIntegral.integral_const_mul _ _
      _ ≤ ω h * (evenSegConst * (m : ℝ)) := mul_le_mul_of_nonneg_left h5 hωh_nn
      _ ≤ 2 * evenSegConst * (m : ℝ) * ω h := by linarith

theorem integral_ratio_segMeasBound_le {m a : ℕ} (hm : 0 < m) (ha : 0 < a)
    {ω v : ModulusOfContinuity}
    (hmono : MonotoneOn (fun t ↦ ω t / v t) (Ioc 0 (2 * Real.pi))) (i : Fin 6) :
    ∫ t in fullSegA (Real.pi / m) i..fullSegB (Real.pi / m) i,
      segRatioArg ω v (Real.pi / m) i t * segMeasBound m a i t ≤
      evenSegConst * (m : ℝ) * (ω (Real.pi / m) / v (Real.pi / m)) := by
  have hpi := Real.pi_pos
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set h := Real.pi / m
  obtain ⟨hh_pos, hh_le_pi⟩ := seg_step_facts hm
  have hvh_pos : 0 < v h := v.pos_of_pos hh_pos
  have hratio_nn : 0 ≤ ω h / v h := div_nonneg (ω.nonneg hh_pos.le) hvh_pos.le
  have hratio_pi : ω Real.pi / v Real.pi ≤ 2 * (m : ℝ) * (ω h / v h) := by
    have hωpi : ω Real.pi / Real.pi ≤ 2 * (ω h / h) := ω.div_le_two_mul_div hh_pos hh_le_pi
    have hvpi : v h ≤ v Real.pi := v.le_of_le hh_pos.le hh_le_pi
    have h1 : ω Real.pi / v Real.pi ≤ ω Real.pi / v h :=
      div_le_div_of_nonneg_left (ω.nonneg hpi.le) hvh_pos hvpi
    have h2 : ω Real.pi / v h = (Real.pi / v h) * (ω Real.pi / Real.pi) := by
      field_simp [hpi.ne', hvh_pos.ne']
    have h3 : (Real.pi / v h) * (ω Real.pi / Real.pi) ≤ (Real.pi / v h) * (2 * (ω h / h)) := by
      gcongr
    have h4 : (Real.pi / v h) * (2 * (ω h / h)) = 2 * (m : ℝ) * (ω h / v h) := by
      dsimp only [h]; field_simp
    linarith
  have hcont_ratio : ContinuousOn (fun t ↦ ω t / v t) (Icc h (2 * Real.pi)) := by
    refine (ω.continuousOn.mono fun t (ht : t ∈ Icc h (2 * Real.pi)) ↦ hh_pos.le.trans ht.1).div
      (v.continuousOn.mono fun t (ht : t ∈ Icc h (2 * Real.pi)) ↦ hh_pos.le.trans ht.1)
      fun t ht ↦ ?_
    exact (v.pos_of_pos (lt_of_lt_of_le hh_pos ht.1)).ne'
  rcases fin6_eq_num (i := i) with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [fullSegA_0, fullSegB_0, segRatioArg_0, segMeasBound_0]
    have hint : IntervalIntegrable
        (fun t ↦ (ω t / v t) * (Real.pi ^ 2 / 48)) volume h Real.pi :=
      ((hcont_ratio.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
        hh_le_pi).mul_const _
    calc
      ∫ t in h..Real.pi, (ω t / v t) * (Real.pi ^ 2 / 48) ≤
          ∫ _ in h..Real.pi, (2 * (m : ℝ) * (ω h / v h)) * (Real.pi ^ 2 / 48) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint
          (intervalIntegrable_const (c := (2 * (m : ℝ) * (ω h / v h)) * (Real.pi ^ 2 / 48)))
          fun t ht ↦ ?_
        have hr_le : ω t / v t ≤ 2 * (m : ℝ) * (ω h / v h) :=
          (hmono ⟨lt_of_lt_of_le hh_pos ht.1, by linarith [ht.2]⟩
            ⟨hpi, by linarith⟩ ht.2).trans hratio_pi
        gcongr
      _ = (Real.pi - h) * ((2 * (m : ℝ) * (ω h / v h)) * (Real.pi ^ 2 / 48)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ Real.pi * ((2 * (m : ℝ) * (ω h / v h)) * (Real.pi ^ 2 / 48)) := by gcongr; linarith
      _ = (Real.pi ^ 3 / 24) * (m : ℝ) * (ω h / v h) := by ring
      _ ≤ evenSegConst * (m : ℝ) * (ω h / v h) := by
        have h1 : Real.pi ^ 3 / 24 ≤ evenSegConst := by
          rw [evenSegConst_def]; nlinarith [pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_1, fullSegB_1, segRatioArg_1, segMeasBound_1]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_segMeasBound_le hm ha 1
    simp only [fullSegA_1, fullSegB_1, segMeasBound_1] at h1
    nlinarith
  · simp only [fullSegA_2, fullSegB_2, segRatioArg_2, segMeasBound_2]
    have heq : (∫ t in h..Real.pi, (ω (t + h) / v (t + h)) * ((3 * h / 2) * (1 / |t| ^ 3))) =
        ∫ t in h..Real.pi, (ω (t + h) / v (t + h)) * ((3 * h / 2) * (1 / t ^ 3)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hh_le_pi] at ht
      rw [abs_of_pos (hh_pos.trans ht.1)]
    rw [heq]
    have hint : IntervalIntegrable
        (fun t ↦ (ω (t + h) / v (t + h)) * ((3 * h / 2) * (1 / t ^ 3))) volume h Real.pi := by
      have hc : ContinuousOn (fun t : ℝ ↦ (3 * h / 2) * (1 / t ^ 3)) (uIcc h Real.pi) := by
        rw [uIcc_of_le hh_le_pi]
        refine continuousOn_const.mul (continuousOn_const.div (continuous_id.pow 3).continuousOn ?_)
        intro t ht; exact pow_ne_zero 3 (lt_of_lt_of_le hh_pos ht.1).ne'
      refine IntervalIntegrable.mul_continuousOn ?_ hc
      refine (hcont_ratio.comp (continuousOn_id.add continuousOn_const)
        ?_).intervalIntegrable_of_Icc hh_le_pi
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    have hdom_int :
        IntervalIntegrable (fun t ↦ 6 * (ω h / v h) * (1 / t ^ 2)) volume h Real.pi := by
      refine (ContinuousOn.intervalIntegrable_of_Icc hh_le_pi ?_).const_mul _
      exact continuousOn_const.div (continuous_id.pow 2).continuousOn fun t ht ↦
        pow_ne_zero 2 (lt_of_lt_of_le hh_pos ht.1).ne'
    calc
      ∫ t in h..Real.pi, (ω (t + h) / v (t + h)) * ((3 * h / 2) * (1 / t ^ 3)) ≤
          ∫ t in h..Real.pi, 6 * (ω h / v h) * (1 / t ^ 2) := by
        refine intervalIntegral.integral_mono_on hh_le_pi hint hdom_int fun t ht ↦ ?_
        have ht_pos : 0 < t := lt_of_lt_of_le hh_pos ht.1
        have hωth : ω (t + h) ≤ 4 * (t / h) * ω h := by
          have h1 : ω (t + h) ≤ ω (2 * t) := ω.le_of_le (by linarith) (by linarith [ht.1])
          have h2 : ω (2 * t) ≤ 2 * ω t := ω.two_mul_le ht_pos.le
          have h3 := subadditive_le_two_mul_div ω.map_zero ω.monotoneOn
            (fun a b ha hb ↦ ω.add_le ha hb) hh_pos ht.1
          change ω t ≤ 2 * (t / h) * ω h at h3
          linarith
        have hvth : v h ≤ v (t + h) := v.le_of_le hh_pos.le (by linarith [ht.1])
        have hr_le : ω (t + h) / v (t + h) ≤ (4 * (t / h) * ω h) / v h :=
          div_le_div₀ (mul_nonneg (mul_nonneg (by positivity) (div_nonneg ht_pos.le hh_pos.le))
            (ω.nonneg hh_pos.le)) hωth hvh_pos hvth
        calc
          (ω (t + h) / v (t + h)) * ((3 * h / 2) * (1 / t ^ 3)) ≤
              ((4 * (t / h) * ω h) / v h) * ((3 * h / 2) * (1 / t ^ 3)) := by gcongr
          _ = 6 * (ω h / v h) * (1 / t ^ 2) := by
            have ht0 : t ≠ 0 := ht_pos.ne'
            have hh0 : h ≠ 0 := hh_pos.ne'
            have hv0 : v h ≠ 0 := hvh_pos.ne'
            field_simp
            ring
      _ = (6 * (ω h / v h)) * ∫ t in h..Real.pi, (1 / t ^ 2) :=
        intervalIntegral.integral_const_mul _ _
      _ ≤ (6 * (ω h / v h)) * (1 / h) := by gcongr; exact integral_inv_sq_le hh_pos hh_le_pi
      _ = (6 / Real.pi) * (m : ℝ) * (ω h / v h) := by dsimp only [h]; field_simp
      _ ≤ evenSegConst * (m : ℝ) * (ω h / v h) := by
        have h1 : 6 / Real.pi ≤ evenSegConst := by
          rw [div_le_iff₀ hpi, evenSegConst_def]
          nlinarith [Real.two_le_pi, pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_3, fullSegB_3, segRatioArg_3, segMeasBound_3]
    have hint : IntervalIntegrable
        (fun t ↦ (ω (t + h) / v (t + h)) * ((m : ℝ) ^ 2 / Real.pi)) volume 0 h := by
      refine IntervalIntegrable.mul_const ?_ _
      refine (hcont_ratio.comp (continuousOn_id.add continuousOn_const)
        ?_).intervalIntegrable_of_Icc hh_pos.le
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    calc
      ∫ t in (0)..h, (ω (t + h) / v (t + h)) * ((m : ℝ) ^ 2 / Real.pi) ≤
          ∫ _ in (0)..h, (2 * (ω h / v h)) * ((m : ℝ) ^ 2 / Real.pi) := by
        refine intervalIntegral.integral_mono_on hh_pos.le hint
          (intervalIntegrable_const (c := (2 * (ω h / v h)) * ((m : ℝ) ^ 2 / Real.pi)))
          fun t ht ↦ ?_
        have hωth : ω (t + h) ≤ 2 * ω h :=
          (ω.le_of_le (by linarith [ht.1]) (by linarith [ht.2])).trans (ω.two_mul_le hh_pos.le)
        have hvth : v h ≤ v (t + h) := v.le_of_le hh_pos.le (by linarith [ht.1])
        have hr_le : ω (t + h) / v (t + h) ≤ 2 * (ω h / v h) := by
          calc
            ω (t + h) / v (t + h) ≤ (2 * ω h) / v h :=
              div_le_div₀ (mul_nonneg two_pos.le (ω.nonneg hh_pos.le)) hωth hvh_pos hvth
            _ = 2 * (ω h / v h) := by ring
        gcongr
      _ = h * ((2 * (ω h / v h)) * ((m : ℝ) ^ 2 / Real.pi)) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = 2 * (m : ℝ) * (ω h / v h) := by dsimp only [h]; field_simp
      _ ≤ evenSegConst * (m : ℝ) * (ω h / v h) := by
        have h1 : 2 ≤ evenSegConst := by rw [evenSegConst_def]; nlinarith [pow_pos hpi 3]
        gcongr
  · simp only [fullSegA_4, fullSegB_4, segRatioArg_4, segMeasBound_4]
    have hsub_le : Real.pi - h ≤ Real.pi := by linarith
    have hint : IntervalIntegrable
        (fun t ↦ (ω (t + h) / v (t + h)) * (1 / (2 * Real.pi ^ 2)))
        volume (Real.pi - h) Real.pi := by
      refine IntervalIntegrable.mul_const ?_ _
      refine (hcont_ratio.comp (continuousOn_id.add continuousOn_const)
        ?_).intervalIntegrable_of_Icc hsub_le
      intro t ht; exact ⟨by simp only [Pi.add_apply, id_eq]; linarith [ht.1],
        by simp only [Pi.add_apply, id_eq]; linarith [ht.2]⟩
    calc
      ∫ t in (Real.pi - h)..Real.pi, (ω (t + h) / v (t + h)) * (1 / (2 * Real.pi ^ 2)) ≤
          ∫ _ in (Real.pi - h)..Real.pi,
            (4 * (m : ℝ) * (ω h / v h)) * (1 / (2 * Real.pi ^ 2)) := by
        refine intervalIntegral.integral_mono_on hsub_le hint
          (intervalIntegrable_const
            (c := (4 * (m : ℝ) * (ω h / v h)) * (1 / (2 * Real.pi ^ 2))))
          fun t ht ↦ ?_
        have hr1 : ω (t + h) / v (t + h) ≤ ω (2 * Real.pi) / v (2 * Real.pi) :=
          hmono ⟨by linarith [ht.1, hh_pos], by linarith [ht.2]⟩
            ⟨Real.two_pi_pos, le_rfl⟩ (by linarith [ht.2])
        have hr2 : ω (2 * Real.pi) / v (2 * Real.pi) ≤ 2 * (ω Real.pi / v Real.pi) := by
          calc
            ω (2 * Real.pi) / v (2 * Real.pi) ≤ (2 * ω Real.pi) / v Real.pi :=
              div_le_div₀ (mul_nonneg two_pos.le (ω.nonneg hpi.le)) (ω.two_mul_le hpi.le)
                (v.pos_of_pos hpi) (v.le_of_le hpi.le (by linarith))
            _ = 2 * (ω Real.pi / v Real.pi) := by ring
        have hr_le : ω (t + h) / v (t + h) ≤ 4 * (m : ℝ) * (ω h / v h) := by
          linarith [hr1, hr2, hratio_pi]
        gcongr
      _ = h * ((4 * (m : ℝ) * (ω h / v h)) * (1 / (2 * Real.pi ^ 2))) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ = (2 / Real.pi) * (ω h / v h) := by dsimp only [h]; field_simp; ring
      _ ≤ evenSegConst * (m : ℝ) * (ω h / v h) := by
        have h1 : 2 / Real.pi ≤ 2 := by
          rw [div_le_iff₀ hpi]; linarith [Real.two_le_pi]
        have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
        have h2 : 2 ≤ evenSegConst * (m : ℝ) := by
          rw [evenSegConst_def]; nlinarith [pow_pos hpi 3]
        nlinarith
  · simp only [fullSegA_5, fullSegB_5, segRatioArg_5]
    rw [intervalIntegral.integral_const_mul]
    have h1 := integral_segMeasBound_le hm ha 5
    simp only [fullSegA_5, fullSegB_5] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hratio_nn]

end Papers.arxiv_2203_01989

