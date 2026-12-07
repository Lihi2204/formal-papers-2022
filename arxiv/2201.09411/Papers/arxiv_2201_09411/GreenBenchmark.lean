module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.SingularShowalter

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Section 4.1 Polynomial Benchmark, Sharp Source Regularity, and Covariance Witness

Formalizes the exact polynomial benchmark (Section 4.1, Eq. (71), lines 953–965)
of Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`) on `greenOp`, together with
a concrete trace-compatible commuting covariance operator witness `greenCovOp`:

1. **Exact polynomial benchmark**: `greenBenchY(s) = s⁴(1 - s)³` and
   `greenBenchX(t) = -6t²(1 - t)(2 - 8t + 7t²)`, proving `-y'' = x†`, `greenOp greenBenchX =
   greenBenchY`, and non-triviality `greenBenchX ≠ 0`.
2. **Sharp `5 / 8` fractional source regularity**: `greenBenchX ∈ R((A* A)^p)` for all
   `p ∈ (0, 5 / 8)` (`exists_cfc_rpow_gramOp_eq_greenBenchX`,
   `exists_cfc_holderIndex_gramOp_eq_greenBenchX`) and non-membership for all `p ≥ 5 / 8`
   (`not_exists_cfc_rpow_gramOp_eq_greenBenchX`).
3. **Trace-compatible commuting covariance witness**: `greenCovEigenval j = λ_j² / (j + 1)²` and
   `greenCovOp`, proving `SummableInvGramTrace greenSingularVal greenCovEigenval`,
   `IsDiagonalizedOn`, positivity, and
   `greenCovOp ∘L greenOp.gramOp = greenOp.gramOp ∘L greenCovOp`.

## Main declarations

* `Papers.arxiv_2201_09411.greenBenchYFun`, `Papers.arxiv_2201_09411.greenBenchXFun`,
  `Papers.arxiv_2201_09411.greenBenchY`, `Papers.arxiv_2201_09411.greenBenchX`,
  `Papers.arxiv_2201_09411.greenOp_greenBenchX`,
  `Papers.arxiv_2201_09411.exists_cfc_rpow_gramOp_eq_greenBenchX`,
  `Papers.arxiv_2201_09411.exists_cfc_holderIndex_gramOp_eq_greenBenchX`,
  `Papers.arxiv_2201_09411.not_exists_cfc_rpow_gramOp_eq_greenBenchX`
* `Papers.arxiv_2201_09411.greenCovEigenval`, `Papers.arxiv_2201_09411.greenCovOp`,
  `Papers.arxiv_2201_09411.summableInvGramTrace_greenCovEigenval`,
  `Papers.arxiv_2201_09411.isDiagonalizedOn_greenCovOp`
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2201_09411

/-! ### Exact Polynomial Benchmark, Fractional Source Regularity, and Covariance Witness -/

/-- Exact polynomial benchmark right-hand side `y(s) = s⁴ (1 - s)³` on `[0, 1]`. -/
def greenBenchYFun (s : ℝ) : ℝ :=
  s ^ 4 * (1 - s) ^ 3

theorem greenBenchYFun_def : greenBenchYFun = fun s : ℝ ↦ s ^ 4 * (1 - s) ^ 3 := by rfl

@[simp]
theorem greenBenchYFun_apply (s : ℝ) : greenBenchYFun s = s ^ 4 * (1 - s) ^ 3 := by rfl

theorem greenBenchYFun_zero : greenBenchYFun 0 = 0 := by simp [greenBenchYFun_apply]

theorem greenBenchYFun_one : greenBenchYFun 1 = 0 := by simp [greenBenchYFun_apply]

theorem contDiff_greenBenchYFun : ContDiff ℝ (⊤ : ℕ∞) greenBenchYFun := by
  rw [greenBenchYFun_def]
  exact (contDiff_id.pow 4).mul ((contDiff_const.sub contDiff_id).pow 3)

/-- Exact polynomial benchmark solution `x†(t) = -6 t² (1 - t) (2 - 8 t + 7 t²)` on `[0, 1]`. -/
def greenBenchXFun (t : ℝ) : ℝ :=
  -6 * t ^ 2 * (1 - t) * (2 - 8 * t + 7 * t ^ 2)

theorem greenBenchXFun_def :
    greenBenchXFun = fun t : ℝ ↦ -6 * t ^ 2 * (1 - t) * (2 - 8 * t + 7 * t ^ 2) := by rfl

@[simp]
theorem greenBenchXFun_apply (t : ℝ) :
    greenBenchXFun t = -6 * t ^ 2 * (1 - t) * (2 - 8 * t + 7 * t ^ 2) := by rfl

theorem contDiff_greenBenchXFun : ContDiff ℝ (⊤ : ℕ∞) greenBenchXFun := by
  rw [greenBenchXFun_def]
  exact ((contDiff_const.mul (contDiff_id.pow 2)).mul (contDiff_const.sub contDiff_id)).mul
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).add
      (contDiff_const.mul (contDiff_id.pow 2)))

/-- Differential relation `-y'' = x†` between `greenBenchYFun` and `greenBenchXFun`. -/
theorem neg_deriv_deriv_greenBenchYFun :
    (fun t ↦ -deriv (deriv greenBenchYFun) t) = greenBenchXFun := by
  have hd1 : deriv greenBenchYFun =
      fun t : ℝ ↦ 4 * t ^ 3 - 15 * t ^ 4 + 18 * t ^ 5 - 7 * t ^ 6 := by
    ext t
    have heq : greenBenchYFun = fun u : ℝ ↦ u ^ 4 - 3 * u ^ 5 + 3 * u ^ 6 - u ^ 7 := by
      ext u; rw [greenBenchYFun_apply]; ring
    rw [heq]
    exact (((((hasDerivAt_pow 4 t).sub ((hasDerivAt_pow 5 t).const_mul 3)).add
      ((hasDerivAt_pow 6 t).const_mul 3)).sub (hasDerivAt_pow 7 t)).congr_deriv (by ring)).deriv
  ext t; rw [hd1, greenBenchXFun_apply]
  have hd2 : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 3 - 15 * u ^ 4 + 18 * u ^ 5 - 7 * u ^ 6)
      (12 * t ^ 2 - 60 * t ^ 3 + 90 * t ^ 4 - 42 * t ^ 5) t := by
    convert (((((hasDerivAt_pow 3 t).const_mul 4).sub
      ((hasDerivAt_pow 4 t).const_mul 15)).add ((hasDerivAt_pow 5 t).const_mul 18)).sub
      ((hasDerivAt_pow 6 t).const_mul 7)) using 1
    ring
  rw [hd2.deriv]; ring

theorem deriv_deriv_greenBenchYFun_apply (t : ℝ) :
    -deriv (deriv greenBenchYFun) t = greenBenchXFun t :=
  congrFun neg_deriv_deriv_greenBenchYFun t

theorem memLp_greenBenchYFun : MemLp greenBenchYFun 2 unitIccMeasure :=
  memLp_unitIccMeasure_of_continuousOn contDiff_greenBenchYFun.continuous.continuousOn

theorem memLp_greenBenchXFun : MemLp greenBenchXFun 2 unitIccMeasure :=
  memLp_unitIccMeasure_of_continuousOn contDiff_greenBenchXFun.continuous.continuousOn

/-- Lift of `greenBenchYFun` into `Lp ℝ 2 unitIccMeasure`. -/
noncomputable def greenBenchY : MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  memLp_greenBenchYFun.toLp greenBenchYFun

theorem greenBenchY_def : greenBenchY = memLp_greenBenchYFun.toLp greenBenchYFun := by rfl

theorem coeFn_greenBenchY : (greenBenchY : ℝ → ℝ) =ᵐ[unitIccMeasure] greenBenchYFun :=
  MemLp.coeFn_toLp memLp_greenBenchYFun

/-- Lift of `greenBenchXFun` into `Lp ℝ 2 unitIccMeasure`. -/
noncomputable def greenBenchX : MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  memLp_greenBenchXFun.toLp greenBenchXFun

theorem greenBenchX_def : greenBenchX = memLp_greenBenchXFun.toLp greenBenchXFun := by rfl

theorem coeFn_greenBenchX : (greenBenchX : ℝ → ℝ) =ᵐ[unitIccMeasure] greenBenchXFun :=
  MemLp.coeFn_toLp memLp_greenBenchXFun

/-- Exact forward relation `greenOp greenBenchX = greenBenchY` in `Lp ℝ 2 unitIccMeasure`. -/
theorem greenOp_greenBenchX : greenOp greenBenchX = greenBenchY := by
  rw [Lp.ext_iff]
  have hcongr_ae : greenIntegralFun (greenBenchX : ℝ → ℝ) = greenIntegralFun greenBenchXFun := by
    ext s
    rw [greenIntegralFun_eq_integral_unitIccMeasure, greenIntegralFun_eq_integral_unitIccMeasure]
    exact integral_congr_ae (coeFn_greenBenchX.mono fun t ht ↦ by dsimp only; rw [ht])
  have h1 : (greenOp greenBenchX : ℝ → ℝ) =ᵐ[unitIccMeasure] greenIntegralFun greenBenchXFun :=
    hcongr_ae ▸ coeFn_greenOp_eq_greenIntegralFun greenBenchX
  refine h1.trans (EventuallyEq.trans ?_ coeFn_greenBenchY.symm)
  have hae_mem : ∀ᵐ s ∂unitIccMeasure, s ∈ Set.Icc (0 : ℝ) 1 := by
    rw [unitIccMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  filter_upwards [hae_mem] with s hs
  rw [greenIntegralFun_apply, ← neg_deriv_deriv_greenBenchYFun]
  exact greenIntegralFun_neg_deriv_deriv
    (contDiff_greenBenchYFun.of_le (by simp)) greenBenchYFun_zero greenBenchYFun_one hs

theorem greenBenchY_ne_zero : greenBenchY ≠ 0 := by
  intro h0
  have hint_zero : (∫ s in (0 : ℝ)..1, greenBenchYFun s) = 0 := by
    rw [← integral_unitIccMeasure]
    have hae : greenBenchYFun =ᵐ[unitIccMeasure] (0 : ℝ → ℝ) :=
      coeFn_greenBenchY.symm.trans (h0 ▸ Lp.coeFn_zero ℝ 2 unitIccMeasure)
    rw [integral_congr_ae hae]; simp
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ ↦ u ^ 5 / 5 - u ^ 6 / 2 + 3 * u ^ 7 / 7 - u ^ 8 / 8)
        (greenBenchYFun s) s := fun s _ ↦ by
    rw [greenBenchYFun_apply]
    exact ((((((hasDerivAt_pow 5 s).div_const 5).sub ((hasDerivAt_pow 6 s).div_const 2)).add
      (((hasDerivAt_pow 7 s).const_mul 3).div_const 7)).sub
      ((hasDerivAt_pow 8 s).div_const 8)).congr_deriv (by ring))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (contDiff_greenBenchYFun.continuous.intervalIntegrable 0 1)] at hint_zero
  norm_num at hint_zero

/-- Non-triviality `greenBenchX ≠ 0` of the exact benchmark solution. -/
theorem greenBenchX_ne_zero : greenBenchX ≠ 0 := fun h0 ↦
  greenBenchY_ne_zero (by rw [← greenOp_greenBenchX, h0, map_zero])

/-- Exact closed-form sine Fourier integral of `greenBenchXFun` on `[0, 1]`. -/
private lemma integral_greenBenchXFun_mul_sin (j : ℕ) :
    (∫ t in (0 : ℝ)..1, greenBenchXFun t * Real.sin (((j : ℝ) + 1) * Real.pi * t)) =
      (96 * (-1 : ℝ) ^ (j + 1) + 24) / (((j : ℝ) + 1) * Real.pi) ^ 3 -
        (2880 * (-1 : ℝ) ^ (j + 1) + 2160) / (((j : ℝ) + 1) * Real.pi) ^ 5 := by
  set w : ℝ := ((j : ℝ) + 1) * Real.pi
  have hw : w ≠ 0 := (mul_pos (by positivity) Real.pi_pos).ne'
  let f₀ : ℝ → ℝ := fun u ↦ -12 * u ^ 2 + 60 * u ^ 3 - 90 * u ^ 4 + 42 * u ^ 5
  let f₁ : ℝ → ℝ := fun u ↦ -24 * u + 180 * u ^ 2 - 360 * u ^ 3 + 210 * u ^ 4
  let f₂ : ℝ → ℝ := fun u ↦ -24 + 360 * u - 1080 * u ^ 2 + 840 * u ^ 3
  let f₃ : ℝ → ℝ := fun u ↦ 360 - 2160 * u + 2520 * u ^ 2
  let f₄ : ℝ → ℝ := fun u ↦ -2160 + 5040 * u
  let P : ℝ → ℝ := fun u ↦
    -(f₀ u / w) * Real.cos (w * u) + (f₁ u / w ^ 2) * Real.sin (w * u) +
      (f₂ u / w ^ 3) * Real.cos (w * u) - (f₃ u / w ^ 4) * Real.sin (w * u) -
      (f₄ u / w ^ 5) * Real.cos (w * u) + (5040 / w ^ 6) * Real.sin (w * u)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt P (greenBenchXFun t * Real.sin (w * t)) t := fun t _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ w * u) w t := by simpa using (hasDerivAt_id' t).const_mul w
    have hsin : HasDerivAt (fun u : ℝ ↦ Real.sin (w * u)) (Real.cos (w * t) * w) t :=
      (Real.hasDerivAt_sin (w * t)).comp t hlin
    have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (w * u)) (-Real.sin (w * t) * w) t :=
      (Real.hasDerivAt_cos (w * t)).comp t hlin
    have hd₀ : HasDerivAt f₀ (f₁ t) t := by
      convert (((((hasDerivAt_pow 2 t).const_mul (-12)).add
        ((hasDerivAt_pow 3 t).const_mul 60)).sub ((hasDerivAt_pow 4 t).const_mul 90)).add
        ((hasDerivAt_pow 5 t).const_mul 42)) using 1
      dsimp only [f₁]; ring
    have hd₁ : HasDerivAt f₁ (f₂ t) t := by
      convert (((((hasDerivAt_id' t).const_mul (-24)).add
        ((hasDerivAt_pow 2 t).const_mul 180)).sub ((hasDerivAt_pow 3 t).const_mul 360)).add
        ((hasDerivAt_pow 4 t).const_mul 210)) using 1
      dsimp only [f₂]; ring
    have hd₂ : HasDerivAt f₂ (f₃ t) t := by
      convert (((((hasDerivAt_const t (-24 : ℝ)).add
        ((hasDerivAt_id' t).const_mul 360)).sub ((hasDerivAt_pow 2 t).const_mul 1080)).add
        ((hasDerivAt_pow 3 t).const_mul 840))) using 1
      dsimp only [f₃]; ring
    have hd₃ : HasDerivAt f₃ (f₄ t) t := by
      convert ((((hasDerivAt_const t (360 : ℝ)).sub
        ((hasDerivAt_id' t).const_mul 2160)).add
        ((hasDerivAt_pow 2 t).const_mul 2520))) using 1
      dsimp only [f₄]; ring
    have hd₄ : HasDerivAt f₄ 5040 t := by
      convert ((hasDerivAt_const t (-2160 : ℝ)).add ((hasDerivAt_id' t).const_mul 5040)) using 1
      ring
    refine (((((((hd₀.div_const w).neg.mul hcos).add ((hd₁.div_const (w ^ 2)).mul hsin)).add
      ((hd₂.div_const (w ^ 3)).mul hcos)).sub ((hd₃.div_const (w ^ 4)).mul hsin)).sub
      ((hd₄.div_const (w ^ 5)).mul hcos)).add (hsin.const_mul (5040 / w ^ 6))).congr_deriv ?_
    rw [greenBenchXFun_apply]; dsimp only [f₀, f₁, f₂, f₃, f₄]; simp only [Pi.neg_apply]
    field_simp [hw]; ring
  have hii : IntervalIntegrable (fun t ↦ greenBenchXFun t * Real.sin (w * t))
      MeasureTheory.volume 0 1 :=
    (contDiff_greenBenchXFun.continuous.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hii]
  have hw_nat : w = ((j + 1 : ℕ) : ℝ) * Real.pi := by dsimp only [w]; push_cast; rfl
  have hsin1 : Real.sin (w * 1) = 0 := by rw [mul_one, hw_nat, Real.sin_nat_mul_pi]
  have hcos1 : Real.cos (w * 1) = (-1 : ℝ) ^ (j + 1) := by rw [mul_one, hw_nat, Real.cos_nat_mul_pi]
  simp only [P, f₀, f₁, f₂, f₃, f₄, hsin1, hcos1, mul_zero, Real.sin_zero, Real.cos_zero]
  field_simp [hw]; ring

private lemma inner_greenBenchX_greenSineLp (j : ℕ) :
    ⟪greenBenchX, greenSineLp j⟫_ℝ =
      Real.sqrt 2 * ((96 * (-1 : ℝ) ^ (j + 1) + 24) / (((j : ℝ) + 1) * Real.pi) ^ 3 -
        (2880 * (-1 : ℝ) ^ (j + 1) + 2160) / (((j : ℝ) + 1) * Real.pi) ^ 5) := by
  rw [inner_greenSineLp_eq_integral, ← integral_unitIccMeasure]
  have hae : (fun t ↦ greenBenchX t * greenSineFun j t) =ᵐ[unitIccMeasure]
      fun t ↦ Real.sqrt 2 * (greenBenchXFun t * Real.sin (((j : ℝ) + 1) * Real.pi * t)) :=
    coeFn_greenBenchX.mono fun t ht ↦ by dsimp only; rw [ht, greenSineFun_apply]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_unitIccMeasure,
    integral_greenBenchXFun_mul_sin]

private lemma rpow_sq_greenSingularVal (j : ℕ) (p : ℝ) :
    ((greenSingularVal j) ^ 2) ^ p = (((j : ℝ) + 1) * Real.pi) ^ (-4 * p) := by
  set w : ℝ := ((j : ℝ) + 1) * Real.pi
  have hw_pos : 0 < w := mul_pos (by positivity) Real.pi_pos
  rw [greenSingularVal_apply]; dsimp only [w]
  have h1 : (1 / w ^ 2) ^ 2 = w ^ (-4 : ℝ) := by
    rw [div_pow, one_pow, ← pow_mul, one_div,
      show (-4 : ℝ) = -((2 * 2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw_pos.le, Real.rpow_natCast]
  rw [h1, ← Real.rpow_mul hw_pos.le]

private lemma abs_inner_greenBenchX_le (j : ℕ) :
    |⟪greenBenchX, greenSineLp j⟫_ℝ| ≤ 10320 / (((j : ℝ) + 1) * Real.pi) ^ 3 := by
  set w : ℝ := ((j : ℝ) + 1) * Real.pi
  have hw_gt1 : 1 < w := by
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith [Real.pi_gt_three]
  have hw_pos : 0 < w := zero_lt_one.trans hw_gt1
  rw [inner_greenBenchX_greenSineLp j, abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq zero_le_two]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsign : |(-1 : ℝ) ^ (j + 1)| = 1 := by simp [abs_pow]
  have hnum1 : |96 * (-1 : ℝ) ^ (j + 1) + 24| ≤ 120 :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, hsign]; norm_num)
  have hnum2 : |2880 * (-1 : ℝ) ^ (j + 1) + 2160| ≤ 5040 :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, hsign]; norm_num)
  have hpow35 : w ^ 3 ≤ w ^ 5 := pow_le_pow_right₀ hw_gt1.le (by norm_num)
  have hint_le : |(96 * (-1 : ℝ) ^ (j + 1) + 24) / w ^ 3 -
      (2880 * (-1 : ℝ) ^ (j + 1) + 2160) / w ^ 5| ≤ 5160 / w ^ 3 := by
    calc |(96 * (-1 : ℝ) ^ (j + 1) + 24) / w ^ 3 - (2880 * (-1 : ℝ) ^ (j + 1) + 2160) / w ^ 5|
        ≤ |96 * (-1 : ℝ) ^ (j + 1) + 24| / w ^ 3 +
            |2880 * (-1 : ℝ) ^ (j + 1) + 2160| / w ^ 5 := by
          refine (abs_sub _ _).trans_eq ?_
          rw [abs_div, abs_div, abs_of_pos (pow_pos hw_pos 3), abs_of_pos (pow_pos hw_pos 5)]
      _ ≤ 120 / w ^ 3 + 5040 / w ^ 5 :=
          add_le_add (div_le_div_of_nonneg_right hnum1 (pow_pos hw_pos 3).le)
            (div_le_div_of_nonneg_right hnum2 (pow_pos hw_pos 5).le)
      _ ≤ 120 / w ^ 3 + 5040 / w ^ 3 := by
          gcongr
      _ = 5160 / w ^ 3 := by ring
  exact (mul_le_mul hsqrt2 hint_le (abs_nonneg _) zero_le_two).trans_eq (by ring)

/-- Fractional range source regularity of `greenBenchX`: for every `p ∈ (0, 5 / 8)`,
`greenBenchX` belongs to the range of `cfc (fun u ↦ (max u 0) ^ p) greenOp.gramOp`. -/
theorem exists_cfc_rpow_gramOp_eq_greenBenchX {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (5 / 8)) :
    ∃ v : MeasureTheory.Lp ℝ 2 unitIccMeasure,
      greenBenchX = cfc (fun u : ℝ ↦ (max u 0) ^ p) greenOp.gramOp v := by
  let g : ℝ → ℝ := fun u ↦ (max u 0) ^ p
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp.1.le
  let c : ℕ → ℝ := fun j ↦ ⟪greenBenchX, greenSineLp j⟫_ℝ / ((greenSingularVal j) ^ 2) ^ p
  have hc_sum : Summable (fun j : ℕ ↦ ‖c j‖ ^ (2 : ℝ)) := by
    have hpseries : Summable (fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ)) ^ (8 * p - 6)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (8 * p - 6)) 1).mpr
        (Real.summable_nat_rpow.mpr (by linarith [hp.2]))
    refine Summable.of_nonneg_of_le (fun j ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun j ↦ ?_)
      (hpseries.mul_left (10320 ^ 2))
    set w : ℝ := ((j : ℝ) + 1) * Real.pi
    have hw_ge : (j : ℝ) + 1 ≤ w :=
      le_mul_of_one_le_right (by positivity) (by linarith [Real.pi_gt_three])
    have hw_pos : 0 < w := mul_pos (by positivity) Real.pi_pos
    have hc_le : |c j| ≤ 10320 * ((j : ℝ) + 1) ^ (4 * p - 3) := by
      dsimp only [c]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos (greenSingularVal_pos j)) p),
        rpow_sq_greenSingularVal j p]
      calc |⟪greenBenchX, greenSineLp j⟫_ℝ| / w ^ (-4 * p)
          ≤ (10320 / w ^ 3) / w ^ (-4 * p) :=
            div_le_div_of_nonneg_right (abs_inner_greenBenchX_le j) (Real.rpow_nonneg hw_pos.le _)
        _ = 10320 * w ^ (4 * p - 3) := by
            rw [div_div, ← Real.rpow_natCast w 3, ← Real.rpow_add hw_pos, div_eq_mul_inv,
              ← Real.rpow_neg hw_pos.le]; congr 2; ring
        _ ≤ 10320 * ((j : ℝ) + 1) ^ (4 * p - 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) hw_ge (by linarith [hp.2])) (by norm_num)
    rw [Real.rpow_two, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hc_le 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_two (((j : ℝ) + 1) ^ (4 * p - 3)), ← Real.rpow_mul (by positivity)]
    push_cast; congr 2; ring
  have hc_lp : Memℓp c 2 := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    (by simpa using hc_sum)
  let v : MeasureTheory.Lp ℝ 2 unitIccMeasure := greenSineBasis.repr.symm ⟨c, hc_lp⟩
  refine ⟨v, ?_⟩
  let T := cfc g greenOp.gramOp
  have hs1 := greenSineBasis.hasSum_inner_smul_apply T v
  have hs2 := greenSineBasis.hasSum_repr greenBenchX
  have hcongr : (fun j ↦ ⟪greenSineBasis j, v⟫_ℝ • T (greenSineBasis j)) =
      fun j ↦ (greenSineBasis.repr greenBenchX j) • greenSineBasis j := by
    ext j
    have hv_coord : ⟪greenSineBasis j, v⟫_ℝ = c j := by
      rw [← greenSineBasis.repr_apply_apply]; simp [v]
    have hTj : T (greenSineBasis j) = ((greenSingularVal j) ^ 2) ^ p • greenSineBasis j := by
      have h := cfc_gramOp_apply_u isSingularBasis_greenOp hg_cont j
      rw [coe_greenKerPerpBasis_apply, ← greenSineBasis_apply] at h
      simpa only [T, g, max_eq_left (sq_nonneg (greenSingularVal j))] using h
    rw [hv_coord, hTj, smul_smul, greenSineBasis.repr_apply_apply, greenSineBasis_apply]
    dsimp only [c]
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos (sq_pos_of_pos (greenSingularVal_pos j)) p).ne',
      real_inner_comm]
  rw [hcongr] at hs1
  exact (hs1.unique hs2).symm

/-- Equivalent Hölder-index functional calculus form of `exists_cfc_rpow_gramOp_eq_greenBenchX`. -/
theorem exists_cfc_holderIndex_gramOp_eq_greenBenchX {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) (5 / 8)) :
    ∃ v : MeasureTheory.Lp ℝ 2 unitIccMeasure,
      greenBenchX = cfc (indexZeroExt (holderIndex p)) greenOp.gramOp v := by
  have hfn : indexZeroExt (holderIndex p) = fun u : ℝ ↦ (max u 0) ^ p := by
    rw [indexZeroExt_holderIndex]; ext u
    by_cases hu : 0 < u
    · rw [holderIndex_of_pos p hu, max_eq_left hu.le]
    · rw [holderIndex_of_nonpos p (not_lt.mp hu), max_eq_right (not_lt.mp hu),
        Real.zero_rpow hp.1.ne']
  rw [hfn]; exact exists_cfc_rpow_gramOp_eq_greenBenchX hp

/-- Sharpness of the `5 / 8` source-regularity threshold: for every `p ≥ 5 / 8`, `greenBenchX`
does not lie in `Set.range (cfc (fun u ↦ (max u 0) ^ p) greenOp.gramOp)`. -/
theorem not_exists_cfc_rpow_gramOp_eq_greenBenchX {p : ℝ} (hp : 5 / 8 ≤ p) :
    ¬ ∃ v : MeasureTheory.Lp ℝ 2 unitIccMeasure,
      greenBenchX = cfc (fun u : ℝ ↦ (max u 0) ^ p) greenOp.gramOp v := by
  rintro ⟨v, hv⟩
  have hp_pos : 0 < p := by linarith
  let g : ℝ → ℝ := fun u ↦ (max u 0) ^ p
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp_pos.le
  have hcoord : ∀ j : ℕ, ⟪greenBenchX, greenSineLp j⟫_ℝ =
      ((greenSingularVal j) ^ 2) ^ p * ⟪v, greenSineLp j⟫_ℝ := fun j ↦ by
    have hsa : IsSelfAdjoint (cfc g greenOp.gramOp) := cfc_predicate g greenOp.gramOp
    have hTj := cfc_gramOp_apply_u isSingularBasis_greenOp hg_cont j
    rw [coe_greenKerPerpBasis_apply] at hTj
    rw [hv, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪v, star (cfc g greenOp.gramOp) (greenSineLp j)⟫_ℝ = _
    rw [hsa.star_eq, hTj, real_inner_smul_right]
    dsimp only [g]
    rw [max_eq_left (sq_nonneg (greenSingularVal j))]
  have hv_sum : Summable (fun j : ℕ ↦ ⟪v, greenSineLp j⟫_ℝ ^ 2) :=
    (greenSineBasis.hasSum_norm_sq_inner v).summable.congr fun j ↦ by
      rw [greenSineBasis_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hv_shift : Summable (fun j : ℕ ↦ ⟪v, greenSineLp (j + 4)⟫_ℝ ^ 2) :=
    (summable_nat_add_iff 4).mpr hv_sum
  have hnot_sum : ¬ Summable (fun j : ℕ ↦ (((j + 5 : ℕ) : ℝ)) ^ (8 * p - 6)) := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (8 * p - 6)) 5, Real.summable_nat_rpow]
    linarith
  set C : ℝ := 37 * Real.pi ^ (4 * p - 3)
  have hC_pos : 0 < C := mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _)
  refine hnot_sum <| Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (by positivity) _)
    (fun j ↦ ?_) (hv_shift.mul_left (1 / C ^ 2))
  set k : ℕ := j + 4
  set w : ℝ := ((k : ℝ) + 1) * Real.pi
  have hk_ge5 : (5 : ℝ) ≤ (k : ℝ) + 1 := by
    dsimp only [k]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hw_gt15 : 15 < w := by dsimp only [w]; nlinarith [Real.pi_gt_three]
  have hw_pos : 0 < w := by linarith
  have hsin_lb : 37 / w ^ 3 ≤ |⟪greenBenchX, greenSineLp k⟫_ℝ| := by
    rw [inner_greenBenchX_greenSineLp k, abs_mul, abs_of_pos (Real.sqrt_pos.mpr zero_lt_two)]
    have hsqrt2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr one_le_two
    have h72 : 72 ≤ |96 * (-1 : ℝ) ^ (k + 1) + 24| := by
      rcases Nat.even_or_odd (k + 1) with hev | hodd
      · rw [hev.neg_one_pow]; norm_num
      · rw [hodd.neg_one_pow]; norm_num
    have hsign : |(-1 : ℝ) ^ (k + 1)| = 1 := by simp [abs_pow]
    have h5040 : |2880 * (-1 : ℝ) ^ (k + 1) + 2160| ≤ 5040 :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, hsign]; norm_num)
    have htail : |(2880 * (-1 : ℝ) ^ (k + 1) + 2160) / w ^ 5| ≤ 35 / w ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hw_pos 5)]
      have hw2 : (144 : ℝ) ≤ w ^ 2 := by nlinarith
      calc |2880 * (-1 : ℝ) ^ (k + 1) + 2160| / w ^ 5
          ≤ 5040 / (w ^ 3 * w ^ 2) := by
            rw [show w ^ 5 = w ^ 3 * w ^ 2 by ring]
            exact div_le_div_of_nonneg_right h5040 (by positivity)
        _ ≤ 5040 / (w ^ 3 * 144) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hw2 (pow_pos hw_pos 3).le)
        _ = 35 / w ^ 3 := by ring
    have hhead : 72 / w ^ 3 ≤ |(96 * (-1 : ℝ) ^ (k + 1) + 24) / w ^ 3| := by
      rw [abs_div, abs_of_pos (pow_pos hw_pos 3)]
      exact div_le_div_of_nonneg_right h72 (pow_pos hw_pos 3).le
    have hrev := abs_sub_abs_le_abs_sub
      ((96 * (-1 : ℝ) ^ (k + 1) + 24) / w ^ 3) ((2880 * (-1 : ℝ) ^ (k + 1) + 2160) / w ^ 5)
    have h37 : (37 : ℝ) / w ^ 3 = 72 / w ^ 3 - 35 / w ^ 3 := by ring
    have hdiff_lb : 37 / w ^ 3 ≤
        |(96 * (-1 : ℝ) ^ (k + 1) + 24) / w ^ 3 - (2880 * (-1 : ℝ) ^ (k + 1) + 2160) / w ^ 5| := by
      linarith
    change 37 / w ^ 3 ≤
      Real.sqrt 2 *
        |(96 * (-1 : ℝ) ^ (k + 1) + 24) / w ^ 3 - (2880 * (-1 : ℝ) ^ (k + 1) + 2160) / w ^ 5|
    exact (le_mul_of_one_le_left (by positivity) hsqrt2).trans
      (mul_le_mul_of_nonneg_left hdiff_lb (Real.sqrt_nonneg 2))
  have hv_lb : C * ((k : ℝ) + 1) ^ (4 * p - 3) ≤ |⟪v, greenSineLp k⟫_ℝ| := by
    have heq := congrArg abs (hcoord k)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (sq_pos_of_pos (greenSingularVal_pos k)) p),
      rpow_sq_greenSingularVal k p] at heq
    have hdiv : |⟪v, greenSineLp k⟫_ℝ| = |⟪greenBenchX, greenSineLp k⟫_ℝ| / w ^ (-4 * p) := by
      rw [heq, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hw_pos _).ne']
    rw [hdiv]
    calc C * ((k : ℝ) + 1) ^ (4 * p - 3)
        = 37 * w ^ (4 * p - 3) := by
          dsimp only [C, w]; rw [Real.mul_rpow (by positivity) Real.pi_pos.le]; ring
      _ = (37 / w ^ 3) / w ^ (-4 * p) := by
          rw [div_div, ← Real.rpow_natCast w 3, ← Real.rpow_add hw_pos, div_eq_mul_inv,
            ← Real.rpow_neg hw_pos.le]; congr 2; ring
      _ ≤ |⟪greenBenchX, greenSineLp k⟫_ℝ| / w ^ (-4 * p) :=
          div_le_div_of_nonneg_right hsin_lb (Real.rpow_nonneg hw_pos.le _)
  have hsq := pow_le_pow_left₀ (mul_nonneg hC_pos.le (Real.rpow_nonneg (by positivity) _)) hv_lb 2
  rw [sq_abs, mul_pow, ← Real.rpow_two (((k : ℝ) + 1) ^ (4 * p - 3)),
    ← Real.rpow_mul (by positivity)] at hsq
  have hk_eq : ((k : ℝ) + 1) ^ ((4 * p - 3) * 2) = (((j + 5 : ℕ) : ℝ)) ^ (8 * p - 6) := by
    dsimp only [k]; push_cast; congr 1 <;> ring
  rw [hk_eq] at hsq
  exact (le_div_iff₀' (sq_pos_of_pos hC_pos)).mpr hsq |>.trans_eq (by rw [div_eq_inv_mul, one_div])

/-- Positive covariance eigenvalues `q_j = λ_j² / (j + 1)²` compatible with `greenOp`. -/
noncomputable def greenCovEigenval (j : ℕ) : ℝ :=
  (greenSingularVal j) ^ 2 / ((j : ℝ) + 1) ^ 2

theorem greenCovEigenval_def :
    greenCovEigenval = fun j : ℕ ↦ (greenSingularVal j) ^ 2 / ((j : ℝ) + 1) ^ 2 := by rfl

@[simp]
theorem greenCovEigenval_apply (j : ℕ) :
    greenCovEigenval j = (greenSingularVal j) ^ 2 / ((j : ℝ) + 1) ^ 2 := by rfl

theorem greenCovEigenval_pos (j : ℕ) : 0 < greenCovEigenval j := by
  rw [greenCovEigenval_apply]
  exact div_pos (sq_pos_of_pos (greenSingularVal_pos j)) (sq_pos_of_pos (by positivity))

theorem greenCovEigenval_nonneg (j : ℕ) : 0 ≤ greenCovEigenval j :=
  (greenCovEigenval_pos j).le

/-- Inverse-Gram trace summability `∑_j q_j / λ_j² = ∑_j 1 / (j + 1)² < ∞`. -/
theorem summableInvGramTrace_greenCovEigenval :
    SummableInvGramTrace greenSingularVal greenCovEigenval := by
  rw [summableInvGramTrace_iff]
  have hpseries : Summable (fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1]
    simpa only [one_div, ← Real.rpow_natCast, Nat.cast_ofNat] using
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  refine hpseries.congr fun j ↦ ?_
  rw [greenCovEigenval_apply]
  have hne : (greenSingularVal j) ^ 2 ≠ 0 := pow_ne_zero 2 (greenSingularVal_ne_zero j)
  push_cast; field_simp [hne]

theorem summable_greenCovEigenval : Summable greenCovEigenval :=
  summable_q_of_summableInvGramTrace greenSingularVal_pos antitone_greenSingularVal
    greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval

/-- Concrete trace-compatible diagonal covariance operator on `Lp ℝ 2 unitIccMeasure`
commuting with `greenOp.gramOp`. -/
noncomputable def greenCovOp :
    MeasureTheory.Lp ℝ 2 unitIccMeasure →L[ℝ] MeasureTheory.Lp ℝ 2 unitIccMeasure :=
  mkDiagonalCovOp greenOp greenKerPerpBasis greenCovEigenval

theorem greenCovOp_def :
    greenCovOp = mkDiagonalCovOp greenOp greenKerPerpBasis greenCovEigenval := by rfl

/-- Diagonalization certificate `IsDiagonalizedOn greenCovOp greenOp greenKerPerpBasis
greenCovEigenval`. -/
theorem isDiagonalizedOn_greenCovOp :
    IsDiagonalizedOn greenCovOp greenOp greenKerPerpBasis greenCovEigenval := by
  rw [greenCovOp_def]
  refine isDiagonalizedOn_mkDiagonalCovOp greenOp greenKerPerpBasis ⟨(greenSingularVal 0) ^ 2, ?_⟩
  intro j
  refine ⟨greenCovEigenval_nonneg j, ?_⟩
  rw [greenCovEigenval_apply]
  have hden : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hnum : (greenSingularVal j) ^ 2 ≤ (greenSingularVal 0) ^ 2 :=
    pow_le_pow_left₀ (greenSingularVal_pos j).le (antitone_greenSingularVal (Nat.zero_le j)) 2
  exact (div_le_self (sq_nonneg _) hden).trans hnum

theorem isSelfAdjoint_greenCovOp : IsSelfAdjoint greenCovOp :=
  isDiagonalizedOn_greenCovOp.isSelfAdjoint

theorem isPositive_greenCovOp : greenCovOp.IsPositive :=
  isPositive_of_isDiagonalizedOn isDiagonalizedOn_greenCovOp

theorem greenCovOp_greenSineLp (j : ℕ) :
    greenCovOp (greenSineLp j) = greenCovEigenval j • greenSineLp j := by
  have h := isDiagonalizedOn_greenCovOp.apply_u j
  rwa [coe_greenKerPerpBasis_apply] at h

theorem commute_greenCovOp_gramOp :
    greenCovOp ∘L greenOp.gramOp = greenOp.gramOp ∘L greenCovOp :=
  commute_gramOp isSingularBasis_greenOp isDiagonalizedOn_greenCovOp

end Papers.arxiv_2201_09411
