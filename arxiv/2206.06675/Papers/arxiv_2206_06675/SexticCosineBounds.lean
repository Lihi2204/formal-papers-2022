module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Hachem Hichri, "Periodic
   expansion of one by Salem numbers", arXiv:2206.06675, https://arxiv.org/abs/2206.06675, DOI:
   https://doi.org/10.1017/etds.2022.66. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Rational Cosine, Arccosine, and Square-Root Interval Bounds (Section 4)

Implements executable integer-scaled interval arithmetic (`cosBoundsScaled`, `divFloor`, `divCeil`)
and proves its analytic soundness against `Real.cos`, `Real.arccos`, and `Real.sqrt` using
14th- and 15th-order Taylor remainder bounds on $[0, \pi]$.
-/

@[expose] public section

namespace Papers.arxiv_2206_06675

section ScalesAndComputableBounds

/-- Coordinate grid scale $S = 10^8$. -/
def gridScale : ℤ := 100000000

/-- Angle and square-root witness scale $Q = 10^9$. -/
def angleScale : ℤ := 1000000000

/-- Taylor evaluation scale $T = 10^{16}$. -/
def taylorScale : ℤ := 10000000000000000

/-- Integral weight scale $W = 10^{12}$. -/
def weightScale : ℤ := 1000000000000

/-- Integer floor division $\lfloor a / b \rfloor$. -/
def divFloor (a b : ℤ) : ℤ := a / b

/-- Integer ceiling division $\lceil a / b \rceil$. -/
def divCeil (a b : ℤ) : ℤ := -((-a) / b)

/-- Lower bound on $\pi/2$ scaled by $T = 10^{16}$. -/
def piHalfLo : ℤ := 15707963267948966

/-- Upper bound on $\pi/2$ scaled by $T = 10^{16}$. -/
def piHalfHi : ℤ := 15707963267948967

/-- Lower bound on $\pi$ scaled by $T = 10^{16}$. -/
def piLo : ℤ := 31415926535897932

/-- Upper bound on $\pi$ scaled by $T = 10^{16}$. -/
def piHi : ℤ := 31415926535897933

/-- Interval product of `[alo, ahi]` and `[blo, bhi]` in $\mathbb{Z}$. -/
def mulIv (alo ahi blo bhi : ℤ) : ℤ × ℤ :=
  let p1 := alo * blo
  let p2 := alo * bhi
  let p3 := ahi * blo
  let p4 := ahi * bhi
  (min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4))

/-- Scaled interval square of `[ulo, uhi]` at scale $T$. -/
def sqIv (ulo uhi : ℤ) : ℤ × ℤ :=
  if 0 ≤ ulo then
    (divFloor (ulo * ulo) taylorScale, divCeil (uhi * uhi) taylorScale)
  else if uhi ≤ 0 then
    (divFloor (uhi * uhi) taylorScale, divCeil (ulo * ulo) taylorScale)
  else
    let a := max (-ulo) uhi
    (0, divCeil (a * a) taylorScale)

/-- One nonnegative Horner step `1 - z * v / d` at scale $T$. -/
def hornerStepPos (zLo zHi vLo vHi d : ℤ) : ℤ × ℤ :=
  (taylorScale - divCeil (zHi * vHi) (d * taylorScale),
   taylorScale - divFloor (zLo * vLo) (d * taylorScale))

/-- Scaled Taylor interval for $\cos(x)$ given $z = x^2 \in [z_{\mathrm{Lo}}/T, z_{\mathrm{Hi}}/T]$
with $x \in [0, 1]$. -/
def cosTaylorScaled (zLo zHi : ℤ) : ℤ × ℤ :=
  let s1 := hornerStepPos zLo zHi taylorScale taylorScale 182
  let s2 := hornerStepPos zLo zHi s1.1 s1.2 132
  let s3 := hornerStepPos zLo zHi s2.1 s2.2 90
  let s4 := hornerStepPos zLo zHi s3.1 s3.2 56
  let s5 := hornerStepPos zLo zHi s4.1 s4.2 30
  let s6 := hornerStepPos zLo zHi s5.1 s5.2 12
  let s7 := hornerStepPos zLo zHi s6.1 s6.2 2
  (s7.1 - 956, s7.2 + 956)

/-- Scaled even Taylor polynomial interval for $\sin(u)/u$ given
$z = u^2 \in [z_{\mathrm{Lo}}/T, z_{\mathrm{Hi}}/T]$ with $|u| \le 1$. -/
def sinPolyScaled (zLo zHi : ℤ) : ℤ × ℤ :=
  let s1 := hornerStepPos zLo zHi taylorScale taylorScale 156
  let s2 := hornerStepPos zLo zHi s1.1 s1.2 110
  let s3 := hornerStepPos zLo zHi s2.1 s2.2 72
  let s4 := hornerStepPos zLo zHi s3.1 s3.2 42
  let s5 := hornerStepPos zLo zHi s4.1 s4.2 20
  hornerStepPos zLo zHi s5.1 s5.2 6

/-- Executable rational lower and upper bounds at scale $T = 10^{16}$ for
$\cos(p / Q)$ where $Q = 10^9$ and $0 \le p \le 3140000000$. -/
def cosBoundsScaled (p : ℤ) : ℤ × ℤ :=
  let scaleRatio : ℤ := taylorScale / angleScale
  if p ≤ angleScale then
    let x := p * scaleRatio
    let z := sqIv x x
    cosTaylorScaled z.1 z.2
  else if p ≤ 2360000000 then
    let uLo := p * scaleRatio - piHalfHi
    let uHi := p * scaleRatio - piHalfLo
    let z := sqIv uLo uHi
    let poly := sinPolyScaled z.1 z.2
    let prod := mulIv uLo uHi poly.1 poly.2
    let sLo := divFloor prod.1 taylorScale - 15295
    let sHi := divCeil prod.2 taylorScale + 15295
    (-sHi, -sLo)
  else
    let xLo := piLo - p * scaleRatio
    let xHi := piHi - p * scaleRatio
    let z := sqIv xLo xHi
    let c := cosTaylorScaled z.1 z.2
    (-c.2, -c.1)

end ScalesAndComputableBounds

end Papers.arxiv_2206_06675

end

public section

namespace Papers.arxiv_2206_06675

open Set

section SoundnessLemmas

/-- Definitional unfolding of `gridScale`. -/
theorem gridScale_def : gridScale = 100000000 := rfl

/-- Definitional unfolding of `angleScale`. -/
theorem angleScale_def : angleScale = 1000000000 := rfl

/-- Definitional unfolding of `taylorScale`. -/
theorem taylorScale_def : taylorScale = 10000000000000000 := rfl

/-- Definitional unfolding of `weightScale`. -/
theorem weightScale_def : weightScale = 1000000000000 := rfl

/-- Floor division lower-bounds rational division for $b > 0$. -/
theorem divFloor_le {a b : ℤ} (hb : 0 < b) :
    ((divFloor a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  dsimp only [divFloor]
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Int.ediv_mul_le a hb.ne'

/-- Ceiling division upper-bounds rational division for $b > 0$. -/
theorem le_divCeil {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((divCeil a b : ℤ) : ℝ) := by
  dsimp only [divCeil]
  rw [div_le_iff₀ (by exact_mod_cast hb), Int.cast_neg]
  have h1 : ((-a) / b) * b ≤ -a := Int.ediv_mul_le (-a) hb.ne'
  have h2 : (a : ℝ) ≤ (-((((-a) / b) * b : ℤ) : ℝ)) := by
    exact_mod_cast (by omega : a ≤ -(((-a) / b) * b))
  push_cast at h2; linarith

/-- Soundness of integer interval multiplication. -/
theorem mulIv_sound {alo ahi blo bhi : ℤ} {x y : ℝ}
    (hx : (alo : ℝ) ≤ x ∧ x ≤ (ahi : ℝ)) (hy : (blo : ℝ) ≤ y ∧ y ≤ (bhi : ℝ)) :
    ((mulIv alo ahi blo bhi).1 : ℝ) ≤ x * y ∧ x * y ≤ ((mulIv alo ahi blo bhi).2 : ℝ) := by
  dsimp only [mulIv]
  have h1 : ∀ z, z ∈ [alo * blo, alo * bhi, ahi * blo, ahi * bhi] →
      ((min (min (alo * blo) (alo * bhi)) (min (ahi * blo) (ahi * bhi)) : ℤ) : ℝ) ≤ (z : ℝ) ∧
      (z : ℝ) ≤ ((max (max (alo * blo) (alo * bhi)) (max (ahi * blo) (ahi * bhi)) : ℤ) : ℝ) := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> constructor <;> exact_mod_cast (by omega)
  have hlin (u v0 v1 : ℝ) (hu : v0 ≤ u ∧ u ≤ v1) (c : ℝ) :
      min (c * v0) (c * v1) ≤ c * u ∧ c * u ≤ max (c * v0) (c * v1) := by
    by_cases hc : 0 ≤ c
    · exact ⟨le_trans (min_le_left _ _) (by nlinarith [hu.1]),
        le_trans (by nlinarith [hu.2]) (le_max_right _ _)⟩
    · have hcn : c < 0 := not_le.mp hc
      exact ⟨le_trans (min_le_right _ _) (by nlinarith [hu.2]),
        le_trans (by nlinarith [hu.1]) (le_max_left _ _)⟩
  obtain ⟨hx0, hx1⟩ := hlin x (alo : ℝ) (ahi : ℝ) hx y
  obtain ⟨hy0, hy1⟩ := hlin y (blo : ℝ) (bhi : ℝ) hy (alo : ℝ)
  obtain ⟨hy2, hy3⟩ := hlin y (blo : ℝ) (bhi : ℝ) hy (ahi : ℝ)
  rw [mul_comm (alo : ℝ) y] at hy0 hy1
  rw [mul_comm (ahi : ℝ) y] at hy2 hy3
  have b1 := h1 (alo * blo) (by simp); push_cast at b1
  have b2 := h1 (alo * bhi) (by simp); push_cast at b2
  have b3 := h1 (ahi * blo) (by simp); push_cast at b3
  have b4 := h1 (ahi * bhi) (by simp); push_cast at b4
  have hxy0 : x * y = y * x := mul_comm x y
  push_cast
  constructor
  · rw [hxy0]
    refine le_trans ?_ hx0
    refine le_min ?_ ?_
    · exact le_trans (le_min b1.1 b2.1) hy0
    · exact le_trans (le_min b3.1 b4.1) hy2
  · rw [hxy0]
    refine le_trans hx1 ?_
    refine max_le ?_ ?_
    · exact le_trans hy1 (max_le b1.2 b2.2)
    · exact le_trans hy3 (max_le b3.2 b4.2)

private lemma sqIv_sound {ulo uhi : ℤ} {u : ℝ}
    (hu : (ulo : ℝ) / (taylorScale : ℝ) ≤ u ∧ u ≤ (uhi : ℝ) / (taylorScale : ℝ)) :
    0 ≤ (sqIv ulo uhi).1 ∧
    ((sqIv ulo uhi).1 : ℝ) / (taylorScale : ℝ) ≤ u ^ 2 ∧
      u ^ 2 ≤ ((sqIv ulo uhi).2 : ℝ) / (taylorScale : ℝ) := by
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hTint : 0 < taylorScale := by rw [taylorScale_def]; omega
  have hsq_eq : u ^ 2 =
      (u * (taylorScale : ℝ)) * (u * (taylorScale : ℝ)) /
        ((taylorScale : ℝ) * (taylorScale : ℝ)) := by
    field_simp [hT.ne']
  dsimp only [sqIv]
  split_ifs with h1 h2
  · have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
    have hu_lo : (ulo : ℝ) ≤ u * (taylorScale : ℝ) := (div_le_iff₀ hT).mp hu.1
    have hu_hi : u * (taylorScale : ℝ) ≤ (uhi : ℝ) := (le_div_iff₀ hT).mp hu.2
    refine ⟨Int.ediv_nonneg (mul_nonneg h1 h1) hTint.le, ?_, ?_⟩
    · refine le_trans (div_le_div_of_nonneg_right (divFloor_le hTint) hT.le) ?_
      rw [div_div, hsq_eq, Int.cast_mul]
      exact div_le_div_of_nonneg_right
        (mul_self_le_mul_self (by exact_mod_cast h1) hu_lo) (by positivity)
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_divCeil hTint) hT.le)
      rw [div_div, hsq_eq, Int.cast_mul]
      exact div_le_div_of_nonneg_right
        (mul_self_le_mul_self (mul_nonneg hu0 hT.le) hu_hi) (by positivity)
  · have hu0 : u ≤ 0 :=
      le_trans hu.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hT.le)
    have hu_lo : (ulo : ℝ) ≤ u * (taylorScale : ℝ) := (div_le_iff₀ hT).mp hu.1
    have hu_hi : u * (taylorScale : ℝ) ≤ (uhi : ℝ) := (le_div_iff₀ hT).mp hu.2
    refine ⟨Int.ediv_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h2) hTint.le, ?_, ?_⟩
    · refine le_trans (div_le_div_of_nonneg_right (divFloor_le hTint) hT.le) ?_
      rw [div_div, hsq_eq]
      have hneg : (-uhi : ℝ) ≤ -(u * (taylorScale : ℝ)) := by linarith
      have hsq_neg : ((-uhi : ℝ)) * ((-uhi : ℝ)) ≤
          (-(u * (taylorScale : ℝ))) * (-(u * (taylorScale : ℝ))) :=
        mul_self_le_mul_self (by exact_mod_cast (by omega : 0 ≤ -uhi)) hneg
      have heq1 : ((-uhi : ℝ)) * ((-uhi : ℝ)) = ((uhi * uhi : ℤ) : ℝ) := by
        rw [Int.cast_mul]; ring
      have heq2 : (-(u * (taylorScale : ℝ))) * (-(u * (taylorScale : ℝ))) =
          (u * (taylorScale : ℝ)) * (u * (taylorScale : ℝ)) := by ring
      rw [heq1, heq2] at hsq_neg
      exact div_le_div_of_nonneg_right hsq_neg (by positivity)
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_divCeil hTint) hT.le)
      rw [div_div, hsq_eq]
      have hneg : -(u * (taylorScale : ℝ)) ≤ (-ulo : ℝ) := by linarith
      have hsq_neg : (-(u * (taylorScale : ℝ))) * (-(u * (taylorScale : ℝ))) ≤
          ((-ulo : ℝ)) * ((-ulo : ℝ)) :=
        mul_self_le_mul_self (by linarith [mul_nonpos_of_nonpos_of_nonneg hu0 hT.le]) hneg
      have heq1 : ((-ulo : ℝ)) * ((-ulo : ℝ)) = ((ulo * ulo : ℤ) : ℝ) := by
        rw [Int.cast_mul]; ring
      have heq2 : (-(u * (taylorScale : ℝ))) * (-(u * (taylorScale : ℝ))) =
          (u * (taylorScale : ℝ)) * (u * (taylorScale : ℝ)) := by ring
      rw [heq1, heq2] at hsq_neg
      exact div_le_div_of_nonneg_right hsq_neg (by positivity)
  · refine ⟨le_rfl, by simp [sq_nonneg u], ?_⟩
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_divCeil hTint) hT.le)
    rw [div_div, hsq_eq]
    have habs : |u * (taylorScale : ℝ)| ≤ ((max (-ulo) uhi : ℤ) : ℝ) := by
      have hu_lo : (ulo : ℝ) ≤ u * (taylorScale : ℝ) := (div_le_iff₀ hT).mp hu.1
      have hu_hi : u * (taylorScale : ℝ) ≤ (uhi : ℝ) := (le_div_iff₀ hT).mp hu.2
      rw [abs_le, Int.cast_max, Int.cast_neg]
      exact ⟨by linarith [le_max_left (-(ulo : ℝ)) (uhi : ℝ)],
        le_trans hu_hi (le_max_right _ _)⟩
    have hsq_abs : (u * (taylorScale : ℝ)) * (u * (taylorScale : ℝ)) ≤
        ((max (-ulo) uhi * max (-ulo) uhi : ℤ) : ℝ) := by
      rw [← abs_mul_abs_self (u * (taylorScale : ℝ)), Int.cast_mul]
      exact mul_self_le_mul_self (abs_nonneg _) habs
    exact div_le_div_of_nonneg_right hsq_abs (by positivity)

private lemma hornerStepPos_bounds {zLo zHi vLo vHi d : ℤ} (hd : 2 ≤ d)
    (hz0 : 0 ≤ zLo) (hzHi0 : 0 ≤ zHi) (hz1 : zHi ≤ taylorScale)
    (hv0 : 0 ≤ vLo) (hv1 : vHi ≤ taylorScale) :
    0 ≤ (hornerStepPos zLo zHi vLo vHi d).1 ∧
      (hornerStepPos zLo zHi vLo vHi d).2 ≤ taylorScale := by
  have hTint : 0 < taylorScale := by rw [taylorScale_def]; omega
  have hdT_pos : 0 < d * taylorScale := by nlinarith
  dsimp only [hornerStepPos, divCeil, divFloor]
  constructor
  · have hprod : zHi * vHi ≤ taylorScale * taylorScale := by
      by_cases hvHi0 : 0 ≤ vHi
      · exact mul_le_mul hz1 hv1 hvHi0 hTint.le
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hzHi0 (by omega)) (by positivity)
    have h1 : (-taylorScale) * (d * taylorScale) ≤ -(zHi * vHi) := by nlinarith
    have h2 : -taylorScale ≤ (-(zHi * vHi)) / (d * taylorScale) :=
      (Int.le_ediv_iff_mul_le hdT_pos).mpr h1
    omega
  · have hprod : 0 ≤ zLo * vLo := mul_nonneg hz0 hv0
    have hq : 0 ≤ (zLo * vLo) / (d * taylorScale) := Int.ediv_nonneg hprod hdT_pos.le
    omega

private lemma hornerStepPos_sound {zLo zHi vLo vHi d : ℤ} (hd : 0 < d)
    (hz0 : 0 ≤ zLo) (hv0 : 0 ≤ vLo) {z v : ℝ}
    (hz : (zLo : ℝ) / (taylorScale : ℝ) ≤ z ∧ z ≤ (zHi : ℝ) / (taylorScale : ℝ))
    (hv : (vLo : ℝ) / (taylorScale : ℝ) ≤ v ∧ v ≤ (vHi : ℝ) / (taylorScale : ℝ)) :
    ((hornerStepPos zLo zHi vLo vHi d).1 : ℝ) / (taylorScale : ℝ) ≤ 1 - z * v / (d : ℝ) ∧
      1 - z * v / (d : ℝ) ≤ ((hornerStepPos zLo zHi vLo vHi d).2 : ℝ) / (taylorScale : ℝ) := by
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hdT_int : 0 < d * taylorScale := by rw [taylorScale_def]; omega
  have hz_nonneg : 0 ≤ z := le_trans (by positivity) hz.1
  have hv_nonneg : 0 ≤ v := le_trans (by positivity) hv.1
  have hzv_lo : ((zLo * vLo : ℤ) : ℝ) / (((d * taylorScale : ℤ) : ℝ) * (taylorScale : ℝ)) ≤
      z * v / (d : ℝ) := by
    have h1 : ((zLo * vLo : ℤ) : ℝ) / (((d * taylorScale : ℤ) : ℝ) * (taylorScale : ℝ)) =
        (((zLo : ℝ) / (taylorScale : ℝ)) * ((vLo : ℝ) / (taylorScale : ℝ))) / (d : ℝ) := by
      push_cast; field_simp [hT.ne', hd_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hz.1 hv.1 (by positivity) hz_nonneg) hd_pos.le
  have hzv_hi : z * v / (d : ℝ) ≤
      ((zHi * vHi : ℤ) : ℝ) / (((d * taylorScale : ℤ) : ℝ) * (taylorScale : ℝ)) := by
    have h1 : ((zHi * vHi : ℤ) : ℝ) / (((d * taylorScale : ℤ) : ℝ) * (taylorScale : ℝ)) =
        (((zHi : ℝ) / (taylorScale : ℝ)) * ((vHi : ℝ) / (taylorScale : ℝ))) / (d : ℝ) := by
      push_cast; field_simp [hT.ne', hd_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right
      (mul_le_mul hz.2 hv.2 hv_nonneg (hz_nonneg.trans hz.2)) hd_pos.le
  dsimp only [hornerStepPos]
  rw [Int.cast_sub, Int.cast_sub, sub_div, sub_div, div_self hT.ne']
  constructor
  · have hceil := div_le_div_of_nonneg_right (@le_divCeil (zHi * vHi) _ hdT_int) hT.le
    rw [div_div] at hceil
    linarith [hzv_hi, hceil]
  · have hfloor := div_le_div_of_nonneg_right (@divFloor_le (zLo * vLo) _ hdT_int) hT.le
    rw [div_div] at hfloor
    linarith [hzv_lo, hfloor]

private lemma iteratedDeriv_cos_zero (k : ℕ) :
    iteratedDeriv k Real.cos 0 =
      if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hk : k = 2 * (2 * (k / 4)) := by omega
    rw [hk, Real.iteratedDeriv_even_cos]; simp [pow_mul]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_right_iff.mpr (fun hn ↦ by omega)]
    have hk : k = 2 * (2 * (k / 4)) + 1 := by omega
    rw [hk, Real.iteratedDeriv_odd_cos]; simp
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hk : k = 2 * (2 * (k / 4) + 1) := by omega
    rw [hk, Real.iteratedDeriv_even_cos]; simp [pow_add, pow_mul]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_right_iff.mpr (fun hn ↦ by omega)]
    have hk : k = 2 * (2 * (k / 4) + 1) + 1 := by omega
    rw [hk, Real.iteratedDeriv_odd_cos]; simp

private lemma iteratedDeriv_sin_zero (k : ℕ) :
    iteratedDeriv k Real.sin 0 =
      if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0 := by
  have hm : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hm with h | h | h | h
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_right_iff.mpr (fun hn ↦ by omega)]
    have hk : k = 2 * (2 * (k / 4)) := by omega
    rw [hk, Real.iteratedDeriv_even_sin]; simp
  · rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hk : k = 2 * (2 * (k / 4)) + 1 := by omega
    rw [hk, Real.iteratedDeriv_odd_sin]; simp [pow_mul]
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_right_iff.mpr (fun hn ↦ by omega)]
    have hk : k = 2 * (2 * (k / 4) + 1) := by omega
    rw [hk, Real.iteratedDeriv_even_sin]; simp
  · rw [ite_eq_right_iff.mpr (fun hn ↦ by omega), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim)]
    have hk : k = 2 * (2 * (k / 4) + 1) + 1 := by omega
    rw [hk, Real.iteratedDeriv_odd_sin]; simp [pow_add, pow_mul]

private lemma abs_cos_sub_taylor15_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 -
      x ^ 14 / 87178291200)| ≤
      2 * x ^ 16 / 20922789888000 := by
  have h := taylor_mean_remainder_bound (f := Real.cos) (a := 0) (b := 1) (C := 1) (x := x)
    (n := 16) (Real.contDiff_cos.contDiffOn) ⟨hx0, hx1⟩ ?_
  · rw [taylor_within_apply, sub_zero] at h
    have hsum : (∑ k ∈ Finset.range 17,
        (((Nat.factorial k : ℝ)⁻¹ * x ^ k) • iteratedDerivWithin k Real.cos (Set.Icc 0 1) 0)) =
        (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
        x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 -
        x ^ 14 / 87178291200) + x ^ 16 / 20922789888000 := by
      simp_rw [Real.iteratedDerivWithin_cos_Icc _ zero_lt_one (Set.left_mem_Icc.mpr zero_le_one),
        iteratedDeriv_cos_zero]
      simp [Finset.sum_range_succ, Nat.factorial]
      ring
    rw [hsum, Real.norm_eq_abs, one_mul] at h
    norm_num [Nat.factorial] at h
    set T14 := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 -
      x ^ 14 / 87178291200
    have htri : |Real.cos x - T14| ≤
        |Real.cos x - (T14 + x ^ 16 / 20922789888000)| +
          |(T14 + x ^ 16 / 20922789888000) - T14| := abs_sub_le _ _ _
    have h16 : |(T14 + x ^ 16 / 20922789888000) - T14| = x ^ 16 / 20922789888000 := by
      rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
    have h17 : x ^ 17 ≤ x ^ 16 := by
      calc x ^ 17 = x ^ 16 * x := by ring
        _ ≤ x ^ 16 * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
        _ = x ^ 16 := mul_one _
    linarith [htri, h, h16, h17]
  · intro y hy
    rw [Real.norm_eq_abs, Real.iteratedDerivWithin_cos_Icc _ zero_lt_one hy]
    exact Real.abs_iteratedDeriv_cos_le_one _ y

private lemma abs_sin_sub_taylor14_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 +
      u ^ 9 / 362880 - u ^ 11 / 39916800 + u ^ 13 / 6227020800)| ≤
      2 * |u| ^ 15 / 1307674368000 := by
  have hpos : ∀ v : ℝ, 0 ≤ v → v ≤ 1 →
      |Real.sin v - (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 +
        v ^ 9 / 362880 - v ^ 11 / 39916800 + v ^ 13 / 6227020800)| ≤
        2 * v ^ 15 / 1307674368000 := by
    intro v hv0 hv1
    have h := taylor_mean_remainder_bound (f := Real.sin) (a := 0) (b := 1) (C := 1) (x := v)
      (n := 15) (Real.contDiff_sin.contDiffOn) ⟨hv0, hv1⟩ ?_
    · rw [taylor_within_apply, sub_zero] at h
      have hsum : (∑ k ∈ Finset.range 16,
          (((Nat.factorial k : ℝ)⁻¹ * v ^ k) • iteratedDerivWithin k Real.sin (Set.Icc 0 1) 0)) =
          (v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 +
          v ^ 9 / 362880 - v ^ 11 / 39916800 + v ^ 13 / 6227020800) -
          v ^ 15 / 1307674368000 := by
        simp_rw [Real.iteratedDerivWithin_sin_Icc _ zero_lt_one (Set.left_mem_Icc.mpr zero_le_one),
          iteratedDeriv_sin_zero]
        simp [Finset.sum_range_succ, Nat.factorial]
        ring
      rw [hsum, Real.norm_eq_abs, one_mul] at h
      norm_num [Nat.factorial] at h
      set T13 := v - v ^ 3 / 6 + v ^ 5 / 120 - v ^ 7 / 5040 +
        v ^ 9 / 362880 - v ^ 11 / 39916800 + v ^ 13 / 6227020800
      have htri : |Real.sin v - T13| ≤
          |Real.sin v - (T13 - v ^ 15 / 1307674368000)| +
            |(T13 - v ^ 15 / 1307674368000) - T13| := abs_sub_le _ _ _
      have h15 : |(T13 - v ^ 15 / 1307674368000) - T13| = v ^ 15 / 1307674368000 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity)]
      have h16 : v ^ 16 ≤ v ^ 15 := by
        calc v ^ 16 = v ^ 15 * v := by ring
          _ ≤ v ^ 15 * 1 := mul_le_mul_of_nonneg_left hv1 (by positivity)
          _ = v ^ 15 := mul_one _
      linarith [htri, h, h15, h16]
    · intro y hy
      rw [Real.norm_eq_abs, Real.iteratedDerivWithin_sin_Icc _ zero_lt_one hy]
      exact Real.abs_iteratedDeriv_sin_le_one _ y
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu ⊢; exact hpos u hu0 hu
  · have hu' : 0 ≤ -u := neg_nonneg.mpr hu0
    have hu1 : -u ≤ 1 := by rwa [abs_of_nonpos hu0] at hu
    have h := hpos (-u) hu' hu1
    rw [Real.sin_neg] at h
    rw [abs_of_nonpos hu0]
    have habs : |-Real.sin u - (-u - (-u) ^ 3 / 6 + (-u) ^ 5 / 120 - (-u) ^ 7 / 5040 +
        (-u) ^ 9 / 362880 - (-u) ^ 11 / 39916800 + (-u) ^ 13 / 6227020800)| =
        |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 +
        u ^ 9 / 362880 - u ^ 11 / 39916800 + u ^ 13 / 6227020800)| := by
      rw [← abs_neg]; congr 1; ring
    rwa [habs] at h

private lemma cosTaylorScaled_sound {zLo zHi : ℤ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ taylorScale)
    (hz : (zLo : ℝ) / (taylorScale : ℝ) ≤ x ^ 2 ∧ x ^ 2 ≤ (zHi : ℝ) / (taylorScale : ℝ)) :
    ((cosTaylorScaled zLo zHi).1 : ℝ) / (taylorScale : ℝ) ≤ Real.cos x ∧
      Real.cos x ≤ ((cosTaylorScaled zLo zHi).2 : ℝ) / (taylorScale : ℝ) := by
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hTint : 0 < taylorScale := by rw [taylorScale_def]; omega
  have hzHi0 : 0 ≤ zHi := by
    by_contra hlt
    have hneg : (zHi : ℝ) / (taylorScale : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast (by omega : zHi < 0)) hT
    linarith [sq_nonneg x, hz.2]
  have h1b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 182) hz0 hzHi0 hz1 hTint.le le_rfl
  have h2b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 132) hz0 hzHi0 hz1 h1b.1 h1b.2
  have h3b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 90) hz0 hzHi0 hz1 h2b.1 h2b.2
  have h4b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 56) hz0 hzHi0 hz1 h3b.1 h3b.2
  have h5b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 30) hz0 hzHi0 hz1 h4b.1 h4b.2
  have h6b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 12) hz0 hzHi0 hz1 h5b.1 h5b.2
  have h0 : (taylorScale : ℝ) / (taylorScale : ℝ) ≤ 1 ∧
      1 ≤ (taylorScale : ℝ) / (taylorScale : ℝ) :=
    ⟨by rw [div_self hT.ne'], by rw [div_self hT.ne']⟩
  have h1 := hornerStepPos_sound (by omega : (0 : ℤ) < 182) hz0 hTint.le hz h0
  have h2 := hornerStepPos_sound (by omega : (0 : ℤ) < 132) hz0 h1b.1 hz h1
  have h3 := hornerStepPos_sound (by omega : (0 : ℤ) < 90) hz0 h2b.1 hz h2
  have h4 := hornerStepPos_sound (by omega : (0 : ℤ) < 56) hz0 h3b.1 hz h3
  have h5 := hornerStepPos_sound (by omega : (0 : ℤ) < 30) hz0 h4b.1 hz h4
  have h6 := hornerStepPos_sound (by omega : (0 : ℤ) < 12) hz0 h5b.1 hz h5
  have h7 := hornerStepPos_sound (by omega : (0 : ℤ) < 2) hz0 h6b.1 hz h6
  have hpoly : 1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 * (1 - x ^ 2 *
      (1 - x ^ 2 * (1 - x ^ 2 * 1 / 182) / 132) / 90) / 56) / 30) / 12) / 2 =
      1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 +
      x ^ 8 / 40320 - x ^ 10 / 3628800 + x ^ 12 / 479001600 -
      x ^ 14 / 87178291200 := by ring
  have hrem := abs_le.mp (abs_cos_sub_taylor15_le hx0 hx1)
  have hx16 : 2 * x ^ 16 / 20922789888000 ≤ 956 / (taylorScale : ℝ) := by
    have hp : 2 * x ^ 16 ≤ 2 := by linarith [pow_le_one₀ (n := 16) hx0 hx1]
    calc 2 * x ^ 16 / 20922789888000 ≤ 2 / 20922789888000 := by linarith
      _ ≤ 956 / (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  dsimp only [cosTaylorScaled]
  rw [Int.cast_sub, Int.cast_add, sub_div, add_div]
  push_cast at hpoly ⊢
  constructor <;> linarith [h7.1, h7.2, hrem.1, hrem.2, hpoly, hx16]

private lemma sinPolyScaled_sound {zLo zHi : ℤ} {u : ℝ}
    (hz0 : 0 ≤ zLo) (hz1 : zHi ≤ taylorScale)
    (hz : (zLo : ℝ) / (taylorScale : ℝ) ≤ u ^ 2 ∧ u ^ 2 ≤ (zHi : ℝ) / (taylorScale : ℝ)) :
    0 ≤ (sinPolyScaled zLo zHi).1 ∧
    ((sinPolyScaled zLo zHi).1 : ℝ) / (taylorScale : ℝ) ≤
      1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 +
      u ^ 8 / 362880 - u ^ 10 / 39916800 + u ^ 12 / 6227020800 ∧
    1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 +
      u ^ 8 / 362880 - u ^ 10 / 39916800 + u ^ 12 / 6227020800 ≤
      ((sinPolyScaled zLo zHi).2 : ℝ) / (taylorScale : ℝ) := by
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hTint : 0 < taylorScale := by rw [taylorScale_def]; omega
  have hzHi0 : 0 ≤ zHi := by
    by_contra hlt
    have hneg : (zHi : ℝ) / (taylorScale : ℝ) < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast (by omega : zHi < 0)) hT
    linarith [sq_nonneg u, hz.2]
  have h1b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 156) hz0 hzHi0 hz1 hTint.le le_rfl
  have h2b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 110) hz0 hzHi0 hz1 h1b.1 h1b.2
  have h3b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 72) hz0 hzHi0 hz1 h2b.1 h2b.2
  have h4b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 42) hz0 hzHi0 hz1 h3b.1 h3b.2
  have h5b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 20) hz0 hzHi0 hz1 h4b.1 h4b.2
  have h6b := hornerStepPos_bounds (by omega : (2 : ℤ) ≤ 6) hz0 hzHi0 hz1 h5b.1 h5b.2
  have h0 : (taylorScale : ℝ) / (taylorScale : ℝ) ≤ 1 ∧
      1 ≤ (taylorScale : ℝ) / (taylorScale : ℝ) :=
    ⟨by rw [div_self hT.ne'], by rw [div_self hT.ne']⟩
  have h1 := hornerStepPos_sound (by omega : (0 : ℤ) < 156) hz0 hTint.le hz h0
  have h2 := hornerStepPos_sound (by omega : (0 : ℤ) < 110) hz0 h1b.1 hz h1
  have h3 := hornerStepPos_sound (by omega : (0 : ℤ) < 72) hz0 h2b.1 hz h2
  have h4 := hornerStepPos_sound (by omega : (0 : ℤ) < 42) hz0 h3b.1 hz h3
  have h5 := hornerStepPos_sound (by omega : (0 : ℤ) < 20) hz0 h4b.1 hz h4
  have h6 := hornerStepPos_sound (by omega : (0 : ℤ) < 6) hz0 h5b.1 hz h5
  have hpoly : 1 - u ^ 2 * (1 - u ^ 2 * (1 - u ^ 2 * (1 - u ^ 2 *
      (1 - u ^ 2 * (1 - u ^ 2 * 1 / 156) / 110) / 72) / 42) / 20) / 6 =
      1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 +
      u ^ 8 / 362880 - u ^ 10 / 39916800 + u ^ 12 / 6227020800 := by ring
  dsimp only [sinPolyScaled]
  refine ⟨h6b.1, ?_, ?_⟩ <;> linarith [h6.1, h6.2, hpoly]

/-- Analytic soundness of `cosBoundsScaled` across $[0, 3.14]$. -/
theorem cosBoundsScaled_sound {p : ℤ} (hp0 : 0 ≤ p) (hp1 : p ≤ 3140000000) :
    ((cosBoundsScaled p).1 : ℝ) / (taylorScale : ℝ) ≤
      Real.cos ((p : ℝ) / (angleScale : ℝ)) ∧
    Real.cos ((p : ℝ) / (angleScale : ℝ)) ≤
      ((cosBoundsScaled p).2 : ℝ) / (taylorScale : ℝ) := by
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hTint : 0 < taylorScale := by rw [taylorScale_def]; omega
  have hQ : (0 : ℝ) < (angleScale : ℝ) := by rw [angleScale_def]; norm_num
  have hpi_lo : (piLo : ℝ) / (taylorScale : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hT]; dsimp [piLo]; rw [taylorScale_def]; push_cast
    linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (piHi : ℝ) / (taylorScale : ℝ) := by
    rw [lt_div_iff₀ hT]; dsimp [piHi]; rw [taylorScale_def]; push_cast
    linarith [Real.pi_lt_d20]
  have hp_scaled : (p : ℝ) / (angleScale : ℝ) =
      ((p * (taylorScale / angleScale) : ℤ) : ℝ) / (taylorScale : ℝ) := by
    rw [taylorScale_def, angleScale_def]; push_cast; field_simp; ring
  dsimp only [cosBoundsScaled]
  split_ifs with h1 h2
  · have hx0 : 0 ≤ (p : ℝ) / (angleScale : ℝ) := div_nonneg (by exact_mod_cast hp0) hQ.le
    have hx1 : (p : ℝ) / (angleScale : ℝ) ≤ 1 := by
      rw [div_le_one hQ]; exact_mod_cast h1
    have hxq : (((p * (taylorScale / angleScale) : ℤ) : ℝ) / (taylorScale : ℝ)) ≤
        (p : ℝ) / (angleScale : ℝ) ∧
        (p : ℝ) / (angleScale : ℝ) ≤
        (((p * (taylorScale / angleScale) : ℤ) : ℝ) / (taylorScale : ℝ)) :=
      ⟨le_of_eq hp_scaled.symm, le_of_eq hp_scaled⟩
    obtain ⟨hz0, hz_lo, hz_hi⟩ := sqIv_sound hxq
    have hz1 : (sqIv (p * (taylorScale / angleScale)) (p * (taylorScale / angleScale))).2 ≤
        taylorScale := by
      dsimp only [sqIv, divCeil]
      have hnn : 0 ≤ p * (taylorScale / angleScale) := by
        rw [taylorScale_def, angleScale_def]; omega
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hnn).elim)]
      rw [angleScale_def] at h1
      have hsq : p * (taylorScale / angleScale) * (p * (taylorScale / angleScale)) ≤
          taylorScale * taylorScale := by
        rw [taylorScale_def, angleScale_def]; norm_num; nlinarith
      have hq : -taylorScale ≤
          (-(p * (taylorScale / angleScale) * (p * (taylorScale / angleScale)))) / taylorScale := by
        rw [Int.le_ediv_iff_mul_le hTint]; linarith
      omega
    exact cosTaylorScaled_sound hx0 hx1 hz0 hz1 ⟨hz_lo, hz_hi⟩
  · set u : ℝ := (p : ℝ) / (angleScale : ℝ) - Real.pi / 2
    set uLo : ℤ := p * (taylorScale / angleScale) - piHalfHi
    set uHi : ℤ := p * (taylorScale / angleScale) - piHalfLo
    have hu_bounds : (uLo : ℝ) / (taylorScale : ℝ) ≤ u ∧ u ≤ (uHi : ℝ) / (taylorScale : ℝ) := by
      dsimp only [u, uLo, uHi, piHalfLo, piHalfHi]
      rw [hp_scaled, Int.cast_sub, Int.cast_sub, sub_div, sub_div]
      have hph_lo : (15707963267948966 : ℝ) / (taylorScale : ℝ) ≤ Real.pi / 2 := by
        rw [div_le_div_iff₀ hT (by norm_num), taylorScale_def]; push_cast
        linarith [Real.pi_gt_d20]
      have hph_hi : Real.pi / 2 ≤ (15707963267948967 : ℝ) / (taylorScale : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hT, taylorScale_def]; push_cast
        linarith [Real.pi_lt_d20]
      constructor <;> linarith
    have hu_abs : |u| ≤ 1 := by
      rw [abs_le]
      rw [angleScale_def] at h1
      have hlo : (-1 : ℝ) ≤ (uLo : ℝ) / (taylorScale : ℝ) := by
        rw [le_div_iff₀ hT]; dsimp [uLo, piHalfHi]; rw [taylorScale_def, angleScale_def]
        push_cast; linarith [show (-10000000000000000 : ℝ) ≤
          (p : ℝ) * 10000000 - 15707963267948967 by exact_mod_cast (by omega :
            -10000000000000000 ≤ p * 10000000 - 15707963267948967)]
      have hhi : (uHi : ℝ) / (taylorScale : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hT]; dsimp [uHi, piHalfLo]; rw [taylorScale_def, angleScale_def]
        push_cast; linarith [show (p : ℝ) * 10000000 - 15707963267948966 ≤
          10000000000000000 by exact_mod_cast (by omega :
            p * 10000000 - 15707963267948966 ≤ 10000000000000000)]
      exact ⟨le_trans hlo hu_bounds.1, le_trans hu_bounds.2 hhi⟩
    obtain ⟨hz0, hz_lo, hz_hi⟩ := sqIv_sound hu_bounds
    have hz1 : (sqIv uLo uHi).2 ≤ taylorScale := by
      rw [angleScale_def] at h1
      have hub : -taylorScale ≤ uLo ∧ uLo ≤ uHi ∧ uHi ≤ taylorScale := by
        dsimp only [uLo, uHi, piHalfLo, piHalfHi]
        rw [taylorScale_def, angleScale_def]; omega
      dsimp only [sqIv, divCeil]
      split_ifs with ha hb
      · have hsq : uHi * uHi ≤ taylorScale * taylorScale := by nlinarith
        have hq : -taylorScale ≤ (-(uHi * uHi)) / taylorScale := by
          rw [Int.le_ediv_iff_mul_le hTint]; linarith
        omega
      · have hsq : uLo * uLo ≤ taylorScale * taylorScale := by nlinarith
        have hq : -taylorScale ≤ (-(uLo * uLo)) / taylorScale := by
          rw [Int.le_ediv_iff_mul_le hTint]; linarith
        omega
      · have ha_le : max (-uLo) uHi ≤ taylorScale := max_le (by omega) hub.2.2
        have ha_nn : 0 ≤ max (-uLo) uHi := le_max_of_le_left (by omega)
        have hsq : max (-uLo) uHi * max (-uLo) uHi ≤ taylorScale * taylorScale :=
          mul_self_le_mul_self ha_nn ha_le
        have hq : -taylorScale ≤ (-(max (-uLo) uHi * max (-uLo) uHi)) / taylorScale := by
          rw [Int.le_ediv_iff_mul_le hTint]; linarith
        omega
    obtain ⟨_, hp_lo, hp_hi⟩ := sinPolyScaled_sound hz0 hz1 ⟨hz_lo, hz_hi⟩
    set P : ℝ := 1 - u ^ 2 / 6 + u ^ 4 / 120 - u ^ 6 / 5040 +
      u ^ 8 / 362880 - u ^ 10 / 39916800 + u ^ 12 / 6227020800
    have hmul := mulIv_sound
      ⟨(div_le_iff₀ hT).mp hu_bounds.1, (le_div_iff₀ hT).mp hu_bounds.2⟩
      ⟨(div_le_iff₀ hT).mp hp_lo, (le_div_iff₀ hT).mp hp_hi⟩
    have hup_eq : u * P = u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 +
      u ^ 9 / 362880 - u ^ 11 / 39916800 + u ^ 13 / 6227020800 := by dsimp [P]; ring
    have hrem := abs_le.mp (abs_sin_sub_taylor14_le hu_abs)
    have hu15 : 2 * |u| ^ 15 / 1307674368000 ≤ 15295 / (taylorScale : ℝ) := by
      have hp : 2 * |u| ^ 15 ≤ 2 := by linarith [pow_le_one₀ (n := 15) (abs_nonneg u) hu_abs]
      calc 2 * |u| ^ 15 / 1307674368000 ≤ 2 / 1307674368000 := by linarith
        _ ≤ 15295 / (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
    have hcos_eq : Real.cos ((p : ℝ) / (angleScale : ℝ)) = -Real.sin u := by
      have heq : (p : ℝ) / (angleScale : ℝ) = u + Real.pi / 2 := by dsimp [u]; ring
      rw [heq, Real.cos_add_pi_div_two]
    set prod := mulIv uLo uHi
      (sinPolyScaled (sqIv uLo uHi).1 (sqIv uLo uHi).2).1
      (sinPolyScaled (sqIv uLo uHi).1 (sqIv uLo uHi).2).2
    have hprod_lo : ((divFloor prod.1 taylorScale : ℤ) : ℝ) / (taylorScale : ℝ) ≤ u * P := by
      refine le_trans (div_le_div_of_nonneg_right (divFloor_le hTint) hT.le) ?_
      rw [div_div, ← sq, div_le_iff₀ (by positivity)]
      calc (prod.1 : ℝ) ≤ (u * (taylorScale : ℝ)) * (P * (taylorScale : ℝ)) := hmul.1
        _ = u * P * (taylorScale : ℝ) ^ 2 := by ring
    have hprod_hi : u * P ≤ ((divCeil prod.2 taylorScale : ℤ) : ℝ) / (taylorScale : ℝ) := by
      refine le_trans ?_ (div_le_div_of_nonneg_right (le_divCeil hTint) hT.le)
      rw [div_div, ← sq, le_div_iff₀ (by positivity)]
      calc u * P * (taylorScale : ℝ) ^ 2 = (u * (taylorScale : ℝ)) * (P * (taylorScale : ℝ)) :=
            by ring
        _ ≤ (prod.2 : ℝ) := hmul.2
    rw [hcos_eq, Int.cast_neg, Int.cast_neg, neg_div, neg_div]
    rw [Int.cast_sub, Int.cast_add, sub_div, add_div]
    push_cast at hup_eq ⊢
    constructor <;> linarith [hprod_lo, hprod_hi, hrem.1, hrem.2, hup_eq, hu15]
  · set x : ℝ := Real.pi - (p : ℝ) / (angleScale : ℝ)
    set xLo : ℤ := piLo - p * (taylorScale / angleScale)
    set xHi : ℤ := piHi - p * (taylorScale / angleScale)
    have hx_bounds : (xLo : ℝ) / (taylorScale : ℝ) ≤ x ∧ x ≤ (xHi : ℝ) / (taylorScale : ℝ) := by
      dsimp only [x, xLo, xHi]
      rw [hp_scaled, Int.cast_sub, Int.cast_sub, sub_div, sub_div]
      constructor <;> linarith
    have hx0 : 0 ≤ x := by
      have h0 : (0 : ℝ) ≤ (xLo : ℝ) / (taylorScale : ℝ) := by
        rw [le_div_iff₀ hT]; dsimp [xLo, piLo]; rw [taylorScale_def, angleScale_def]
        exact_mod_cast (by omega : 0 ≤ 31415926535897932 - p * 10000000)
      exact le_trans h0 hx_bounds.1
    have hx1 : x ≤ 1 := by
      have h1' : (xHi : ℝ) / (taylorScale : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hT]; dsimp [xHi, piHi]; rw [taylorScale_def, angleScale_def]
        exact_mod_cast (by omega : 31415926535897933 - p * 10000000 ≤ 10000000000000000)
      exact le_trans hx_bounds.2 h1'
    obtain ⟨hz0, hz_lo, hz_hi⟩ := sqIv_sound hx_bounds
    have hz1 : (sqIv xLo xHi).2 ≤ taylorScale := by
      have hxb : 0 ≤ xLo ∧ xLo ≤ xHi ∧ xHi ≤ taylorScale := by
        dsimp only [xLo, xHi, piLo, piHi]
        rw [taylorScale_def, angleScale_def]; omega
      dsimp only [sqIv, divCeil]
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hxb.1).elim)]
      have hsq : xHi * xHi ≤ taylorScale * taylorScale := by nlinarith
      have hq : -taylorScale ≤ (-(xHi * xHi)) / taylorScale := by
        rw [Int.le_ediv_iff_mul_le hTint]; linarith
      omega
    obtain ⟨hc_lo, hc_hi⟩ := cosTaylorScaled_sound hx0 hx1 hz0 hz1 ⟨hz_lo, hz_hi⟩
    have hcos_eq : Real.cos ((p : ℝ) / (angleScale : ℝ)) = -Real.cos x := by
      have heq : (p : ℝ) / (angleScale : ℝ) = Real.pi - x := by dsimp [x]; ring
      rw [heq, Real.cos_pi_sub]
    rw [hcos_eq, Int.cast_neg, Int.cast_neg, neg_div, neg_div]
    exact ⟨neg_le_neg hc_hi, neg_le_neg hc_lo⟩

/-- Lower bound on $\arccos(-a / (2 S))$ from an integer-certified cosine lower bound. -/
theorem arccos_lower_of_cos_ge {p a : ℤ} (hp0 : 0 ≤ p) (hp1 : p ≤ 3140000000)
    (hcos : -a * taylorScale ≤ 2 * gridScale * (cosBoundsScaled p).1) :
    (p : ℝ) / (angleScale : ℝ) ≤ Real.arccos (-(a : ℝ) / (2 * (gridScale : ℝ))) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hQ : (0 : ℝ) < (angleScale : ℝ) := by rw [angleScale_def]; norm_num
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hp_lo : 0 ≤ (p : ℝ) / (angleScale : ℝ) := div_nonneg (by exact_mod_cast hp0) hQ.le
  have hp_hi : (p : ℝ) / (angleScale : ℝ) ≤ Real.pi := by
    have h1 : (p : ℝ) / (angleScale : ℝ) ≤ 314 / 100 := by
      rw [div_le_div_iff₀ hQ (by norm_num), angleScale_def]
      exact_mod_cast (by omega : p * 100 ≤ 314 * 1000000000)
    linarith [Real.pi_gt_d2]
  have hcos_ge : -(a : ℝ) / (2 * (gridScale : ℝ)) ≤ Real.cos ((p : ℝ) / (angleScale : ℝ)) := by
    have h1 : -(a : ℝ) / (2 * (gridScale : ℝ)) ≤
        ((cosBoundsScaled p).1 : ℝ) / (taylorScale : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hT]
      have h' : ((-a * taylorScale : ℤ) : ℝ) ≤
          ((2 * gridScale * (cosBoundsScaled p).1 : ℤ) : ℝ) := by exact_mod_cast hcos
      push_cast at h'; linarith
    exact le_trans h1 (cosBoundsScaled_sound hp0 hp1).1
  rw [← Real.arccos_cos hp_lo hp_hi]
  exact Real.arccos_le_arccos hcos_ge

/-- Upper bound on $\arccos(-a / (2 S))$ from an integer-certified cosine upper bound. -/
theorem arccos_upper_of_cos_le {p a : ℤ} (hp0 : 0 ≤ p) (hp1 : p ≤ 3140000000)
    (hcos : 2 * gridScale * (cosBoundsScaled p).2 ≤ -a * taylorScale) :
    Real.arccos (-(a : ℝ) / (2 * (gridScale : ℝ))) ≤ (p : ℝ) / (angleScale : ℝ) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hQ : (0 : ℝ) < (angleScale : ℝ) := by rw [angleScale_def]; norm_num
  have hT : (0 : ℝ) < (taylorScale : ℝ) := by rw [taylorScale_def]; norm_num
  have hp_lo : 0 ≤ (p : ℝ) / (angleScale : ℝ) := div_nonneg (by exact_mod_cast hp0) hQ.le
  have hp_hi : (p : ℝ) / (angleScale : ℝ) ≤ Real.pi := by
    have h1 : (p : ℝ) / (angleScale : ℝ) ≤ 314 / 100 := by
      rw [div_le_div_iff₀ hQ (by norm_num), angleScale_def]
      exact_mod_cast (by omega : p * 100 ≤ 314 * 1000000000)
    linarith [Real.pi_gt_d2]
  have hcos_le : Real.cos ((p : ℝ) / (angleScale : ℝ)) ≤ -(a : ℝ) / (2 * (gridScale : ℝ)) := by
    have h1 : ((cosBoundsScaled p).2 : ℝ) / (taylorScale : ℝ) ≤
        -(a : ℝ) / (2 * (gridScale : ℝ)) := by
      rw [div_le_div_iff₀ hT (by positivity)]
      have h' : ((2 * gridScale * (cosBoundsScaled p).2 : ℤ) : ℝ) ≤
          ((-a * taylorScale : ℤ) : ℝ) := by exact_mod_cast hcos
      push_cast at h'; linarith
    exact le_trans (cosBoundsScaled_sound hp0 hp1).2 h1
  rw [← Real.arccos_cos hp_lo hp_hi]
  exact Real.arccos_le_arccos hcos_le

/-- Soundness of integer-squared lower and upper bounds on $\sqrt{4 - (a/S)^2}$. -/
theorem sqrt_four_sub_bounds {sLo sHi a : ℤ} (hs0 : 0 ≤ sLo) (hs1 : sLo ≤ sHi)
    (hlo : sLo ^ 2 * gridScale ^ 2 ≤ (4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2)
    (hhi : (4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2 ≤ sHi ^ 2 * gridScale ^ 2) :
    (sLo : ℝ) / (angleScale : ℝ) ≤ Real.sqrt (4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2) ∧
      Real.sqrt (4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2) ≤ (sHi : ℝ) / (angleScale : ℝ) := by
  have hS : (0 : ℝ) < (gridScale : ℝ) := by rw [gridScale_def]; norm_num
  have hQ : (0 : ℝ) < (angleScale : ℝ) := by rw [angleScale_def]; norm_num
  have hlo_real : ((sLo : ℝ) / (angleScale : ℝ)) ^ 2 ≤ 4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, le_sub_iff_add_le, div_add_div _ _ (by positivity) (by positivity),
      div_le_iff₀ (by positivity)]
    have h' : ((sLo ^ 2 * gridScale ^ 2 : ℤ) : ℝ) ≤
        (((4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2 : ℤ) : ℝ) := by exact_mod_cast hlo
    push_cast at h'; linarith
  have hhi_real : 4 - ((a : ℝ) / (gridScale : ℝ)) ^ 2 ≤ ((sHi : ℝ) / (angleScale : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, sub_le_iff_le_add, div_add_div _ _ (by positivity) (by positivity),
      le_div_iff₀ (by positivity)]
    have h' : (((4 * gridScale ^ 2 - a ^ 2) * angleScale ^ 2 : ℤ) : ℝ) ≤
        ((sHi ^ 2 * gridScale ^ 2 : ℤ) : ℝ) := by exact_mod_cast hhi
    push_cast at h'; linarith
  constructor
  · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast hs0) hQ.le)]
    exact Real.sqrt_le_sqrt hlo_real
  · rw [← Real.sqrt_sq (div_nonneg (by exact_mod_cast (hs0.trans hs1)) hQ.le)]
    exact Real.sqrt_le_sqrt hhi_real

end SoundnessLemmas

end Papers.arxiv_2206_06675
