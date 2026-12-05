module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Beiner, Nancy Mae Eagles, William
   Verreault, Runyue Wang, "A counterexample to symmetry of $L^p$ norms of eigenfunctions",
   arXiv:2208.14880 (v1), https://arxiv.org/abs/2208.14880. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2208_14880.TrigIntervalArith

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified 49-Node Darboux Quadrature for Reduced 1D Torus Moments

Builds on the Taylor polynomial enclosures and `ScaledInterval` fixed-point interval arithmetic
at scale `quadScale = 100000` in `Papers.arxiv_2208_14880.TrigIntervalArith` to certify the
49-node quadrature partition `Papers.arxiv_2208_14880.quadNodes` via pure kernel `decide` and
deduce positivity and sharp upper bounds on all five reduced 1D moment ratios ($p = 0, \dots, 4$)
for the 3-torus eigenfunction counterexample (standard Lean axioms).

## Main declarations

- `Papers.arxiv_2208_14880.QuadNode`, `Papers.arxiv_2208_14880.checkQuadNode`,
  `Papers.arxiv_2208_14880.quadFpIv`, `Papers.arxiv_2208_14880.quadFmIv`,
  `Papers.arxiv_2208_14880.checkQuadNode_sound`
- `Papers.arxiv_2208_14880.quadNodes`, `Papers.arxiv_2208_14880.nodesChainOk`,
  `Papers.arxiv_2208_14880.quadFpSumIv`, `Papers.arxiv_2208_14880.quadFmSumIv`,
  `Papers.arxiv_2208_14880.checkQuadPartition`,
  `Papers.arxiv_2208_14880.checkQuadPartition_quadNodes`
- `Papers.arxiv_2208_14880.quad_moment_bounds`

## Source correspondence

- `main.tex`:
  certified 1D integral moment-ratio estimates replacing floating-point 3D Riemann sums with
  pure-Lean Taylor enclosures and monotone/antitone Darboux quadrature on a 49-node partition.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14880

/-! ### Node Validator, 49-Node Table, and Soundness -/

/-- Certified quadrature node carrying fixed-point enclosures at scale `quadScale = 100000` for
`s = sin(π v)`, `θ = arccos((1 - 2s²) / (2s))`, and `sin θ`. -/
@[ext]
structure QuadNode where
  /-- Rational coordinate numerator `v = vNum / vDen`. -/
  vNum : ℤ
  /-- Rational coordinate denominator `vDen > 0`. -/
  vDen : ℤ
  /-- Scaled lower bound on `sin(π v)`. -/
  sLo : ℤ
  /-- Scaled upper bound on `sin(π v)`. -/
  sHi : ℤ
  /-- Scaled lower bound on `θ = arccos(b / a)`. -/
  thLo : ℤ
  /-- Scaled upper bound on `θ = arccos(b / a)`. -/
  thHi : ℤ
  /-- Scaled lower bound on `sin θ`. -/
  sinThLo : ℤ
  /-- Scaled upper bound on `sin θ`. -/
  sinThHi : ℤ
  deriving DecidableEq, Repr

/-- Decidable certificate checker verifying all trigonometric enclosures at node `r`. -/
@[expose] def checkQuadNode (r : QuadNode) : Bool :=
  let baseOk :=
    0 < r.vNum && 0 < r.vDen && 2 * r.vNum ≤ r.vDen &&
    0 ≤ r.sLo && r.sLo ≤ r.sHi && r.sHi ≤ quadScale &&
    0 ≤ r.thLo && r.thLo ≤ r.thHi && r.thHi ≤ 210000 &&
    0 ≤ r.sinThLo && r.sinThLo ≤ r.sinThHi && r.sinThHi ≤ quadScale
  let sBoundsOk :=
    if 4 * r.vNum ≤ r.vDen then
      let xLo :=
        ScaledInterval.floorDiv (3141592 * r.vNum * quadScale) (1000000 * r.vDen).toNat
      let xHi :=
        ScaledInterval.ceilDiv (3141593 * r.vNum * quadScale) (1000000 * r.vDen).toNat
      0 ≤ xLo && xHi ≤ 157000 &&
        r.sLo ≤ (ivSinT7 ⟨xLo, xLo⟩).lo && (ivSinT9 ⟨xHi, xHi⟩).hi ≤ r.sHi
    else
      let wNum := r.vDen - 2 * r.vNum; let wDen := 2 * r.vDen
      let wLo := ScaledInterval.floorDiv (3141592 * wNum * quadScale) (1000000 * wDen).toNat
      let wHi := ScaledInterval.ceilDiv (3141593 * wNum * quadScale) (1000000 * wDen).toNat
      0 ≤ wLo && wHi ≤ 210000 &&
        r.sLo ≤ (ivCosT6 ⟨wHi, wHi⟩).lo && (ivCosT8 ⟨wLo, wLo⟩).hi ≤ r.sHi
  let sIv : ScaledInterval := ⟨r.sLo, r.sHi⟩
  let aIv := scaledScalePos 2 1 sIv
  let bIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub
    (scaledScalePos 2 1 (sIv.sq quadScale))
  let thBoundsOk :=
    if aIv.hi ≤ bIv.lo then r.thLo == 0 && r.thHi == 0 && r.sinThLo == 0 && r.sinThHi == 0
    else
      let c0Iv := scaledDivPos bIv aIv
      let oneSubC0SqIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub (c0Iv.sq quadScale)
      0 < aIv.lo && bIv.hi < aIv.lo && -(quadScale : ℤ) ≤ c0Iv.lo &&
        c0Iv.hi < (quadScale : ℤ) &&
        (ivCosT12 ⟨r.thHi, r.thHi⟩).hi ≤ c0Iv.lo &&
        c0Iv.hi ≤ (ivCosT14 ⟨r.thLo, r.thLo⟩).lo &&
        r.sinThLo * r.sinThLo ≤ oneSubC0SqIv.lo * (quadScale : ℤ) &&
        (r.sinThHi == (quadScale : ℤ) ||
          oneSubC0SqIv.hi * (quadScale : ℤ) ≤ r.sinThHi * r.sinThHi)
  baseOk && sBoundsOk && thBoundsOk

/-- Interval evaluator for `Papers.arxiv_2208_14880.quadFp p` at node `r`. -/
@[expose] def quadFpIv (p : ℕ) (r : QuadNode) : ScaledInterval :=
  let sIv : ScaledInterval := ⟨r.sLo, r.sHi⟩
  let aIv := scaledScalePos 2 1 sIv
  let bIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub
    (scaledScalePos 2 1 (sIv.sq quadScale))
  if aIv.hi ≤ bIv.lo then (⟨0, 0⟩ : ScaledInterval)
  else scaledDivPos
    (((quadPIv p aIv bIv).mul quadScale ⟨r.thLo, r.thHi⟩).add
      ((quadQIv p aIv bIv).mul quadScale ⟨r.sinThLo, r.sinThHi⟩))
    piIv

/-- Interval evaluator for `Papers.arxiv_2208_14880.quadFm p` at node `r`. -/
@[expose] def quadFmIv (p : ℕ) (r : QuadNode) : ScaledInterval :=
  let sIv : ScaledInterval := ⟨r.sLo, r.sHi⟩
  let aIv := scaledScalePos 2 1 sIv
  let bIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub
    (scaledScalePos 2 1 (sIv.sq quadScale))
  if p % 2 == 0 then (quadPIv p aIv bIv).sub (quadFpIv p r)
  else (quadFpIv p r).sub (quadPIv p aIv bIv)

private lemma pi_mul_rat_bounds {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) :
    (ScaledInterval.floorDiv (3141592 * n * quadScale) (1000000 * d).toNat : ℝ) / 100000 ≤
      Real.pi * ((n : ℝ) / d) ∧
    Real.pi * ((n : ℝ) / d) ≤
      (ScaledInterval.ceilDiv (3141593 * n * quadScale) (1000000 * d).toNat : ℝ) / 100000 := by
  have hd' : (0 : ℝ) < (d : ℝ) := Int.cast_pos.2 hd
  have hn' : (0 : ℝ) ≤ (n : ℝ) := Int.cast_nonneg hn
  have hdenPos : 0 < (1000000 * d).toNat := by omega
  have hdenCast : ((1000000 * d).toNat : ℝ) = (1000000 * d : ℤ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hpiLo : (3141592 : ℝ) / 1000000 < Real.pi := by linarith [Real.pi_gt_d6]
  have hpiHi : Real.pi < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  constructor
  · have hfd' :
        (ScaledInterval.floorDiv (3141592 * n * quadScale) (1000000 * d).toNat : ℝ) ≤
          (3141592 : ℝ) * n * 100000 / (1000000 * d) := by
      have h := ScaledInterval.floorDiv_le_div (a := 3141592 * n * quadScale) hdenPos
      rw [hdenCast] at h
      simpa [quadScale_def] using h
    have heq : ((3141592 : ℝ) * n * 100000 / (1000000 * d)) / 100000 =
        ((3141592 : ℝ) / 1000000) * ((n : ℝ) / d) := by field_simp
    exact (show (ScaledInterval.floorDiv
          (3141592 * n * quadScale) (1000000 * d).toNat : ℝ) / 100000 ≤
        ((3141592 : ℝ) / 1000000) * ((n : ℝ) / d) by linarith).trans
      (mul_le_mul_of_nonneg_right hpiLo.le (div_nonneg hn' hd'.le))
  · have hcd' : (3141593 : ℝ) * n * 100000 / (1000000 * d) ≤
        (ScaledInterval.ceilDiv (3141593 * n * quadScale) (1000000 * d).toNat : ℝ) := by
      have h := ScaledInterval.div_le_ceilDiv (a := 3141593 * n * quadScale) hdenPos
      rw [hdenCast] at h
      simpa [quadScale_def] using h
    have heq : ((3141593 : ℝ) * n * 100000 / (1000000 * d)) / 100000 =
        ((3141593 : ℝ) / 1000000) * ((n : ℝ) / d) := by field_simp
    exact (mul_le_mul_of_nonneg_right hpiHi.le (div_nonneg hn' hd'.le)).trans (by linarith)

private lemma sin_enclosure_of_checkQuadNode {r : QuadNode} (h : checkQuadNode r = true) :
    (ScaledInterval.mk r.sLo r.sHi).mem quadScale
      (Real.sin (Real.pi * ((r.vNum : ℝ) / r.vDen))) := by
  simp only [checkQuadNode, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hBase, hs⟩, _⟩
  rcases hBase with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvNum, hvDen⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rw [ScaledInterval.mem_mk, quadScale_def]
  norm_num only
  by_cases hq : 4 * r.vNum ≤ r.vDen
  · simp only [hq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨hxLo0, hxHiLe⟩, hsLo⟩, hsHi⟩
    let xLo := ScaledInterval.floorDiv (3141592 * r.vNum * quadScale) (1000000 * r.vDen).toNat
    let xHi := ScaledInterval.ceilDiv (3141593 * r.vNum * quadScale) (1000000 * r.vDen).toNat
    obtain ⟨hxLo_le, hxHi_ge⟩ := pi_mul_rat_bounds hvNum.le hvDen
    have hxLo_nn : 0 ≤ (xLo : ℝ) / 100000 := div_nonneg (Int.cast_nonneg hxLo0) (by norm_num)
    have hxHi_nn : 0 ≤ (xHi : ℝ) / 100000 := hxLo_nn.trans (hxLo_le.trans hxHi_ge)
    have hxHi_le : (xHi : ℝ) ≤ 157000 := Int.cast_le.2 hxHiLe
    have hxHi_pi2 : (xHi : ℝ) / 100000 ≤ Real.pi / 2 := by linarith [Real.pi_gt_d2]
    have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hxLo_nn]) (hxHi_ge.trans hxHi_pi2) hxLo_le
    have hsin_hi := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hxLo_nn, hxLo_le]) hxHi_pi2 hxHi_ge
    have hx_le : xLo ≤ xHi := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 100000)).1
        (hxLo_le.trans hxHi_ge)
    have hT7 := (ivSinT7_mem (mem_quadPoint xLo)).1
    have hT9 := (ivSinT9_mem (mem_quadPoint xHi)).2
    rw [quadScale_def] at hT7 hT9
    norm_num only at hT7 hT9
    have hxLo_le10 : (xLo : ℝ) / 100000 ≤ 10 := by
      have : (xLo : ℝ) ≤ (xHi : ℝ) := Int.cast_le.2 hx_le; linarith
    have hxHi_le12 : (xHi : ℝ) / 100000 ≤ 12 := by linarith
    have hT7_le := sinT7_le_sin hxLo_nn hxLo_le10
    have hT9_ge := sin_le_sinT9 hxHi_nn hxHi_le12
    have hsLo' : (r.sLo : ℝ) ≤ ((ivSinT7 ⟨xLo, xLo⟩).lo : ℝ) := Int.cast_le.2 hsLo
    have hsHi' : ((ivSinT9 ⟨xHi, xHi⟩).hi : ℝ) ≤ (r.sHi : ℝ) := Int.cast_le.2 hsHi
    constructor <;> nlinarith
  · simp only [hq, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases hs with ⟨⟨⟨hwLo0, hwHiLe⟩, hsLo⟩, hsHi⟩
    let wNum := r.vDen - 2 * r.vNum; let wDen := 2 * r.vDen
    let wLo := ScaledInterval.floorDiv (3141592 * wNum * quadScale) (1000000 * wDen).toNat
    let wHi := ScaledInterval.ceilDiv (3141593 * wNum * quadScale) (1000000 * wDen).toNat
    have hwNum_nn : 0 ≤ wNum := by omega
    have hwDen_pos : 0 < wDen := by omega
    obtain ⟨hwLo_le, hwHi_ge⟩ := pi_mul_rat_bounds hwNum_nn hwDen_pos
    have hw_sin : Real.sin (Real.pi * ((r.vNum : ℝ) / r.vDen)) =
        Real.cos (Real.pi * ((wNum : ℝ) / wDen)) := by
      have hw_eq : Real.pi * (1 / 2 - (r.vNum : ℝ) / r.vDen) =
          Real.pi * ((wNum : ℝ) / wDen) := by
        have hd0 : (r.vDen : ℝ) ≠ 0 := (Int.cast_pos.2 hvDen).ne'
        push_cast [wNum, wDen]; field_simp
      rw [← hw_eq, mul_sub, mul_one_div, Real.cos_pi_div_two_sub]
    have hwLo_nn : 0 ≤ (wLo : ℝ) / 100000 := div_nonneg (Int.cast_nonneg hwLo0) (by norm_num)
    have hwHi_nn : 0 ≤ (wHi : ℝ) / 100000 := hwLo_nn.trans (hwLo_le.trans hwHi_ge)
    have hwHi_le : (wHi : ℝ) ≤ 210000 := Int.cast_le.2 hwHiLe
    have hwHi_pi : (wHi : ℝ) / 100000 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hpiw_nn : 0 ≤ Real.pi * ((wNum : ℝ) / wDen) :=
      mul_nonneg Real.pi_pos.le (div_nonneg (Int.cast_nonneg hwNum_nn)
        (Int.cast_pos.2 hwDen_pos).le)
    have hcos_lo := Real.cos_le_cos_of_nonneg_of_le_pi hpiw_nn hwHi_pi hwHi_ge
    have hcos_hi := Real.cos_le_cos_of_nonneg_of_le_pi hwLo_nn (hwHi_ge.trans hwHi_pi) hwLo_le
    have hw_le : wLo ≤ wHi := by
      exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 100000)).1
        (hwLo_le.trans hwHi_ge)
    have hT6 := (ivCosT6_mem (mem_quadPoint wHi)).1
    have hT8 := (ivCosT8_mem (mem_quadPoint wLo)).2
    rw [quadScale_def] at hT6 hT8
    norm_num only at hT6 hT8
    have hT6_le := cosT6_le_cos (x := (wHi : ℝ) / 100000) (abs_le.2 ⟨by linarith, by linarith⟩)
    have hT8_ge := cos_le_cosT8 (x := (wLo : ℝ) / 100000) (abs_le.2 ⟨by linarith, by
      have : (wLo : ℝ) ≤ (wHi : ℝ) := Int.cast_le.2 hw_le; linarith⟩)
    have hsLo' : (r.sLo : ℝ) ≤ ((ivCosT6 ⟨wHi, wHi⟩).lo : ℝ) := Int.cast_le.2 hsLo
    have hsHi' : ((ivCosT8 ⟨wLo, wLo⟩).hi : ℝ) ≤ (r.sHi : ℝ) := Int.cast_le.2 hsHi
    rw [hw_sin]; constructor <;> nlinarith

/-- Soundness of `checkQuadNode`: every certified node yields valid `ScaledInterval` enclosures
at scale `quadScale` for `Papers.arxiv_2208_14880.quadFp p v` and
`Papers.arxiv_2208_14880.quadFm p v` at `v = r.vNum / r.vDen` for all `p : ℕ`. -/
theorem checkQuadNode_sound {r : QuadNode} (h : checkQuadNode r = true) (p : ℕ) :
    (quadFpIv p r).mem quadScale (quadFp p ((r.vNum : ℝ) / r.vDen)) ∧
      (quadFmIv p r).mem quadScale (quadFm p ((r.vNum : ℝ) / r.vDen)) := by
  have hsIv := sin_enclosure_of_checkQuadNode h
  set s := Real.sin (Real.pi * ((r.vNum : ℝ) / r.vDen)); set a := 2 * s; set b := 1 - 2 * s ^ 2
  set sIv : ScaledInterval := ⟨r.sLo, r.sHi⟩
  set aIv := scaledScalePos 2 1 sIv
  set bIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub
    (scaledScalePos 2 1 (sIv.sq quadScale))
  simp only [checkQuadNode, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hBase, _⟩, hTh⟩
  rcases hBase with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, hth0⟩, hthLe⟩, hthHi⟩, hsin0⟩, hsinLe⟩, _⟩
  have haIv : aIv.mem quadScale a := by
    rw [show a = ((2 : ℤ) : ℝ) / (1 : ℕ) * s by push_cast; ring]
    exact scaledScalePos_mem (by decide) (by decide) hsIv
  have hbIv : bIv.mem quadScale b := by
    rw [show b = 1 - ((2 : ℤ) : ℝ) / (1 : ℕ) * (s ^ 2) by push_cast; ring]
    exact ScaledInterval.mem_sub mem_quadOne
      (scaledScalePos_mem (by decide) (by decide)
        (ScaledInterval.mem_sq (by decide : 0 < quadScale) hsIv))
  have hFp : (quadFpIv p r).mem quadScale (quadFp p ((r.vNum : ℝ) / r.vDen)) := by
    rw [quadFpIv, quadFp_def]
    change (if aIv.hi ≤ bIv.lo then (⟨0, 0⟩ : ScaledInterval) else
      scaledDivPos
        (((quadPIv p aIv bIv).mul quadScale ⟨r.thLo, r.thHi⟩).add
          ((quadQIv p aIv bIv).mul quadScale ⟨r.sinThLo, r.sinThHi⟩))
        piIv).mem quadScale
      (if a ≤ b then 0 else let θ := Real.arccos (b / a)
        (quadP p a b * θ + quadQ p a b * Real.sin θ) / Real.pi)
    by_cases hle : aIv.hi ≤ bIv.lo
    · have hab : a ≤ b := by
        have h1 := haIv.2; have h2 := hbIv.1
        rw [quadScale_def] at h1 h2; norm_num only at h1 h2
        have h3 : (aIv.hi : ℝ) ≤ (bIv.lo : ℝ) := Int.cast_le.2 hle; linarith
      simp only [hle, hab, ↓reduceIte]; exact mem_quadZero
    · change (if aIv.hi ≤ bIv.lo then _ else _) = true at hTh
      simp only [hle, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq, beq_iff_eq] at hTh
      rcases hTh with ⟨⟨⟨⟨⟨⟨⟨ha0, hba⟩, hc0Lo⟩, hc0Hi⟩, hcos12⟩, hcos14⟩, hsinSqLo⟩, hsinSqHi⟩
      have hab_not : ¬ a ≤ b := by
        have h1 := haIv.1; have h2 := hbIv.2
        rw [quadScale_def] at h1 h2; norm_num only at h1 h2
        have h3 : (bIv.hi : ℝ) < (aIv.lo : ℝ) := Int.cast_lt.2 hba; linarith
      simp only [hle, hab_not, ↓reduceIte]; set c0Iv := scaledDivPos bIv aIv
      have hc0Iv : c0Iv.mem quadScale (b / a) := scaledDivPos_mem ha0 hbIv haIv
      have hc0_ge : -1 ≤ b / a := by
        have h1 : -(100000 : ℝ) ≤ (c0Iv.lo : ℝ) := by
          simpa [quadScale_def] using (Int.cast_le (R := ℝ)).2 hc0Lo
        have hmem := hc0Iv.1
        rw [quadScale_def] at hmem; norm_num only at hmem
        linarith
      have hc0_le : b / a ≤ 1 := by
        have h2 : (c0Iv.hi : ℝ) < (100000 : ℝ) := by
          simpa [quadScale_def] using (Int.cast_lt (R := ℝ)).2 hc0Hi
        have hmem := hc0Iv.2
        rw [quadScale_def] at hmem; norm_num only at hmem
        linarith
      set th := Real.arccos (b / a)
      have hthLo_nn : 0 ≤ (r.thLo : ℝ) / 100000 := div_nonneg (Int.cast_nonneg hth0) (by norm_num)
      have hthHi_nn : 0 ≤ (r.thHi : ℝ) / 100000 :=
        hthLo_nn.trans (div_le_div_of_nonneg_right (Int.cast_le.2 hthLe) (by norm_num))
      have hthHi_le : (r.thHi : ℝ) ≤ 210000 := Int.cast_le.2 hthHi
      have hthHi_pi : (r.thHi : ℝ) / 100000 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hthLo_pi : (r.thLo : ℝ) / 100000 ≤ Real.pi :=
        (div_le_div_of_nonneg_right (Int.cast_le.2 hthLe) (by norm_num)).trans hthHi_pi
      have hcos_hi : Real.cos ((r.thHi : ℝ) / 100000) ≤ b / a := by
        have ht := (ivCosT12_mem (mem_quadPoint r.thHi)).2
        rw [quadScale_def] at ht; norm_num only at ht
        have := cos_le_cosT12 (x := (r.thHi : ℝ) / 100000) (abs_le.2 ⟨by linarith, by linarith⟩)
        have : ((ivCosT12 ⟨r.thHi, r.thHi⟩).hi : ℝ) ≤ (c0Iv.lo : ℝ) := Int.cast_le.2 hcos12
        have hmem := hc0Iv.1
        rw [quadScale_def] at hmem; norm_num only at hmem
        linarith
      have hcos_lo : b / a ≤ Real.cos ((r.thLo : ℝ) / 100000) := by
        have ht := (ivCosT14_mem (mem_quadPoint r.thLo)).1
        rw [quadScale_def] at ht; norm_num only at ht
        have hthLo_le : (r.thLo : ℝ) ≤ (r.thHi : ℝ) := Int.cast_le.2 hthLe
        have := cosT14_le_cos (x := (r.thLo : ℝ) / 100000) (abs_le.2 ⟨by linarith, by linarith⟩)
        have : (c0Iv.hi : ℝ) ≤ ((ivCosT14 ⟨r.thLo, r.thLo⟩).lo : ℝ) := Int.cast_le.2 hcos14
        have hmem := hc0Iv.2
        rw [quadScale_def] at hmem; norm_num only at hmem
        linarith
      have hthIv : (ScaledInterval.mk r.thLo r.thHi).mem quadScale th := by
        have hth_lo : (r.thLo : ℝ) / 100000 ≤ th := by
          rw [← Real.arccos_cos hthLo_nn hthLo_pi]; exact Real.arccos_le_arccos hcos_lo
        have hth_hi : th ≤ (r.thHi : ℝ) / 100000 := by
          rw [← Real.arccos_cos hthHi_nn hthHi_pi]; exact Real.arccos_le_arccos hcos_hi
        rw [ScaledInterval.mem_mk, quadScale_def]; norm_num only; exact ⟨hth_lo, hth_hi⟩
      set oneSubC0SqIv := (⟨quadScale, quadScale⟩ : ScaledInterval).sub (c0Iv.sq quadScale)
      have hOneSub : oneSubC0SqIv.mem quadScale (1 - (b / a) ^ 2) :=
        ScaledInterval.mem_sub mem_quadOne (ScaledInterval.mem_sq (by decide) hc0Iv)
      have hsin_eq : Real.sin th * 100000 = Real.sqrt ((1 - (b / a) ^ 2) * 100000 ^ 2) := by
        have hsq1 : (b / a) ^ 2 ≤ 1 :=
          (sq_le_one_iff_abs_le_one (b / a)).2 (abs_le.2 ⟨hc0_ge, hc0_le⟩)
        rw [Real.sin_arccos, Real.sqrt_mul (sub_nonneg.2 hsq1), Real.sqrt_sq (by norm_num)]
      have hsin_lo : (r.sinThLo : ℝ) ≤ Real.sin th * 100000 := by
        rw [hsin_eq]; refine Real.le_sqrt_of_sq_le ?_
        have hle1 : (r.sinThLo : ℝ) * (r.sinThLo : ℝ) ≤ (oneSubC0SqIv.lo : ℝ) * 100000 := by
          simpa [quadScale_def] using (Int.cast_le (R := ℝ)).2 hsinSqLo
        have hmem := hOneSub.1
        rw [quadScale_def] at hmem; norm_num only at hmem
        nlinarith
      have hsin_hi : Real.sin th * 100000 ≤ (r.sinThHi : ℝ) := by
        rcases hsinSqHi with htop | hsq
        · have := Real.sin_le_one th
          have heq : (r.sinThHi : ℝ) = 100000 := by rw [htop, quadScale_def]; norm_num
          linarith
        · rw [hsin_eq, Real.sqrt_le_iff]; refine ⟨Int.cast_nonneg (hsin0.trans hsinLe), ?_⟩
          have hle1 : (oneSubC0SqIv.hi : ℝ) * 100000 ≤ (r.sinThHi : ℝ) * (r.sinThHi : ℝ) := by
            simpa [quadScale_def] using (Int.cast_le (R := ℝ)).2 hsq
          have hmem := hOneSub.2
          rw [quadScale_def] at hmem; norm_num only at hmem
          nlinarith
      have hsinThIv : (ScaledInterval.mk r.sinThLo r.sinThHi).mem quadScale (Real.sin th) := by
        rw [ScaledInterval.mem_mk, quadScale_def]; norm_num only
        constructor <;> linarith
      have hnum := ScaledInterval.mem_add
        (ScaledInterval.mem_mul (by decide) (quadPIv_mem (p := p) haIv hbIv) hthIv)
        (ScaledInterval.mem_mul (by decide) (quadQIv_mem (p := p) haIv hbIv) hsinThIv)
      exact scaledDivPos_mem (by decide) hnum piIv_mem
  refine ⟨hFp, ?_⟩; rw [quadFmIv, quadFm_def]; by_cases hp : p % 2 = 0
  · simp only [hp, ↓reduceIte, beq_self_eq_true]
    exact ScaledInterval.mem_sub (quadPIv_mem (p := p) haIv hbIv) hFp
  · simp only [hp, ↓reduceIte, beq_false_of_ne hp, Bool.false_eq_true]
    exact ScaledInterval.mem_sub hFp (quadPIv_mem (p := p) haIv hbIv)

/-- The 49-node quadrature partition of `[119/1000, 1/2]`. -/
@[expose] def quadNodes : List QuadNode :=
  [ ⟨119,1000,36518,36521,0,0,0,0⟩, ⟨120,1000,36811,36814,14010,14136,13964,14090⟩,
    ⟨122,1000,37395,37397,27226,27286,26892,26949⟩, ⟨125,1000,38267,38269,39247,39287,38247,38284⟩,
    ⟨130,1000,39714,39716,53184,53208,50712,50732⟩, ⟨137,1000,41722,41724,67420,67438,62427,62442⟩,
    ⟨146,1000,44275,44277,81401,81419,72704,72716⟩, ⟨156,1000,47069,47071,93774,93787,80622,80631⟩,
    ⟨20,120,49999,50001,104714,104727,86599,86606⟩, ⟨21,120,52249,52251,112132,112144,90067,90073⟩,
    ⟨22,120,54462,54465,118805,118819,92764,92770⟩, ⟨23,120,56639,56641,124884,124896,94862,94866⟩,
    ⟨24,120,58777,58780,130475,130487,96481,96485⟩, ⟨25,120,60874,60877,135651,135664,97712,97716⟩,
    ⟨26,120,62930,62933,140477,140490,98625,98628⟩, ⟨27,120,64943,64946,144999,145012,99270,99273⟩,
    ⟨28,120,66911,66914,149253,149265,99693,99696⟩, ⟨29,120,68834,68837,153272,153284,99927,99928⟩,
    ⟨30,120,70709,70712,157073,157085,99999,100000⟩, ⟨31,120,72536,72539,160681,160694,99934,99936⟩,
    ⟨32,120,74313,74316,164113,164124,99751,99753⟩, ⟨33,120,76039,76042,167378,167390,99469,99471⟩,
    ⟨34,120,77714,77716,170492,170502,99100,99102⟩, ⟨35,120,79334,79337,173457,173471,98659,98662⟩,
    ⟨36,120,80901,80903,176291,176302,98158,98161⟩, ⟨37,120,82411,82414,178990,179003,97606,97610⟩,
    ⟨38,120,83866,83868,181567,181578,97014,97017⟩, ⟨39,120,85263,85265,184021,184032,96389,96393⟩,
    ⟨40,120,86602,86604,186360,186370,95741,95744⟩, ⟨41,120,87881,87883,188580,188591,95076,95079⟩,
    ⟨42,120,89100,89102,190689,190699,94401,94405⟩, ⟨43,120,90258,90260,192686,192695,93724,93728⟩,
    ⟨44,120,91353,91356,194568,194583,93049,93055⟩, ⟨45,120,92387,92389,196343,196355,92386,92390⟩,
    ⟨46,120,93357,93359,198009,198021,91736,91740⟩, ⟨47,120,94263,94265,199562,199575,91106,91111⟩,
    ⟨48,120,95105,95106,201006,201016,90502,90506⟩, ⟨49,120,95881,95883,202338,202350,89927,89932⟩,
    ⟨50,120,96592,96594,203560,203572,89386,89391⟩, ⟨51,120,97236,97238,204667,204679,88884,88889⟩,
    ⟨52,120,97814,97816,205660,205672,88425,88430⟩, ⟨53,120,98325,98326,206543,206552,88010,88015⟩,
    ⟨54,120,98768,98770,207306,207318,87644,87649⟩, ⟨55,120,99144,99145,207955,207966,87330,87335⟩,
    ⟨56,120,99451,99453,208486,208497,87071,87076⟩, ⟨57,120,99691,99693,208899,208911,86865,86871⟩,
    ⟨58,120,99862,99864,209196,209210,86718,86724⟩, ⟨59,120,99965,99967,209375,209389,86629,86634⟩,
    ⟨60,120,100000,100000,209437,209441,86602,86603⟩ ]

/-- Checks that the rational coordinates `vNum / vDen` along `nodes` are nondecreasing. -/
@[expose] def nodesChainOk : List QuadNode → Bool
  | [] => true | [_] => true
  | r₁ :: r₂ :: rest => r₁.vNum * r₂.vDen ≤ r₂.vNum * r₁.vDen && nodesChainOk (r₂ :: rest)

/-- Monotone Darboux interval sum for `2 * ∫ Papers.arxiv_2208_14880.quadFp p` across an ordered
node list. -/
@[expose] def quadFpSumIv (p : ℕ) : List QuadNode → ScaledInterval
  | [] => ⟨0, 0⟩ | [_] => ⟨0, 0⟩
  | r₁ :: r₂ :: rest =>
      let num := 2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen)
      let den := (r₁.vDen * r₂.vDen).toNat
      let seg : ScaledInterval :=
        ⟨(scaledScalePos num den (quadFpIv p r₁)).lo,
          (scaledScalePos num den (quadFpIv p r₂)).hi⟩
      seg.add (quadFpSumIv p (r₂ :: rest))

/-- Antitone Darboux interval sum for `2 * ∫ Papers.arxiv_2208_14880.quadFm p` across an ordered
node list. -/
@[expose] def quadFmSumIv (p : ℕ) : List QuadNode → ScaledInterval
  | [] => ⟨0, 0⟩ | [_] => ⟨0, 0⟩
  | r₁ :: r₂ :: rest =>
      let num := 2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen)
      let den := (r₁.vDen * r₂.vDen).toNat
      let seg : ScaledInterval :=
        ⟨(scaledScalePos num den (quadFmIv p r₂)).lo,
          (scaledScalePos num den (quadFmIv p r₁)).hi⟩
      seg.add (quadFmSumIv p (r₂ :: rest))

/-- Checks node enclosures, monotonicity of grid coordinates, split at `1/6`, and all five
positivity and moment-ratio inequalities for a partition `nodes`. -/
@[expose] def checkQuadPartition (nodes : List QuadNode) : Bool :=
  let left := nodes.take 9; let right := nodes.drop 8
  let endpointsOk :=
    match left.head?, left.getLast?, right.head?, right.getLast? with
    | some lh, some ll, some rh, some rl =>
        lh.vNum * 1000 == 119 * lh.vDen && ll.vNum * 6 == ll.vDen &&
        rh.vNum * 6 == rh.vDen && rl.vNum * 2 == rl.vDen
    | _, _, _, _ => false
  let leftOk := left.all checkQuadNode && nodesChainOk left
  let rightOk := right.all checkQuadNode && nodesChainOk right
  let ip16_2 := quadFpSumIv 2 left; let ip16_3 := quadFpSumIv 3 left
  let ip16_4 := quadFpSumIv 4 left
  let ip0 := (quadFpSumIv 0 left).add (quadFpSumIv 0 right)
  let ip1 := (quadFpSumIv 1 left).add (quadFpSumIv 1 right)
  let ip2 := ip16_2.add (quadFpSumIv 2 right)
  let ip3 := ip16_3.add (quadFpSumIv 3 right)
  let im2 := ((exactZeroToSixthIv 2).sub ip16_2).add (quadFmSumIv 2 right)
  let im3 := ((exactZeroToSixthIv 3).add ip16_3).add (quadFmSumIv 3 right)
  let im4 := ((exactZeroToSixthIv 4).sub ip16_4).add (quadFmSumIv 4 right)
  endpointsOk && leftOk && rightOk &&
    0 < ip1.lo && 0 < ip2.lo && 0 < ip3.lo && 0 < im2.lo && 0 < im3.lo &&
    5 * ip0.hi < 4 * ip1.lo && 5 * ip1.hi < 3 * ip2.lo && 2 * ip2.hi < ip3.lo &&
    5 * im3.hi < 6 * im2.lo && 10 * im4.hi < 13 * im3.lo

/-- Pure-kernel verification of the 49-node quadrature table `quadNodes`. -/
theorem checkQuadPartition_quadNodes : checkQuadPartition quadNodes = true := by decide +kernel

private noncomputable def nodeVal (r : QuadNode) : ℝ := (r.vNum : ℝ) / (r.vDen : ℝ)

private lemma vDen_pos_of_checkQuadNode {r : QuadNode} (h : checkQuadNode r = true) :
    0 < r.vDen := by
  simp only [checkQuadNode, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2

private lemma nodeVal_le_of_chain_step {r₁ r₂ : QuadNode}
    (hd₁ : 0 < r₁.vDen) (hd₂ : 0 < r₂.vDen) (hord : r₁.vNum * r₂.vDen ≤ r₂.vNum * r₁.vDen) :
    nodeVal r₁ ≤ nodeVal r₂ := by
  rw [nodeVal, nodeVal, div_le_div_iff₀ (Int.cast_pos.2 hd₁) (Int.cast_pos.2 hd₂)]
  exact_mod_cast hord

private lemma darboux_seg_mem {f : ℝ → ℝ} {a b : ℝ} {r₁ r₂ : QuadNode} {iLo iHi : ScaledInterval}
    (hd₁ : 0 < r₁.vDen) (hd₂ : 0 < r₂.vDen) (hle : nodeVal r₁ ≤ nodeVal r₂)
    (hm₁ : a ≤ nodeVal r₁ ∧ nodeVal r₁ ≤ b) (hm₂ : a ≤ nodeVal r₂ ∧ nodeVal r₂ ≤ b)
    (hf_int : IntervalIntegrable f MeasureTheory.volume a b) {cLo cHi : ℝ}
    (hf_lo : ∀ v ∈ Set.Icc (nodeVal r₁) (nodeVal r₂), cLo ≤ f v)
    (hf_hi : ∀ v ∈ Set.Icc (nodeVal r₁) (nodeVal r₂), f v ≤ cHi)
    (hiLo : iLo.mem quadScale cLo) (hiHi : iHi.mem quadScale cHi) :
    (ScaledInterval.mk
      (scaledScalePos (2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen))
        (r₁.vDen * r₂.vDen).toNat iLo).lo
      (scaledScalePos (2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen))
        (r₁.vDen * r₂.vDen).toNat iHi).hi).mem quadScale
      (2 * ∫ v in (nodeVal r₁)..(nodeVal r₂), f v) := by
  have hden_int : 0 < r₁.vDen * r₂.vDen := mul_pos hd₁ hd₂
  have hden : 0 < (r₁.vDen * r₂.vDen).toNat := by omega
  have hdenCast : ((r₁.vDen * r₂.vDen).toNat : ℝ) = ((r₁.vDen * r₂.vDen : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hden_int.le
  have hnum : 0 ≤ 2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen) := by
    have : nodeVal r₁ ≤ nodeVal r₂ := hle
    rw [nodeVal, nodeVal, div_le_div_iff₀ (Int.cast_pos.2 hd₁) (Int.cast_pos.2 hd₂)] at this
    have : r₁.vNum * r₂.vDen ≤ r₂.vNum * r₁.vDen := by exact_mod_cast this
    omega
  have hint_sub : IntervalIntegrable f MeasureTheory.volume (nodeVal r₁) (nodeVal r₂) :=
    hf_int.mono_set (by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le (hm₁.1.trans hm₁.2)]
      exact Set.Icc_subset_Icc hm₁.1 hm₂.2)
  have hlo : (nodeVal r₂ - nodeVal r₁) * cLo ≤ ∫ v in (nodeVal r₁)..(nodeVal r₂), f v := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_sub hf_lo
  have hhi : ∫ v in (nodeVal r₁)..(nodeVal r₂), f v ≤ (nodeVal r₂ - nodeVal r₁) * cHi := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_on hle hint_sub intervalIntegrable_const hf_hi
  have hdiff : 2 * (nodeVal r₂ - nodeVal r₁) =
      ((2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen) : ℤ) : ℝ) /
        (((r₁.vDen * r₂.vDen).toNat : ℕ) : ℝ) := by
    rw [hdenCast, nodeVal, nodeVal]
    have hd₁' : (r₁.vDen : ℝ) ≠ 0 := (Int.cast_pos.2 hd₁).ne'
    have hd₂' : (r₂.vDen : ℝ) ≠ 0 := (Int.cast_pos.2 hd₂).ne'
    push_cast; field_simp
  have hs1 := scaledScalePos_mem hnum hden hiLo
  have hs2 := scaledScalePos_mem hnum hden hiHi
  rw [← hdiff] at hs1 hs2
  rw [ScaledInterval.mem_mk, quadScale_def] at hs1 hs2 ⊢
  norm_num only at hs1 hs2 ⊢
  constructor <;> nlinarith

private lemma intervalIntegrable_subIcc {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume a b)
    (c d : ℝ) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    IntervalIntegrable f MeasureTheory.volume c d :=
  hf.mono_set (by
    rw [Set.uIcc_of_le hcd, Set.uIcc_of_le (hac.trans (hcd.trans hdb))]
    exact Set.Icc_subset_Icc hac hdb)

private lemma cons_chain_step {r₁ r₂ : QuadNode} {rest : List QuadNode}
    (hall : (r₁ :: r₂ :: rest).all checkQuadNode = true)
    (hchain : nodesChainOk (r₁ :: r₂ :: rest) = true) :
    checkQuadNode r₁ = true ∧ checkQuadNode r₂ = true ∧
      (r₂ :: rest).all checkQuadNode = true ∧ nodesChainOk (r₂ :: rest) = true ∧
      nodeVal r₁ ≤ nodeVal r₂ := by
  rw [List.all_cons, Bool.and_eq_true] at hall
  rw [nodesChainOk, Bool.and_eq_true, decide_eq_true_eq] at hchain
  have hr₂ : checkQuadNode r₂ = true := by
    have := hall.2; rw [List.all_cons, Bool.and_eq_true] at this; exact this.1
  exact ⟨hall.1, hr₂, hall.2, hchain.2, nodeVal_le_of_chain_step
    (vDen_pos_of_checkQuadNode hall.1) (vDen_pos_of_checkQuadNode hr₂) hchain.1⟩

private lemma chain_head_le_last :
    ∀ nodes : List QuadNode, nodes.all checkQuadNode = true → nodesChainOk nodes = true →
      ∀ rFirst rLast, nodes.head? = some rFirst → nodes.getLast? = some rLast →
        nodeVal rFirst ≤ nodeVal rLast
  | [], _, _, _, _, hhead, _ => by simp at hhead
  | [r], _, _, rFirst, rLast, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast; exact le_rfl
  | r₁ :: r₂ :: rest, hall, hchain, rFirst, rLast, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨_, _, hall2, hchain2, h12⟩ := cons_chain_step hall hchain
      exact h12.trans (chain_head_le_last (r₂ :: rest) hall2 hchain2 r₂ rLast rfl
        (by simpa [List.getLast?_cons_cons] using hlast))

private lemma listDarboux_mem {f : ℝ → ℝ} {a b : ℝ}
    (hf_int : IntervalIntegrable f MeasureTheory.volume a b)
    (segIv : QuadNode → QuadNode → ScaledInterval) (sumIv : List QuadNode → ScaledInterval)
    (hsingle : ∀ r, sumIv [r] = ⟨0, 0⟩)
    (hrec : ∀ r₁ r₂ rest, sumIv (r₁ :: r₂ :: rest) = (segIv r₁ r₂).add (sumIv (r₂ :: rest)))
    (hseg_sound : ∀ r₁ r₂, checkQuadNode r₁ = true → checkQuadNode r₂ = true →
      nodeVal r₁ ≤ nodeVal r₂ → (a ≤ nodeVal r₁ ∧ nodeVal r₁ ≤ b) →
      (a ≤ nodeVal r₂ ∧ nodeVal r₂ ≤ b) →
      (segIv r₁ r₂).mem quadScale (2 * ∫ v in (nodeVal r₁)..(nodeVal r₂), f v)) :
    ∀ nodes : List QuadNode,
      nodes.all checkQuadNode = true → nodesChainOk nodes = true →
      (∀ r ∈ nodes, a ≤ nodeVal r ∧ nodeVal r ≤ b) →
      ∀ rFirst rLast, nodes.head? = some rFirst → nodes.getLast? = some rLast →
        (sumIv nodes).mem quadScale (2 * ∫ v in (nodeVal rFirst)..(nodeVal rLast), f v)
  | [], _, _, _, _, _, hhead, _ => by simp at hhead
  | [r], _, _, _, rFirst, rLast, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast; simp [hsingle, intervalIntegral.integral_same]
  | r₁ :: r₂ :: rest, hall, hchain, hmem, rFirst, rLast, hhead, hlast => by
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨hr₁, hr₂, hall2, hchain2, hle⟩ := cons_chain_step hall hchain
      have hm₁ := hmem r₁ (by simp); have hm₂ := hmem r₂ (by simp)
      have hlastRest : (r₂ :: rest).getLast? = some rLast := by
        simpa [List.getLast?_cons_cons] using hlast
      have hmemRest : ∀ r ∈ r₂ :: rest, a ≤ nodeVal r ∧ nodeVal r ≤ b :=
        fun r hr ↦ hmem r (List.mem_cons_of_mem _ hr)
      have ih := listDarboux_mem hf_int segIv sumIv hsingle hrec hseg_sound
        (r₂ :: rest) hall2 hchain2 hmemRest r₂ rLast rfl hlastRest
      have hmLast := hmemRest rLast (List.mem_of_getLast? hlastRest)
      have hle2 := chain_head_le_last (r₂ :: rest) hall2 hchain2 r₂ rLast rfl hlastRest
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_subIcc hf_int (nodeVal r₁) (nodeVal r₂) hm₁.1 hle hm₂.2)
        (intervalIntegrable_subIcc hf_int (nodeVal r₂) (nodeVal rLast) hm₂.1 hle2 hmLast.2)
      have hsplit : 2 * ∫ v in (nodeVal r₁)..(nodeVal rLast), f v =
          (2 * ∫ v in (nodeVal r₁)..(nodeVal r₂), f v) +
          (2 * ∫ v in (nodeVal r₂)..(nodeVal rLast), f v) := by rw [← hadj]; ring
      rw [hsplit, hrec]
      exact ScaledInterval.mem_add (hseg_sound r₁ r₂ hr₁ hr₂ hle hm₁ hm₂) ih

private lemma mem_bounds_of_chain {a b : ℝ} :
    ∀ nodes : List QuadNode,
      nodes.all checkQuadNode = true → nodesChainOk nodes = true →
      ∀ rFirst rLast, nodes.head? = some rFirst → nodes.getLast? = some rLast →
        a ≤ nodeVal rFirst → nodeVal rLast ≤ b →
        ∀ r ∈ nodes, a ≤ nodeVal r ∧ nodeVal r ≤ b
  | [], _, _, _, _, hhead, _, _, _, _, hr => by simp at hr
  | [x], _, _, rFirst, rLast, hhead, hlast, ha, hb, r, hr => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      simp only [List.mem_singleton] at hr; subst hhead hlast hr; exact ⟨ha, hb⟩
  | r₁ :: r₂ :: rest, hall, hchain, rFirst, rLast, hhead, hlast, ha, hb, r, hr => by
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      obtain ⟨_, _, hall2, hchain2, h12⟩ := cons_chain_step hall hchain
      have hRest := mem_bounds_of_chain (r₂ :: rest) hall2 hchain2 r₂ rLast rfl
        (by simpa [List.getLast?_cons_cons] using hlast) (ha.trans h12) hb
      rcases List.mem_cons.1 hr with rfl | hrRest
      · exact ⟨ha, h12.trans (hRest r₂ (by simp)).2⟩
      · exact hRest r hrRest

private lemma ratio_lt_of_scaledInterval (p q : ℤ) {ix iy : ScaledInterval} {x y : ℝ}
    (hx : ix.mem quadScale x) (hy : iy.mem quadScale y) (hyPos : 0 < iy.lo)
    (hpPos : 0 ≤ p) (hqPos : 0 < q) (hcmp : q * ix.hi < p * iy.lo) :
    x / y < (p : ℝ) / q := by
  rw [ScaledInterval.mem_def, quadScale_def] at hx hy
  norm_num only at hx hy
  have hyLo_pos : (0 : ℝ) < (iy.lo : ℝ) := Int.cast_pos.2 hyPos
  have hy_pos : 0 < y := by linarith [hy.1]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Int.cast_pos.2 hqPos
  rw [div_lt_div_iff₀ hy_pos hq_pos]
  have h1 := mul_le_mul_of_nonneg_left hx.2 hq_pos.le
  have h2 : (q : ℝ) * (ix.hi : ℝ) < (p : ℝ) * (iy.lo : ℝ) := by exact_mod_cast hcmp
  have h3 := mul_le_mul_of_nonneg_left hy.1 (Int.cast_nonneg hpPos)
  nlinarith

private lemma pos_of_scaledInterval {iv : ScaledInterval} {x : ℝ}
    (hcx : iv.mem quadScale x) (hlo : 0 < iv.lo) : 0 < x := by
  rw [ScaledInterval.mem_def, quadScale_def] at hcx
  norm_num only at hcx
  have hpos : (0 : ℝ) < (iv.lo : ℝ) := Int.cast_pos.2 hlo
  linarith

private lemma nodeVal_eq_of_mul {r : QuadNode} {nodes : List QuadNode}
    (hall : nodes.all checkQuadNode = true) (hmem : r ∈ nodes) {n d : ℤ} (hd : 0 < d)
    (heq : r.vNum * d = n * r.vDen) : nodeVal r = (n : ℝ) / d := by
  have hd_r := vDen_pos_of_checkQuadNode (List.all_eq_true.1 hall r hmem)
  rw [nodeVal, div_eq_div_iff (Int.cast_pos.2 hd_r).ne' (Int.cast_pos.2 hd).ne']
  exact_mod_cast heq

/-- Certified moment positivity and five moment-ratio inequalities for
`Papers.arxiv_2208_14880.quadFp` and `Papers.arxiv_2208_14880.quadFm`. -/
theorem quad_moment_bounds
    (hFp_mono : ∀ p < 5, MonotoneOn (quadFp p) (Set.Icc 0 (1 / 2)))
    (hFm_anti : ∀ p, 2 ≤ p → p < 5 → AntitoneOn (quadFm p) (Set.Icc (1 / 6) (1 / 2)))
    (hFp_zero : ∀ p < 5, ∀ v ∈ Set.Icc (0 : ℝ) (119 / 1000), quadFp p v = 0)
    (hFp_int : ∀ p < 5, IntervalIntegrable (quadFp p) MeasureTheory.volume 0 (1 / 2))
    (hFm_int : ∀ p, 2 ≤ p → p < 5 →
      IntervalIntegrable (quadFm p) MeasureTheory.volume (1 / 6) (1 / 2)) :
    let Ip : ℕ → ℝ := fun p ↦ 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp p v
    let Ip16 : ℕ → ℝ := fun p ↦ 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v
    let Im : ℕ → ℝ := fun p ↦
      exactZeroToSixth p + (if p = 3 then Ip16 p else -Ip16 p) +
        2 * ∫ v in (1 / 6)..(1 / 2), quadFm p v
    0 < Ip 1 ∧ 0 < Ip 2 ∧ 0 < Ip 3 ∧ 0 < Im 2 ∧ 0 < Im 3 ∧
      Ip 0 / Ip 1 < 4 / 5 ∧ Ip 1 / Ip 2 < 3 / 5 ∧ Ip 2 / Ip 3 < 1 / 2 ∧
      Im 3 / Im 2 < 6 / 5 ∧ Im 4 / Im 3 < 13 / 10 := by
  have hcert := checkQuadPartition_quadNodes
  simp only [checkQuadPartition, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hend, hleft⟩, hright⟩, hpos1⟩, hpos2⟩, hpos3⟩, hposm2⟩, hposm3⟩,
    hr01⟩, hr12⟩, hr23⟩, hrm32⟩, hrm43⟩
  set left := quadNodes.take 9; set right := quadNodes.drop 8
  rcases hleft with ⟨hleftAll, hleftChain⟩; rcases hright with ⟨hrightAll, hrightChain⟩
  cases hleftHead : left.head? with | none => simp [hleftHead] at hend | some lh =>
  cases hleftLast : left.getLast? with | none => simp [hleftHead, hleftLast] at hend | some ll =>
  cases hrightHead : right.head? with
  | none => simp [hleftHead, hleftLast, hrightHead] at hend | some rh =>
  cases hrightLast : right.getLast? with
  | none => simp [hleftHead, hleftLast, hrightHead, hrightLast] at hend | some rl =>
  simp only [hleftHead, hleftLast, hrightHead, hrightLast, Bool.and_eq_true, beq_iff_eq] at hend
  rcases hend with ⟨⟨⟨hlhEq, hllEq⟩, hrhEq⟩, hrlEq⟩
  have hlh_val : nodeVal lh = 119 / 1000 := by
    simpa using nodeVal_eq_of_mul hleftAll (List.mem_of_head? hleftHead) (by decide) hlhEq
  have hll_val : nodeVal ll = 1 / 6 := by
    simpa using nodeVal_eq_of_mul hleftAll (List.mem_of_getLast? hleftLast) (by decide)
      (by linarith : ll.vNum * 6 = 1 * ll.vDen)
  have hrh_val : nodeVal rh = 1 / 6 := by
    simpa using nodeVal_eq_of_mul hrightAll (List.mem_of_head? hrightHead) (by decide)
      (by linarith : rh.vNum * 6 = 1 * rh.vDen)
  have hrl_val : nodeVal rl = 1 / 2 := by
    simpa using nodeVal_eq_of_mul hrightAll (List.mem_of_getLast? hrightLast) (by decide)
      (by linarith : rl.vNum * 2 = 1 * rl.vDen)
  have hleftMem : ∀ r ∈ left, (0 : ℝ) ≤ nodeVal r ∧ nodeVal r ≤ 1 / 2 :=
    mem_bounds_of_chain left hleftAll hleftChain lh ll hleftHead hleftLast
      (by linarith [hlh_val]) (by linarith [hll_val])
  have hrightMemFp : ∀ r ∈ right, (0 : ℝ) ≤ nodeVal r ∧ nodeVal r ≤ 1 / 2 :=
    mem_bounds_of_chain right hrightAll hrightChain rh rl hrightHead hrightLast
      (by linarith [hrh_val]) (by linarith [hrl_val])
  have hrightMemFm : ∀ r ∈ right, (1 / 6 : ℝ) ≤ nodeVal r ∧ nodeVal r ≤ 1 / 2 :=
    mem_bounds_of_chain right hrightAll hrightChain rh rl hrightHead hrightLast
      (by linarith [hrh_val]) (by linarith [hrl_val])
  have hFpSum : ∀ p < 5, ∀ nodes : List QuadNode,
      nodes.all checkQuadNode = true → nodesChainOk nodes = true →
      (∀ r ∈ nodes, (0 : ℝ) ≤ nodeVal r ∧ nodeVal r ≤ 1 / 2) →
      ∀ rFirst rLast, nodes.head? = some rFirst → nodes.getLast? = some rLast →
        (quadFpSumIv p nodes).mem quadScale
          (2 * ∫ v in (nodeVal rFirst)..(nodeVal rLast), quadFp p v) := fun p hp ↦
    listDarboux_mem (hFp_int p hp)
      (fun r₁ r₂ ↦
        let num := 2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen)
        let den := (r₁.vDen * r₂.vDen).toNat
        ⟨(scaledScalePos num den (quadFpIv p r₁)).lo,
          (scaledScalePos num den (quadFpIv p r₂)).hi⟩)
      (quadFpSumIv p) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) fun r₁ r₂ hr₁ hr₂ hle hm₁ hm₂ ↦
      darboux_seg_mem (vDen_pos_of_checkQuadNode hr₁) (vDen_pos_of_checkQuadNode hr₂)
        hle hm₁ hm₂ (hFp_int p hp)
        (fun v hv ↦ hFp_mono p hp hm₁ ⟨hm₁.1.trans hv.1, hv.2.trans hm₂.2⟩ hv.1)
        (fun v hv ↦ hFp_mono p hp ⟨hm₁.1.trans hv.1, hv.2.trans hm₂.2⟩ hm₂ hv.2)
        (checkQuadNode_sound hr₁ p).1 (checkQuadNode_sound hr₂ p).1
  have hIp16_mem : ∀ p < 5,
      (quadFpSumIv p left).mem quadScale (2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v) := by
    intro p hp
    have hsum := hFpSum p hp left hleftAll hleftChain hleftMem lh ll hleftHead hleftLast
    rw [hlh_val, hll_val] at hsum
    have hint0 := intervalIntegrable_subIcc (hFp_int p hp) 0 (119 / 1000)
      le_rfl (by norm_num) (by norm_num)
    have hint1 := intervalIntegrable_subIcc (hFp_int p hp) (119 / 1000) (1 / 6)
      (by norm_num) (by norm_num) (by norm_num)
    have hzeroInt : ∫ v in (0 : ℝ)..(119 / 1000), quadFp p v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro v hv; rw [Set.uIcc_of_le (by norm_num)] at hv; exact hFp_zero p hp v hv
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint0 hint1
    have heq : 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v =
        2 * ∫ v in (119 / 1000 : ℝ)..(1 / 6), quadFp p v := by rw [← hadj, hzeroInt, zero_add]
    rwa [heq]
  have hIp_mem : ∀ p < 5, ((quadFpSumIv p left).add (quadFpSumIv p right)).mem quadScale
      (2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp p v) := by
    intro p hp
    have h1 := hIp16_mem p hp
    have h2 := hFpSum p hp right hrightAll hrightChain hrightMemFp rh rl hrightHead hrightLast
    rw [hrh_val, hrl_val] at h2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_subIcc (hFp_int p hp) 0 (1 / 6) le_rfl (by norm_num) (by norm_num))
      (intervalIntegrable_subIcc (hFp_int p hp) (1 / 6) (1 / 2) (by norm_num) (by norm_num) le_rfl)
    have hsplit : 2 * ∫ v in (0 : ℝ)..(1 / 2), quadFp p v =
        (2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v) +
        (2 * ∫ v in (1 / 6)..(1 / 2), quadFp p v) := by rw [← hadj]; ring
    rw [hsplit]; exact ScaledInterval.mem_add h1 h2
  have hIm_mem : ∀ p, 2 ≤ p → p < 5 →
      (let ez := exactZeroToSixthIv p
       let base := if p = 3 then ez.add (quadFpSumIv p left) else ez.sub (quadFpSumIv p left)
       base.add (quadFmSumIv p right)).mem quadScale
        (exactZeroToSixth p + (if p = 3 then 2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v
           else -(2 * ∫ v in (0 : ℝ)..(1 / 6), quadFp p v)) +
          2 * ∫ v in (1 / 6)..(1 / 2), quadFm p v) := by
    intro p hp2 hp5
    have h1 := hIp16_mem p hp5; have hez := exactZeroToSixthIv_mem p
    have hm : (quadFmSumIv p right).mem quadScale
        (2 * ∫ v in (1 / 6)..(1 / 2), quadFm p v) := by
      rw [← hrh_val, ← hrl_val]
      refine listDarboux_mem (hFm_int p hp2 hp5) (fun r₁ r₂ ↦
          let num := 2 * (r₂.vNum * r₁.vDen - r₁.vNum * r₂.vDen)
          let den := (r₁.vDen * r₂.vDen).toNat
          ⟨(scaledScalePos num den (quadFmIv p r₂)).lo,
            (scaledScalePos num den (quadFmIv p r₁)).hi⟩)
        (quadFmSumIv p) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun r₁ r₂ hr₁ hr₂ hle hm₁ hm₂ ↦
        darboux_seg_mem (vDen_pos_of_checkQuadNode hr₁) (vDen_pos_of_checkQuadNode hr₂)
          hle hm₁ hm₂ (hFm_int p hp2 hp5)
          (fun v hv ↦ hFm_anti p hp2 hp5 ⟨hm₁.1.trans hv.1, hv.2.trans hm₂.2⟩ hm₂ hv.2)
          (fun v hv ↦ hFm_anti p hp2 hp5 hm₁ ⟨hm₁.1.trans hv.1, hv.2.trans hm₂.2⟩ hv.1)
          (checkQuadNode_sound hr₂ p).2 (checkQuadNode_sound hr₁ p).2)
        right hrightAll hrightChain hrightMemFm rh rl hrightHead hrightLast
    by_cases hp3 : p = 3
    · subst hp3; simp only [↓reduceIte]
      exact ScaledInterval.mem_add (ScaledInterval.mem_add hez h1) hm
    · simp only [hp3, ↓reduceIte]
      exact ScaledInterval.mem_add (ScaledInterval.mem_sub hez h1) hm
  have hip0 := hIp_mem 0 (by decide); have hip1 := hIp_mem 1 (by decide)
  have hip2 := hIp_mem 2 (by decide); have hip3 := hIp_mem 3 (by decide)
  have him2 := hIm_mem 2 (by decide) (by decide)
  have him3 := hIm_mem 3 (by decide) (by decide)
  have him4 := hIm_mem 4 (by decide) (by decide)
  dsimp only at him2 him3 him4
  simp only [show (2 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 3 by decide, ↓reduceIte] at him2 him4
  refine ⟨pos_of_scaledInterval hip1 hpos1, pos_of_scaledInterval hip2 hpos2,
    pos_of_scaledInterval hip3 hpos3, pos_of_scaledInterval him2 hposm2,
    pos_of_scaledInterval him3 hposm3,
    by simpa using ratio_lt_of_scaledInterval 4 5 hip0 hip1 hpos1 (by decide) (by decide) hr01,
    by simpa using ratio_lt_of_scaledInterval 3 5 hip1 hip2 hpos2 (by decide) (by decide) hr12,
    by simpa using ratio_lt_of_scaledInterval 1 2 hip2 hip3 hpos3 (by decide) (by decide) hr23,
    by simpa using ratio_lt_of_scaledInterval 6 5 him3 him2 hposm2 (by decide) (by decide) hrm32,
    by simpa using ratio_lt_of_scaledInterval 13 10 him4 him3 hposm3 (by decide) (by decide) hrm43⟩

end Papers.arxiv_2208_14880
