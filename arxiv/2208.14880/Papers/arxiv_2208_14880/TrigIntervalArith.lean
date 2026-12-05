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
public import PaperLib.Data.Rat.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Verified Trigonometric Taylor Polynomials and Fixed-Point Interval Arithmetic

Verified trigonometric Maclaurin polynomial bounds (from
`PaperLib.Analysis.SpecialFunctions.TrigMaclaurinBounds`), reduced 1D moment integrands, and
outward-rounded fixed-point integer interval arithmetic at scale `quadScale = 100000` (built on
`ScaledInterval` from `PaperLib.Data.Rat.Interval`) supporting the certified Darboux quadrature
in `Papers/arxiv_2208_14880/TrigQuadrature.lean` (standard Lean axioms).

## Main declarations

* `Papers.arxiv_2208_14880.sinT7`, `Papers.arxiv_2208_14880.sinT9`,
  `Papers.arxiv_2208_14880.cosT6`, `Papers.arxiv_2208_14880.cosT8`,
  `Papers.arxiv_2208_14880.cosT12`, `Papers.arxiv_2208_14880.cosT14`: truncated Maclaurin
  enclosure polynomials and bounds (`sinT7_le_sin`, `sin_le_sinT9`, `cosT6_le_cos`,
  `cos_le_cosT8`, `cos_le_cosT12`, `cosT14_le_cos`).
* `Papers.arxiv_2208_14880.quadP`, `Papers.arxiv_2208_14880.quadQ`,
  `Papers.arxiv_2208_14880.quadFp`, `Papers.arxiv_2208_14880.quadFm`,
  `Papers.arxiv_2208_14880.exactZeroToSixth`: reduced 1D moment integrands.
* `Papers.arxiv_2208_14880.quadScale`, `Papers.arxiv_2208_14880.scaledScalePos`,
  `Papers.arxiv_2208_14880.scaledScale`, `Papers.arxiv_2208_14880.scaledDivPos`,
  `Papers.arxiv_2208_14880.ivSinT7`, `Papers.arxiv_2208_14880.ivSinT9`,
  `Papers.arxiv_2208_14880.ivCosT6`, `Papers.arxiv_2208_14880.ivCosT8`,
  `Papers.arxiv_2208_14880.ivCosT12`, `Papers.arxiv_2208_14880.ivCosT14`,
  `Papers.arxiv_2208_14880.piIv`, `Papers.arxiv_2208_14880.sqrt3Iv`,
  `Papers.arxiv_2208_14880.quadPIv`, `Papers.arxiv_2208_14880.quadQIv`,
  `Papers.arxiv_2208_14880.exactZeroToSixthIv`: fixed-point `ScaledInterval` evaluators and
  soundness theorems.

## Source correspondence

- `main.tex`:
  certified trigonometric enclosures and fixed-point interval arithmetic for the 1D moment ratios.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14880

/-! ### Part 1: Alternating Maclaurin Polynomial Bounds for `sin` and `cos` -/

noncomputable section

/-- Degree-7 Maclaurin lower-bound polynomial for `Real.sin` on `[0, 10]`. -/
def sinT7 (x : ℝ) : ℝ := Real.sinMaclaurinPoly 4 x

/-- Degree-9 Maclaurin upper-bound polynomial for `Real.sin` on `[0, 12]`. -/
def sinT9 (x : ℝ) : ℝ := Real.sinMaclaurinPoly 5 x

/-- Degree-6 Maclaurin lower-bound polynomial for `Real.cos` on `[-9, 9]`. -/
def cosT6 (x : ℝ) : ℝ := Real.cosMaclaurinPoly 4 x

/-- Degree-8 Maclaurin upper-bound polynomial for `Real.cos` on `[-11, 11]`. -/
def cosT8 (x : ℝ) : ℝ := Real.cosMaclaurinPoly 5 x

/-- Degree-12 Maclaurin upper-bound polynomial for `Real.cos` on `[-15, 15]`. -/
def cosT12 (x : ℝ) : ℝ := Real.cosMaclaurinPoly 7 x

/-- Degree-14 Maclaurin lower-bound polynomial for `Real.cos` on `[-17, 17]`. -/
def cosT14 (x : ℝ) : ℝ := Real.cosMaclaurinPoly 8 x

/-- Explicit polynomial expansion of `sinT7`. -/
theorem sinT7_def (x : ℝ) : sinT7 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 :=
  Real.sinMaclaurinPoly_four x

/-- Explicit polynomial expansion of `sinT9`. -/
theorem sinT9_def (x : ℝ) :
    sinT9 x = x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  dsimp only [sinT9]
  rw [Real.sinMaclaurinPoly_succ 4, Real.sinMaclaurinPoly_four]
  norm_num [Nat.factorial]

/-- Explicit polynomial expansion of `cosT6`. -/
theorem cosT6_def (x : ℝ) : cosT6 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 :=
  Real.cosMaclaurinPoly_four x

/-- Explicit polynomial expansion of `cosT8`. -/
theorem cosT8_def (x : ℝ) :
    cosT8 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  dsimp only [cosT8]
  rw [Real.cosMaclaurinPoly_succ 4, Real.cosMaclaurinPoly_four]
  norm_num [Nat.factorial]

/-- Explicit polynomial expansion of `cosT12`. -/
theorem cosT12_def (x : ℝ) :
    cosT12 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 := by
  dsimp only [cosT12]
  rw [Real.cosMaclaurinPoly_succ 6, Real.cosMaclaurinPoly_succ 5, Real.cosMaclaurinPoly_succ 4,
    Real.cosMaclaurinPoly_four]
  norm_num [Nat.factorial]
  ring

/-- Explicit polynomial expansion of `cosT14`. -/
theorem cosT14_def (x : ℝ) :
    cosT14 x = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 +
      x ^ 12 / 479001600 - x ^ 14 / 87178291200 := by
  dsimp only [cosT14]
  rw [Real.cosMaclaurinPoly_succ 7, Real.cosMaclaurinPoly_succ 6, Real.cosMaclaurinPoly_succ 5,
    Real.cosMaclaurinPoly_succ 4, Real.cosMaclaurinPoly_four]
  norm_num [Nat.factorial]
  ring

/-- For `x ∈ [0, 10]`, the degree-7 Maclaurin polynomial `sinT7 x` lower-bounds `Real.sin x`. -/
theorem sinT7_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 10) : sinT7 x ≤ Real.sin x :=
  Real.sinMaclaurin_le_sin (k := 4) (by decide) hx0 (by norm_num; nlinarith)

/-- For `x ∈ [0, 12]`, `Real.sin x` is upper-bounded by the degree-9 Maclaurin polynomial
`sinT9 x`. -/
theorem sin_le_sinT9 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 12) : Real.sin x ≤ sinT9 x :=
  Real.sin_le_sinMaclaurin (k := 5) (by decide) hx0 (by norm_num; nlinarith)

/-- For `|x| ≤ 9`, the degree-6 Maclaurin polynomial `cosT6 x` lower-bounds `Real.cos x`. -/
theorem cosT6_le_cos {x : ℝ} (hx : |x| ≤ 9) : cosT6 x ≤ Real.cos x :=
  Real.cosMaclaurin_le_cos (k := 4) (by decide) (by have := abs_le.1 hx; norm_num; nlinarith)

/-- For `|x| ≤ 11`, `Real.cos x` is upper-bounded by the degree-8 Maclaurin polynomial
`cosT8 x`. -/
theorem cos_le_cosT8 {x : ℝ} (hx : |x| ≤ 11) : Real.cos x ≤ cosT8 x :=
  Real.cos_le_cosMaclaurin (k := 5) (by decide) (by have := abs_le.1 hx; norm_num; nlinarith)

/-- For `|x| ≤ 15`, `Real.cos x` is upper-bounded by the degree-12 Maclaurin polynomial
`cosT12 x`. -/
theorem cos_le_cosT12 {x : ℝ} (hx : |x| ≤ 15) : Real.cos x ≤ cosT12 x :=
  Real.cos_le_cosMaclaurin (k := 7) (by decide) (by have := abs_le.1 hx; norm_num; nlinarith)

/-- For `|x| ≤ 17`, the degree-14 Maclaurin polynomial `cosT14 x` lower-bounds `Real.cos x`. -/
theorem cosT14_le_cos {x : ℝ} (hx : |x| ≤ 17) : cosT14 x ≤ Real.cos x :=
  Real.cosMaclaurin_le_cos (k := 8) (by decide) (by have := abs_le.1 hx; norm_num; nlinarith)

/-! ### Part 2: Exact Reduced 1D Moment Integrands -/

/-- Polynomial coefficient of $\theta$ in the trigonometric reduction of
$(a \cos u - b)_+^p$ for $p \in \{0, \dots, 4\}$. -/
def quadP (p : ℕ) (a b : ℝ) : ℝ :=
  match p with
  | 0 => 1 | 1 => -b | 2 => a ^ 2 / 2 + b ^ 2
  | 3 => -3 / 2 * a ^ 2 * b - b ^ 3 | 4 => 3 / 8 * a ^ 4 + 3 * a ^ 2 * b ^ 2 + b ^ 4 | _ => 0

/-- Polynomial coefficient of $\sin \theta$ in the trigonometric reduction of
$(a \cos u - b)_+^p$ for $p \in \{0, \dots, 4\}$. -/
def quadQ (p : ℕ) (a b : ℝ) : ℝ :=
  match p with
  | 0 => 0 | 1 => a | 2 => -3 / 2 * a * b
  | 3 => 2 / 3 * a ^ 3 + 11 / 6 * a * b ^ 2
  | 4 => -55 / 24 * a ^ 3 * b - 25 / 12 * a * b ^ 3 | _ => 0

/-- Reduced 1D positive-part moment integrand $F_p^+(v)$ on $[0, 1/2]$. -/
def quadFp (p : ℕ) (v : ℝ) : ℝ :=
  let s := Real.sin (Real.pi * v); let a := 2 * s; let b := 1 - 2 * s ^ 2
  if a ≤ b then 0
  else let θ := Real.arccos (b / a); (quadP p a b * θ + quadQ p a b * Real.sin θ) / Real.pi

/-- Reduced 1D negative-part moment integrand $F_p^-(v)$ on $[1/6, 1/2]$. -/
def quadFm (p : ℕ) (v : ℝ) : ℝ :=
  let s := Real.sin (Real.pi * v); let a := 2 * s; let b := 1 - 2 * s ^ 2
  if p % 2 = 0 then quadP p a b - quadFp p v else quadFp p v - quadP p a b

/-- Exact integral $2 \int_0^{1/6} (-1)^p P_p(a(v), b(v)) \, dv$ for $p = 2, 3, 4$. -/
def exactZeroToSixth (p : ℕ) : ℝ :=
  if p = 2 then 1 / 2 - 3 * Real.sqrt 3 / (8 * Real.pi)
  else if p = 3 then -1 / 2 + 3 * Real.sqrt 3 / (2 * Real.pi)
  else if p = 4 then 15 / 8 - 173 * Real.sqrt 3 / (64 * Real.pi) else 0

/-- Unfolding lemma for `quadP`. -/
theorem quadP_def (p : ℕ) (a b : ℝ) :
    quadP p a b = match p with
      | 0 => 1 | 1 => -b | 2 => a ^ 2 / 2 + b ^ 2
      | 3 => -3 / 2 * a ^ 2 * b - b ^ 3
      | 4 => 3 / 8 * a ^ 4 + 3 * a ^ 2 * b ^ 2 + b ^ 4 | _ => 0 := by rfl

/-- Unfolding lemma for `quadQ`. -/
theorem quadQ_def (p : ℕ) (a b : ℝ) :
    quadQ p a b = match p with
      | 0 => 0 | 1 => a | 2 => -3 / 2 * a * b
      | 3 => 2 / 3 * a ^ 3 + 11 / 6 * a * b ^ 2
      | 4 => -55 / 24 * a ^ 3 * b - 25 / 12 * a * b ^ 3 | _ => 0 := by rfl

/-- Unfolding lemma for `quadFp`. -/
theorem quadFp_def (p : ℕ) (v : ℝ) :
    quadFp p v =
      let s := Real.sin (Real.pi * v); let a := 2 * s; let b := 1 - 2 * s ^ 2
      if a ≤ b then 0 else let θ := Real.arccos (b / a)
        (quadP p a b * θ + quadQ p a b * Real.sin θ) / Real.pi := by rfl

/-- Unfolding lemma for `quadFm`. -/
theorem quadFm_def (p : ℕ) (v : ℝ) :
    quadFm p v =
      let s := Real.sin (Real.pi * v); let a := 2 * s; let b := 1 - 2 * s ^ 2
      if p % 2 = 0 then quadP p a b - quadFp p v else quadFp p v - quadP p a b := by rfl

/-- Unfolding lemma for `exactZeroToSixth`. -/
theorem exactZeroToSixth_def (p : ℕ) :
    exactZeroToSixth p =
      if p = 2 then 1 / 2 - 3 * Real.sqrt 3 / (8 * Real.pi)
      else if p = 3 then -1 / 2 + 3 * Real.sqrt 3 / (2 * Real.pi)
      else if p = 4 then 15 / 8 - 173 * Real.sqrt 3 / (64 * Real.pi) else 0 := by rfl

end

/-! ### Part 3: Fixed-Point Interval Helpers and Enclosures via `ScaledInterval` -/

/-- Fixed-point scaling factor (`10^5`) for `ScaledInterval` quadrature enclosures. -/
@[expose] def quadScale : ℕ := 100000

/-- Value identity `quadScale = 100000`. -/
theorem quadScale_def : quadScale = 100000 := rfl

/-- Outward-rounded rational scaling by `cn / cd` assuming `0 ≤ cn` and `0 < cd`. -/
@[expose] def scaledScalePos (cn : ℤ) (cd : ℕ) (x : ScaledInterval) : ScaledInterval :=
  ⟨ScaledInterval.floorDiv (cn * x.lo) cd, ScaledInterval.ceilDiv (cn * x.hi) cd⟩

/-- Outward-rounded rational scaling by `cn / cd` for arbitrary `cn : ℤ` and `0 < cd`. -/
@[expose] def scaledScale (cn : ℤ) (cd : ℕ) (x : ScaledInterval) : ScaledInterval :=
  if 0 ≤ cn then scaledScalePos cn cd x
  else ⟨ScaledInterval.floorDiv (cn * x.hi) cd, ScaledInterval.ceilDiv (cn * x.lo) cd⟩

/-- Totalized outward-rounded division `x / y` at scale `quadScale` (intended for `0 < y.lo`). -/
@[expose] def scaledDivPos (x y : ScaledInterval) : ScaledInterval :=
  (x.div? quadScale y).getD ⟨0, 0⟩

/-- Soundness of nonnegative rational scaling `scaledScalePos cn cd` for `0 ≤ cn`, `0 < cd`. -/
theorem scaledScalePos_mem {S : ℕ} {ix : ScaledInterval} {x : ℝ} {cn : ℤ} {cd : ℕ}
    (hcn : 0 ≤ cn) (hcd : 0 < cd) (hx : ix.mem S x) :
    (scaledScalePos cn cd ix).mem S (((cn : ℝ) / (cd : ℝ)) * x) := by
  have hcn' : (0 : ℝ) ≤ (cn : ℝ) := Int.cast_nonneg hcn
  have hcd' : (0 : ℝ) ≤ (cd : ℝ) := Nat.cast_nonneg cd
  have hqnn : (0 : ℝ) ≤ (cn : ℝ) / (cd : ℝ) := div_nonneg hcn' hcd'
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  rw [scaledScalePos, ScaledInterval.mem_mk]
  constructor
  · calc
      (ScaledInterval.floorDiv (cn * ix.lo) cd : ℝ) / S
          ≤ (((cn * ix.lo : ℤ) : ℝ) / cd) / S :=
        div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hcd) hS
      _ = ((cn : ℝ) / cd) * ((ix.lo : ℝ) / S) := by push_cast; ring
      _ ≤ ((cn : ℝ) / cd) * x := mul_le_mul_of_nonneg_left hx.1 hqnn
  · calc
      ((cn : ℝ) / cd) * x
          ≤ ((cn : ℝ) / cd) * ((ix.hi : ℝ) / S) := mul_le_mul_of_nonneg_left hx.2 hqnn
      _ = (((cn * ix.hi : ℤ) : ℝ) / cd) / S := by push_cast; ring
      _ ≤ (ScaledInterval.ceilDiv (cn * ix.hi) cd : ℝ) / S :=
        div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hcd) hS

/-- Soundness of general rational scaling `scaledScale cn cd` for `0 < cd`. -/
theorem scaledScale_mem {S : ℕ} {ix : ScaledInterval} {x : ℝ} {cn : ℤ} {cd : ℕ}
    (hcd : 0 < cd) (hx : ix.mem S x) :
    (scaledScale cn cd ix).mem S (((cn : ℝ) / (cd : ℝ)) * x) := by
  rw [scaledScale]
  split_ifs with hcn
  · exact scaledScalePos_mem hcn hcd hx
  · have hcn' : (cn : ℝ) ≤ 0 := by exact_mod_cast (Int.lt_of_not_ge hcn).le
    have hcd' : (0 : ℝ) ≤ (cd : ℝ) := Nat.cast_nonneg cd
    have hqnp : (cn : ℝ) / (cd : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hcn' hcd'
    have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    rw [ScaledInterval.mem_mk]
    constructor
    · calc
        (ScaledInterval.floorDiv (cn * ix.hi) cd : ℝ) / S
            ≤ (((cn * ix.hi : ℤ) : ℝ) / cd) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div hcd) hS
        _ = ((cn : ℝ) / cd) * ((ix.hi : ℝ) / S) := by push_cast; ring
        _ ≤ ((cn : ℝ) / cd) * x := mul_le_mul_of_nonpos_left hx.2 hqnp
    · calc
        ((cn : ℝ) / cd) * x
            ≤ ((cn : ℝ) / cd) * ((ix.lo : ℝ) / S) := mul_le_mul_of_nonpos_left hx.1 hqnp
        _ = (((cn * ix.lo : ℤ) : ℝ) / cd) / S := by push_cast; ring
        _ ≤ (ScaledInterval.ceilDiv (cn * ix.lo) cd : ℝ) / S :=
          div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv hcd) hS

/-- Soundness of positive-divisor interval division `scaledDivPos` at scale `quadScale` when
`0 < iy.lo`. -/
theorem scaledDivPos_mem {ix iy : ScaledInterval} {x y : ℝ}
    (hypos : 0 < iy.lo) (hx : ix.mem quadScale x) (hy : iy.mem quadScale y) :
    (scaledDivPos ix iy).mem quadScale (x / y) := by
  have hS : 0 < quadScale := by decide
  have hS' : (0 : ℝ) < quadScale := Nat.cast_pos.2 hS
  have hyhi : 0 < iy.hi := by
    have hle : (iy.lo : ℝ) ≤ (iy.hi : ℝ) :=
      (div_le_div_iff_of_pos_right hS').1 (hy.1.trans hy.2)
    exact hypos.trans_le (Int.cast_le.1 hle)
  have hdiv : ix.div? quadScale iy = some (ScaledInterval.divPos quadScale ix iy) :=
    (ite_eq_left_iff.mpr fun h ↦ absurd hypos h).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd hyhi h)
  have hmem := ScaledInterval.mem_div? hS hdiv hx hy
  simpa [scaledDivPos, hdiv] using hmem

/-- Exact point-interval containment at scale `quadScale`. -/
theorem mem_quadPoint (n : ℤ) : (ScaledInterval.mk n n).mem quadScale ((n : ℝ) / 100000) := by
  rw [ScaledInterval.mem_mk, quadScale_def]; norm_num

/-- Exact point-interval containment for `1` at scale `quadScale`. -/
theorem mem_quadOne : (ScaledInterval.mk quadScale quadScale).mem quadScale 1 := by
  rw [ScaledInterval.mem_mk, quadScale_def]; norm_num

/-- Exact point-interval containment for `0` at scale `quadScale`. -/
theorem mem_quadZero : (ScaledInterval.mk 0 0).mem quadScale 0 := by
  rw [ScaledInterval.mem_mk]; norm_num

/-- Horner interval evaluator for even-power Maclaurin tails `1 - x²/d₁ * (1 - x²/d₂ * ...)`. -/
@[expose] def ivEvenHorner (x2 : ScaledInterval) : List ℕ → ScaledInterval
  | [] => ⟨quadScale, quadScale⟩
  | d :: ds =>
      (⟨quadScale, quadScale⟩ : ScaledInterval).sub
        (scaledScalePos 1 d (x2.mul quadScale (ivEvenHorner x2 ds)))

private noncomputable def evenHorner (x2 : ℝ) : List ℕ → ℝ
  | [] => 1
  | d :: ds => 1 - (x2 * evenHorner x2 ds) / (d : ℝ)

private lemma ivEvenHorner_mem {ix2 : ScaledInterval} {x2 : ℝ} (hx2 : ix2.mem quadScale x2) :
    ∀ ds : List ℕ, (∀ d ∈ ds, 0 < d) →
      (ivEvenHorner ix2 ds).mem quadScale (evenHorner x2 ds)
  | [], _ => mem_quadOne
  | d :: ds, hds => by
      have hdpos : 0 < d := hds d (by simp)
      have ih := ivEvenHorner_mem hx2 ds fun k hk ↦ hds k (by simp [hk])
      have hmul := ScaledInterval.mem_mul (by decide : 0 < quadScale) hx2 ih
      have hsc := scaledScalePos_mem (by decide : (0 : ℤ) ≤ 1) hdpos hmul
      rw [show evenHorner x2 (d :: ds) =
          1 - (((1 : ℤ) : ℝ) / (d : ℝ)) * (x2 * evenHorner x2 ds) by
        rw [evenHorner]; push_cast; ring]
      exact ScaledInterval.mem_sub mem_quadOne hsc

private lemma ivSinEvenHorner_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (ix.mul quadScale (ivEvenHorner (ix.sq quadScale) ds)).mem quadScale
      (x * evenHorner (x * x) ds) := by
  have hx2 : (ix.sq quadScale).mem quadScale (x * x) := by
    simpa [sq] using ScaledInterval.mem_sq (by decide : 0 < quadScale) hx
  exact ScaledInterval.mem_mul (by decide : 0 < quadScale) hx (ivEvenHorner_mem hx2 ds hds)

private lemma ivCosEvenHorner_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x)
    (ds : List ℕ) (hds : ∀ d ∈ ds, 0 < d) :
    (ivEvenHorner (ix.sq quadScale) ds).mem quadScale (evenHorner (x * x) ds) := by
  have hx2 : (ix.sq quadScale).mem quadScale (x * x) := by
    simpa [sq] using ScaledInterval.mem_sq (by decide : 0 < quadScale) hx
  exact ivEvenHorner_mem hx2 ds hds

/-- Interval Horner evaluator for `sinT7`. -/
@[expose] def ivSinT7 (x : ScaledInterval) : ScaledInterval :=
  x.mul quadScale (ivEvenHorner (x.sq quadScale) [6, 20, 42])

/-- Interval Horner evaluator for `sinT9`. -/
@[expose] def ivSinT9 (x : ScaledInterval) : ScaledInterval :=
  x.mul quadScale (ivEvenHorner (x.sq quadScale) [6, 20, 42, 72])

/-- Interval Horner evaluator for `cosT6`. -/
@[expose] def ivCosT6 (x : ScaledInterval) : ScaledInterval :=
  ivEvenHorner (x.sq quadScale) [2, 12, 30]

/-- Interval Horner evaluator for `cosT8`. -/
@[expose] def ivCosT8 (x : ScaledInterval) : ScaledInterval :=
  ivEvenHorner (x.sq quadScale) [2, 12, 30, 56]

/-- Interval Horner evaluator for `cosT12`. -/
@[expose] def ivCosT12 (x : ScaledInterval) : ScaledInterval :=
  ivEvenHorner (x.sq quadScale) [2, 12, 30, 56, 90, 132]

/-- Interval Horner evaluator for `cosT14`. -/
@[expose] def ivCosT14 (x : ScaledInterval) : ScaledInterval :=
  ivEvenHorner (x.sq quadScale) [2, 12, 30, 56, 90, 132, 182]

/-- Soundness of the interval Horner evaluator `ivSinT7`. -/
theorem ivSinT7_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivSinT7 ix).mem quadScale (sinT7 x) := by
  have heq : sinT7 x = x * evenHorner (x * x) [6, 20, 42] := by
    rw [sinT7_def]; simp [evenHorner]; ring
  simpa [ivSinT7, heq] using ivSinEvenHorner_mem hx [6, 20, 42] (by decide)

/-- Soundness of the interval Horner evaluator `ivSinT9`. -/
theorem ivSinT9_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivSinT9 ix).mem quadScale (sinT9 x) := by
  have heq : sinT9 x = x * evenHorner (x * x) [6, 20, 42, 72] := by
    rw [sinT9_def]; simp [evenHorner]; ring
  simpa [ivSinT9, heq] using ivSinEvenHorner_mem hx [6, 20, 42, 72] (by decide)

/-- Soundness of the interval Horner evaluator `ivCosT6`. -/
theorem ivCosT6_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivCosT6 ix).mem quadScale (cosT6 x) := by
  have heq : cosT6 x = evenHorner (x * x) [2, 12, 30] := by
    rw [cosT6_def]; simp [evenHorner]; ring
  simpa [ivCosT6, heq] using ivCosEvenHorner_mem hx [2, 12, 30] (by decide)

/-- Soundness of the interval Horner evaluator `ivCosT8`. -/
theorem ivCosT8_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivCosT8 ix).mem quadScale (cosT8 x) := by
  have heq : cosT8 x = evenHorner (x * x) [2, 12, 30, 56] := by
    rw [cosT8_def]; simp [evenHorner]; ring
  simpa [ivCosT8, heq] using ivCosEvenHorner_mem hx [2, 12, 30, 56] (by decide)

/-- Soundness of the interval Horner evaluator `ivCosT12`. -/
theorem ivCosT12_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivCosT12 ix).mem quadScale (cosT12 x) := by
  have heq : cosT12 x = evenHorner (x * x) [2, 12, 30, 56, 90, 132] := by
    rw [cosT12_def]; simp [evenHorner]; ring
  simpa [ivCosT12, heq] using ivCosEvenHorner_mem hx [2, 12, 30, 56, 90, 132] (by decide)

/-- Soundness of the interval Horner evaluator `ivCosT14`. -/
theorem ivCosT14_mem {ix : ScaledInterval} {x : ℝ} (hx : ix.mem quadScale x) :
    (ivCosT14 ix).mem quadScale (cosT14 x) := by
  have heq : cosT14 x = evenHorner (x * x) [2, 12, 30, 56, 90, 132, 182] := by
    rw [cosT14_def]; simp [evenHorner]; ring
  simpa [ivCosT14, heq] using
    ivCosEvenHorner_mem hx [2, 12, 30, 56, 90, 132, 182] (by decide)

/-- Fixed-point enclosure `[3.14159, 3.14160]` for `Real.pi`. -/
@[expose] def piIv : ScaledInterval := ⟨314159, 314160⟩

/-- Fixed-point enclosure `[1.73205, 1.73206]` for `Real.sqrt 3`. -/
@[expose] def sqrt3Iv : ScaledInterval := ⟨173205, 173206⟩

/-- Enclosure soundness for `piIv` containing `Real.pi`. -/
theorem piIv_mem : piIv.mem quadScale Real.pi := by
  rw [piIv, ScaledInterval.mem_mk, quadScale_def]
  constructor <;> · norm_num; linarith [Real.pi_gt_d6, Real.pi_lt_d6]

/-- Enclosure soundness for `sqrt3Iv` containing `Real.sqrt 3`. -/
theorem sqrt3Iv_mem : sqrt3Iv.mem quadScale (Real.sqrt 3) := by
  rw [sqrt3Iv, ScaledInterval.mem_mk, quadScale_def]
  have hlo : ((173205 : ℝ) / 100000) ^ 2 ≤ 3 := by norm_num
  have hhi : 3 ≤ ((173206 : ℝ) / 100000) ^ 2 := by norm_num
  exact ⟨Real.le_sqrt_of_sq_le hlo, Real.sqrt_le_iff.2 ⟨by norm_num, hhi⟩⟩

/-- Interval evaluator for `quadP`. -/
@[expose] def quadPIv (p : ℕ) (aIv bIv : ScaledInterval) : ScaledInterval :=
  let a2 := aIv.sq quadScale; let b2 := bIv.sq quadScale
  match p with
  | 0 => ⟨quadScale, quadScale⟩
  | 1 => bIv.neg
  | 2 => (scaledScalePos 1 2 a2).add b2
  | 3 => (scaledScale (-3) 2 (a2.mul quadScale bIv)).sub (b2.mul quadScale bIv)
  | 4 =>
      ((scaledScalePos 3 8 (a2.sq quadScale)).add
        (scaledScalePos 3 1 (a2.mul quadScale b2))).add (b2.sq quadScale)
  | _ => ⟨0, 0⟩

/-- Interval evaluator for `quadQ`. -/
@[expose] def quadQIv (p : ℕ) (aIv bIv : ScaledInterval) : ScaledInterval :=
  let a2 := aIv.sq quadScale; let b2 := bIv.sq quadScale
  match p with
  | 0 => ⟨0, 0⟩
  | 1 => aIv
  | 2 => scaledScale (-3) 2 (aIv.mul quadScale bIv)
  | 3 =>
      (scaledScalePos 2 3 (a2.mul quadScale aIv)).add
        (scaledScalePos 11 6 (aIv.mul quadScale b2))
  | 4 =>
      (scaledScale (-55) 24 ((a2.mul quadScale aIv).mul quadScale bIv)).sub
        (scaledScalePos 25 12 (aIv.mul quadScale (b2.mul quadScale bIv)))
  | _ => ⟨0, 0⟩

/-- Interval evaluator for `exactZeroToSixth`. -/
@[expose] def exactZeroToSixthIv (p : ℕ) : ScaledInterval :=
  let r := scaledDivPos sqrt3Iv piIv
  match p with
  | 2 => (⟨50000, 50000⟩ : ScaledInterval).sub (scaledScalePos 3 8 r)
  | 3 => (⟨-50000, -50000⟩ : ScaledInterval).add (scaledScalePos 3 2 r)
  | 4 => (⟨187500, 187500⟩ : ScaledInterval).sub (scaledScalePos 173 64 r)
  | _ => ⟨0, 0⟩

/-- Soundness of the interval evaluator `quadPIv` for `quadP`. -/
theorem quadPIv_mem {p : ℕ} {aIv bIv : ScaledInterval} {a b : ℝ}
    (ha : aIv.mem quadScale a) (hb : bIv.mem quadScale b) :
    (quadPIv p aIv bIv).mem quadScale (quadP p a b) := by
  have ha2 : (aIv.sq quadScale).mem quadScale (a ^ 2) :=
    ScaledInterval.mem_sq (by decide : 0 < quadScale) ha
  have hb2 : (bIv.sq quadScale).mem quadScale (b ^ 2) :=
    ScaledInterval.mem_sq (by decide : 0 < quadScale) hb
  rcases p with _ | _ | _ | _ | _ | p
  · simpa [quadPIv, quadP_def] using mem_quadOne
  · simpa [quadPIv, quadP_def] using ScaledInterval.mem_neg hb
  · rw [quadPIv, quadP_def, show a ^ 2 / 2 + b ^ 2 =
        ((1 : ℤ) : ℝ) / (2 : ℕ) * a ^ 2 + b ^ 2 by push_cast; ring]
    exact ScaledInterval.mem_add (scaledScalePos_mem (by decide) (by decide) ha2) hb2
  · rw [quadPIv, quadP_def, show -3 / 2 * a ^ 2 * b - b ^ 3 =
        ((-3 : ℤ) : ℝ) / (2 : ℕ) * (a ^ 2 * b) - b ^ 2 * b by push_cast; ring]
    exact ScaledInterval.mem_sub
      (scaledScale_mem (by decide) (ScaledInterval.mem_mul (by decide) ha2 hb))
      (ScaledInterval.mem_mul (by decide) hb2 hb)
  · rw [quadPIv, quadP_def, show 3 / 8 * a ^ 4 + 3 * a ^ 2 * b ^ 2 + b ^ 4 =
        (((3 : ℤ) : ℝ) / (8 : ℕ) * (a ^ 2) ^ 2 +
          ((3 : ℤ) : ℝ) / (1 : ℕ) * (a ^ 2 * b ^ 2)) + (b ^ 2) ^ 2 by push_cast; ring]
    exact ScaledInterval.mem_add
      (ScaledInterval.mem_add
        (scaledScalePos_mem (by decide) (by decide) (ScaledInterval.mem_sq (by decide) ha2))
        (scaledScalePos_mem (by decide) (by decide) (ScaledInterval.mem_mul (by decide) ha2 hb2)))
      (ScaledInterval.mem_sq (by decide) hb2)
  · simp [quadPIv, quadP_def]

/-- Soundness of the interval evaluator `quadQIv` for `quadQ`. -/
theorem quadQIv_mem {p : ℕ} {aIv bIv : ScaledInterval} {a b : ℝ}
    (ha : aIv.mem quadScale a) (hb : bIv.mem quadScale b) :
    (quadQIv p aIv bIv).mem quadScale (quadQ p a b) := by
  have ha2 : (aIv.sq quadScale).mem quadScale (a ^ 2) :=
    ScaledInterval.mem_sq (by decide : 0 < quadScale) ha
  have hb2 : (bIv.sq quadScale).mem quadScale (b ^ 2) :=
    ScaledInterval.mem_sq (by decide : 0 < quadScale) hb
  rcases p with _ | _ | _ | _ | _ | p
  · simp [quadQIv, quadQ_def]
  · simpa [quadQIv, quadQ_def] using ha
  · rw [quadQIv, quadQ_def, show -3 / 2 * a * b =
        ((-3 : ℤ) : ℝ) / (2 : ℕ) * (a * b) by push_cast; ring]
    exact scaledScale_mem (by decide) (ScaledInterval.mem_mul (by decide) ha hb)
  · rw [quadQIv, quadQ_def, show 2 / 3 * a ^ 3 + 11 / 6 * a * b ^ 2 =
        ((2 : ℤ) : ℝ) / (3 : ℕ) * (a ^ 2 * a) + ((11 : ℤ) : ℝ) / (6 : ℕ) * (a * b ^ 2)
        by push_cast; ring]
    exact ScaledInterval.mem_add
      (scaledScalePos_mem (by decide) (by decide) (ScaledInterval.mem_mul (by decide) ha2 ha))
      (scaledScalePos_mem (by decide) (by decide) (ScaledInterval.mem_mul (by decide) ha hb2))
  · rw [quadQIv, quadQ_def, show -55 / 24 * a ^ 3 * b - 25 / 12 * a * b ^ 3 =
        ((-55 : ℤ) : ℝ) / (24 : ℕ) * (a ^ 2 * a * b) -
          ((25 : ℤ) : ℝ) / (12 : ℕ) * (a * (b ^ 2 * b)) by push_cast; ring]
    exact ScaledInterval.mem_sub
      (scaledScale_mem (by decide)
        (ScaledInterval.mem_mul (by decide) (ScaledInterval.mem_mul (by decide) ha2 ha) hb))
      (scaledScalePos_mem (by decide) (by decide)
        (ScaledInterval.mem_mul (by decide) ha (ScaledInterval.mem_mul (by decide) hb2 hb)))
  · simp [quadQIv, quadQ_def]

/-- Soundness of the interval evaluator `exactZeroToSixthIv` for `exactZeroToSixth`. -/
theorem exactZeroToSixthIv_mem (p : ℕ) :
    (exactZeroToSixthIv p).mem quadScale (exactZeroToSixth p) := by
  have hr : (scaledDivPos sqrt3Iv piIv).mem quadScale (Real.sqrt 3 / Real.pi) :=
    scaledDivPos_mem (by decide) sqrt3Iv_mem piIv_mem
  rcases p with _ | _ | _ | _ | _ | p
  · simp [exactZeroToSixthIv, exactZeroToSixth_def]
  · simp [exactZeroToSixthIv, exactZeroToSixth_def]
  · rw [exactZeroToSixth_def]; dsimp only [exactZeroToSixthIv]; simp only [↓reduceIte]
    rw [show 1 / 2 - 3 * Real.sqrt 3 / (8 * Real.pi) =
        ((50000 : ℤ) : ℝ) / 100000 - ((3 : ℤ) : ℝ) / (8 : ℕ) * (Real.sqrt 3 / Real.pi)
        by push_cast; ring]
    exact ScaledInterval.mem_sub (mem_quadPoint 50000)
      (scaledScalePos_mem (by decide) (by decide) hr)
  · rw [exactZeroToSixth_def]; dsimp only [exactZeroToSixthIv]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show -1 / 2 + 3 * Real.sqrt 3 / (2 * Real.pi) =
        ((-50000 : ℤ) : ℝ) / 100000 + ((3 : ℤ) : ℝ) / (2 : ℕ) * (Real.sqrt 3 / Real.pi)
        by push_cast; ring]
    exact ScaledInterval.mem_add (mem_quadPoint (-50000))
      (scaledScalePos_mem (by decide) (by decide) hr)
  · rw [exactZeroToSixth_def]; dsimp only [exactZeroToSixthIv]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    rw [show 15 / 8 - 173 * Real.sqrt 3 / (64 * Real.pi) =
        ((187500 : ℤ) : ℝ) / 100000 - ((173 : ℤ) : ℝ) / (64 : ℕ) * (Real.sqrt 3 / Real.pi)
        by push_cast; ring]
    exact ScaledInterval.mem_sub (mem_quadPoint 187500)
      (scaledScalePos_mem (by decide) (by decide) hr)
  · rw [exactZeroToSixth_def]; dsimp only [exactZeroToSixthIv]
    have hne : p + 5 ≠ 2 ∧ p + 5 ≠ 3 ∧ p + 5 ≠ 4 := by omega
    simp only [hne.1, hne.2.1, hne.2.2, ↓reduceIte]
    exact mem_quadZero

end Papers.arxiv_2208_14880
