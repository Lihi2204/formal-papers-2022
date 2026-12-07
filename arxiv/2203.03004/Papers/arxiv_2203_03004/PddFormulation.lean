module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v2),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2203_03004.SystemModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PDD Variable-Splitting Equivalence and WMMSE Surrogate Formulation

Formalization of the Penalty Dual Decomposition (PDD) variable-splitting reformulation, the
augmented Lagrangian penalty `Q_γ(S)`, the weighted MMSE (WMMSE) surrogate bound (Theorem 2), the
two literal Theorem 2 unit/scaling errata counterexamples, and the BSUM subproblem objective from
`arXiv:2203.03004v2`.

## Main declarations

* **Two-element constructors and Frobenius norm**: `Papers.arxiv_2203_03004.pairSel`,
  `Papers.arxiv_2203_03004.fin2Mat`, `Papers.arxiv_2203_03004.frobNormSq2x2`.
* **PDD equivalence and penalty**: `Papers.arxiv_2203_03004.PddObj`,
  `Papers.arxiv_2203_03004.channelTargetMatrix`, `Papers.arxiv_2203_03004.IsPddFeasible`,
  `Papers.arxiv_2203_03004.nomaOpt_equiv_pddOpt`, `Papers.arxiv_2203_03004.penaltyQ`,
  `Papers.arxiv_2203_03004.IsPddPenaltyFeasible`.
* **WMMSE reformulation and errata**: `Papers.arxiv_2203_03004.pddNatsObj`,
  `Papers.arxiv_2203_03004.wmmseF1`, `Papers.arxiv_2203_03004.wmmseF2`,
  `Papers.arxiv_2203_03004.pddBsumObj`, `Papers.arxiv_2203_03004.wmmseSurrogate`,
  `Papers.arxiv_2203_03004.wmmseSurrogateBits`,
  `Papers.arxiv_2203_03004.wmmseSurrogateLiteralLog2`,
  `Papers.arxiv_2203_03004.q1Opt`, `Papers.arxiv_2203_03004.q2Opt`,
  `Papers.arxiv_2203_03004.d1Opt`, `Papers.arxiv_2203_03004.d2Opt`,
  `Papers.arxiv_2203_03004.theorem2_wmmse_nats_eq`,
  `Papers.arxiv_2203_03004.theorem2_wmmse_bits_eq`,
  `Papers.arxiv_2203_03004.theorem2_literal_nats_counterexample`,
  `Papers.arxiv_2203_03004.theorem2_literal_log2_counterexample`,
  `Papers.arxiv_2203_03004.theorem2_lower_bound_le`,
  `Papers.arxiv_2203_03004.theorem2_lower_bound_tight`.

## Source correspondence

* Section III.A (`main.tex:392-481`): variable splitting (13),
  augmented Lagrangian (14)-(15), Theorem 2 WMMSE reformulation (16)-(23), and BSUM subproblem
  objective (24).

## Formalization Notes

* **Theorem 2 (eq. (16), `main.tex:436-439`)**: Mixes base-2 rate in (13) with `log(d_i)` in
  (16) without the `1 / log 2` scaling on the WMMSE surrogate. Both literal natural-log and
  literal base-2 interpretations fail (counterexamples formalized); dividing the WMMSE surrogate
  by `Real.log 2` repairs (16) and (23).
-/

public section

noncomputable section

open Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2203_03004

/-! ### 0. Shared Two-Element Constructors, Matrix Norms, and Quadratic Helpers -/

/-- Selector returning `a` at index `0` and `b` at index `1` on `Fin 2`. -/
def pairSel {α : Type*} (a b : α) (i : Fin 2) : α :=
  if i = 0 then a else b

/-- Definitional unfolding of `pairSel`. -/
theorem pairSel_def {α : Type*} (a b : α) (i : Fin 2) :
    pairSel a b i = if i = 0 then a else b :=
  (rfl)

/-- Value of `pairSel` at index `0`. -/
@[simp]
theorem pairSel_zero {α : Type*} (a b : α) : pairSel a b 0 = a := by
  rw [pairSel_def]; rfl

/-- Value of `pairSel` at index `1`. -/
@[simp]
theorem pairSel_one {α : Type*} (a b : α) : pairSel a b 1 = b := by
  rw [pairSel_def]; rfl

/-- Explicit `2 × 2` matrix constructor avoiding nested 2D notation. -/
def fin2Mat {α : Type*} (a00 a01 a10 a11 : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ pairSel (pairSel a00 a01 j) (pairSel a10 a11 j) i

/-- Definitional unfolding of `fin2Mat`. -/
theorem fin2Mat_def {α : Type*} (a00 a01 a10 a11 : α) :
    fin2Mat a00 a01 a10 a11 =
      Matrix.of fun i j ↦ pairSel (pairSel a00 a01 j) (pairSel a10 a11 j) i :=
  (rfl)

/-- `(0, 0)` entry of `fin2Mat`. -/
@[simp]
theorem fin2Mat_00 {α : Type*} (a00 a01 a10 a11 : α) :
    fin2Mat a00 a01 a10 a11 0 0 = a00 := by
  simp [fin2Mat_def]

/-- `(0, 1)` entry of `fin2Mat`. -/
@[simp]
theorem fin2Mat_01 {α : Type*} (a00 a01 a10 a11 : α) :
    fin2Mat a00 a01 a10 a11 0 1 = a01 := by
  simp [fin2Mat_def]

/-- `(1, 0)` entry of `fin2Mat`. -/
@[simp]
theorem fin2Mat_10 {α : Type*} (a00 a01 a10 a11 : α) :
    fin2Mat a00 a01 a10 a11 1 0 = a10 := by
  simp [fin2Mat_def]

/-- `(1, 1)` entry of `fin2Mat`. -/
@[simp]
theorem fin2Mat_11 {α : Type*} (a00 a01 a10 a11 : α) :
    fin2Mat a00 a01 a10 a11 1 1 = a11 := by
  simp [fin2Mat_def]

/-- Squared Frobenius norm `∑ i j, ‖A i j‖ ^ 2` for `2 × 2` complex matrices. -/
def frobNormSq2x2 (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2

/-- Definitional unfolding of `frobNormSq2x2`. -/
theorem frobNormSq2x2_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNormSq2x2 A = ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 :=
  (rfl)

/-- Expansion of `‖z - w‖ ^ 2` for complex scalars `z, w`. -/
theorem norm_sq_sub_complex (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 - 2 * (z * star w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Expansion of `‖z + w‖ ^ 2` for complex scalars `z, w`. -/
theorem norm_sq_add_complex (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (z * star w).re + ‖w‖ ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Symmetry of the real inner product `(star a * b).re = (a * star b).re`. -/
theorem re_star_mul_eq (a b : ℂ) : (star a * b).re = (a * star b).re := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- Scaling property `vecNormSq (c • w) = ‖c‖ ^ 2 * vecNormSq w`. -/
theorem vecNormSq_smul {N : ℕ} (c : ℂ) (w : Fin N → ℂ) :
    vecNormSq (c • w) = ‖c‖ ^ 2 * vecNormSq w := by
  simp only [vecNormSq_def, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]

/-- Quadratic expansion of `vecNormSq (w - p) - vecNormSq (wOpt - p)` around `wOpt`. -/
theorem vecNormSq_sub_diff {N : ℕ} (w wOpt p : Fin N → ℂ) :
    vecNormSq (w - p) - vecNormSq (wOpt - p) =
      vecNormSq (w - wOpt) + 2 * ((w - wOpt) ⬝ᵥ star (wOpt - p)).re := by
  have h : w - p = (w - wOpt) + (wOpt - p) := by abel
  rw [h]
  simp only [vecNormSq_def, Pi.add_apply, Pi.star_apply, norm_sq_add_complex, dotProduct,
    Complex.re_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Quadratic expansion of `vecNormSq w - vecNormSq wOpt` around `wOpt`. -/
theorem vecNormSq_diff {N : ℕ} (w wOpt : Fin N → ℂ) :
    vecNormSq w - vecNormSq wOpt =
      vecNormSq (w - wOpt) + 2 * ((w - wOpt) ⬝ᵥ star wOpt).re := by
  simpa using vecNormSq_sub_diff w wOpt 0

private lemma norm_sq_sub_diff_complex (z zOpt c : ℂ) :
    ‖z - c‖ ^ 2 - ‖zOpt - c‖ ^ 2 =
      ‖z - zOpt‖ ^ 2 + 2 * ((z - zOpt) * star (zOpt - c)).re := by
  have h : z - c = (z - zOpt) + (zOpt - c) := by ring
  rw [h, norm_sq_add_complex]
  ring

/-- Completing the square minimizes the real quadratic `a x^2 - 2 b x + c` at `x = b / a`. -/
theorem complete_sq_real_isMin {a b c : ℝ} (ha : 0 < a) (x : ℝ) :
    a * (b / a) ^ 2 - 2 * b * (b / a) + c ≤ a * x ^ 2 - 2 * b * x + c := by
  have h1 : a * x ^ 2 - 2 * b * x + c = a * (x - b / a) ^ 2 + (c - b ^ 2 / a) := by
    field_simp [ha.ne']; ring
  have h2 : a * (b / a) ^ 2 - 2 * b * (b / a) + c = c - b ^ 2 / a := by
    field_simp [ha.ne']; ring
  rw [h1, h2]
  exact le_add_of_nonneg_left (mul_nonneg ha.le (sq_nonneg _))

/-- Completing the square minimizes a complex Hermitian quadratic form with two quadratic penalty
terms at `(c0 + b0 c1 + b1 c2) / (a + b0 + b1)`. -/
theorem complete_sq_complex (a b0 b1 : ℝ) (hden : 0 < a + b0 + b1) (c0 c1 c2 z : ℂ) :
    let zOpt := (c0 + (b0 : ℂ) * c1 + (b1 : ℂ) * c2) / ((a + b0 + b1 : ℝ) : ℂ)
    a * ‖zOpt‖ ^ 2 - 2 * (zOpt * star c0).re + b0 * ‖zOpt - c1‖ ^ 2 + b1 * ‖zOpt - c2‖ ^ 2 ≤
      a * ‖z‖ ^ 2 - 2 * (z * star c0).re + b0 * ‖z - c1‖ ^ 2 + b1 * ‖z - c2‖ ^ 2 := by
  intro zOpt
  set A : ℝ := a + b0 + b1
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hA : (A : ℂ) = (a : ℂ) + (b0 : ℂ) + (b1 : ℂ) := by dsimp only [A]; push_cast; rfl
  have hlin : (a : ℂ) * zOpt - c0 + (b0 : ℂ) * (zOpt - c1) + (b1 : ℂ) * (zOpt - c2) = 0 := by
    have hz : zOpt = (c0 + (b0 : ℂ) * c1 + (b1 : ℂ) * c2) / (A : ℂ) := rfl
    rw [hz]; field_simp [hAC]; rw [hA]; ring
  have hre : ((z - zOpt) * star ((a : ℂ) * zOpt - c0 + (b0 : ℂ) * (zOpt - c1) +
      (b1 : ℂ) * (zOpt - c2))).re = 0 := by
    rw [hlin, star_zero, mul_zero, Complex.zero_re]
  have hz : ‖z‖ ^ 2 - ‖zOpt‖ ^ 2 = ‖z - zOpt‖ ^ 2 + 2 * ((z - zOpt) * star zOpt).re := by
    simpa using norm_sq_sub_diff_complex z zOpt 0
  have h1 := norm_sq_sub_diff_complex z zOpt c1
  have h2 := norm_sq_sub_diff_complex z zOpt c2
  have hcross : a * ((z - zOpt) * star zOpt).re - ((z - zOpt) * star c0).re +
      b0 * ((z - zOpt) * star (zOpt - c1)).re + b1 * ((z - zOpt) * star (zOpt - c2)).re =
      ((z - zOpt) * star ((a : ℂ) * zOpt - c0 + (b0 : ℂ) * (zOpt - c1) +
        (b1 : ℂ) * (zOpt - c2))).re := by
    simp only [← Complex.re_ofReal_mul, ← Complex.add_re, ← Complex.sub_re]
    congr 1
    simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hdiff : (a * ‖z‖ ^ 2 - 2 * (z * star c0).re + b0 * ‖z - c1‖ ^ 2 + b1 * ‖z - c2‖ ^ 2) -
      (a * ‖zOpt‖ ^ 2 - 2 * (zOpt * star c0).re + b0 * ‖zOpt - c1‖ ^ 2 +
        b1 * ‖zOpt - c2‖ ^ 2) = A * ‖z - zOpt‖ ^ 2 := by
    calc
      (a * ‖z‖ ^ 2 - 2 * (z * star c0).re + b0 * ‖z - c1‖ ^ 2 + b1 * ‖z - c2‖ ^ 2) -
          (a * ‖zOpt‖ ^ 2 - 2 * (zOpt * star c0).re + b0 * ‖zOpt - c1‖ ^ 2 +
            b1 * ‖zOpt - c2‖ ^ 2)
        = a * (‖z‖ ^ 2 - ‖zOpt‖ ^ 2) - 2 * ((z - zOpt) * star c0).re +
            b0 * (‖z - c1‖ ^ 2 - ‖zOpt - c1‖ ^ 2) + b1 * (‖z - c2‖ ^ 2 - ‖zOpt - c2‖ ^ 2) := by
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re]; ring
      _ = A * ‖z - zOpt‖ ^ 2 + 2 * (a * ((z - zOpt) * star zOpt).re -
            ((z - zOpt) * star c0).re + b0 * ((z - zOpt) * star (zOpt - c1)).re +
            b1 * ((z - zOpt) * star (zOpt - c2)).re) := by
          rw [hz, h1, h2]; dsimp only [A]; ring
      _ = A * ‖z - zOpt‖ ^ 2 := by rw [hcross, hre, mul_zero, add_zero]
  have hnn : 0 ≤ A * ‖z - zOpt‖ ^ 2 := mul_nonneg hden.le (sq_nonneg _)
  linarith

/-! ### 1. PDD Variable Set, Problem Equivalence, and Augmented Lagrangian Penalty -/

/-- Objective function of the PDD variable-splitting problem in bits per channel use. -/
def PddObj {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) : ℝ :=
  Real.logb 2 (1 + α1 ^ 2 * ‖T 0 0‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) +
    Real.logb 2 (1 + α2 ^ 2 * ‖T 1 1‖ ^ 2 /
      (α1 ^ 2 * ‖T 0 1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq))

/-- Definitional unfolding of `PddObj`. -/
theorem PddObj_def {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    PddObj α1 α2 T w1 w2 σh_sq σn_sq =
      Real.logb 2 (1 + α1 ^ 2 * ‖T 0 0‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) +
        Real.logb 2 (1 + α2 ^ 2 * ‖T 1 1‖ ^ 2 /
          (α1 ^ 2 * ‖T 0 1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) :=
  (rfl)

/-- Channel-beamformer inner-product target matrix `W^H * H^H` with entries
`T i j = star (chanInner (h j) (w i))`. -/
def channelTargetMatrix {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ star (chanInner (pairSel h1 h2 j) (pairSel w1 w2 i))

/-- Definitional unfolding of `channelTargetMatrix`. -/
theorem channelTargetMatrix_def {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) :
    channelTargetMatrix h1 h2 w1 w2 =
      Matrix.of fun i j ↦ star (chanInner (pairSel h1 h2 j) (pairSel w1 w2 i)) :=
  (rfl)

/-- Entrywise evaluation of `channelTargetMatrix`. -/
@[simp]
theorem channelTargetMatrix_apply {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (i j : Fin 2) :
    channelTargetMatrix h1 h2 w1 w2 i j =
      star (chanInner (pairSel h1 h2 j) (pairSel w1 w2 i)) := by
  rw [channelTargetMatrix_def]; rfl

/-- Matrix-product identity `channelTargetMatrix h1 h2 w1 w2 = W^H * H^H`. -/
theorem channelTargetMatrix_eq_conjTranspose_mul {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) :
    channelTargetMatrix h1 h2 w1 w2 =
      (Matrix.of fun n i ↦ pairSel w1 w2 i n)ᴴ * (Matrix.of fun j n ↦ pairSel h1 h2 j n)ᴴ := by
  ext i j
  simp only [channelTargetMatrix_apply, chanInner_def, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul, mul_comm]

/-- Equivalence between `PddObj` at `T = channelTargetMatrix h1 h2 w1 w2` and `nomaSumRate`. -/
theorem pddObj_eq_nomaSumRate {N : ℕ} (h1 h2 w1 w2 : Fin N → ℂ) (α1 α2 σh_sq σn_sq : ℝ) :
    PddObj α1 α2 (channelTargetMatrix h1 h2 w1 w2) w1 w2 σh_sq σn_sq =
      nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq := by
  simp only [PddObj_def, nomaSumRate_def, nomaUser1Rate_def, nomaUser2Rate_def,
    channelTargetMatrix_apply, pairSel_zero, pairSel_one, norm_star]

/-- Feasibility predicate for the variable-splitting PDD reformulation. -/
def IsPddFeasible {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P : ℝ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (α1 α2 αBar1 αBar2 : ℝ) : Prop :=
  v ∈ continuousPhaseVec M ∧
    vecNormSq wBar1 + vecNormSq wBar2 ≤ P ∧
    αBar1 ^ 2 + αBar2 ^ 2 = 1 ∧
    ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2 ∧
    T = channelTargetMatrix
      (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v) w1 w2 ∧
    TBar = T ∧ wBar1 = w1 ∧ wBar2 = w2 ∧ αBar1 = α1 ∧ αBar2 = α2

/-- Definitional equivalence for `IsPddFeasible`. -/
theorem isPddFeasible_iff {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P : ℝ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (α1 α2 αBar1 αBar2 : ℝ) :
    IsPddFeasible hAU1 hAU2 hIU1 hIU2 GAI P T TBar v w1 w2 wBar1 wBar2 α1 α2 αBar1 αBar2 ↔
      v ∈ continuousPhaseVec M ∧
        vecNormSq wBar1 + vecNormSq wBar2 ≤ P ∧
        αBar1 ^ 2 + αBar2 ^ 2 = 1 ∧
        ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2 ∧
        T = channelTargetMatrix
          (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v) w1 w2 ∧
        TBar = T ∧ wBar1 = w1 ∧ wBar2 = w2 ∧ αBar1 = α1 ∧ αBar2 = α2 :=
  Iff.rfl

/-- Exact bidirectional equivalence between the original NOMA problem and the PDD split problem:
every feasible NOMA tuple lifts to a feasible PDD tuple with equal objective, and conversely every
feasible PDD tuple projects to a feasible NOMA tuple with equal objective. -/
theorem nomaOpt_equiv_pddOpt {M N : ℕ} (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (P σh_sq σn_sq : ℝ) :
    (∀ w1 w2 v α1 α2,
      IsNomaFeasible hAU1 hAU2 hIU1 hIU2 GAI P w1 w2 v α1 α2 →
        ∃ T TBar wBar1 wBar2 αBar1 αBar2,
          IsPddFeasible hAU1 hAU2 hIU1 hIU2 GAI P T TBar v w1 w2 wBar1 wBar2
            α1 α2 αBar1 αBar2 ∧
          PddObj α1 α2 T w1 w2 σh_sq σn_sq =
            nomaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
              w1 w2 α1 α2 σh_sq σn_sq) ∧
    (∀ T TBar v w1 w2 wBar1 wBar2 α1 α2 αBar1 αBar2,
      IsPddFeasible hAU1 hAU2 hIU1 hIU2 GAI P T TBar v w1 w2 wBar1 wBar2 α1 α2 αBar1 αBar2 →
        IsNomaFeasible hAU1 hAU2 hIU1 hIU2 GAI P w1 w2 v α1 α2 ∧
          PddObj α1 α2 T w1 w2 σh_sq σn_sq =
            nomaSumRate (effectiveChannel hAU1 hIU1 GAI v) (effectiveChannel hAU2 hIU2 GAI v)
              w1 w2 α1 α2 σh_sq σn_sq) := by
  refine ⟨?_, ?_⟩
  · intro w1 w2 v α1 α2 hfeas
    rw [isNomaFeasible_iff] at hfeas
    rcases hfeas with ⟨hv, hpow, hα, hord⟩
    set h1 := effectiveChannel hAU1 hIU1 GAI v
    set h2 := effectiveChannel hAU2 hIU2 GAI v
    set T := channelTargetMatrix h1 h2 w1 w2
    refine ⟨T, T, w1, w2, α1, α2, ?_, pddObj_eq_nomaSumRate h1 h2 w1 w2 α1 α2 σh_sq σn_sq⟩
    rw [isPddFeasible_iff]
    refine ⟨hv, hpow, hα, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simpa [T, norm_star] using hord
  · intro T TBar v w1 w2 wBar1 wBar2 α1 α2 αBar1 αBar2 hfeas
    rw [isPddFeasible_iff] at hfeas
    rcases hfeas with ⟨hv, hpow, hα, hord, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨?_, pddObj_eq_nomaSumRate _ _ _ _ _ _ σh_sq σn_sq⟩
    rw [isNomaFeasible_iff]
    refine ⟨hv, hpow, hα, ?_⟩
    simpa [norm_star] using hord

/-- Augmented Lagrangian penalty term `Q_γ(S)` penalizing all equality-splitting residuals. -/
def penaltyQ {M N : ℕ} (γ : ℝ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (α1 α2 αBar1 αBar2 : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ)
    (lamA1 lamA2 : ℝ) : ℝ :=
  let h1 := effectiveChannel hAU1 hIU1 GAI v
  let h2 := effectiveChannel hAU2 hIU2 GAI v
  let W_H := channelTargetMatrix h1 h2 w1 w2
  (1 / (2 * γ)) *
    (vecNormSq (w1 - wBar1 + (γ : ℂ) • lamW1) + vecNormSq (w2 - wBar2 + (γ : ℂ) • lamW2) +
      (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - W_H i j + (γ : ℂ) * lamH i j‖ ^ 2) +
      (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2) +
      ((α1 - αBar1 + γ * lamA1) ^ 2 + (α2 - αBar2 + γ * lamA2) ^ 2))

/-- Definitional unfolding of `penaltyQ`. -/
theorem penaltyQ_def {M N : ℕ} (γ : ℝ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (α1 α2 αBar1 αBar2 : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ)
    (lamA1 lamA2 : ℝ) :
    penaltyQ γ v w1 w2 wBar1 wBar2 T TBar α1 α2 αBar1 αBar2 hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 =
      (1 / (2 * γ)) *
        (vecNormSq (w1 - wBar1 + (γ : ℂ) • lamW1) + vecNormSq (w2 - wBar2 + (γ : ℂ) • lamW2) +
          (∑ i : Fin 2, ∑ j : Fin 2,
            ‖T i j - channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
              (effectiveChannel hAU2 hIU2 GAI v) w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2) +
          ((α1 - αBar1 + γ * lamA1) ^ 2 + (α2 - αBar2 + γ * lamA2) ^ 2)) :=
  (rfl)

/-- Nonnegativity of `penaltyQ` for positive penalty parameter `γ`. -/
theorem penaltyQ_nonneg {M N : ℕ} {γ : ℝ} (hγ : 0 < γ) (v : Fin M → ℂ)
    (w1 w2 wBar1 wBar2 : Fin N → ℂ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (α1 α2 αBar1 αBar2 : ℝ) (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (lamW1 lamW2 : Fin N → ℂ)
    (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ) :
    0 ≤ penaltyQ γ v w1 w2 wBar1 wBar2 T TBar α1 α2 αBar1 αBar2 hAU1 hAU2 hIU1 hIU2 GAI
      lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  rw [penaltyQ_def]
  have hv1 := vecNormSq_nonneg (w1 - wBar1 + (γ : ℂ) • lamW1)
  have hv2 := vecNormSq_nonneg (w2 - wBar2 + (γ : ℂ) • lamW2)
  have hs1 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
      ‖T i j - channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hs2 : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

/-- Feasibility predicate for the augmented-Lagrangian PDD penalty subproblem. -/
def IsPddPenaltyFeasible {M N : ℕ} (P : ℝ) (TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 : ℝ) : Prop :=
  v ∈ continuousPhaseVec M ∧
    vecNormSq wBar1 + vecNormSq wBar2 ≤ P ∧
    αBar1 ^ 2 + αBar2 ^ 2 = 1 ∧
    ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2

/-- Definitional equivalence for `IsPddPenaltyFeasible`. -/
theorem isPddPenaltyFeasible_iff {M N : ℕ} (P : ℝ) (TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 : ℝ) :
    IsPddPenaltyFeasible P TBar v wBar1 wBar2 αBar1 αBar2 ↔
      v ∈ continuousPhaseVec M ∧
        vecNormSq wBar1 + vecNormSq wBar2 ≤ P ∧
        αBar1 ^ 2 + αBar2 ^ 2 = 1 ∧
        ‖TBar 1 1‖ ^ 2 ≤ ‖TBar 0 0‖ ^ 2 :=
  Iff.rfl

/-! ### 2. WMMSE Reformulation, BSUM Objective, Errata Counterexamples, and Repaired Bound -/

/-- Natural-logarithm objective corresponding to `PddObj` in nats per channel use. -/
def pddNatsObj {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) : ℝ :=
  Real.log (1 + α1 ^ 2 * ‖T 0 0‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) +
    Real.log (1 + α2 ^ 2 * ‖T 1 1‖ ^ 2 /
      (α1 ^ 2 * ‖T 0 1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq))

/-- Definitional unfolding of `pddNatsObj`. -/
theorem pddNatsObj_def {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq =
      Real.log (1 + α1 ^ 2 * ‖T 0 0‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) +
        Real.log (1 + α2 ^ 2 * ‖T 1 1‖ ^ 2 /
          (α1 ^ 2 * ‖T 0 1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)) :=
  (rfl)

/-- Scaling relation `pddNatsObj = Real.log 2 * PddObj`. -/
theorem pddNatsObj_eq_log_two_mul_pddObj {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq = Real.log 2 * PddObj α1 α2 T w1 w2 σh_sq σn_sq := by
  rw [pddNatsObj_def, PddObj_def, Real.logb, Real.logb]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]

/-- User 1 WMMSE mean-square-error function `f_1(q_1, S)`. -/
def wmmseF1 {N : ℕ} (q1 : ℂ) (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) : ℝ :=
  ‖1 - star q1 * (α1 : ℂ) * t11‖ ^ 2 +
    σh_sq * (vecNormSq ((star q1) • w1) + vecNormSq ((star q1) • w2)) +
    σn_sq * ‖q1‖ ^ 2

/-- Definitional unfolding of `wmmseF1`. -/
theorem wmmseF1_def {N : ℕ} (q1 : ℂ) (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    wmmseF1 q1 α1 t11 w1 w2 σh_sq σn_sq =
      ‖1 - star q1 * (α1 : ℂ) * t11‖ ^ 2 +
        σh_sq * (vecNormSq ((star q1) • w1) + vecNormSq ((star q1) • w2)) +
        σn_sq * ‖q1‖ ^ 2 :=
  (rfl)

/-- Simplified scalar form of `wmmseF1`. -/
theorem wmmseF1_eq {N : ℕ} (q1 : ℂ) (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    wmmseF1 q1 α1 t11 w1 w2 σh_sq σn_sq =
      ‖1 - star q1 * ((α1 : ℂ) * t11)‖ ^ 2 +
        (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq) * ‖q1‖ ^ 2 := by
  rw [wmmseF1_def, vecNormSq_smul, vecNormSq_smul, norm_star]
  ring

/-- User 2 WMMSE mean-square-error function `f_2(q_2, S)`. -/
def wmmseF2 {N : ℕ} (q2 : ℂ) (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) : ℝ :=
  ‖1 - star q2 * (α2 : ℂ) * t22‖ ^ 2 + α1 ^ 2 * ‖star q2 * t12‖ ^ 2 +
    σh_sq * (vecNormSq ((star q2) • w1) + vecNormSq ((star q2) • w2)) +
    σn_sq * ‖q2‖ ^ 2

/-- Definitional unfolding of `wmmseF2`. -/
theorem wmmseF2_def {N : ℕ} (q2 : ℂ) (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    wmmseF2 q2 α1 α2 t12 t22 w1 w2 σh_sq σn_sq =
      ‖1 - star q2 * (α2 : ℂ) * t22‖ ^ 2 + α1 ^ 2 * ‖star q2 * t12‖ ^ 2 +
        σh_sq * (vecNormSq ((star q2) • w1) + vecNormSq ((star q2) • w2)) +
        σn_sq * ‖q2‖ ^ 2 :=
  (rfl)

/-- Simplified scalar form of `wmmseF2`. -/
theorem wmmseF2_eq {N : ℕ} (q2 : ℂ) (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ)
    (σh_sq σn_sq : ℝ) :
    wmmseF2 q2 α1 α2 t12 t22 w1 w2 σh_sq σn_sq =
      ‖1 - star q2 * ((α2 : ℂ) * t22)‖ ^ 2 +
        (α1 ^ 2 * ‖t12‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq) * ‖q2‖ ^ 2 := by
  rw [wmmseF2_def, vecNormSq_smul, vecNormSq_smul, norm_mul, norm_star]
  ring

/-- BSUM inner subproblem objective `∑_{i=1}^2 d_i f_i(q_i, S) + Q_γ(S)` from equation (24)
(`main.tex:468`). -/
def pddBsumObj {M N : ℕ} (γ d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (αBar1 αBar2 σh_sq σn_sq : ℝ) (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (lamW1 lamW2 : Fin N → ℂ)
    (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ) : ℝ :=
  d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq +
    d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq +
    penaltyQ γ v w1 w2 wBar1 wBar2 T TBar α1 α2 αBar1 αBar2
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2

/-- Definitional unfolding of `pddBsumObj`. -/
theorem pddBsumObj_def {M N : ℕ} (γ d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ)
    (αBar1 αBar2 σh_sq σn_sq : ℝ) (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ)
    (GAI : Matrix (Fin M) (Fin N) ℂ) (lamW1 lamW2 : Fin N → ℂ)
    (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ) :
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 =
      d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq +
        d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq +
        penaltyQ γ v w1 w2 wBar1 wBar2 T TBar α1 α2 αBar1 αBar2
          hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 :=
  (rfl)

/-- Natural-log WMMSE surrogate `∑ (log d_i - d_i f_i(q_i)) + 2`. -/
def wmmseSurrogate {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  (Real.log d1 - d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq) +
    (Real.log d2 - d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) + 2

/-- Definitional unfolding of `wmmseSurrogate`. -/
theorem wmmseSurrogate_def {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
      (Real.log d1 - d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq) +
        (Real.log d2 - d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) + 2 :=
  (rfl)

/-- Repaired base-2 WMMSE surrogate obtaining bits per channel use by dividing by `Real.log 2`. -/
def wmmseSurrogateBits {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq / Real.log 2

/-- Definitional unfolding of `wmmseSurrogateBits`. -/
theorem wmmseSurrogateBits_def {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    wmmseSurrogateBits d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
      wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq / Real.log 2 :=
  (rfl)

/-- Literal base-2 reading of the unscaled WMMSE surrogate `∑ (logb 2 d_i - d_i f_i) + 2`. -/
def wmmseSurrogateLiteralLog2 {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  (Real.logb 2 d1 - d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq) +
    (Real.logb 2 d2 - d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) + 2

/-- Definitional unfolding of `wmmseSurrogateLiteralLog2`. -/
theorem wmmseSurrogateLiteralLog2_def {N : ℕ} (d1 d2 : ℝ) (q1 q2 : ℂ) (α1 α2 : ℝ)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    wmmseSurrogateLiteralLog2 d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
      (Real.logb 2 d1 - d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq) +
        (Real.logb 2 d2 - d2 * wmmseF2 q2 α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) + 2 :=
  (rfl)

/-- Optimal User 1 WMMSE equalizer `q_1^{opt}`. -/
def q1Opt {N : ℕ} (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℂ :=
  ((α1 : ℂ) * t11) /
    (((α1 ^ 2 * ‖t11‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq : ℝ) : ℂ))

/-- Definitional unfolding of `q1Opt`. -/
theorem q1Opt_def {N : ℕ} (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    q1Opt α1 t11 w1 w2 σh_sq σn_sq =
      ((α1 : ℂ) * t11) /
        (((α1 ^ 2 * ‖t11‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq : ℝ) : ℂ)) :=
  (rfl)

/-- Optimal User 2 WMMSE equalizer `q_2^{opt}`. -/
def q2Opt {N : ℕ} (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℂ :=
  ((α2 : ℂ) * t22) /
    (((α2 ^ 2 * ‖t22‖ ^ 2 + α1 ^ 2 * ‖t12‖ ^ 2 +
      σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq : ℝ) : ℂ))

/-- Definitional unfolding of `q2Opt`. -/
theorem q2Opt_def {N : ℕ} (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    q2Opt α1 α2 t12 t22 w1 w2 σh_sq σn_sq =
      ((α2 : ℂ) * t22) /
        (((α2 ^ 2 * ‖t22‖ ^ 2 + α1 ^ 2 * ‖t12‖ ^ 2 +
          σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq : ℝ) : ℂ)) :=
  (rfl)

/-- Optimal User 1 WMMSE weight `d_1^{opt}`. -/
def d1Opt {N : ℕ} (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  1 + α1 ^ 2 * ‖t11‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)

/-- Definitional unfolding of `d1Opt`. -/
theorem d1Opt_def {N : ℕ} (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    d1Opt α1 t11 w1 w2 σh_sq σn_sq =
      1 + α1 ^ 2 * ‖t11‖ ^ 2 / (σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq) :=
  (rfl)

/-- Optimal User 2 WMMSE weight `d_2^{opt}`. -/
def d2Opt {N : ℕ} (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) : ℝ :=
  1 + α2 ^ 2 * ‖t22‖ ^ 2 /
    (α1 ^ 2 * ‖t12‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq)

/-- Definitional unfolding of `d2Opt`. -/
theorem d2Opt_def {N : ℕ} (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ) (σh_sq σn_sq : ℝ) :
    d2Opt α1 α2 t12 t22 w1 w2 σh_sq σn_sq =
      1 + α2 ^ 2 * ‖t22‖ ^ 2 /
        (α1 ^ 2 * ‖t12‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq) :=
  (rfl)

/-- `d1Opt ≥ 1` under nonnegative interference-plus-noise denominator. -/
theorem d1Opt_ge_one {N : ℕ} (α1 : ℝ) (t11 : ℂ) (w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ}
    (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) :
    1 ≤ d1Opt α1 t11 w1 w2 σh_sq σn_sq := by
  rw [d1Opt_def]
  have hden : 0 ≤ σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq :=
    add_nonneg (mul_nonneg hσh (add_nonneg (vecNormSq_nonneg w1) (vecNormSq_nonneg w2))) hσn
  exact le_add_of_nonneg_right (div_nonneg (by positivity) hden)

/-- `d2Opt ≥ 1` under nonnegative interference-plus-noise denominator. -/
theorem d2Opt_ge_one {N : ℕ} (α1 α2 : ℝ) (t12 t22 : ℂ) (w1 w2 : Fin N → ℂ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 ≤ σn_sq) :
    1 ≤ d2Opt α1 α2 t12 t22 w1 w2 σh_sq σn_sq := by
  rw [d2Opt_def]
  have hv1 := vecNormSq_nonneg w1
  have hv2 := vecNormSq_nonneg w2
  have hden : 0 ≤ α1 ^ 2 * ‖t12‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq := by
    positivity
  exact le_add_of_nonneg_right (div_nonneg (by positivity) hden)

private lemma wmmse_scalar_exact {a : ℂ} {D : ℝ} (hD : 0 < D) (d : ℝ) (hd : 0 < d) (q : ℂ) :
    let qOpt : ℂ := a / ((‖a‖ ^ 2 + D : ℝ) : ℂ)
    let dOpt : ℝ := 1 + ‖a‖ ^ 2 / D
    let f : ℂ → ℝ := fun q ↦ ‖1 - star q * a‖ ^ 2 + D * ‖q‖ ^ 2
    Real.log dOpt - (Real.log d - d * f q + 1) =
      d * (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + (d / dOpt - 1 - Real.log (d / dOpt)) := by
  intro qOpt dOpt f
  have hA : 0 < ‖a‖ ^ 2 + D := by positivity
  have hdOpt : 0 < dOpt := by dsimp only [dOpt]; positivity
  have hdOpt_eq : dOpt = (‖a‖ ^ 2 + D) / D := by
    dsimp only [dOpt]; field_simp [hD.ne']; ring
  have hf_eq : f q = (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + 1 / dOpt := by
    have hqOpt_norm : ‖qOpt‖ ^ 2 = ‖a‖ ^ 2 / (‖a‖ ^ 2 + D) ^ 2 := by
      dsimp only [qOpt]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, div_pow]
    have hre_qOpt : (star q * qOpt).re = (star q * a).re / (‖a‖ ^ 2 + D) := by
      dsimp only [qOpt]
      rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← mul_assoc, mul_comm (star q) _, mul_assoc,
        Complex.re_ofReal_mul]
      ring
    have hf1 : f q = 1 - 2 * (star q * a).re + (‖a‖ ^ 2 + D) * ‖q‖ ^ 2 := by
      dsimp only [f]
      rw [norm_sq_sub_complex, norm_mul, norm_star, mul_pow, norm_one, one_pow,
        one_mul, star_mul, star_star, mul_comm (star a) q, ← re_star_mul_eq q a]
      ring
    have hf2 : (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + 1 / dOpt =
        (‖a‖ ^ 2 + D) * (‖q‖ ^ 2 - 2 * (q * star qOpt).re + ‖qOpt‖ ^ 2) +
          D / (‖a‖ ^ 2 + D) := by
      rw [norm_sq_sub_complex, hdOpt_eq, one_div_div]
    rw [hf1, hf2, ← re_star_mul_eq, hre_qOpt, hqOpt_norm]
    field_simp [hA.ne']
    ring
  have hlog : Real.log dOpt - Real.log d = -Real.log (d / dOpt) := by
    rw [Real.log_div hd.ne' hdOpt.ne']; ring
  rw [hf_eq]
  calc
    Real.log dOpt - (Real.log d - d * ((‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + 1 / dOpt) + 1)
      = d * (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + (d / dOpt - 1 + (Real.log dOpt - Real.log d)) := by
        ring
    _ = d * (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 + (d / dOpt - 1 - Real.log (d / dOpt)) := by
        rw [hlog]; ring

private lemma wmmse_scalar_le {a : ℂ} {D : ℝ} (hD : 0 < D) {d : ℝ} (hd : 0 < d) (q : ℂ) :
    Real.log d - d * (‖1 - star q * a‖ ^ 2 + D * ‖q‖ ^ 2) + 1 ≤
      Real.log (1 + ‖a‖ ^ 2 / D) := by
  have hex := wmmse_scalar_exact (a := a) hD d hd q
  have hA : 0 ≤ d * (‖a‖ ^ 2 + D) * ‖q - a / ((‖a‖ ^ 2 + D : ℝ) : ℂ)‖ ^ 2 := by positivity
  have hdOpt : 0 < 1 + ‖a‖ ^ 2 / D := by positivity
  have hlog : 0 ≤ d / (1 + ‖a‖ ^ 2 / D) - 1 - Real.log (d / (1 + ‖a‖ ^ 2 / D)) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hd hdOpt))
  linarith

private lemma wmmse_scalar_eq_iff {a : ℂ} {D : ℝ} (hD : 0 < D) {d : ℝ} (hd : 0 < d) (q : ℂ) :
    Real.log d - d * (‖1 - star q * a‖ ^ 2 + D * ‖q‖ ^ 2) + 1 = Real.log (1 + ‖a‖ ^ 2 / D) ↔
      q = a / ((‖a‖ ^ 2 + D : ℝ) : ℂ) ∧ d = 1 + ‖a‖ ^ 2 / D := by
  set qOpt : ℂ := a / ((‖a‖ ^ 2 + D : ℝ) : ℂ)
  set dOpt : ℝ := 1 + ‖a‖ ^ 2 / D
  have hA : 0 < ‖a‖ ^ 2 + D := by positivity
  have hdOpt : 0 < dOpt := by dsimp only [dOpt]; positivity
  have hex := wmmse_scalar_exact (a := a) hD d hd q
  have ht1 : 0 ≤ d * (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 := by positivity
  have ht2 : 0 ≤ d / dOpt - 1 - Real.log (d / dOpt) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hd hdOpt))
  constructor
  · intro heq
    have hq0 : d * (‖a‖ ^ 2 + D) * ‖q - qOpt‖ ^ 2 = 0 := by linarith
    have hd0 : d / dOpt - 1 - Real.log (d / dOpt) = 0 := by linarith
    have hq_norm : ‖q - qOpt‖ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hq0 with hda | hnorm
      · exact absurd hda (mul_pos hd hA).ne'
      · exact hnorm
    have hq : q = qOpt := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq_norm))
    have hd_eq : d = dOpt := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hd hdOpt)
        fun h1 ↦ hne ((div_eq_one_iff_eq hdOpt.ne').mp h1)
      linarith
    exact ⟨hq, hd_eq⟩
  · rintro ⟨hq, hd_eq⟩
    rw [hq, hd_eq]
    have heq' := wmmse_scalar_exact (a := a) hD dOpt hdOpt qOpt
    dsimp only at heq'
    have hq0 : qOpt - a / ((‖a‖ ^ 2 + D : ℝ) : ℂ) = 0 := sub_self _
    have hd0 : dOpt / (1 + ‖a‖ ^ 2 / D) = 1 := div_self hdOpt.ne'
    rw [hq0, hd0, norm_zero, zero_pow two_ne_zero, mul_zero, Real.log_one, sub_self,
      zero_add] at heq'
    linarith

/-- **Repaired Theorem 2 (nats)**: the natural-log WMMSE surrogate is always bounded above by
`pddNatsObj`, with equality if and only if `(q1, q2, d1, d2) = (q1Opt, q2Opt, d1Opt, d2Opt)`. -/
theorem theorem2_wmmse_nats_eq {N : ℕ} (d1 d2 : ℝ) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq ≤
        pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq ∧
      (wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
          pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq ↔
        q1 = q1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq ∧
          q2 = q2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq ∧
          d1 = d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq ∧
          d2 = d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) := by
  set D1 := σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq
  set D2 := α1 ^ 2 * ‖T 0 1‖ ^ 2 + σh_sq * (vecNormSq w1 + vecNormSq w2) + σn_sq
  have hv1 := vecNormSq_nonneg w1
  have hv2 := vecNormSq_nonneg w2
  have hD1 : 0 < D1 := by dsimp only [D1]; nlinarith
  have hD2 : 0 < D2 := by dsimp only [D2]; positivity
  set a1 : ℂ := (α1 : ℂ) * T 0 0
  set a2 : ℂ := (α2 : ℂ) * T 1 1
  have ha1 : ‖a1‖ ^ 2 = α1 ^ 2 * ‖T 0 0‖ ^ 2 := by
    dsimp only [a1]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have ha2 : ‖a2‖ ^ 2 = α2 ^ 2 * ‖T 1 1‖ ^ 2 := by
    dsimp only [a2]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hle1 := wmmse_scalar_le (a := a1) hD1 hd1 q1
  have hle2 := wmmse_scalar_le (a := a2) hD2 hd2 q2
  have hsur : wmmseSurrogate d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
      (Real.log d1 - d1 * (‖1 - star q1 * a1‖ ^ 2 + D1 * ‖q1‖ ^ 2) + 1) +
        (Real.log d2 - d2 * (‖1 - star q2 * a2‖ ^ 2 + D2 * ‖q2‖ ^ 2) + 1) := by
    rw [wmmseSurrogate_def, wmmseF1_eq, wmmseF2_eq]; dsimp only [a1, a2, D1, D2]; ring
  have hobj : pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq =
      Real.log (1 + ‖a1‖ ^ 2 / D1) + Real.log (1 + ‖a2‖ ^ 2 / D2) := by
    rw [pddNatsObj_def, ha1, ha2]
  refine ⟨by rw [hsur, hobj]; linarith, ?_⟩
  rw [hsur, hobj]
  have heq1 := wmmse_scalar_eq_iff (a := a1) hD1 hd1 q1
  have heq2 := wmmse_scalar_eq_iff (a := a2) hD2 hd2 q2
  have hq1Opt : a1 / ((‖a1‖ ^ 2 + D1 : ℝ) : ℂ) = q1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq := by
    rw [q1Opt_def, ha1]; dsimp only [a1, D1]; congr 2; ring
  have hq2Opt :
      a2 / ((‖a2‖ ^ 2 + D2 : ℝ) : ℂ) = q2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq := by
    rw [q2Opt_def, ha2]; dsimp only [a2, D2]; congr 2; ring
  have hd1Opt : 1 + ‖a1‖ ^ 2 / D1 = d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq := by
    rw [d1Opt_def, ha1]
  have hd2Opt : 1 + ‖a2‖ ^ 2 / D2 = d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq := by
    rw [d2Opt_def, ha2]
  constructor
  · intro heq
    have h1 : Real.log d1 - d1 * (‖1 - star q1 * a1‖ ^ 2 + D1 * ‖q1‖ ^ 2) + 1 =
        Real.log (1 + ‖a1‖ ^ 2 / D1) := by linarith
    have h2 : Real.log d2 - d2 * (‖1 - star q2 * a2‖ ^ 2 + D2 * ‖q2‖ ^ 2) + 1 =
        Real.log (1 + ‖a2‖ ^ 2 / D2) := by linarith
    obtain ⟨hq1, hd1'⟩ := heq1.mp h1
    obtain ⟨hq2, hd2'⟩ := heq2.mp h2
    exact ⟨hq1.trans hq1Opt, hq2.trans hq2Opt, hd1'.trans hd1Opt, hd2'.trans hd2Opt⟩
  · rintro ⟨hq1, hq2, hd1', hd2'⟩
    have h1 := heq1.mpr ⟨hq1.trans hq1Opt.symm, hd1'.trans hd1Opt.symm⟩
    have h2 := heq2.mpr ⟨hq2.trans hq2Opt.symm, hd2'.trans hd2Opt.symm⟩
    linarith

/-- **Repaired Theorem 2 (bits)**: dividing the WMMSE surrogate by `Real.log 2` matches `PddObj`
exactly in bits per channel use, with unique equality at `(q1Opt, q2Opt, d1Opt, d2Opt)`. -/
theorem theorem2_wmmse_bits_eq {N : ℕ} (d1 d2 : ℝ) (hd1 : 0 < d1) (hd2 : 0 < d2)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ) (w1 w2 : Fin N → ℂ)
    {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    wmmseSurrogateBits d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq ≤
        PddObj α1 α2 T w1 w2 σh_sq σn_sq ∧
      (wmmseSurrogateBits d1 d2 q1 q2 α1 α2 T w1 w2 σh_sq σn_sq =
          PddObj α1 α2 T w1 w2 σh_sq σn_sq ↔
        q1 = q1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq ∧
          q2 = q2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq ∧
          d1 = d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq ∧
          d2 = d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hle, heq_iff⟩ := theorem2_wmmse_nats_eq d1 d2 hd1 hd2 q1 q2 α1 α2 T w1 w2 hσh hσn
  rw [pddNatsObj_eq_log_two_mul_pddObj] at hle heq_iff
  rw [wmmseSurrogateBits_def]
  refine ⟨(div_le_iff₀' hlog2).mpr hle, ?_⟩
  rw [div_eq_iff hlog2.ne', mul_comm _ (Real.log 2)]
  exact heq_iff

/-- **Case 1 Erratum (Theorem 2, natural-log reading)**: on the canonical unit-gain point
`α1 = α2 = 1`, `T = I`, `w1 = w2 = 0`, `σh_sq = 0`, `σn_sq = 1`, `PddObj` equals `2` bits whereas
the supremum of `wmmseSurrogate` over `0 < d1, 0 < d2` and `q1, q2 : ℂ` equals `2 * Real.log 2`,
strictly differing from `2`. -/
theorem theorem2_literal_nats_counterexample :
    let w0 : Fin 1 → ℂ := 0
    let T1 : Matrix (Fin 2) (Fin 2) ℂ := 1
    PddObj 1 1 T1 w0 w0 0 1 = 2 ∧
      sSup {r : ℝ | ∃ d1 > 0, ∃ d2 > 0, ∃ q1 q2 : ℂ,
        r = wmmseSurrogate d1 d2 q1 q2 1 1 T1 w0 w0 0 1} = 2 * Real.log 2 ∧
      2 * Real.log 2 ≠ PddObj 1 1 T1 w0 w0 0 1 := by
  dsimp only
  set w0 : Fin 1 → ℂ := 0
  set T1 : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hpdd : PddObj 1 1 T1 w0 w0 0 1 = 2 := by
    simp only [PddObj_def, T1, Matrix.one_apply, ↓reduceIte, norm_one, one_pow, mul_one,
      add_zero, zero_mul, zero_add, div_one, zero_ne_one, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_add_one_eq_two]
    rw [Real.logb_self_eq_one one_lt_two]
    norm_num
  have hnats : pddNatsObj 1 1 T1 w0 w0 0 1 = 2 * Real.log 2 := by
    rw [pddNatsObj_eq_log_two_mul_pddObj, hpdd]; ring
  have hne : 2 * Real.log 2 ≠ 2 := by linarith [Real.log_two_lt_d9]
  refine ⟨hpdd, ?_, ?_⟩
  · apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · exact ⟨_, 2, by norm_num, 2, by norm_num, 1 / 2, 1 / 2, rfl⟩
    · rintro r ⟨d1, hd1, d2, hd2, q1, q2, rfl⟩
      linarith [(theorem2_wmmse_nats_eq d1 d2 hd1 hd2 q1 q2 1 1 T1 w0 w0 le_rfl zero_lt_one).1]
    · intro w hw
      refine ⟨2 * Real.log 2, ⟨2, by norm_num, 2, by norm_num, 1 / 2, 1 / 2, ?_⟩, hw⟩
      have hopt := (theorem2_wmmse_nats_eq 2 2 (by norm_num) (by norm_num) (1 / 2) (1 / 2)
        1 1 T1 w0 w0 le_rfl zero_lt_one).2.mpr ⟨by simp [q1Opt_def, T1]; norm_num,
        by simp [q2Opt_def, T1]; norm_num, by simp [d1Opt_def, T1]; norm_num,
        by simp [d2Opt_def, T1]; norm_num⟩
      linarith
  · rwa [hpdd]

/-- **Case 1 Erratum (Theorem 2, literal base-2 reading)**: at `T = 0`, `w1 = w2 = 0`,
`σh_sq = 0`, `σn_sq = 1`, `PddObj = 0`, yet the literal `logb 2` expression at
`d1 = d2 = 1 / Real.log 2, q1 = q2 = 0` is strictly positive and strictly exceeds its value at
`d_i^{opt} = 1`. -/
theorem theorem2_literal_log2_counterexample :
    let w0 : Fin 1 → ℂ := 0
    let T0 : Matrix (Fin 2) (Fin 2) ℂ := 0
    PddObj 1 1 T0 w0 w0 0 1 = 0 ∧
      wmmseSurrogateLiteralLog2 1 1 0 0 1 1 T0 w0 w0 0 1 = 0 ∧
      0 < wmmseSurrogateLiteralLog2 (1 / Real.log 2) (1 / Real.log 2) 0 0 1 1 T0 w0 w0 0 1 ∧
      wmmseSurrogateLiteralLog2 1 1 0 0 1 1 T0 w0 w0 0 1 <
        wmmseSurrogateLiteralLog2 (1 / Real.log 2) (1 / Real.log 2) 0 0 1 1 T0 w0 w0 0 1 := by
  dsimp only
  set w0 : Fin 1 → ℂ := 0
  set T0 : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hpdd : PddObj 1 1 T0 w0 w0 0 1 = 0 := by simp [PddObj_def, T0]
  have h1 : wmmseSurrogateLiteralLog2 1 1 0 0 1 1 T0 w0 w0 0 1 = 0 := by
    simp [wmmseSurrogateLiteralLog2_def, wmmseF1_def, wmmseF2_def, T0]; norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlt_sub : Real.log (Real.log 2) < Real.log 2 - 1 :=
    Real.log_lt_sub_one_of_pos hlog2_pos hlog2_lt.ne
  have hval : wmmseSurrogateLiteralLog2 (1 / Real.log 2) (1 / Real.log 2) 0 0 1 1 T0 w0 w0 0 1 =
      2 * ((Real.log 2 - 1 - Real.log (Real.log 2)) / Real.log 2) := by
    rw [wmmseSurrogateLiteralLog2_def, wmmseF1_eq, wmmseF2_eq]
    simp only [T0, Matrix.zero_apply, star_zero, zero_mul, sub_zero, norm_one, one_pow,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.logb, one_div, Real.log_inv]
    field_simp [hlog2_pos.ne']
    ring
  have hpos : 0 < 2 * ((Real.log 2 - 1 - Real.log (Real.log 2)) / Real.log 2) :=
    mul_pos zero_lt_two (div_pos (by linarith) hlog2_pos)
  rw [← hval] at hpos
  exact ⟨hpdd, h1, hpos, by linarith⟩

/-- Locally tight lower bound (nats and bits) at arbitrary reference points `(q1Opt S0, d1Opt S0)`
evaluated at `S`. -/
theorem theorem2_lower_bound_le {N : ℕ} (q1_0 q2_0 : ℂ) (d1_0 d2_0 : ℝ)
    (hd1 : 0 < d1_0) (hd2 : 0 < d2_0) (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    wmmseSurrogate d1_0 d2_0 q1_0 q2_0 α1 α2 T w1 w2 σh_sq σn_sq ≤
        pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq ∧
      wmmseSurrogateBits d1_0 d2_0 q1_0 q2_0 α1 α2 T w1 w2 σh_sq σn_sq ≤
        PddObj α1 α2 T w1 w2 σh_sq σn_sq :=
  ⟨(theorem2_wmmse_nats_eq d1_0 d2_0 hd1 hd2 q1_0 q2_0 α1 α2 T w1 w2 hσh hσn).1,
   (theorem2_wmmse_bits_eq d1_0 d2_0 hd1 hd2 q1_0 q2_0 α1 α2 T w1 w2 hσh hσn).1⟩

/-- Local tightness at `(q1Opt, q2Opt, d1Opt, d2Opt)` for both `pddNatsObj` and `PddObj`. -/
theorem theorem2_lower_bound_tight {N : ℕ} (α1 α2 : ℝ) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (w1 w2 : Fin N → ℂ) {σh_sq σn_sq : ℝ} (hσh : 0 ≤ σh_sq) (hσn : 0 < σn_sq) :
    wmmseSurrogate (d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq)
        (d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq)
        (q1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq)
        (q2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq)
        α1 α2 T w1 w2 σh_sq σn_sq = pddNatsObj α1 α2 T w1 w2 σh_sq σn_sq ∧
      wmmseSurrogateBits (d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq)
        (d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq)
        (q1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq)
        (q2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq)
        α1 α2 T w1 w2 σh_sq σn_sq = PddObj α1 α2 T w1 w2 σh_sq σn_sq := by
  have hd1 : 0 < d1Opt α1 (T 0 0) w1 w2 σh_sq σn_sq :=
    lt_of_lt_of_le zero_lt_one (d1Opt_ge_one α1 (T 0 0) w1 w2 hσh hσn.le)
  have hd2 : 0 < d2Opt α1 α2 (T 0 1) (T 1 1) w1 w2 σh_sq σn_sq :=
    lt_of_lt_of_le zero_lt_one (d2Opt_ge_one α1 α2 (T 0 1) (T 1 1) w1 w2 hσh hσn.le)
  exact ⟨(theorem2_wmmse_nats_eq _ _ hd1 hd2 _ _ α1 α2 T w1 w2 hσh hσn).2.mpr
      ⟨rfl, rfl, rfl, rfl⟩,
    (theorem2_wmmse_bits_eq _ _ hd1 hd2 _ _ α1 α2 T w1 w2 hσh hσn).2.mpr
      ⟨rfl, rfl, rfl, rfl⟩⟩

end Papers.arxiv_2203_03004
