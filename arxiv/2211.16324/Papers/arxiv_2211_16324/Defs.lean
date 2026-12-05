module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Loris Perez, Sylvie
   Tissot, Lou Vettier, "QuBOBS, interactive objects and a visual representation to explain
   quantum computing", arXiv:2211.16324, https://arxiv.org/abs/2211.16324. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QuBOBS Core Definitions, Single-Qubit Bijection, and Interference Laws

Core mathematical definitions and foundational theorems for the QuBOBS representation of qubits
from Sophie Laplante, Loris Perez, Sylvie Tissot, and Lou Vettier, *QuBOBS, interactive objects
and a visual representation to explain quantum computing* (`arXiv:2211.16324`).

## Main definitions

* `Papers.arxiv_2211_16324.signedSq` and `Papers.arxiv_2211_16324.signedSqrt`: the signed
  square `r ↦ sgn(r) r²` and signed square root `a ↦ sgn(a) √|a|` of Section 2.1 (`main.tex:771`).
* `Papers.arxiv_2211_16324.IsRealState`, `Papers.arxiv_2211_16324.realQubit`, and
  `Papers.arxiv_2211_16324.realTwoQubit`: real-amplitude quantum states on `EuclideanSpace ℂ`.
* `Papers.arxiv_2211_16324.Qubob` and `Papers.arxiv_2211_16324.TwoQubitQubob`: signed-area
  QuBOBS encodings (`encodeQubob`, `decodeQubob`, `encodeTwoQubit`, `decodeTwoQubit`).
* `Papers.arxiv_2211_16324.ColorDisk`, `Papers.arxiv_2211_16324.syncOutcome`, and
  `Papers.arxiv_2211_16324.syncProb`: contiguous two-color circular disks on `[0, 1)` under
  Lebesgue measure and their synchronous-window joint probability distribution.

## Main results

* `decodeQubob_encodeQubob`, `encodeQubob_decodeQubob`, `measure_eq_abs_encodeQubob`: the
  single-qubit QuBOBS bijection and Born-rule probability correspondence (Section 2.1,
  `main.tex:724-773`).
* `exact_destructive_cancellation`, `freshmans_dream_iff`, `signedSq_add_eq_add_iff`: exact
  destructive cancellation and the characterization of signed-square additivity (Section 2.3,
  `main.tex:885-889`).
* `ColorDisk.volume_blueSet`, `ColorDisk.volume_orangeSet`: Lebesgue-measure formulas for
  contiguous two-color circular disks on `[0, 1)`.
-/

public section

namespace Papers.arxiv_2211_16324

open Cslib.Quantum MeasureTheory Set
open scoped ENNReal

/-! ### Signed square and signed square root (Section 2.1 & Section 2.3) -/

/-- Signed squared amplitude `sgn(x) * x²` mapping a real amplitude to its signed QuBOBS area
(Section 2.1, `main.tex:771`). -/
noncomputable def signedSq (x : ℝ) : ℝ :=
  Real.sign x * x ^ 2

/-- Signed square root `sgn(a) * √|a|` recovering a real amplitude from its signed QuBOBS area
(Section 2.1, `main.tex:772`). -/
noncomputable def signedSqrt (a : ℝ) : ℝ :=
  Real.sign a * Real.sqrt |a|

/-- `signedSq x` equals `x * |x|`. -/
theorem signedSq_eq_mul_abs (x : ℝ) : signedSq x = x * |x| := by
  unfold signedSq
  obtain hx | rfl | hx := lt_trichotomy x (0 : ℝ)
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

/-- `signedSq 0 = 0`. -/
@[simp]
theorem signedSq_zero : signedSq 0 = 0 := by
  simp [signedSq]

/-- `signedSq 1 = 1`. -/
@[simp]
theorem signedSq_one : signedSq 1 = 1 := by
  simp [signedSq]

/-- `signedSq` is an odd function. -/
@[simp]
theorem signedSq_neg (x : ℝ) : signedSq (-x) = -signedSq x := by
  simp [signedSq, Real.sign_neg]

/-- The absolute value of `signedSq x` is `x ^ 2`. -/
@[simp]
theorem abs_signedSq (x : ℝ) : |signedSq x| = x ^ 2 := by
  rw [signedSq_eq_mul_abs, abs_mul, abs_abs, ← sq, sq_abs]

/-- On nonnegative reals, `signedSq x = x ^ 2`. -/
theorem signedSq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signedSq x = x ^ 2 := by
  rw [signedSq_eq_mul_abs, abs_of_nonneg hx, sq]

/-- On nonpositive reals, `signedSq x = -(x ^ 2)`. -/
theorem signedSq_of_nonpos {x : ℝ} (hx : x ≤ 0) : signedSq x = -(x ^ 2) := by
  rw [signedSq_eq_mul_abs, abs_of_nonpos hx]
  ring

/-- `signedSq` is multiplicative. -/
theorem signedSq_mul (x y : ℝ) : signedSq (x * y) = signedSq x * signedSq y := by
  simp only [signedSq_eq_mul_abs, abs_mul]
  ring

/-- `signedSq x = 0` iff `x = 0`. -/
@[simp]
theorem signedSq_eq_zero_iff {x : ℝ} : signedSq x = 0 ↔ x = 0 := by
  rw [signedSq_eq_mul_abs, mul_eq_zero, abs_eq_zero, or_self]

/-- `signedSq` preserves sign. -/
@[simp]
theorem sign_signedSq (x : ℝ) : Real.sign (signedSq x) = Real.sign x := by
  obtain hx | rfl | hx := lt_trichotomy x (0 : ℝ)
  · rw [Real.sign_of_neg hx, signedSq_of_nonpos hx.le, Real.sign_of_neg]
    have hpos : 0 < x ^ 2 := sq_pos_of_neg hx
    linarith
  · simp
  · rw [Real.sign_of_pos hx, signedSq_of_nonneg hx.le, Real.sign_of_pos (sq_pos_of_pos hx)]

/-- `signedSqrt 0 = 0`. -/
@[simp]
theorem signedSqrt_zero : signedSqrt 0 = 0 := by
  simp [signedSqrt]

/-- `signedSqrt 1 = 1`. -/
@[simp]
theorem signedSqrt_one : signedSqrt 1 = 1 := by
  simp [signedSqrt]

/-- `signedSqrt` is an odd function. -/
@[simp]
theorem signedSqrt_neg (a : ℝ) : signedSqrt (-a) = -signedSqrt a := by
  simp [signedSqrt, Real.sign_neg]

/-- Squaring `signedSqrt a` gives `|a|`. -/
@[simp]
theorem signedSqrt_sq (a : ℝ) : signedSqrt a ^ 2 = |a| := by
  unfold signedSqrt
  obtain ha | rfl | ha := lt_trichotomy a (0 : ℝ)
  · rw [Real.sign_of_neg ha]
    simp [Real.sq_sqrt (abs_nonneg a)]
  · simp
  · rw [Real.sign_of_pos ha]
    simp [Real.sq_sqrt (abs_nonneg a)]

/-- On nonnegative reals, `signedSqrt a = √a`. -/
theorem signedSqrt_of_nonneg {a : ℝ} (ha : 0 ≤ a) : signedSqrt a = Real.sqrt a := by
  unfold signedSqrt
  rcases ha.eq_or_lt with rfl | hpos
  · simp
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]

/-- `signedSqrt` is a left inverse to `signedSq` (Section 2.1, `main.tex:771-772`). -/
@[simp]
theorem signedSqrt_signedSq (x : ℝ) : signedSqrt (signedSq x) = x := by
  unfold signedSqrt
  rw [sign_signedSq, abs_signedSq, Real.sqrt_sq_eq_abs]
  obtain hx | rfl | hx := lt_trichotomy x (0 : ℝ)
  · rw [Real.sign_of_neg hx, abs_of_neg hx]
    ring
  · simp
  · rw [Real.sign_of_pos hx, abs_of_pos hx]
    ring

/-- `signedSq` is a left inverse to `signedSqrt` (Section 2.1, `main.tex:771-772`). -/
@[simp]
theorem signedSq_signedSqrt (a : ℝ) : signedSq (signedSqrt a) = a := by
  unfold signedSq signedSqrt
  obtain ha | rfl | ha := lt_trichotomy a (0 : ℝ)
  · have hsqrt : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha.ne)
    rw [Real.sign_of_neg ha, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hsqrt),
      neg_sq, Real.sq_sqrt (abs_nonneg a), abs_of_neg ha]
    ring
  · simp
  · have hsqrt : 0 < Real.sqrt |a| := Real.sqrt_pos.mpr (abs_pos.mpr ha.ne')
    rw [Real.sign_of_pos ha, one_mul, Real.sign_of_pos hsqrt, one_mul,
      Real.sq_sqrt (abs_nonneg a), abs_of_pos ha]

/-- `signedSq` is injective. -/
theorem signedSq_injective : Function.Injective signedSq :=
  Function.LeftInverse.injective signedSqrt_signedSq

/-- `signedSqrt` is injective. -/
theorem signedSqrt_injective : Function.Injective signedSqrt :=
  Function.LeftInverse.injective signedSq_signedSqrt

/-- `signedSqrt` is multiplicative. -/
theorem signedSqrt_mul (a b : ℝ) : signedSqrt (a * b) = signedSqrt a * signedSqrt b := by
  apply signedSq_injective
  rw [signedSq_signedSqrt, signedSq_mul, signedSq_signedSqrt, signedSq_signedSqrt]

/-- Exact destructive cancellation of opposing equal amplitudes (Section 2.3, `main.tex:886-887`):
`|α - α'|² = |α|² - |α'|² = 0` when `α = α'`. -/
theorem exact_destructive_cancellation {α α' : ℝ} (h : α = α') :
    |α - α'| ^ 2 = |α| ^ 2 - |α'| ^ 2 ∧ |α - α'| ^ 2 = 0 := by
  subst h
  simp

/-- Characterization of the "freshman's dream" identity `(x + y)² = x² + y²` over `ℝ`
(Section 2.3, `main.tex:887-888` footnote): it holds iff at least one summand vanishes. -/
theorem freshmans_dream_iff (x y : ℝ) : (x + y) ^ 2 = x ^ 2 + y ^ 2 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h
    have hxy : x * y = 0 := by nlinarith
    exact mul_eq_zero.mp hxy
  · rintro (rfl | rfl) <;> ring

/-- Exact characterization of when naive signed-area addition equals true quantum amplitude
addition (Section 2.3, `main.tex:885-891`): `signedSq (x + y) = signedSq x + signedSq y` holds
if and only if there is no interference (`x = 0` or `y = 0`) or exact destructive cancellation
(`x + y = 0`). -/
theorem signedSq_add_eq_add_iff (x y : ℝ) :
    signedSq (x + y) = signedSq x + signedSq y ↔ x = 0 ∨ y = 0 ∨ x + y = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    rcases hne with ⟨hx, hy, hxy⟩
    rcases lt_or_gt_of_ne hx with hx_lt | hx_gt <;>
      rcases lt_or_gt_of_ne hy with hy_lt | hy_gt
    · have hsum : x + y < 0 := by linarith
      rw [signedSq_of_nonpos hsum.le, signedSq_of_nonpos hx_lt.le,
        signedSq_of_nonpos hy_lt.le] at h
      have hpos : 0 < x * y := mul_pos_of_neg_of_neg hx_lt hy_lt
      nlinarith
    · rcases lt_or_gt_of_ne hxy with hsum_lt | hsum_gt
      · rw [signedSq_of_nonpos hsum_lt.le, signedSq_of_nonpos hx_lt.le,
          signedSq_of_nonneg hy_gt.le] at h
        have : 0 < y * (x + y) → False := fun hp ↦ by nlinarith
        nlinarith [mul_neg_of_pos_of_neg hy_gt hsum_lt]
      · rw [signedSq_of_nonneg hsum_gt.le, signedSq_of_nonpos hx_lt.le,
          signedSq_of_nonneg hy_gt.le] at h
        nlinarith [mul_neg_of_neg_of_pos hx_lt hsum_gt]
    · rcases lt_or_gt_of_ne hxy with hsum_lt | hsum_gt
      · rw [signedSq_of_nonpos hsum_lt.le, signedSq_of_nonneg hx_gt.le,
          signedSq_of_nonpos hy_lt.le] at h
        nlinarith [mul_neg_of_pos_of_neg hx_gt hsum_lt]
      · rw [signedSq_of_nonneg hsum_gt.le, signedSq_of_nonneg hx_gt.le,
          signedSq_of_nonpos hy_lt.le] at h
        nlinarith [mul_neg_of_neg_of_pos hy_lt hsum_gt]
    · have hsum : 0 < x + y := by linarith
      rw [signedSq_of_nonneg hsum.le, signedSq_of_nonneg hx_gt.le,
        signedSq_of_nonneg hy_gt.le] at h
      nlinarith [mul_pos hx_gt hy_gt]
  · rintro (rfl | rfl | hsum)
    · simp
    · simp
    · have hy : y = -x := by linarith
      subst hy
      simp

/-! ### Real quantum states on `EuclideanSpace ℂ` -/

/-- A quantum state vector `ψ : EuclideanSpace ℂ ι` has purely real computational-basis
amplitudes (Section 2.1, `main.tex:764-772`). -/
def IsRealState {ι : Type*} (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ i, (ψ.ofLp i).im = 0

/-- Characterization of `IsRealState`. -/
theorem isRealState_iff {ι : Type*} {ψ : EuclideanSpace ℂ ι} :
    IsRealState ψ ↔ ∀ i, (ψ.ofLp i).im = 0 := by rfl

/-- For a real state, each complex amplitude equals its coerced real part. -/
theorem IsRealState.coe_re {ι : Type*} {ψ : EuclideanSpace ℂ ι} (hψ : IsRealState ψ) (i : ι) :
    ((ψ.ofLp i).re : ℂ) = ψ.ofLp i :=
  Complex.ext rfl (by simp [hψ i])

/-- For a real state, the complex norm of each amplitude equals the absolute value of its real
part. -/
theorem IsRealState.norm_ofLp {ι : Type*} {ψ : EuclideanSpace ℂ ι} (hψ : IsRealState ψ) (i : ι) :
    ‖ψ.ofLp i‖ = |(ψ.ofLp i).re| := by
  conv_lhs => rw [← hψ.coe_re i]
  rw [Complex.norm_real, Real.norm_eq_abs]

/-- For a real state on a finite index set, `‖ψ‖² = ∑ i, (ψ_i.re)²`. -/
theorem IsRealState.norm_sq_eq_sum {ι : Type*} [Fintype ι] {ψ : EuclideanSpace ℂ ι}
    (hψ : IsRealState ψ) : ‖ψ‖ ^ 2 = ∑ i, (ψ.ofLp i).re ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hψ.norm_ofLp i, sq_abs]

/-- The real single-qubit state `α |0⟩ + β |1⟩` in `EuclideanSpace ℂ Bool`. -/
noncomputable def realQubit (α β : ℝ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun b ↦ if b then (β : ℂ) else (α : ℂ))

/-- Amplitude of `realQubit α β` at `|0⟩` (`false`). -/
@[simp]
theorem realQubit_apply_false (α β : ℝ) : (realQubit α β).ofLp false = α := by rfl

/-- Amplitude of `realQubit α β` at `|1⟩` (`true`). -/
@[simp]
theorem realQubit_apply_true (α β : ℝ) : (realQubit α β).ofLp true = β := by rfl

/-- `realQubit α β` is a real state. -/
theorem isRealState_realQubit (α β : ℝ) : IsRealState (realQubit α β) := by
  intro b
  cases b <;> simp [realQubit]

/-- `realQubit α β = α • |0⟩ + β • |1⟩`. -/
theorem realQubit_eq_linear_comb (α β : ℝ) :
    realQubit α β = (α : ℂ) • ket false + (β : ℂ) • ket true := by
  ext b
  cases b <;> simp [ket_apply]

/-- Squared norm of `realQubit α β` is `α² + β²`. -/
theorem norm_sq_realQubit (α β : ℝ) : ‖realQubit α β‖ ^ 2 = α ^ 2 + β ^ 2 := by
  rw [(isRealState_realQubit α β).norm_sq_eq_sum, Fintype.sum_bool]
  simp [add_comm]

/-- A real single-qubit state has unit norm iff `α² + β² = 1`. -/
theorem norm_realQubit_eq_one_iff (α β : ℝ) : ‖realQubit α β‖ = 1 ↔ α ^ 2 + β ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_sq_realQubit, h, one_pow]
  · intro h
    have hsq : ‖realQubit α β‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_realQubit, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Every real single-qubit state is `realQubit` of its real parts. -/
theorem realQubit_of_isRealState {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    realQubit (ψ.ofLp false).re (ψ.ofLp true).re = ψ := by
  ext b
  cases b
  · exact hψ.coe_re false
  · exact hψ.coe_re true

/-- The real two-qubit state `α |00⟩ + β |01⟩ + γ |11⟩ + δ |10⟩` in Gray-code order
(Section 2.2.1, `main.tex:797`). -/
noncomputable def realTwoQubit (α β γ δ : ℝ) : EuclideanSpace ℂ (Bool × Bool) :=
  WithLp.toLp 2 (fun p ↦ match p with
    | (false, false) => (α : ℂ)
    | (false, true) => (β : ℂ)
    | (true, true) => (γ : ℂ)
    | (true, false) => (δ : ℂ))

/-- Amplitude of `realTwoQubit` at `|00⟩`. -/
@[simp]
theorem realTwoQubit_apply_ff (α β γ δ : ℝ) :
    (realTwoQubit α β γ δ).ofLp (false, false) = α := by rfl

/-- Amplitude of `realTwoQubit` at `|01⟩`. -/
@[simp]
theorem realTwoQubit_apply_ft (α β γ δ : ℝ) :
    (realTwoQubit α β γ δ).ofLp (false, true) = β := by rfl

/-- Amplitude of `realTwoQubit` at `|11⟩`. -/
@[simp]
theorem realTwoQubit_apply_tt (α β γ δ : ℝ) :
    (realTwoQubit α β γ δ).ofLp (true, true) = γ := by rfl

/-- Amplitude of `realTwoQubit` at `|10⟩`. -/
@[simp]
theorem realTwoQubit_apply_tf (α β γ δ : ℝ) :
    (realTwoQubit α β γ δ).ofLp (true, false) = δ := by rfl

/-- `realTwoQubit α β γ δ` is a real state. -/
theorem isRealState_realTwoQubit (α β γ δ : ℝ) : IsRealState (realTwoQubit α β γ δ) := by
  rintro ⟨a, b⟩
  cases a <;> cases b <;> simp [realTwoQubit]

/-- Squared norm of `realTwoQubit α β γ δ` is `α² + β² + γ² + δ²`. -/
theorem norm_sq_realTwoQubit (α β γ δ : ℝ) :
    ‖realTwoQubit α β γ δ‖ ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 := by
  rw [(isRealState_realTwoQubit α β γ δ).norm_sq_eq_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, realTwoQubit_apply_ff, realTwoQubit_apply_ft,
    realTwoQubit_apply_tt, realTwoQubit_apply_tf, Complex.ofReal_re]
  ring

/-- A real two-qubit state has unit norm iff `α² + β² + γ² + δ² = 1`. -/
theorem norm_realTwoQubit_eq_one_iff (α β γ δ : ℝ) :
    ‖realTwoQubit α β γ δ‖ = 1 ↔ α ^ 2 + β ^ 2 + γ ^ 2 + δ ^ 2 = 1 := by
  constructor
  · intro h
    rw [← norm_sq_realTwoQubit, h, one_pow]
  · intro h
    have hsq : ‖realTwoQubit α β γ δ‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_realTwoQubit, h, one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-! ### Single- and two-qubit QuBOBS encodings (Section 2.1) -/

/-- A single-qubit QuBOBS representation `(P, Q)` where `P` is the signed blue (`|0⟩`) area and
`Q` is the signed orange (`|1⟩`) area (Section 2.1, `main.tex:769-772`). -/
@[ext]
structure Qubob where
  /-- Signed area of the blue (`|0⟩`) slice. -/
  blue : ℝ
  /-- Signed area of the orange (`|1⟩`) slice. -/
  orange : ℝ

/-- Total unsigned disk area `|P| + |Q|` of a single-qubit QuBOBS representation. -/
def Qubob.totalArea (q : Qubob) : ℝ :=
  |q.blue| + |q.orange|

/-- Characterization of `Qubob.totalArea`. -/
theorem Qubob.totalArea_eq (q : Qubob) : q.totalArea = |q.blue| + |q.orange| := by rfl

/-- Total area of `Qubob.mk p q`. -/
@[simp]
theorem Qubob.totalArea_mk (p q : ℝ) : (Qubob.mk p q).totalArea = |p| + |q| := by rfl

/-- A single-qubit QuBOBS representation is normalized when its total area equals `1`. -/
def Qubob.IsNormalized (q : Qubob) : Prop :=
  q.totalArea = 1

/-- Characterization of `Qubob.IsNormalized`. -/
theorem Qubob.isNormalized_iff (q : Qubob) : q.IsNormalized ↔ q.totalArea = 1 := by rfl

/-- Total area of a QuBOBS disk is nonnegative. -/
theorem Qubob.totalArea_nonneg (q : Qubob) : 0 ≤ q.totalArea :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The forward QuBOBS encoding `|φ⟩ ↦ (sgn(α)|α|², sgn(β)|β|²)` on real single-qubit states
(Section 2.1, `main.tex:770-771`). -/
noncomputable def encodeQubob (ψ : EuclideanSpace ℂ Bool) : Qubob where
  blue := signedSq (ψ.ofLp false).re
  orange := signedSq (ψ.ofLp true).re

/-- Blue component of `encodeQubob ψ`. -/
theorem encodeQubob_blue (ψ : EuclideanSpace ℂ Bool) :
    (encodeQubob ψ).blue = signedSq (ψ.ofLp false).re := by rfl

/-- Orange component of `encodeQubob ψ`. -/
theorem encodeQubob_orange (ψ : EuclideanSpace ℂ Bool) :
    (encodeQubob ψ).orange = signedSq (ψ.ofLp true).re := by rfl

/-- QuBOBS encoding of `|0⟩` is `(1, 0)`. -/
theorem encodeQubob_ket_false : encodeQubob (ket false) = ⟨1, 0⟩ := by
  ext <;> simp [encodeQubob, ket_apply]

/-- QuBOBS encoding of `|1⟩` is `(0, 1)`. -/
theorem encodeQubob_ket_true : encodeQubob (ket true) = ⟨0, 1⟩ := by
  ext <;> simp [encodeQubob, ket_apply]

/-- The inverse QuBOBS decoding `(A, B) ↦ sgn(A)√|A| |0⟩ + sgn(B)√|B| |1⟩`
(Section 2.1, `main.tex:771-772`). -/
noncomputable def decodeQubob (q : Qubob) : EuclideanSpace ℂ Bool :=
  realQubit (signedSqrt q.blue) (signedSqrt q.orange)

/-- `encodeQubob` on `realQubit α β` gives `⟨signedSq α, signedSq β⟩`. -/
@[simp]
theorem encodeQubob_realQubit (α β : ℝ) :
    encodeQubob (realQubit α β) = ⟨signedSq α, signedSq β⟩ := by
  ext <;> simp [encodeQubob]

/-- `decodeQubob` always produces a real state. -/
theorem isRealState_decodeQubob (q : Qubob) : IsRealState (decodeQubob q) :=
  isRealState_realQubit _ _

/-- `decodeQubob ∘ encodeQubob = id` on all real single-qubit states
(Section 2.1, `main.tex:770-772`). -/
theorem decodeQubob_encodeQubob {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    decodeQubob (encodeQubob ψ) = ψ := by
  rw [← realQubit_of_isRealState hψ]
  simp [decodeQubob, encodeQubob]

/-- `encodeQubob ∘ decodeQubob = id` on all single-qubit QuBOBS representations
(Section 2.1, `main.tex:770-772`). -/
@[simp]
theorem encodeQubob_decodeQubob (q : Qubob) : encodeQubob (decodeQubob q) = q := by
  ext <;> simp [encodeQubob, decodeQubob]

/-- Total area of `encodeQubob ψ` equals `‖ψ‖²` for every real state `ψ`. -/
theorem totalArea_encodeQubob {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ) :
    (encodeQubob ψ).totalArea = ‖ψ‖ ^ 2 := by
  rw [← realQubit_of_isRealState hψ, norm_sq_realQubit, encodeQubob_realQubit]
  simp [Qubob.totalArea]

/-- Squared norm of `decodeQubob q` equals `q.totalArea`. -/
theorem norm_sq_decodeQubob (q : Qubob) : ‖decodeQubob q‖ ^ 2 = q.totalArea := by
  rw [decodeQubob, norm_sq_realQubit, signedSqrt_sq, signedSqrt_sq, Qubob.totalArea]

/-- Unit-norm real qubits correspond to normalized QuBOBS disks. -/
theorem isNormalized_encodeQubob {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ)
    (hnorm : ‖ψ‖ = 1) : (encodeQubob ψ).IsNormalized := by
  rw [Qubob.IsNormalized, totalArea_encodeQubob hψ, hnorm, one_pow]

/-- Born-rule standard-basis measurement probabilities equal the unsigned blue and orange
disk fractions (Section 2.1, `main.tex:726-728, 751-753`). -/
theorem measure_eq_abs_encodeQubob {ψ : EuclideanSpace ℂ Bool} (hψ : IsRealState ψ)
    (hnorm : ‖ψ‖ = 1) :
    measure ψ hnorm false = ENNReal.ofReal |(encodeQubob ψ).blue| ∧
      measure ψ hnorm true = ENNReal.ofReal |(encodeQubob ψ).orange| := by
  constructor <;>
    simp only [measure_apply, encodeQubob, abs_signedSq, hψ.norm_ofLp, sq_abs]

/-- Concrete Section 2.3 figure (`main.tex:897-900`): `(|0⟩ - |1⟩)/√2` is represented as
`(1/2, -1/2)`. -/
theorem encodeQubob_ketMinus :
    encodeQubob (realQubit (1 / Real.sqrt 2) (-(1 / Real.sqrt 2))) = ⟨1 / 2, -(1 / 2)⟩ := by
  rw [encodeQubob_realQubit]
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  ext
  · rw [signedSq_of_nonneg hpos.le, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  · rw [signedSq_neg, signedSq_of_nonneg hpos.le, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- A four-slice QuBOBS disk `(A, B, C, D)` with alternating blue, orange, blue, orange slices
produced by applying a single-qubit gate to `(P, Q)` (Section 2.4, `main.tex:970-975, 1004`). -/
@[ext]
structure FourSliceQubob where
  /-- First blue (`|0⟩`) slice area `A = P · sgn(a) |a|²`. -/
  a : ℝ
  /-- First orange (`|1⟩`) slice area `B = P · sgn(b) |b|²`. -/
  b : ℝ
  /-- Second blue (`|0⟩`) slice area `C = Q · sgn(c) |c|²`. -/
  c : ℝ
  /-- Second orange (`|1⟩`) slice area `D = Q · sgn(d) |d|²`. -/
  d : ℝ

/-- Total unsigned area `|A| + |B| + |C| + |D|` of a four-slice QuBOBS disk. -/
def FourSliceQubob.totalArea (f : FourSliceQubob) : ℝ :=
  |f.a| + |f.b| + |f.c| + |f.d|

/-- Characterization of `FourSliceQubob.totalArea`. -/
theorem FourSliceQubob.totalArea_eq (f : FourSliceQubob) :
    f.totalArea = |f.a| + |f.b| + |f.c| + |f.d| := by rfl

/-- A two-qubit QuBOBS representation in Gray-code order `(s00, s01, s11, s10)`
(Section 2.2.1 & Section 2.5, `main.tex:797, 1028`). -/
@[ext]
structure TwoQubitQubob where
  /-- Signed area of the `|00⟩` region. -/
  s00 : ℝ
  /-- Signed area of the `|01⟩` region. -/
  s01 : ℝ
  /-- Signed area of the `|11⟩` region. -/
  s11 : ℝ
  /-- Signed area of the `|10⟩` region. -/
  s10 : ℝ

/-- Total unsigned area of a two-qubit QuBOBS representation. -/
def TwoQubitQubob.totalArea (q : TwoQubitQubob) : ℝ :=
  |q.s00| + |q.s01| + |q.s11| + |q.s10|

/-- Forward QuBOBS encoding of a real two-qubit state in Gray-code order. -/
noncomputable def encodeTwoQubit (ψ : EuclideanSpace ℂ (Bool × Bool)) : TwoQubitQubob where
  s00 := signedSq (ψ.ofLp (false, false)).re
  s01 := signedSq (ψ.ofLp (false, true)).re
  s11 := signedSq (ψ.ofLp (true, true)).re
  s10 := signedSq (ψ.ofLp (true, false)).re

/-- `|00⟩` component of `encodeTwoQubit ψ`. -/
theorem encodeTwoQubit_s00 (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    (encodeTwoQubit ψ).s00 = signedSq (ψ.ofLp (false, false)).re := by rfl

/-- `|01⟩` component of `encodeTwoQubit ψ`. -/
theorem encodeTwoQubit_s01 (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    (encodeTwoQubit ψ).s01 = signedSq (ψ.ofLp (false, true)).re := by rfl

/-- `|11⟩` component of `encodeTwoQubit ψ`. -/
theorem encodeTwoQubit_s11 (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    (encodeTwoQubit ψ).s11 = signedSq (ψ.ofLp (true, true)).re := by rfl

/-- `|10⟩` component of `encodeTwoQubit ψ`. -/
theorem encodeTwoQubit_s10 (ψ : EuclideanSpace ℂ (Bool × Bool)) :
    (encodeTwoQubit ψ).s10 = signedSq (ψ.ofLp (true, false)).re := by rfl

/-- Inverse QuBOBS decoding of a two-qubit QuBOBS representation into a real two-qubit state. -/
noncomputable def decodeTwoQubit (q : TwoQubitQubob) : EuclideanSpace ℂ (Bool × Bool) :=
  realTwoQubit (signedSqrt q.s00) (signedSqrt q.s01) (signedSqrt q.s11) (signedSqrt q.s10)

/-- `encodeTwoQubit` on `realTwoQubit α β γ δ`. -/
@[simp]
theorem encodeTwoQubit_realTwoQubit (α β γ δ : ℝ) :
    encodeTwoQubit (realTwoQubit α β γ δ) =
      ⟨signedSq α, signedSq β, signedSq γ, signedSq δ⟩ := by
  ext <;> simp [encodeTwoQubit]

/-- `decodeTwoQubit ∘ encodeTwoQubit = id` on all real two-qubit states. -/
theorem decodeTwoQubit_encodeTwoQubit {ψ : EuclideanSpace ℂ (Bool × Bool)} (hψ : IsRealState ψ) :
    decodeTwoQubit (encodeTwoQubit ψ) = ψ := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> simp [decodeTwoQubit, encodeTwoQubit, hψ.coe_re]

/-- `encodeTwoQubit ∘ decodeTwoQubit = id` on all two-qubit QuBOBS representations. -/
@[simp]
theorem encodeTwoQubit_decodeTwoQubit (q : TwoQubitQubob) :
    encodeTwoQubit (decodeTwoQubit q) = q := by
  ext <;> simp [encodeTwoQubit, decodeTwoQubit]

/-! ### Contiguous two-color circular disks on `[0, 1)` (Section 2.2) -/

/-- A physical two-color circular disk on the unit circle `ℝ / ℤ ≃ [0, 1)` consisting of one
contiguous clockwise blue (`|0⟩`, `false`) arc starting at `blueStart` of normalized length
`blueFrac` and the complementary contiguous orange (`|1⟩`, `true`) arc of length `1 - blueFrac`
(Section 2.1–2.2, `main.tex:725-728, 807-810, 841-842`). -/
@[ext]
structure ColorDisk where
  /-- Starting clockwise position in `[0, 1)` of the blue (`|0⟩`) arc. -/
  blueStart : ℝ
  /-- Fraction of the circumference occupied by the blue (`|0⟩`) arc. -/
  blueFrac : ℝ
  /-- The starting position is nonnegative. -/
  blueStart_nonneg : 0 ≤ blueStart
  /-- The starting position lies strictly below `1`. -/
  blueStart_lt_one : blueStart < 1
  /-- The blue fraction is nonnegative. -/
  blueFrac_nonneg : 0 ≤ blueFrac
  /-- The blue fraction is at most `1`. -/
  blueFrac_le_one : blueFrac ≤ 1

/-- The color (`false` = blue / `|0⟩`, `true` = orange / `|1⟩`) observed through a window at
clockwise position `t ∈ [0, 1)`. -/
noncomputable def ColorDisk.color (d : ColorDisk) (t : ℝ) : Bool :=
  if Int.fract (t - d.blueStart) < d.blueFrac then false else true

/-- The blue (`|0⟩`) arc of `d` inside `[0, 1)`. -/
def ColorDisk.blueSet (d : ColorDisk) : Set ℝ :=
  {t ∈ Ico (0 : ℝ) 1 | d.color t = false}

/-- Membership characterization for `ColorDisk.blueSet`. -/
theorem ColorDisk.mem_blueSet_iff (d : ColorDisk) (t : ℝ) :
    t ∈ d.blueSet ↔ t ∈ Ico (0 : ℝ) 1 ∧ d.color t = false := by rfl

/-- The orange (`|1⟩`) arc of `d` inside `[0, 1)`. -/
def ColorDisk.orangeSet (d : ColorDisk) : Set ℝ :=
  {t ∈ Ico (0 : ℝ) 1 | d.color t = true}

/-- Membership characterization for `ColorDisk.orangeSet`. -/
theorem ColorDisk.mem_orangeSet_iff (d : ColorDisk) (t : ℝ) :
    t ∈ d.orangeSet ↔ t ∈ Ico (0 : ℝ) 1 ∧ d.color t = true := by rfl

/-- `d.color t = false` iff `Int.fract (t - d.blueStart) < d.blueFrac`. -/
theorem ColorDisk.color_eq_false_iff (d : ColorDisk) (t : ℝ) :
    d.color t = false ↔ Int.fract (t - d.blueStart) < d.blueFrac := by
  unfold ColorDisk.color
  split_ifs with h <;> simp [h]

/-- `d.color t = true` iff `d.blueFrac ≤ Int.fract (t - d.blueStart)`. -/
theorem ColorDisk.color_eq_true_iff (d : ColorDisk) (t : ℝ) :
    d.color t = true ↔ d.blueFrac ≤ Int.fract (t - d.blueStart) := by
  unfold ColorDisk.color
  split_ifs with h
  · simp [not_le.mpr h]
  · simp [le_of_not_gt h]

/-- Helper computing `Int.fract (t - s)` for `t, s ∈ [0, 1)`. -/
theorem fract_sub_eq_ite {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Int.fract (t - s) = if s ≤ t then t - s else t - s + 1 := by
  split_ifs with h
  · exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  · have h1 : Int.fract (t - s + 1) = t - s + 1 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    simpa [Int.fract_add_one] using h1

/-- Explicit interval decomposition of `d.blueSet` when `d.blueStart + d.blueFrac ≤ 1`. -/
theorem ColorDisk.blueSet_of_add_le_one (d : ColorDisk) (h : d.blueStart + d.blueFrac ≤ 1) :
    d.blueSet = Ico d.blueStart (d.blueStart + d.blueFrac) := by
  ext t
  simp only [ColorDisk.blueSet, mem_ofPred_eq, ColorDisk.color_eq_false_iff, mem_Ico]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hlt⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one] at hlt
    split_ifs at hlt with hst
    · exact ⟨hst, by linarith⟩
    · linarith
  · rintro ⟨hst, hlt⟩
    have ht0 : 0 ≤ t := le_trans d.blueStart_nonneg hst
    have ht1 : t < 1 := lt_of_lt_of_le hlt h
    refine ⟨⟨ht0, ht1⟩, ?_⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one, ite_eq_left hst]
    linarith

/-- Explicit union-of-two-intervals decomposition of `d.blueSet` when
`1 < d.blueStart + d.blueFrac`. -/
theorem ColorDisk.blueSet_of_one_lt_add (d : ColorDisk) (h : 1 < d.blueStart + d.blueFrac) :
    d.blueSet = Ico 0 (d.blueStart + d.blueFrac - 1) ∪ Ico d.blueStart 1 := by
  ext t
  simp only [ColorDisk.blueSet, mem_ofPred_eq, ColorDisk.color_eq_false_iff, mem_union, mem_Ico]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hlt⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one] at hlt
    split_ifs at hlt with hst
    · exact Or.inr ⟨hst, ht1⟩
    · exact Or.inl ⟨ht0, by linarith⟩
  · rintro (⟨ht0, hlt⟩ | ⟨hst, ht1⟩)
    · have ht1 : t < 1 := by linarith [d.blueStart_lt_one, d.blueFrac_le_one]
      have hst : ¬ d.blueStart ≤ t := by linarith [d.blueFrac_le_one]
      refine ⟨⟨ht0, ht1⟩, ?_⟩
      rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one, ite_eq_right hst]
      linarith
    · have ht0 : 0 ≤ t := le_trans d.blueStart_nonneg hst
      refine ⟨⟨ht0, ht1⟩, ?_⟩
      rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one, ite_eq_left hst]
      linarith

/-- Explicit interval decomposition of `d.orangeSet` when `1 ≤ d.blueStart + d.blueFrac`. -/
theorem ColorDisk.orangeSet_of_one_le_add (d : ColorDisk) (h : 1 ≤ d.blueStart + d.blueFrac) :
    d.orangeSet = Ico (d.blueStart + d.blueFrac - 1) d.blueStart := by
  ext t
  simp only [ColorDisk.orangeSet, mem_ofPred_eq, ColorDisk.color_eq_true_iff, mem_Ico]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hle⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one] at hle
    split_ifs at hle with hst
    · linarith
    · exact ⟨by linarith, lt_of_not_ge hst⟩
  · rintro ⟨hle, hlt⟩
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t < 1 := lt_trans hlt d.blueStart_lt_one
    refine ⟨⟨ht0, ht1⟩, ?_⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one,
      ite_eq_right (not_le.mpr hlt)]
    linarith

/-- Explicit union-of-two-intervals decomposition of `d.orangeSet` when
`d.blueStart + d.blueFrac ≤ 1`. -/
theorem ColorDisk.orangeSet_of_add_le_one (d : ColorDisk) (h : d.blueStart + d.blueFrac ≤ 1) :
    d.orangeSet = Ico 0 d.blueStart ∪ Ico (d.blueStart + d.blueFrac) 1 := by
  ext t
  simp only [ColorDisk.orangeSet, mem_ofPred_eq, ColorDisk.color_eq_true_iff, mem_union, mem_Ico]
  constructor
  · rintro ⟨⟨ht0, ht1⟩, hle⟩
    rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one] at hle
    split_ifs at hle with hst
    · exact Or.inr ⟨by linarith, ht1⟩
    · exact Or.inl ⟨ht0, lt_of_not_ge hst⟩
  · rintro (⟨ht0, hlt⟩ | ⟨hle, ht1⟩)
    · have ht1 : t < 1 := lt_trans hlt d.blueStart_lt_one
      refine ⟨⟨ht0, ht1⟩, ?_⟩
      rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one,
        ite_eq_right (not_le.mpr hlt)]
      linarith
    · have hst : d.blueStart ≤ t := by linarith [d.blueFrac_nonneg]
      have ht0 : 0 ≤ t := le_trans d.blueStart_nonneg hst
      refine ⟨⟨ht0, ht1⟩, ?_⟩
      rw [fract_sub_eq_ite ht0 ht1 d.blueStart_nonneg d.blueStart_lt_one, ite_eq_left hst]
      linarith

/-- The blue arc of a `ColorDisk` has Lebesgue measure `d.blueFrac`. -/
theorem ColorDisk.volume_blueSet (d : ColorDisk) :
    volume d.blueSet = ENNReal.ofReal d.blueFrac := by
  rcases le_or_gt (d.blueStart + d.blueFrac) 1 with h | h
  · rw [d.blueSet_of_add_le_one h, Real.volume_Ico]
    ring_nf
  · rw [d.blueSet_of_one_lt_add h, measure_union]
    · rw [Real.volume_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_add (by linarith) (by linarith [d.blueStart_lt_one])]
      congr 1
      ring
    · rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [mem_Ico] at ht1 ht2
      linarith [d.blueFrac_le_one]
    · exact measurableSet_Ico

/-- The orange arc of a `ColorDisk` has Lebesgue measure `1 - d.blueFrac`. -/
theorem ColorDisk.volume_orangeSet (d : ColorDisk) :
    volume d.orangeSet = ENNReal.ofReal (1 - d.blueFrac) := by
  rcases le_or_gt (d.blueStart + d.blueFrac) 1 with h | h
  · rw [d.orangeSet_of_add_le_one h, measure_union]
    · rw [Real.volume_Ico, Real.volume_Ico,
        ← ENNReal.ofReal_add (by linarith [d.blueStart_nonneg]) (by linarith)]
      congr 1
      ring
    · rw [Set.disjoint_left]
      intro t ht1 ht2
      simp only [mem_Ico] at ht1 ht2
      linarith [d.blueFrac_nonneg]
    · exact measurableSet_Ico
  · rw [d.orangeSet_of_one_le_add h.le, Real.volume_Ico]
    congr 1
    ring

/-- The joint outcome vector observed through `n` synchronously spinning observation windows at
clockwise position `t ∈ [0, 1)` (Section 2.2.1, `main.tex:804-810, 841-842`). -/
noncomputable def syncOutcome {n : ℕ} (d : Fin n → ColorDisk) (t : ℝ) : Fin n → Bool :=
  fun i ↦ (d i).color t

/-- Coordinate evaluation of `syncOutcome`. -/
theorem syncOutcome_apply {n : ℕ} (d : Fin n → ColorDisk) (t : ℝ) (i : Fin n) :
    syncOutcome d t i = (d i).color t := by rfl

/-- Joint probability of outcome `x : Fin n → Bool` under a uniform synchronous observation
window `t ∈ [0, 1)` on `n` contiguous two-color disks. -/
noncomputable def syncProb {n : ℕ} (d : Fin n → ColorDisk) (x : Fin n → Bool) : ℝ≥0∞ :=
  volume {t ∈ Ico (0 : ℝ) 1 | syncOutcome d t = x}

/-- Measure-theoretic formula for `syncProb`. -/
theorem syncProb_eq_volume {n : ℕ} (d : Fin n → ColorDisk) (x : Fin n → Bool) :
    syncProb d x = volume {t ∈ Ico (0 : ℝ) 1 | syncOutcome d t = x} := by rfl

/-- Joint probability of outcome `p : Bool × Bool` under a uniform synchronous observation
window on two contiguous two-color disks `d₁, d₂`. -/
noncomputable def syncProb₂ (d₁ d₂ : ColorDisk) (p : Bool × Bool) : ℝ≥0∞ :=
  volume {t ∈ Ico (0 : ℝ) 1 | d₁.color t = p.1 ∧ d₂.color t = p.2}

/-- `syncProb₂ d₁ d₂ (b₁, b₂)` equals the Lebesgue measure of the intersection of the two
corresponding color arcs. -/
theorem syncProb₂_eq_volume_inter (d₁ d₂ : ColorDisk) (b₁ b₂ : Bool) :
    syncProb₂ d₁ d₂ (b₁, b₂) =
      volume ((if b₁ then d₁.orangeSet else d₁.blueSet) ∩
        (if b₂ then d₂.orangeSet else d₂.blueSet)) := by
  unfold syncProb₂
  congr 1
  ext t
  cases b₁ <;> cases b₂ <;> simp [ColorDisk.blueSet, ColorDisk.orangeSet] <;> tauto

/-- `syncProb₂ d₁ d₂ (b₁, b₂)` equals `syncProb ![d₁, d₂] ![b₁, b₂]`. -/
theorem syncProb₂_eq_syncProb (d₁ d₂ : ColorDisk) (b₁ b₂ : Bool) :
    syncProb₂ d₁ d₂ (b₁, b₂) = syncProb ![d₁, d₂] ![b₁, b₂] := by
  unfold syncProb₂ syncProb syncOutcome
  congr 1
  ext t
  simp only [mem_ofPred_eq, funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]

end Papers.arxiv_2211_16324
