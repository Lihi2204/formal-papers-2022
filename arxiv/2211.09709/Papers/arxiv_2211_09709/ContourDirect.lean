module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyeong Min Kim, "Toy model of particle
   scattering theory", arXiv:2211.09709 (v1), https://arxiv.org/abs/2211.09709. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09709.Model
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import TauCeti.Analysis.Contour.Residue.Theorem
public import TauCeti.Analysis.Contour.Cycle.Residue
public import TauCeti.Analysis.Contour.Cycle.Circle

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.StarConvex

/-!
# Direct Contour-Integral Proof of Scattering Probabilities (Section 4.2)

This module formalizes Section 4.2 (*"Direct proof using partial fraction decomposition"*) of
Kyeong Min Kim, *"Toy model of particle scattering theory"*, `arXiv:2211.09709v1` (2022), giving
a direct complex-analytic and inductive proof that the contour-integral representation equals
`scatteringWinProb`, together with the reflection identity `P(A wins) + P(B wins) = 1`.

All results are proved under standard Lean axioms.

## Main declarations

- **Integrands and canonical enclosing contours**: `directIntegrandT`, `directIntegrandW`,
  `IsAPoleCircleT`, `IsAPoleCircleW`, `IsBPoleCircleT`, `canonicalRightCenter`,
  `canonicalRightRadius`, `canonicalUpperCenter`, `canonicalUpperRadius`, `canonicalLowerCenter`,
  `canonicalLowerRadius`, and their enclosure/avoidance theorems.
- **Full-plane contour vanishing**: `lemma_4_2_1_circleIntegral_eq_zero`,
  `lemma_4_2_1_cycleIntegral_eq_zero`.
- **Partial fractions and contour recurrence**: `partial_fraction_collision_factor`,
  `contourIntegralT_independence`, `contourIntegralT_rec`.
- **Sum of `S`- and `T`-contour integrals**: `lemma_4_2_2_sum_a_b_contours_eq_one`.
- **Direct inductive evaluation and reflection symmetry**: `contourIntegralT_one_left`,
  `contourIntegralT_one_right`, `contourIntegralT_eq_scatteringWinProb`,
  `contourIntegralW_eq_scatteringWinProb`, `contourIntegralT_b_poles_eq_swap`,
  `scatteringWinProb_add_swap_via_contours`.

## Source correspondence

- Eq. (4.16) & Eq. (4.18): `directIntegrandT`, `directIntegrandW`, `IsAPoleCircleT`,
  `IsAPoleCircleW`, `canonicalRightCenter`, `canonicalRightRadius`, `canonicalUpperCenter`,
  `canonicalUpperRadius`.
- Lemma 4.2.1 / Eq. (4.19): `lemma_4_2_1_circleIntegral_eq_zero`,
  `lemma_4_2_1_cycleIntegral_eq_zero`.
- Section 4.2 partial fraction identity & recurrence: `partial_fraction_collision_factor`,
  `contourIntegralT_independence`, `contourIntegralT_rec`.
- Lemma 4.2.2 / Eq. (4.21): `lemma_4_2_2_sum_a_b_contours_eq_one`.
- Eq. (4.20) & Eq. (4.22): `contourIntegralT_one_left`, `contourIntegralT_one_right`,
  `contourIntegralT_eq_scatteringWinProb`, `contourIntegralW_eq_scatteringWinProb`,
  `contourIntegralT_b_poles_eq_swap`, `scatteringWinProb_add_swap_via_contours`.

## Formalization Notes

None in Section 4.2 (routine standing assumptions $m, n \ge 1$ and $c_i \neq 0$ are made
explicit).
-/

@[expose] public section

open Complex Metric MeasureTheory Filter Topology
open scoped Real NNReal

namespace Papers.arxiv_2211_09709

noncomputable section

/-! ### Integrands and Enclosing Contours -/

/-- Rational integrand in the `t`-plane for `m` right-moving particles of speeds `a` and `n`
left-moving particles of speeds `b`. -/
def directIntegrandT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (t : ℂ) : ℂ :=
  (∏ i, 1 / (1 + Complex.I * a i * t)) * (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / t)

/-- Definitional equation for `directIntegrandT`. -/
theorem directIntegrandT_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (t : ℂ) :
    directIntegrandT a b t =
      (∏ i, 1 / (1 + Complex.I * a i * t)) * (∏ j, 1 / (1 - Complex.I * b j * t)) * (1 / t) :=
  rfl

/-- Evaluation of `directIntegrandT` at `0`. -/
@[simp]
theorem directIntegrandT_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    directIntegrandT a b 0 = 0 := by simp [directIntegrandT_def]

/-- Evaluation of `directIntegrandT` under negation `t ↦ -t`. -/
theorem directIntegrandT_neg {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (t : ℂ) :
    directIntegrandT a b (-t) = -directIntegrandT b a t := by
  simp only [directIntegrandT_def]
  rw [Finset.prod_congr rfl fun i _ => show (1 : ℂ) / (1 + Complex.I * a i * -t) =
        1 / (1 - Complex.I * a i * t) from by ring_nf,
      Finset.prod_congr rfl fun j _ => show (1 : ℂ) / (1 - Complex.I * b j * -t) =
        1 / (1 + Complex.I * b j * t) from by ring_nf]
  ring

/-- Rational integrand in the rotated `w`-plane (`w = -i t`). -/
def directIntegrandW {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (w : ℂ) : ℂ :=
  (∏ i, 1 / (1 - a i * w)) * (∏ j, 1 / (1 + b j * w)) * (1 / w)

/-- Definitional equation for `directIntegrandW`. -/
theorem directIntegrandW_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (w : ℂ) :
    directIntegrandW a b w =
      (∏ i, 1 / (1 - a i * w)) * (∏ j, 1 / (1 + b j * w)) * (1 / w) := rfl

/-- Evaluation of `directIntegrandW` at `0`. -/
@[simp]
theorem directIntegrandW_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    directIntegrandW a b 0 = 0 := by simp [directIntegrandW_def]

/-- Pointwise identity `I * directIntegrandT a b (I * w) = directIntegrandW a b w`. -/
theorem I_mul_directIntegrandT_I_mul {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (w : ℂ) :
    Complex.I * directIntegrandT a b (Complex.I * w) = directIntegrandW a b w := by
  by_cases hw : w = 0
  · subst hw; simp
  · simp only [directIntegrandT_def, directIntegrandW_def]
    rw [Finset.prod_congr rfl fun i _ => show (1 : ℂ) / (1 + Complex.I * a i * (Complex.I * w)) =
          1 / (1 - a i * w) from by
        congr 1; rw [show 1 + Complex.I * (a i : ℂ) * (Complex.I * w) =
          1 + Complex.I ^ 2 * ((a i : ℂ) * w) from by ring, Complex.I_sq]; ring,
      Finset.prod_congr rfl fun j _ => show (1 : ℂ) / (1 - Complex.I * b j * (Complex.I * w)) =
          1 / (1 + b j * w) from by
        congr 1; rw [show 1 - Complex.I * (b j : ℂ) * (Complex.I * w) =
          1 - Complex.I ^ 2 * ((b j : ℂ) * w) from by ring, Complex.I_sq]; ring]
    have hI : Complex.I * (1 / (Complex.I * w)) = 1 / w := by
      rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    calc Complex.I *
          ((∏ i, 1 / (1 - a i * w)) * (∏ j, 1 / (1 + b j * w)) * (1 / (Complex.I * w)))
        = (∏ i, 1 / (1 - a i * w)) * (∏ j, 1 / (1 + b j * w)) *
            (Complex.I * (1 / (Complex.I * w))) := by ring
      _ = (∏ i, 1 / (1 - a i * w)) * (∏ j, 1 / (1 + b j * w)) * (1 / w) := by rw [hI]

/-- Circle `C(c, R)` in the `t`-plane enclosing all `a`-poles `I * (a i)⁻¹` while keeping `0` and
all `b`-poles `-I * (b j)⁻¹` strictly outside the closed disc. -/
def IsAPoleCircleT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ (∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball c R) ∧
    (0 : ℂ) ∉ Metric.closedBall c R ∧ (∀ j, -Complex.I * (b j : ℂ)⁻¹ ∉ Metric.closedBall c R)

/-- Definitional characterization of `IsAPoleCircleT`. -/
theorem IsAPoleCircleT_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) :
    IsAPoleCircleT a b c R ↔ 0 < R ∧ (∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball c R) ∧
      (0 : ℂ) ∉ Metric.closedBall c R ∧
      (∀ j, -Complex.I * (b j : ℂ)⁻¹ ∉ Metric.closedBall c R) := Iff.rfl

/-- Circle `C(c, R)` in the `w`-plane enclosing all `a`-poles `(a i)⁻¹` while keeping `0` and all
`b`-poles `-(b j)⁻¹` strictly outside the closed disc. -/
def IsAPoleCircleW {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ (∀ i, (a i : ℂ)⁻¹ ∈ Metric.ball c R) ∧
    (0 : ℂ) ∉ Metric.closedBall c R ∧ (∀ j, -(b j : ℂ)⁻¹ ∉ Metric.closedBall c R)

/-- Definitional characterization of `IsAPoleCircleW`. -/
theorem IsAPoleCircleW_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) :
    IsAPoleCircleW a b c R ↔ 0 < R ∧ (∀ i, (a i : ℂ)⁻¹ ∈ Metric.ball c R) ∧
      (0 : ℂ) ∉ Metric.closedBall c R ∧ (∀ j, -(b j : ℂ)⁻¹ ∉ Metric.closedBall c R) := Iff.rfl

/-- Circle `C(c, R)` in the `t`-plane enclosing all `b`-poles `-I * (b j)⁻¹` while keeping `0` and
all `a`-poles `I * (a i)⁻¹` strictly outside the closed disc. -/
def IsBPoleCircleT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) : Prop :=
  0 < R ∧ (∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.ball c R) ∧
    (0 : ℂ) ∉ Metric.closedBall c R ∧ (∀ i, Complex.I * (a i : ℂ)⁻¹ ∉ Metric.closedBall c R)

/-- Definitional characterization of `IsBPoleCircleT`. -/
theorem IsBPoleCircleT_def {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) (c : ℂ) (R : ℝ) :
    IsBPoleCircleT a b c R ↔ 0 < R ∧ (∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.ball c R) ∧
      (0 : ℂ) ∉ Metric.closedBall c R ∧
      (∀ i, Complex.I * (a i : ℂ)⁻¹ ∉ Metric.closedBall c R) := Iff.rfl

private lemma dist_I_mul_left (z w : ℂ) : dist (Complex.I * z) (Complex.I * w) = dist z w := by
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, norm_I, one_mul]

/-- Equivalence between `IsAPoleCircleW a b c R` and `IsAPoleCircleT a b (I * c) R`. -/
@[simp]
theorem isAPoleCircleW_iff_isAPoleCircleT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) (R : ℝ) : IsAPoleCircleW a b c R ↔ IsAPoleCircleT a b (Complex.I * c) R := by
  simp only [IsAPoleCircleW_def, IsAPoleCircleT_def, Metric.mem_ball, Metric.mem_closedBall,
    not_le, dist_zero_left, norm_mul, norm_I, one_mul]
  simp_rw [fun i => dist_I_mul_left ((a i : ℂ)⁻¹) c,
    fun j => show dist (-Complex.I * (b j : ℂ)⁻¹) (Complex.I * c) = dist (-(b j : ℂ)⁻¹) c from by
      rw [show -Complex.I * (b j : ℂ)⁻¹ = Complex.I * (-(b j : ℂ)⁻¹) from by ring,
        dist_I_mul_left]]

/-- Equivalence between `IsBPoleCircleT a b c R` and `IsAPoleCircleT b a (-c) R`. -/
@[simp]
theorem isBPoleCircleT_iff_isAPoleCircleT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) (R : ℝ) : IsBPoleCircleT a b c R ↔ IsAPoleCircleT b a (-c) R := by
  simp only [IsBPoleCircleT_def, IsAPoleCircleT_def, Metric.mem_ball, Metric.mem_closedBall,
    not_le, dist_zero_left, norm_neg]
  simp_rw [fun i => show dist (-Complex.I * (a i : ℂ)⁻¹) (-c) = dist (Complex.I * (a i : ℂ)⁻¹) c
    from by rw [← dist_neg_neg, neg_neg]; congr 1; ring,
    fun j => show dist (Complex.I * (b j : ℂ)⁻¹) (-c) = dist (-Complex.I * (b j : ℂ)⁻¹) c
    from by rw [← dist_neg_neg, neg_neg]; congr 1; ring]

theorem IsAPoleCircleT.pos_radius {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ} {c : ℂ} {R : ℝ}
    (h : IsAPoleCircleT a b c R) : 0 < R := h.1
theorem IsAPoleCircleT.mem_ball {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ} {c : ℂ} {R : ℝ}
    (h : IsAPoleCircleT a b c R) (i : Fin m) : Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball c R := h.2.1 i
theorem IsAPoleCircleT.zero_notMem_closedBall {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {c : ℂ} {R : ℝ} (h : IsAPoleCircleT a b c R) : (0 : ℂ) ∉ Metric.closedBall c R := h.2.2.1
theorem IsAPoleCircleT.b_notMem_closedBall {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {c : ℂ} {R : ℝ} (h : IsAPoleCircleT a b c R) (j : Fin n) :
    -Complex.I * (b j : ℂ)⁻¹ ∉ Metric.closedBall c R := h.2.2.2 j
theorem IsAPoleCircleT.tail_left {m n : ℕ} {a : Fin (m + 1) → ℝ} {b : Fin n → ℝ}
    {c : ℂ} {R : ℝ} (h : IsAPoleCircleT a b c R) : IsAPoleCircleT (a ∘ Fin.succ) b c R :=
  ⟨h.1, fun i => h.2.1 i.succ, h.2.2.1, h.2.2.2⟩
theorem IsAPoleCircleT.tail_right {m n : ℕ} {a : Fin m → ℝ} {b : Fin (n + 1) → ℝ}
    {c : ℂ} {R : ℝ} (h : IsAPoleCircleT a b c R) : IsAPoleCircleT a (b ∘ Fin.succ) c R :=
  ⟨h.1, h.2.1, h.2.2.1, fun j => h.2.2.2 j.succ⟩

/-- Canonical right-half-plane center `(u_min + u_max) / 2` where `u_i = (a i)⁻¹`. -/
def canonicalRightCenter {m : ℕ} (a : Fin (m + 1) → ℝ) : ℂ :=
  ((Finset.univ.inf' Finset.univ_nonempty (fun i => (a i)⁻¹) +
    Finset.univ.sup' Finset.univ_nonempty (fun i => (a i)⁻¹)) / 2 : ℝ)

/-- Definitional equation for `canonicalRightCenter`. -/
theorem canonicalRightCenter_def {m : ℕ} (a : Fin (m + 1) → ℝ) : canonicalRightCenter a =
    ((Finset.univ.inf' Finset.univ_nonempty (fun i => (a i)⁻¹) +
      Finset.univ.sup' Finset.univ_nonempty (fun i => (a i)⁻¹)) / 2 : ℝ) := rfl

/-- Canonical right-half-plane radius `u_max / 2` where `u_i = (a i)⁻¹`. -/
def canonicalRightRadius {m : ℕ} (a : Fin (m + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (a i)⁻¹) / 2

/-- Definitional equation for `canonicalRightRadius`. -/
theorem canonicalRightRadius_def {m : ℕ} (a : Fin (m + 1) → ℝ) :
    canonicalRightRadius a = Finset.univ.sup' Finset.univ_nonempty (fun i => (a i)⁻¹) / 2 := rfl

private lemma inf'_inv_pos {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    0 < Finset.univ.inf' Finset.univ_nonempty (fun i => (a i)⁻¹) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => (a i)⁻¹)
  exact hi₀ ▸ inv_pos.mpr (ha i₀)

private lemma sup'_inv_pos {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    0 < Finset.univ.sup' Finset.univ_nonempty (fun i => (a i)⁻¹) := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => (a i)⁻¹)
  exact hi₀ ▸ inv_pos.mpr (ha i₀)

theorem canonicalRightRadius_pos {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    0 < canonicalRightRadius a := half_pos (sup'_inv_pos a ha)

theorem isAPoleCircleW_canonicalRight {m n : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    IsAPoleCircleW a b (canonicalRightCenter a) (canonicalRightRadius a) := by
  rw [IsAPoleCircleW_def, canonicalRightCenter_def, canonicalRightRadius_def]
  have huMin := inf'_inv_pos a ha; have huMax := sup'_inv_pos a ha
  refine ⟨half_pos huMax, fun i => ?_, ?_, fun j => ?_⟩
  · rw [Metric.mem_ball, ← Complex.ofReal_inv, Complex.dist_eq, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [Finset.inf'_le (fun k => (a k)⁻¹) (Finset.mem_univ i)],
      by linarith [Finset.le_sup' (fun k => (a k)⁻¹) (Finset.mem_univ i)]⟩
  · rw [Metric.mem_closedBall, not_le, ← Complex.ofReal_zero, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, zero_sub, abs_neg,
      abs_of_pos (by linarith)]
    linarith
  · rw [Metric.mem_closedBall, not_le, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
      Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith [inv_pos.mpr (hb j)])]
    linarith [inv_pos.mpr (hb j)]

/-- Canonical upper-half-plane center `I * canonicalRightCenter a` enclosing all `a`-poles
`I * (a i)⁻¹`. -/
def canonicalUpperCenter {m : ℕ} (a : Fin (m + 1) → ℝ) : ℂ := Complex.I * canonicalRightCenter a

/-- Definitional equation for `canonicalUpperCenter`. -/
theorem canonicalUpperCenter_def {m : ℕ} (a : Fin (m + 1) → ℝ) : canonicalUpperCenter a =
    Complex.I * canonicalRightCenter a := rfl

/-- Canonical upper-half-plane radius `canonicalRightRadius a`. -/
def canonicalUpperRadius {m : ℕ} (a : Fin (m + 1) → ℝ) : ℝ := canonicalRightRadius a

/-- Definitional equation for `canonicalUpperRadius`. -/
theorem canonicalUpperRadius_def {m : ℕ} (a : Fin (m + 1) → ℝ) : canonicalUpperRadius a =
    canonicalRightRadius a := rfl

theorem canonicalUpperRadius_pos {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : ∀ i, 0 < a i) :
    0 < canonicalUpperRadius a := canonicalRightRadius_pos a ha

theorem isAPoleCircleT_canonicalUpper {m n : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    IsAPoleCircleT a b (canonicalUpperCenter a) (canonicalUpperRadius a) := by
  rw [canonicalUpperCenter_def, canonicalUpperRadius_def, ← isAPoleCircleW_iff_isAPoleCircleT]
  exact isAPoleCircleW_canonicalRight a b ha hb

/-- Canonical lower-half-plane center `-I * canonicalRightCenter b` enclosing all `b`-poles
`-I * (b j)⁻¹`. -/
def canonicalLowerCenter {n : ℕ} (b : Fin (n + 1) → ℝ) : ℂ := -Complex.I * canonicalRightCenter b

/-- Definitional equation for `canonicalLowerCenter`. -/
theorem canonicalLowerCenter_def {n : ℕ} (b : Fin (n + 1) → ℝ) : canonicalLowerCenter b =
    -Complex.I * canonicalRightCenter b := rfl

/-- Canonical lower-half-plane radius `canonicalRightRadius b`. -/
def canonicalLowerRadius {n : ℕ} (b : Fin (n + 1) → ℝ) : ℝ := canonicalRightRadius b

/-- Definitional equation for `canonicalLowerRadius`. -/
theorem canonicalLowerRadius_def {n : ℕ} (b : Fin (n + 1) → ℝ) : canonicalLowerRadius b =
    canonicalRightRadius b := rfl

theorem canonicalLowerRadius_pos {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : ∀ j, 0 < b j) :
    0 < canonicalLowerRadius b := canonicalRightRadius_pos b hb

theorem isBPoleCircleT_canonicalLower {m n : ℕ} (a : Fin m → ℝ) (b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    IsBPoleCircleT a b (canonicalLowerCenter b) (canonicalLowerRadius b) := by
  rw [canonicalLowerCenter_def, canonicalLowerRadius_def, isBPoleCircleT_iff_isAPoleCircleT,
    show -(-Complex.I * canonicalRightCenter b) = Complex.I * canonicalRightCenter b from by ring,
    ← isAPoleCircleW_iff_isAPoleCircleT]
  exact isAPoleCircleW_canonicalRight b a hb ha

/-! ### Meromorphy, Analyticity, and Circle-Integral Symmetries -/

private lemma eq_I_mul_inv_of_one_add_I_mul {x : ℝ} {t : ℂ} (hx : (x : ℂ) ≠ 0)
    (h : 1 + Complex.I * x * t = 0) : t = Complex.I * (x : ℂ)⁻¹ := by
  have h1 : Complex.I * (x : ℂ) * t = -1 := by linear_combination h
  rw [show t = (Complex.I * (x : ℂ))⁻¹ * (Complex.I * (x : ℂ) * t) from by
    field_simp [hx, Complex.I_ne_zero], h1]
  field_simp [hx, Complex.I_ne_zero]; rw [Complex.I_sq]

private lemma eq_neg_I_mul_inv_of_one_sub_I_mul {y : ℝ} {t : ℂ} (hy : (y : ℂ) ≠ 0)
    (h : 1 - Complex.I * y * t = 0) : t = -Complex.I * (y : ℂ)⁻¹ := by
  have h1 : Complex.I * (y : ℂ) * t = 1 := by linear_combination -h
  rw [show t = (Complex.I * (y : ℂ))⁻¹ * (Complex.I * (y : ℂ) * t) from by
    field_simp [hy, Complex.I_ne_zero], h1]
  field_simp [hy, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

private lemma meromorphicAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, MeromorphicAt (f i) z₀) : MeromorphicAt (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact analyticAt_const.meromorphicAt
  | succ m ih =>
      simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

private lemma analyticAt_fin_prod {m : ℕ} (f : Fin m → ℂ → ℂ) (z₀ : ℂ)
    (hf : ∀ i, AnalyticAt ℂ (f i) z₀) : AnalyticAt ℂ (fun z => ∏ i, f i z) z₀ := by
  induction m with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact analyticAt_const
  | succ m ih =>
      simp_rw [Fin.prod_univ_succ]; exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

private lemma meromorphicOn_directIntegrandT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    MeromorphicOn (directIntegrandT a b) Set.univ := by
  rw [show directIntegrandT a b = _ from funext (directIntegrandT_def a b)]
  intro t _
  refine ((meromorphicAt_fin_prod _ t fun i => analyticAt_const.meromorphicAt.div
    (analyticAt_const.add
      ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)).meromorphicAt).mul
    (meromorphicAt_fin_prod _ t fun j => analyticAt_const.meromorphicAt.div
      (analyticAt_const.sub
        ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)).meromorphicAt)).mul
    (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt)

private lemma analyticAt_directIntegrandT {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) {t : ℂ}
    (ht0 : t ≠ 0) (ha : ∀ i, t ≠ Complex.I * (a i : ℂ)⁻¹)
    (hb : ∀ j, t ≠ -Complex.I * (b j : ℂ)⁻¹) : AnalyticAt ℂ (directIntegrandT a b) t := by
  rw [show directIntegrandT a b = _ from funext (directIntegrandT_def a b)]
  refine ((analyticAt_fin_prod _ t fun i => ?_).mul
    (analyticAt_fin_prod _ t fun j => ?_)).mul (analyticAt_const.div analyticAt_id ht0)
  · refine analyticAt_const.div
      (analyticAt_const.add ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)) ?_
    intro heq; by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact ha i (eq_I_mul_inv_of_one_add_I_mul hai heq)
  · refine analyticAt_const.div
      (analyticAt_const.sub ((analyticAt_const.mul analyticAt_const).mul analyticAt_id)) ?_
    intro heq; by_cases hbj : (b j : ℂ) = 0
    · simp [hbj] at heq
    · exact hb j (eq_neg_I_mul_inv_of_one_sub_I_mul hbj heq)

private lemma directIntegrandT_poles_subset {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    {c : ℂ} {R : ℝ} (U : Finset ℂ) (h0 : (0 : ℂ) ∈ Metric.closedBall c R → (0 : ℂ) ∈ U)
    (ha : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.closedBall c R → Complex.I * (a i : ℂ)⁻¹ ∈ U)
    (hb : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.closedBall c R → -Complex.I * (b j : ℂ)⁻¹ ∈ U) :
    ∀ t ∈ Metric.closedBall c R, meromorphicOrderAt (directIntegrandT a b) t < 0 → t ∈ U := by
  intro t ht hneg; by_contra htU
  have ht0 : t ≠ 0 := by intro h; subst h; exact htU (h0 ht)
  have hta : ∀ i, t ≠ Complex.I * (a i : ℂ)⁻¹ := by intro i h; subst h; exact htU (ha i ht)
  have htb : ∀ j, t ≠ -Complex.I * (b j : ℂ)⁻¹ := by intro j h; subst h; exact htU (hb j ht)
  exact absurd (analyticAt_directIntegrandT a b ht0 hta htb).meromorphicOrderAt_nonneg
    (not_le.mpr hneg)

private lemma circleIntegral_directIntegrandT_eq_sum {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (U : Finset ℂ) (hU : ∀ s ∈ U, s ∈ Metric.ball c R)
    (h0 : (0 : ℂ) ∈ Metric.closedBall c R → (0 : ℂ) ∈ U)
    (ha : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.closedBall c R → Complex.I * (a i : ℂ)⁻¹ ∈ U)
    (hb : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.closedBall c R → -Complex.I * (b j : ℂ)⁻¹ ∈ U) :
    ∮ t in C(c, R), directIntegrandT a b t =
      2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ U, TauCeti.Contour.residue (directIntegrandT a b) s :=
  TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR U
    (fun t _ => meromorphicOn_directIntegrandT a b t (Set.mem_univ t)) hU
    (directIntegrandT_poles_subset a b U h0 ha hb)

private lemma circleIntegral_rotate (f : ℂ → ℂ) (c : ℂ) (R : ℝ) {α : ℂ} {φ : ℝ}
    (hα : Complex.exp (φ * Complex.I) = α) :
    ∮ z in C(α * c, R), f z = ∮ w in C(c, R), α * f (α * w) := by
  simp only [circleIntegral, smul_eq_mul]
  let g : ℝ → ℂ := fun θ => deriv (circleMap (α * c) R) θ * f (circleMap (α * c) R θ)
  have hg_per : Function.Periodic g (2 * π) := fun θ => by
    simp only [g, deriv_circleMap]; rw [periodic_circleMap 0 R θ, periodic_circleMap (α * c) R θ]
  have hper := hg_per.intervalIntegral_add_eq 0 φ
  rw [zero_add] at hper
  rw [show ∫ θ in (0 : ℝ)..(2 * π), g θ = ∫ θ in (0 : ℝ)..(2 * π), g (θ + φ) from by
    rw [intervalIntegral.integral_comp_add_right g φ, zero_add, add_comm (2 * π) φ, ← hper]]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmap : circleMap (α * c) R (θ + φ) = α * circleMap c R θ := by
    simp only [circleMap, Complex.ofReal_add, add_mul, Complex.exp_add, hα]; ring
  have hderiv : deriv (circleMap (α * c) R) (θ + φ) = α * deriv (circleMap c R) θ := by
    rw [deriv_circleMap, deriv_circleMap,
      show circleMap 0 R (θ + φ) = α * circleMap 0 R θ from by
        simp only [circleMap, zero_add, Complex.ofReal_add, add_mul, Complex.exp_add, hα]; ring]
    ring
  simp only [g, hmap, hderiv]; ring

private lemma circleIntegral_directIntegrandT_reflect {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) (R : ℝ) :
    ∮ t in C(c, R), directIntegrandT a b t = ∮ t' in C(-c, R), directIntegrandT b a t' := by
  conv_lhs => rw [← neg_neg c]
  have hrot := circleIntegral_rotate (directIntegrandT a b) (-c) R (α := -1) (φ := π)
    Complex.exp_pi_mul_I
  simp only [neg_one_mul] at hrot; rw [hrot]
  exact intervalIntegral.integral_congr fun θ _ => by simp [directIntegrandT_neg]

private lemma circleIntegral_directIntegrandW_eq {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    (c : ℂ) (R : ℝ) :
    ∮ w in C(c, R), directIntegrandW a b w =
      ∮ t in C(Complex.I * c, R), directIntegrandT a b t := by
  rw [circleIntegral_rotate (directIntegrandT a b) c R (α := Complex.I) (φ := π / 2)
    (by rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I])]
  exact intervalIntegral.integral_congr fun θ _ => by simp [I_mul_directIntegrandT_I_mul]

/-! ### Lemma 4.2.1: Vanishing of Full-Plane Contour Integral -/

private def fullPlaneIntegrand {m : ℕ} (c : Fin (m + 1) → ℝ) (w : ℂ) : ℂ :=
  (1 / w) * ∏ i : Fin (m + 1), (1 / (1 + c i * w))

private lemma meromorphicOn_fullPlaneIntegrand {m : ℕ} (c : Fin (m + 1) → ℝ) :
    MeromorphicOn (fullPlaneIntegrand c) Set.univ := by
  rw [show fullPlaneIntegrand c = _ from funext fun _ => rfl]
  intro w _
  refine (analyticAt_const.meromorphicAt.div analyticAt_id.meromorphicAt).mul
    (meromorphicAt_fin_prod _ w fun i => analyticAt_const.meromorphicAt.div
      (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).meromorphicAt)

private lemma analyticAt_fullPlaneIntegrand {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) {w : ℂ} (hw0 : w ≠ 0) (hwc : ∀ i, w ≠ -(c i : ℂ)⁻¹) :
    AnalyticAt ℂ (fullPlaneIntegrand c) w := by
  rw [show fullPlaneIntegrand c = _ from funext fun _ => rfl]
  refine (analyticAt_const.div analyticAt_id hw0).mul (analyticAt_fin_prod _ w fun i => ?_)
  refine analyticAt_const.div (analyticAt_const.add (analyticAt_const.mul analyticAt_id)) ?_
  intro heq; apply hwc i
  have hci : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i)
  rw [show w = (c i : ℂ)⁻¹ * ((c i : ℂ) * w) from by field_simp [hci],
    show (c i : ℂ) * w = -1 from by linear_combination heq]
  ring

private lemma fullPlaneIntegrand_circleIntegral_eq_residueSum {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : ℂ) ∈ Metric.ball z₀ R) (hc_ball : ∀ i, -(c i : ℂ)⁻¹ ∈ Metric.ball z₀ R) :
    ∮ w in C(z₀, R), fullPlaneIntegrand c w =
      2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ insert (0 : ℂ) (Finset.univ.image fun i : Fin (m + 1) => -(c i : ℂ)⁻¹),
          TauCeti.Contour.residue (fullPlaneIntegrand c) s := by
  let S : Finset ℂ := insert (0 : ℂ) (Finset.univ.image fun i : Fin (m + 1) => -(c i : ℂ)⁻¹)
  refine TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR S
    (fun w _ => meromorphicOn_fullPlaneIntegrand c w (Set.mem_univ w)) ?_ ?_
  · intro s hs; rcases Finset.mem_insert.mp hs with h0' | hs
    · rw [h0']; exact h0
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hc_ball i
  · intro w _ hneg; by_contra hwS
    exact absurd (analyticAt_fullPlaneIntegrand c hc (fun h => hwS (by simp [S, h]))
      (fun i h => hwS (by simp [S, h]))).meromorphicOrderAt_nonneg (not_le.mpr hneg)

private lemma fullPlaneIntegrand_circleIntegral_raw_eq_zero {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : ℂ) ∈ Metric.ball z₀ R) (hc_ball : ∀ i, -(c i : ℂ)⁻¹ ∈ Metric.ball z₀ R) :
    ∮ w in C(z₀, R), fullPlaneIntegrand c w = 0 := by
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  rw [zero_add]
  let R_poles : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) => 4 / |c i|)
  let M : ℝ := 2 * ∏ i : Fin (m + 1), (4 / |c i|)
  let R' : ℝ := max R (max (2 * ‖z₀‖) (max R_poles (max 1 ((2 * π * M + 1) / ε))))
  have hRR' : R ≤ R' := le_max_left _ _
  have hR'_pos : 0 < R' := lt_of_lt_of_le hR hRR'
  have hz₀_le : 2 * ‖z₀‖ ≤ R' := le_trans (le_max_left _ _) (le_max_right _ _)
  have hRp_le : R_poles ≤ R' :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have h1_le : 1 ≤ R' := le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hε_le : (2 * π * M + 1) / ε ≤ R' := le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  rw [fullPlaneIntegrand_circleIntegral_eq_residueSum c hc hR h0 hc_ball,
    ← fullPlaneIntegrand_circleIntegral_eq_residueSum c hc hR'_pos
      (Metric.ball_subset_ball hRR' h0) (fun i => Metric.ball_subset_ball hRR' (hc_ball i))]
  have hbound : ∀ w ∈ Metric.sphere z₀ R', ‖fullPlaneIntegrand c w‖ ≤ M / R' ^ (m + 2) := by
    intro w hw; rw [mem_sphere_iff_norm] at hw
    have hw_norm : R' / 2 ≤ ‖w‖ := by have := norm_sub_le w z₀; linarith
    have hi_inv : ∀ i : Fin (m + 1), ‖(1 : ℂ) / (1 + c i * w)‖ ≤ (4 / |c i|) * (1 / R') := by
      intro i; have hci_pos : 0 < |c i| := abs_pos.mpr (hc i)
      have h4_le : 4 / |c i| ≤ R' :=
        le_trans (Finset.le_sup' (fun k : Fin (m + 1) => 4 / |c k|) (Finset.mem_univ i)) hRp_le
      have hci_inv : |c i|⁻¹ ≤ R' / 4 := by
        rw [inv_eq_one_div, div_le_div_iff₀ hci_pos (by norm_num : (0 : ℝ) < 4)]
        rw [div_le_iff₀ hci_pos] at h4_le; linarith
      have hlow : (|c i| / 4) * R' ≤ ‖1 + (c i : ℂ) * w‖ := by
        have hmul : 1 + (c i : ℂ) * w = (c i : ℂ) * (w + (c i : ℂ)⁻¹) := by
          have hciC : (c i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc i); field_simp [hciC]; ring
        rw [hmul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have htri := norm_add_le (w + (c i : ℂ)⁻¹) (-(c i : ℂ)⁻¹)
        simp only [add_neg_cancel_right, norm_neg, norm_inv, Complex.norm_real,
          Real.norm_eq_abs] at htri
        nlinarith
      rw [norm_div, norm_one, one_div]
      exact (inv_anti₀ (mul_pos (div_pos hci_pos (by norm_num)) hR'_pos) hlow).trans_eq
        (by field_simp [hci_pos.ne', hR'_pos.ne'])
    simp only [fullPlaneIntegrand, norm_mul, norm_prod]
    calc ‖(1 : ℂ) / w‖ * ∏ i : Fin (m + 1), ‖(1 : ℂ) / (1 + c i * w)‖
        ≤ (2 / R') * ∏ i : Fin (m + 1), ((4 / |c i|) * (1 / R')) :=
          mul_le_mul (by rw [norm_div, norm_one, one_div]; exact
            (inv_anti₀ (half_pos hR'_pos) hw_norm).trans_eq (inv_div R' 2))
            (by gcongr with i _; exact hi_inv i)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
      _ = M / R' ^ (m + 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, pow_add, pow_one]; ring
  calc ‖∮ w in C(z₀, R'), fullPlaneIntegrand c w‖
      ≤ 2 * π * R' * (M / R' ^ (m + 2)) :=
        circleIntegral.norm_integral_le_of_norm_le_const hR'_pos.le hbound
    _ = (2 * π * M) / R' ^ (m + 1) := by rw [pow_succ']; field_simp [hR'_pos.ne']
    _ ≤ (2 * π * M) / R' := div_le_div_of_nonneg_left (by positivity) hR'_pos
        (by simpa using pow_le_pow_right₀ h1_le (by omega : 1 ≤ m + 1))
    _ ≤ ε := by rw [div_le_iff₀ hR'_pos]; have := (div_le_iff₀ hε).mp hε_le; linarith

/-- Vanishing of the full-plane circle integral enclosing `0` and all `c`-poles. -/
theorem lemma_4_2_1_circleIntegral_eq_zero {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : ℂ) ∈ Metric.ball z₀ R) (hc_ball : ∀ i, -(c i : ℂ)⁻¹ ∈ Metric.ball z₀ R) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∮ w in C(z₀, R), (1 / w) * ∏ i : Fin (m + 1), (1 / (1 + c i * w)) = 0 := by
  change (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(z₀, R), fullPlaneIntegrand c w = 0
  rw [fullPlaneIntegrand_circleIntegral_raw_eq_zero c hc hR h0 hc_ball, mul_zero]

/-- Vanishing of the full-plane circle integral for arbitrary real coefficients `c : Fin m → ℝ`
provided at least one `c i` is nonzero and the circle encloses `0` and all nonzero `c`-poles. -/
theorem lemma_4_2_1_circleIntegral_eq_zero_of_exists_ne_zero {m : ℕ} (c : Fin m → ℝ)
    (hc : ∃ i, c i ≠ 0) {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (h0 : (0 : ℂ) ∈ Metric.ball z₀ R)
    (hc_ball : ∀ i, c i ≠ 0 → -(c i : ℂ)⁻¹ ∈ Metric.ball z₀ R) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∮ w in C(z₀, R), (1 / w) * ∏ i : Fin m, (1 / (1 + c i * w)) = 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun i => c i ≠ 0
  obtain ⟨i₀, hi₀⟩ := hc
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hS_pos.ne'
  let e : Fin (k + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hk])).symm
  let c' : Fin (k + 1) → ℝ := fun j => c (e j).1
  have hc' : ∀ j, c' j ≠ 0 := fun j => (Finset.mem_filter.mp (e j).2).2
  have hc'_ball : ∀ j, -(c' j : ℂ)⁻¹ ∈ Metric.ball z₀ R := fun j => hc_ball (e j).1 (hc' j)
  have hprod : ∀ w : ℂ, (∏ i : Fin m, (1 : ℂ) / (1 + c i * w)) =
      ∏ j : Fin (k + 1), (1 : ℂ) / (1 + c' j * w) := fun w => by
    have hfilter : (∏ i : Fin m, (1 : ℂ) / (1 + c i * w)) =
        ∏ i ∈ S, (1 : ℂ) / (1 + c i * w) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => c i ≠ 0)]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬c i ≠ 0),
          (1 : ℂ) / (1 + c i * w)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have hci : c i = 0 := not_not.mp (Finset.mem_filter.mp hi).2
          simp [hci]
      rw [h1, mul_one]
    rw [hfilter, ← Finset.prod_coe_sort S]
    exact Fintype.prod_equiv e.symm _ _ fun x => by simp [c']
  simp_rw [hprod]
  exact lemma_4_2_1_circleIntegral_eq_zero c' hc' hR h0 hc'_ball

private lemma fullPlaneIntegrand_residue_sum_eq_zero {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) :
    ∑ s ∈ insert (0 : ℂ) (Finset.univ.image fun i : Fin (m + 1) => -(c i : ℂ)⁻¹),
      TauCeti.Contour.residue (fullPlaneIntegrand c) s = 0 := by
  let f := fun i : Fin (m + 1) => ‖-(c i : ℂ)⁻¹‖₊
  let R : ℝ := (Finset.univ.sup f : ℝ≥0) + 1
  have hR : 0 < R := by positivity
  have hc_ball : ∀ i, -(c i : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) R := fun i => by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [show ‖-(c i : ℂ)⁻¹‖ ≤ (Finset.univ.sup f : ℝ≥0) from
      Finset.le_sup (f := f) (Finset.mem_univ i)]
  have hsum := fullPlaneIntegrand_circleIntegral_eq_residueSum c hc hR (by simp [hR]) hc_ball
  rw [fullPlaneIntegrand_circleIntegral_raw_eq_zero c hc hR (by simp [hR]) hc_ball] at hsum
  exact (mul_eq_zero.mp hsum.symm).resolve_left Complex.two_pi_I_ne_zero

/-- Vanishing of the full-plane contour cycle integral for any cycle winding once around `0`
and all `c`-poles while avoiding them. -/
theorem lemma_4_2_1_cycleIntegral_eq_zero {m : ℕ} (c : Fin (m + 1) → ℝ)
    (hc : ∀ i, c i ≠ 0) (C : TauCeti.Contour.Cycle)
    (h0_trace : (0 : ℂ) ∉ TauCeti.Contour.Cycle.trace C)
    (hc_trace : ∀ i, -(c i : ℂ)⁻¹ ∉ TauCeti.Contour.Cycle.trace C)
    (h0_wind : TauCeti.Contour.Cycle.windingNumber 0 C = 1)
    (hc_wind : ∀ i, TauCeti.Contour.Cycle.windingNumber (-(c i : ℂ)⁻¹) C = 1) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      TauCeti.Contour.Cycle.integral
        (fun w => (1 / w) * ∏ i : Fin (m + 1), (1 / (1 + c i * w))) C = 0 := by
  let S : Finset ℂ := insert (0 : ℂ) (Finset.univ.image fun i : Fin (m + 1) => -(c i : ℂ)⁻¹)
  have hres := TauCeti.Contour.Cycle.classicalResidueTheorem_starConvex
    (f := fullPlaneIntegrand c) (S := S) (convex_univ.starConvex (Set.mem_univ 0)) isOpen_univ
    (fun w hw => (analyticAt_fullPlaneIntegrand c hc (fun h => hw.2 (by simp [S, h]))
      (fun i h => hw.2 (by simp [S, h]))).differentiableAt.differentiableWithinAt)
    (fun s _ _ => meromorphicOn_fullPlaneIntegrand c s (Set.mem_univ s))
    (TauCeti.Contour.Cycle.isIn_iff.mpr (Set.subset_univ _))
    (fun s hs => by
      rcases Finset.mem_insert.mp hs with h0' | hs
      · rw [h0']; exact h0_trace
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hc_trace i)
  change (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    TauCeti.Contour.Cycle.integral (fullPlaneIntegrand c) C = 0
  rw [hres, Finset.sum_congr rfl fun s hs => by
    rcases Finset.mem_insert.mp hs with h0' | hs
    · rw [h0', h0_wind, one_mul]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; rw [hc_wind i, one_mul],
    fullPlaneIntegrand_residue_sum_eq_zero c hc, mul_zero, mul_zero]

/-! ### Partial Fraction Decomposition and Contour Recurrence -/

/-- Partial fraction decomposition of a colliding pair of `A`- and `B`-factors. -/
theorem partial_fraction_collision_factor (a b : ℝ) (t : ℂ)
    (hab : a + b ≠ 0) (ha : 1 - a * Complex.I * t ≠ 0) (hb : 1 + b * Complex.I * t ≠ 0) :
    (1 / (1 - a * Complex.I * t)) * (1 / (1 + b * Complex.I * t)) =
      (a / (a + b)) * (1 / (1 - a * Complex.I * t)) +
        (b / (a + b)) * (1 / (1 + b * Complex.I * t)) := by
  have habC : (a : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast hab
  rw [one_div_mul_one_div, div_mul_div_comm, mul_one, div_mul_div_comm, mul_one,
    div_add_div _ _ (mul_ne_zero habC ha) (mul_ne_zero habC hb),
    div_eq_div_iff (mul_ne_zero ha hb)
      (mul_ne_zero (mul_ne_zero habC ha) (mul_ne_zero habC hb))]
  ring

private lemma directIntegrandT_denom_ne_zero {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) {t : ℂ} (ht : t ∈ Metric.sphere c R) :
    t ≠ 0 ∧ (∀ i, 1 + Complex.I * a i * t ≠ 0) ∧ (∀ j, 1 - Complex.I * b j * t ≠ 0) := by
  refine ⟨fun h => hc.zero_notMem_closedBall (h ▸ Metric.sphere_subset_closedBall ht), ?_, ?_⟩
  · intro i heq; by_cases hai : (a i : ℂ) = 0
    · simp [hai] at heq
    · exact Metric.sphere_disjoint_ball.notMem_of_mem_right (hc.mem_ball i)
        (eq_I_mul_inv_of_one_add_I_mul hai heq ▸ ht)
  · intro j heq; by_cases hbj : (b j : ℂ) = 0
    · simp [hbj] at heq
    · exact hc.b_notMem_closedBall j
        (eq_neg_I_mul_inv_of_one_sub_I_mul hbj heq ▸ Metric.sphere_subset_closedBall ht)

private lemma circleIntegrable_directIntegrandT {m n : ℕ} {a : Fin m → ℝ} {b : Fin n → ℝ}
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    CircleIntegrable (directIntegrandT a b) c R := by
  refine ContinuousOn.circleIntegrable hc.pos_radius.le fun t ht => ?_
  obtain ⟨ht0, ha, hb⟩ := directIntegrandT_denom_ne_zero hc ht
  rw [show directIntegrandT a b = _ from funext (directIntegrandT_def a b)]
  refine ContinuousAt.continuousWithinAt ?_
  fun_prop (disch := first | exact ht0 | exact ha _ | exact hb _)

/-- Contour independence of `directIntegrandT` over any two circles enclosing all `a`-poles
while avoiding `0` and all `b`-poles. -/
theorem contourIntegralT_independence {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ)
    {c₁ c₂ : ℂ} {R₁ R₂ : ℝ}
    (hc₁ : IsAPoleCircleT a b c₁ R₁) (hc₂ : IsAPoleCircleT a b c₂ R₂) :
    ∮ t in C(c₁, R₁), directIntegrandT a b t = ∮ t in C(c₂, R₂), directIntegrandT a b t := by
  let S : Finset ℂ := Finset.univ.image fun i : Fin m => Complex.I * (a i : ℂ)⁻¹
  have hres : ∀ {c : ℂ} {R : ℝ}, IsAPoleCircleT a b c R →
      ∮ t in C(c, R), directIntegrandT a b t = 2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ S, TauCeti.Contour.residue (directIntegrandT a b) s := fun {c} {R} hc =>
    circleIntegral_directIntegrandT_eq_sum a b c hc.pos_radius S
      (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hc.mem_ball i)
      (fun h => absurd h hc.zero_notMem_closedBall)
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      (fun j h => absurd h (hc.b_notMem_closedBall j))
  exact (hres hc₁).trans (hres hc₂).symm

/-- Contour recurrence relation for `directIntegrandT` via partial fraction decomposition. -/
theorem contourIntegralT_rec {m n : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t =
      (a 0 / (a 0 + b 0)) * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), directIntegrandT a (b ∘ Fin.succ) t) +
      (b 0 / (a 0 + b 0)) * (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∮ t in C(c, R), directIntegrandT (a ∘ Fin.succ) b t) := by
  have hcongr : ∮ t in C(c, R), directIntegrandT a b t =
      ∮ t in C(c, R), ((a 0 : ℂ) / (a 0 + b 0)) * directIntegrandT a (b ∘ Fin.succ) t +
        ((b 0 : ℂ) / (a 0 + b 0)) * directIntegrandT (a ∘ Fin.succ) b t := by
    refine circleIntegral.integral_congr hc.pos_radius.le fun t ht => ?_
    obtain ⟨_, ha_ne, hb_ne⟩ := directIntegrandT_denom_ne_zero hc ht
    have hpf := partial_fraction_collision_factor (-a 0) (-b 0) t (by linarith [ha 0, hb 0])
      (by convert ha_ne 0 using 1; push_cast; ring) (by convert hb_ne 0 using 1; push_cast; ring)
    have hneg_div : ∀ u v : ℂ, -u / (-u + -v) = u / (u + v) := fun u v => by
      rw [show -u + -v = -(u + v) from by ring, neg_div_neg_eq]
    have hpf' : (1 / (1 + Complex.I * a 0 * t)) * (1 / (1 - Complex.I * b 0 * t)) =
        ((a 0 : ℂ) / (a 0 + b 0)) * (1 / (1 + Complex.I * a 0 * t)) +
          ((b 0 : ℂ) / (a 0 + b 0)) * (1 / (1 - Complex.I * b 0 * t)) := by
      push_cast at hpf
      rw [hneg_div _ _, show (-↑(b 0) : ℂ) / (-↑(a 0) + -↑(b 0)) = ↑(b 0) / (↑(a 0) + ↑(b 0))
        from by rw [add_comm (-↑(a 0) : ℂ), hneg_div]; congr 1; exact add_comm _ _] at hpf
      convert hpf using 2 <;> ring
    simp only [directIntegrandT_def, Fin.prod_univ_succ, Function.comp_apply]
    rw [show (1 / (1 + Complex.I * a 0 * t)) * (∏ i : Fin m, 1 / (1 + Complex.I * a i.succ * t)) *
        ((1 / (1 - Complex.I * b 0 * t)) * (∏ j : Fin n, 1 / (1 - Complex.I * b j.succ * t))) *
        (1 / t) = ((1 / (1 + Complex.I * a 0 * t)) * (1 / (1 - Complex.I * b 0 * t))) *
        ((∏ i : Fin m, 1 / (1 + Complex.I * a i.succ * t)) *
          (∏ j : Fin n, 1 / (1 - Complex.I * b j.succ * t)) * (1 / t)) from by ring, hpf']
    ring
  have hint1 : CircleIntegrable
      (fun t => ((a 0 : ℂ) / (a 0 + b 0)) * directIntegrandT a (b ∘ Fin.succ) t) c R :=
    (circleIntegrable_directIntegrandT hc.tail_right).const_mul _
  have hint2 : CircleIntegrable
      (fun t => ((b 0 : ℂ) / (a 0 + b 0)) * directIntegrandT (a ∘ Fin.succ) b t) c R :=
    (circleIntegrable_directIntegrandT hc.tail_left).const_mul _
  rw [hcongr, circleIntegral.integral_add hint1 hint2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]
  ring

/-! ### Lemma 4.2.2: Sum of `S`- and `T`-Contour Integrals -/

private lemma residue_directIntegrandT_zero {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    TauCeti.Contour.residue (directIntegrandT a b) 0 = 1 := by
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (meromorphicOn_directIntegrandT a b 0 (Set.mem_univ 0)) ?_
  have heq : (fun t : ℂ => (t - 0) * directIntegrandT a b t) =ᶠ[𝓝[≠] 0]
      fun t : ℂ => (∏ i : Fin m, 1 / (1 + Complex.I * a i * t)) *
        (∏ j : Fin n, 1 / (1 - Complex.I * b j * t)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht; simp only [directIntegrandT_def, sub_zero]; field_simp [ht0]
  rw [tendsto_congr' heq]
  have hcont : ContinuousAt (fun t : ℂ =>
      (∏ i : Fin m, (1 : ℂ) / (1 + Complex.I * a i * t)) *
        (∏ j : Fin n, (1 : ℂ) / (1 - Complex.I * b j * t))) 0 := by fun_prop (disch := simp)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma im_a_pole_pos {x : ℝ} (hx : 0 < x) : 0 < (Complex.I * (x : ℂ)⁻¹).im := by
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, inv_pos.mpr hx]

private lemma im_b_pole_neg {y : ℝ} (hy : 0 < y) : (-Complex.I * (y : ℂ)⁻¹).im < 0 := by
  simp [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, inv_pos.mpr hy]

private lemma circleIntegral_directIntegrandT_big_eq_zero {m n : ℕ} (hm : 0 < m ∨ 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {Rbig : ℝ}
    (hRbig : 0 < Rbig) (ha_big : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig)
    (hb_big : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig) :
    ∮ t in C(0, Rbig), directIntegrandT a b t = 0 := by
  have hrot := circleIntegral_rotate (directIntegrandT a b) 0 Rbig (α := Complex.I) (φ := π / 2)
    (by rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I])
  rw [mul_zero] at hrot; rw [hrot]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + n = k + 1 := ⟨m + n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  let c₀ : Fin (m + n) → ℝ := Fin.addCases (fun i => -a i) b
  let c : Fin (k + 1) → ℝ := c₀ ∘ Fin.cast hk.symm
  have hc_ne : ∀ r, c r ≠ 0 := fun r => @Fin.addCases m n (fun x => c₀ x ≠ 0)
    (fun i => by simp [c₀, neg_ne_zero.mpr (ha i).ne']) (fun j => by simp [c₀, (hb j).ne'])
    (Fin.cast hk.symm r)
  have hc_ball : ∀ r, -(c r : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig := fun r =>
    @Fin.addCases m n (fun x => -(c₀ x : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig)
      (fun i => by simpa [c₀, Metric.mem_ball] using ha_big i)
      (fun j => by simpa [c₀, Metric.mem_ball] using hb_big j) (Fin.cast hk.symm r)
  have hfun : (fun w : ℂ => Complex.I * directIntegrandT a b (Complex.I * w)) =
      fullPlaneIntegrand c := by
    ext w; rw [I_mul_directIntegrandT_I_mul, directIntegrandW_def, fullPlaneIntegrand]
    have hprod : (∏ i : Fin m, (1 : ℂ) / (1 - a i * w)) *
        (∏ j : Fin n, (1 : ℂ) / (1 + b j * w)) =
        ∏ r : Fin (k + 1), (1 : ℂ) / (1 + c r * w) := by
      have hcast : (∏ r : Fin (k + 1), (1 : ℂ) / (1 + c r * w)) =
          ∏ x : Fin (m + n), (1 : ℂ) / (1 + c₀ x * w) :=
        Fintype.prod_equiv (finCongr hk.symm) _ _ fun _ => rfl
      rw [hcast, Fin.prod_univ_add]
      congr 1
      · exact Finset.prod_congr rfl fun i _ => by simp [c₀, sub_eq_add_neg, neg_mul]
      · exact Finset.prod_congr rfl fun j _ => by simp [c₀]
    rw [hprod]; ring
  rw [hfun]
  exact fullPlaneIntegrand_circleIntegral_raw_eq_zero c hc_ne hRbig (by simp [hRbig]) hc_ball

/-- Sum of the `S`-contour (around `a`-poles) and `T`-contour (around `b`-poles) integrals of
`directIntegrandT` equals `1`. -/
theorem lemma_4_2_2_sum_a_b_contours_eq_one {m n : ℕ} (hm : 0 < m ∨ 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {cS cT : ℂ} {RS RT : ℝ} (hcS : IsAPoleCircleT a b cS RS) (hcT : IsBPoleCircleT a b cT RT) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ((∮ t in C(cS, RS), directIntegrandT a b t) +
          (∮ t in C(cT, RT), directIntegrandT a b t)) = 1 := by
  let SA : Finset ℂ := Finset.univ.image fun i : Fin m => Complex.I * (a i : ℂ)⁻¹
  let SB : Finset ℂ := Finset.univ.image fun j : Fin n => -Complex.I * (b j : ℂ)⁻¹
  let Sall : Finset ℂ := insert (0 : ℂ) (SA ∪ SB)
  have hdisj : Disjoint SA SB := Finset.disjoint_left.mpr fun z hzA hzB => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hzA; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hzB
    have h1 := im_a_pole_pos (ha i); have h2 := im_b_pole_neg (hb j); rw [hj] at h2; linarith
  have h0_notA : (0 : ℂ) ∉ SA := fun h0 => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h0
    have h1 := im_a_pole_pos (ha i); rw [hi, Complex.zero_im] at h1; exact lt_irrefl 0 h1
  have h0_notB : (0 : ℂ) ∉ SB := fun h0 => by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h0
    have h2 := im_b_pole_neg (hb j); rw [hj, Complex.zero_im] at h2; exact lt_irrefl 0 h2
  have hS_int := circleIntegral_directIntegrandT_eq_sum a b cS hcS.pos_radius SA
    (fun s hs => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact hcS.mem_ball i)
    (fun h => absurd h hcS.zero_notMem_closedBall)
    (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    (fun j h => absurd h (hcS.b_notMem_closedBall j))
  have hT_int := circleIntegral_directIntegrandT_eq_sum a b cT hcT.1 SB
    (fun s hs => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hcT.2.1 j)
    (fun h => absurd h hcT.2.2.1) (fun i h => absurd h (hcT.2.2.2 i))
    (fun j _ => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  let fa := fun i : Fin m => ‖Complex.I * (a i : ℂ)⁻¹‖₊
  let fb := fun j : Fin n => ‖-Complex.I * (b j : ℂ)⁻¹‖₊
  let Ra : ℝ≥0 := Finset.univ.sup fa
  let Rb : ℝ≥0 := Finset.univ.sup fb
  let Rbig : ℝ := (max Ra Rb : ℝ≥0) + 1
  have hRbig : 0 < Rbig := by positivity
  have ha_big : ∀ i, Complex.I * (a i : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig := fun i => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖Complex.I * (a i : ℂ)⁻¹‖ ≤ (Ra : ℝ) := Finset.le_sup (f := fa) (Finset.mem_univ i)
    have h2 : (Ra : ℝ) ≤ (max Ra Rb : ℝ≥0) := by exact_mod_cast le_max_left Ra Rb
    linarith
  have hb_big : ∀ j, -Complex.I * (b j : ℂ)⁻¹ ∈ Metric.ball (0 : ℂ) Rbig := fun j => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖-Complex.I * (b j : ℂ)⁻¹‖ ≤ (Rb : ℝ) := Finset.le_sup (f := fb) (Finset.mem_univ j)
    have h2 : (Rb : ℝ) ≤ (max Ra Rb : ℝ≥0) := by exact_mod_cast le_max_right Ra Rb
    linarith
  have hbig_res := circleIntegral_directIntegrandT_eq_sum a b 0 hRbig Sall
    (fun s hs => by
      rcases Finset.mem_insert.mp hs with h0' | hs
      · rw [h0']; simp [hRbig]
      · rcases Finset.mem_union.mp hs with hs | hs
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs; exact ha_big i
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs; exact hb_big j)
    (fun _ => Finset.mem_insert_self 0 _)
    (fun i _ => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)))
    (fun j _ => Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)))
  have hsum_zero : ∑ s ∈ Sall, TauCeti.Contour.residue (directIntegrandT a b) s = 0 := by
    rw [circleIntegral_directIntegrandT_big_eq_zero hm a b ha hb hRbig ha_big hb_big] at hbig_res
    exact (mul_eq_zero.mp hbig_res.symm).resolve_left Complex.two_pi_I_ne_zero
  rw [Finset.sum_insert (by rw [Finset.mem_union]; rintro (h | h); exacts [h0_notA h, h0_notB h]),
    Finset.sum_union hdisj, residue_directIntegrandT_zero] at hsum_zero
  rw [hS_int, hT_int, ← mul_add, show (∑ s ∈ SA, TauCeti.Contour.residue (directIntegrandT a b) s) +
    (∑ s ∈ SB, TauCeti.Contour.residue (directIntegrandT a b) s) = -1 from by
    linear_combination hsum_zero]
  field_simp [Complex.two_pi_I_ne_zero]

/-! ### Direct Inductive Evaluation and Reflection Symmetry -/

/-- Base case `m = 1`: the `A`-pole contour integral equals
`scatteringWinProb [a 0] (List.ofFn b)`. -/
theorem contourIntegralT_one_left {n : ℕ} (a : Fin 1 → ℝ) (b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t =
      (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) := by
  let t₀ : ℂ := Complex.I * (a 0 : ℂ)⁻¹
  have ha0 : (a 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ha 0).ne'
  have hint : ∮ t in C(c, R), directIntegrandT a b t =
      2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue (directIntegrandT a b) t₀ := by
    simpa using circleIntegral_directIntegrandT_eq_sum a b c hc.pos_radius {t₀}
      (by simpa [t₀] using hc.mem_ball 0) (fun h => absurd h hc.zero_notMem_closedBall)
      (fun i _ => by fin_cases i; exact Finset.mem_singleton_self t₀)
      (fun j h => absurd h (hc.b_notMem_closedBall j))
  have hres : TauCeti.Contour.residue (directIntegrandT a b) t₀ =
      -∏ j : Fin n, (a 0 : ℂ) / ((a 0 : ℂ) + (b j : ℂ)) := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (meromorphicOn_directIntegrandT a b t₀ (Set.mem_univ t₀)) ?_
    have heq : (fun t : ℂ => (t - t₀) * directIntegrandT a b t) =ᶠ[𝓝[≠] t₀]
        fun t : ℂ => (1 / (Complex.I * (a 0 : ℂ))) *
          (∏ j : Fin n, (1 : ℂ) / (1 - Complex.I * (b j : ℂ) * t)) * (1 / t) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have htt0 : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
      simp only [directIntegrandT_def, Fin.prod_univ_one]
      have hfac : 1 + Complex.I * (a 0 : ℂ) * t = Complex.I * (a 0 : ℂ) * (t - t₀) := by
        rw [show (1 : ℂ) = -Complex.I ^ 2 from by rw [Complex.I_sq]; ring]
        simp only [t₀]; field_simp [ha0]; ring
      rw [hfac]; field_simp [htt0, ha0, Complex.I_ne_zero]
    rw [tendsto_congr' heq]
    have hbj_eval : ∀ j : Fin n,
        1 - Complex.I * (b j : ℂ) * t₀ = ((a 0 : ℂ) + (b j : ℂ)) / (a 0 : ℂ) := fun j => by
      simp only [t₀]; field_simp [ha0]; rw [Complex.I_sq]; ring
    have hb_at : ∀ j : Fin n, 1 - Complex.I * (b j : ℂ) * t₀ ≠ 0 := fun j => by
      rw [hbj_eval j]; exact div_ne_zero (by exact_mod_cast (add_pos (ha 0) (hb j)).ne') ha0
    have hcont : ContinuousAt (fun t : ℂ => (1 / (Complex.I * (a 0 : ℂ))) *
        (∏ j : Fin n, (1 : ℂ) / (1 - Complex.I * (b j : ℂ) * t)) * (1 / t)) t₀ := by
      fun_prop (disch := first
        | exact mul_ne_zero Complex.I_ne_zero (inv_ne_zero ha0) | exact hb_at _)
    rw [← show (1 / (Complex.I * (a 0 : ℂ))) *
        (∏ j : Fin n, (1 : ℂ) / (1 - Complex.I * (b j : ℂ) * t₀)) * (1 / t₀) =
        -∏ j : Fin n, (a 0 : ℂ) / ((a 0 : ℂ) + (b j : ℂ)) from by
      rw [Finset.prod_congr rfl fun j _ => by rw [hbj_eval j, one_div_div]]
      simp only [t₀]; field_simp [ha0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring]
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [show -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t =
      ∏ j : Fin n, (a 0 : ℂ) / ((a 0 : ℂ) + (b j : ℂ)) from by
    rw [hint, hres]; field_simp [Complex.two_pi_I_ne_zero],
    show List.ofFn a = [a 0] from by simp [List.ofFn_succ],
    scatteringWinProb_one_left (a 0) (List.ofFn b) (ha 0) (List.forall_mem_ofFn_iff.mpr hb),
    List.length_ofFn, show ((List.ofFn b).map (fun y => a 0 + y)).prod = ∏ j : Fin n, (a 0 + b j)
      from by rw [List.map_ofFn, List.prod_ofFn]; rfl]
  push_cast; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]

/-- Base case `n = 1`: the `A`-pole contour integral equals
`scatteringWinProb (List.ofFn a) [b 0]`. -/
theorem contourIntegralT_one_right {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin 1 → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t =
      (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) := by
  have hcT := isBPoleCircleT_canonicalLower a b ha hb
  have hsum := lemma_4_2_2_sum_a_b_contours_eq_one (Or.inl (Nat.succ_pos m)) a b ha hb hc hcT
  have href : -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      ∮ t in C(canonicalLowerCenter b, canonicalLowerRadius b), directIntegrandT a b t =
      (scatteringWinProb (List.ofFn b) (List.ofFn a) : ℂ) := by
    rw [circleIntegral_directIntegrandT_reflect]
    exact contourIntegralT_one_left b a hb ha ((isBPoleCircleT_iff_isAPoleCircleT a b _ _).mp hcT)
  have hswapC : (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) +
      (scatteringWinProb (List.ofFn b) (List.ofFn a) : ℂ) = 1 := by
    exact_mod_cast scatteringWinProb_add_swap (List.ofFn a) (List.ofFn b)
      (List.forall_mem_ofFn_iff.mpr ha) (List.forall_mem_ofFn_iff.mpr hb)
      (Or.inr (by simp [List.ofFn_succ]))
  rw [mul_add, href] at hsum; linear_combination hsum - hswapC

/-- **Main direct theorem (`t`-plane)**: for positive particle speeds `a` and `b` (`m, n ≥ 1`)
and any circle `C(c, R)` enclosing all `a`-poles while avoiding `0` and all `b`-poles, the
contour integral equals `scatteringWinProb (List.ofFn a) (List.ofFn b)`. -/
theorem contourIntegralT_eq_scatteringWinProb {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleT a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(c, R), directIntegrandT a b t =
      (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rcases n with _ | n'; · exact absurd hn (Nat.lt_irrefl 0)
  clear hm hn
  induction hN : m' + n' using Nat.strong_induction_on generalizing m' n' a b c R with
  | ind N ih =>
      rcases m' with _ | m''; · exact contourIntegralT_one_left a b ha hb hc
      rcases n' with _ | n''; · exact contourIntegralT_one_right a b ha hb hc
      have hA : List.ofFn a = a 0 :: List.ofFn (a ∘ Fin.succ) := @List.ofFn_succ ℝ (m'' + 1) a
      have hB : List.ofFn b = b 0 :: List.ofFn (b ∘ Fin.succ) := @List.ofFn_succ ℝ (n'' + 1) b
      rw [contourIntegralT_rec a b ha hb hc,
        ih ((m'' + 1) + n'') (by omega) (m'' + 1) a ha n'' (b ∘ Fin.succ)
          (fun j => hb j.succ) hc.tail_right rfl,
        ih (m'' + (n'' + 1)) (by omega) m'' (a ∘ Fin.succ) (fun i => ha i.succ)
          (n'' + 1) b hb hc.tail_left rfl,
        hA, hB, scatteringWinProb_cons_cons]
      push_cast; ring

/-- **Rotated contour formula (`w`-plane)**: for positive particle speeds `a` and `b` (`m, n ≥ 1`)
and any circle `C(c, R)` enclosing all `w = (a i)⁻¹` while avoiding `0` and all `w = -(b j)⁻¹`,
the `w`-plane contour integral equals `scatteringWinProb (List.ofFn a) (List.ofFn b)`. -/
theorem contourIntegralW_eq_scatteringWinProb {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {c : ℂ} {R : ℝ} (hc : IsAPoleCircleW a b c R) :
    -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ w in C(c, R), directIntegrandW a b w =
      (scatteringWinProb (List.ofFn a) (List.ofFn b) : ℂ) := by
  rw [circleIntegral_directIntegrandW_eq]
  exact contourIntegralT_eq_scatteringWinProb hm hn a b ha hb
    ((isAPoleCircleW_iff_isAPoleCircleT a b c R).mp hc)

/-- **Reflection identity (`t ↦ -t'`)**: the `T`-contour integral around the `b`-poles of
`(a, b)` equals `-scatteringWinProb (List.ofFn b) (List.ofFn a)`. -/
theorem contourIntegralT_b_poles_eq_swap {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    {cT : ℂ} {RT : ℝ} (hcT : IsBPoleCircleT a b cT RT) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) * ∮ t in C(cT, RT), directIntegrandT a b t =
      -(scatteringWinProb (List.ofFn b) (List.ofFn a) : ℂ) := by
  have hmain := contourIntegralT_eq_scatteringWinProb hn hm b a hb ha
    ((isBPoleCircleT_iff_isAPoleCircleT a b cT RT).mp hcT)
  rw [← circleIntegral_directIntegrandT_reflect] at hmain; linear_combination -hmain

/-- **Complex-analytic proof of `P(A wins) + P(B wins) = 1`**: combining the `S`- and `T`-contour
sum identity with the reflection identity `t ↦ -t'`. -/
theorem scatteringWinProb_add_swap_via_contours {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j) :
    scatteringWinProb (List.ofFn a) (List.ofFn b) +
      scatteringWinProb (List.ofFn b) (List.ofFn a) = 1 := by
  rcases m with _ | m'; · exact absurd hm (Nat.lt_irrefl 0)
  rcases n with _ | n'; · exact absurd hn (Nat.lt_irrefl 0)
  have hcS := isAPoleCircleT_canonicalUpper a b ha hb
  have hcT := isBPoleCircleT_canonicalLower a b ha hb
  have hsum := lemma_4_2_2_sum_a_b_contours_eq_one (Or.inl (Nat.succ_pos m')) a b ha hb hcS hcT
  have hB := contourIntegralT_b_poles_eq_swap (Nat.succ_pos m') (Nat.succ_pos n') a b ha hb hcT
  rw [mul_add, contourIntegralT_eq_scatteringWinProb (Nat.succ_pos m') (Nat.succ_pos n')
    a b ha hb hcS, show -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ∮ t in C(canonicalLowerCenter b, canonicalLowerRadius b), directIntegrandT a b t =
    (scatteringWinProb (List.ofFn b) (List.ofFn a) : ℂ) from by linear_combination -hB] at hsum
  exact Complex.ofReal_injective (by simpa using hsum)

end

end Papers.arxiv_2211_09709
