module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Convex.LpStrongConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for $\ell_1$-Randomized Online Zero-Order Optimization

Canonical definitions and API lemmas on top of `Convex.lpNorm`
(`PaperLib.Analysis.Convex.LpStrongConvex`) on `EuclideanSpace ℝ (Fin d)`, the componentwise
sign map (with $\mathrm{sign}(0) = 1$), the dimension-dependent scaling sequences $\mathrm{b}_q(d)$,
$1$-strong convexity with respect to $\ell_p$ norms, and the zero-order $\ell_1$-randomized online
dual averaging recursion (Algorithm 1).

## Main declarations

- `lpNorm_top_le_of_forall`, `lpNorm_le_rpow_mul_norm`, `continuous_lpNorm`, `measurable_lpNorm`:
  topological, measurability, and $\ell_q$-to-$\ell_2$ norm comparison bridges for
  `Convex.lpNorm`.
- `IsLpLipschitz`: $L$-Lipschitz continuity with respect to `Convex.lpNorm q`.
- `signReal`, `signVec`, `lpNorm_signVec`, `lpNorm_signVec_sq`:
  componentwise sign function with $\mathrm{sign}(0) = 1$.
- `bSeq`, `regretRateFactor`, `sqrt_bSeq_mul_rpow_le_regretRateFactor`:
  dimension/norm scaling sequences appearing in the regret bounds.
- `IsOneStronglyConvexOn`, `isOneStronglyConvexOn_iff_subdifferential`:
  $1$-strong convexity w.r.t. `Convex.lpNorm p` via subgradients.
- `daArgmax`, `l1TwoPointEst`, `daGradHistory`, `daDual`, `daStepSize`, `daIter`, `daGrad`,
  `constStepRule`, `adaptiveStepRule`, `constA1`, `constA2`:
  Zero-Order $\ell_1$-Randomized Online Dual Averaging (Algorithm 1).

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 1 (Notation), Section 2 (Algorithm 1, ),
  Section 3 (Assumptions, ), Section 4 (`\mathrm{b}_q(d)`),
  Section 5 (Adaptive step-size rule).

## Formalization Notes

None in the definitions; statement discrepancies in downstream theorems and lemmas are documented
in `README.md#formalization-notes`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### Bridges for Canonical `Convex.lpNorm` on `EuclideanSpace ℝ (Fin d)` -/

theorem lpNorm_top_le_of_forall {x : EuclideanSpace ℝ (Fin d)} {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ i, |x i| ≤ M) : Convex.lpNorm ∞ x ≤ M := by
  rw [Convex.lpNorm_top_eq]
  exact Real.iSup_le hx hM

/-- Comparison between the $\ell_q$-norm and the $\ell_2$-norm: for every $q \in [1, \infty]$,
$\|x\|_q \le d^{\frac{1}{q \wedge 2} - \frac{1}{2}} \|x\|_2$. -/
theorem lpNorm_le_rpow_mul_norm {q : ℝ≥0∞} [Fact (1 ≤ q)] (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm q x ≤ (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) * ‖x‖ := by
  by_cases hq2 : (2 : ℝ≥0∞) ≤ q
  · have hmin : min q 2 = 2 := min_eq_right hq2
    rw [hmin]
    have hexp : ((2 : ℝ≥0∞)⁻¹).toReal - (1 / 2 : ℝ) = 0 := by
      simp [ENNReal.toReal_inv]
    rw [hexp, Real.rpow_zero, one_mul, ← Convex.lpNorm_two_eq]
    exact Convex.lpNorm_le_of_le (by norm_num) hq2 x
  · have hlt : q < 2 := not_le.mp hq2
    have hq_top : q ≠ ⊤ := ne_top_of_lt hlt
    have hmin : min q 2 = q := min_eq_left hlt.le
    rw [hmin]
    have hq_ge1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : (1 : ℝ≥0∞) ≤ q)
    have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
    have hq_lt2 : q.toReal < 2 := by
      have h1 : q.toReal < (2 : ℝ≥0∞).toReal :=
        ENNReal.toReal_strict_mono (by simp) hlt
      simpa using h1
    set r : ℝ := 2 / q.toReal
    set s : ℝ := 2 / (2 - q.toReal)
    have hrs : r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [one_lt_div hq_pos]; exact hq_lt2, ?_⟩
      dsimp [r, s]
      field_simp [hq_pos.ne', (sub_pos.mpr hq_lt2).ne']
      ring
    have hholder :=
      Real.inner_le_Lp_mul_Lq Finset.univ (fun i : Fin d ↦ |x i| ^ q.toReal)
        (fun _ : Fin d ↦ (1 : ℝ)) hrs
    have hsum_le : ∑ i : Fin d, |x i| ^ q.toReal ≤
        (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (q.toReal / 2) *
          (d : ℝ) ^ (1 - q.toReal / 2) := by
      have h1 : ∑ i : Fin d, |x i| ^ q.toReal =
          ∑ i : Fin d, |x i| ^ q.toReal * (1 : ℝ) := by simp
      rw [h1]
      refine le_trans hholder ?_
      have hA : (∑ i : Fin d, |(|x i| ^ q.toReal)| ^ r) ^ (1 / r) =
          (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (q.toReal / 2) := by
        have hterm : ∀ i : Fin d, |(|x i| ^ q.toReal)| ^ r = |x i| ^ (2 : ℝ) := fun i ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
            ← Real.rpow_mul (abs_nonneg _)]
          congr 1
          dsimp [r]
          field_simp [hq_pos.ne']
        simp_rw [hterm]
        congr 1
        dsimp [r]
        field_simp [hq_pos.ne']
      have hB : (∑ _i : Fin d, |(1 : ℝ)| ^ s) ^ (1 / s) = (d : ℝ) ^ (1 - q.toReal / 2) := by
        simp only [abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        congr 1
        dsimp [s]
        field_simp [(sub_pos.mpr hq_lt2).ne']
      rw [hA, hB]
    have hnorm2 : ‖x‖ = (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
      have h2 := Convex.lpNorm_ofReal_eq_sum (by norm_num : (0 : ℝ) < 2) x
      simpa [show (ENNReal.ofReal 2 : ℝ≥0∞) = 2 by norm_num, Convex.lpNorm_two_eq] using h2
    have hnorm_q : Convex.lpNorm q x = (∑ i : Fin d, |x i| ^ q.toReal) ^ (1 / q.toReal) := by
      simpa [ENNReal.ofReal_toReal hq_top] using Convex.lpNorm_ofReal_eq_sum hq_pos x
    rw [hnorm_q, hnorm2]
    have hqinv : (q⁻¹).toReal = 1 / q.toReal := by
      rw [ENNReal.toReal_inv, one_div]
    rw [hqinv]
    calc
      (∑ i : Fin d, |x i| ^ q.toReal) ^ (1 / q.toReal)
          ≤ ((∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (q.toReal / 2) *
              (d : ℝ) ^ (1 - q.toReal / 2)) ^ (1 / q.toReal) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsum_le (one_div_nonneg.mpr hq_pos.le)
      _ = ((∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ (q.toReal / 2)) ^ (1 / q.toReal) *
            ((d : ℝ) ^ (1 - q.toReal / 2)) ^ (1 / q.toReal) :=
        Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) _) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
      _ = (d : ℝ) ^ (1 / q.toReal - 1 / 2) *
            (∑ i : Fin d, |x i| ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg d), mul_comm]
        congr 1
        · congr 1
          field_simp [hq_pos.ne']
        · congr 1
          field_simp [hq_pos.ne']

theorem continuous_lpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (Convex.lpNorm (d := d) p) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (WithLp.toLp p (WithLp.ofLp x) : PiLp p (fun _ : Fin d ↦ ℝ))) :=
    (PiLp.continuous_toLp p _).comp (PiLp.continuous_ofLp 2 _)
  exact continuous_norm.comp h1

theorem measurable_lpNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Measurable (Convex.lpNorm (d := d) p) :=
  (continuous_lpNorm p).measurable

/-- $L$-Lipschitz continuity with respect to the $\ell_q$-norm on `EuclideanSpace ℝ (Fin d)`. -/
def IsLpLipschitz (q : ℝ≥0∞) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ L * Convex.lpNorm q (x - y)

theorem isLpLipschitz_iff (q : ℝ≥0∞) (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLpLipschitz q L f ↔ ∀ x y, |f x - f y| ≤ L * Convex.lpNorm q (x - y) := by
  rfl

theorem IsLpLipschitz.lipschitzWith_euclidean {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) :
    LipschitzWith (Real.toNNReal (L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)))) f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, dist_eq_norm,
    Real.coe_toNNReal _ (mul_nonneg hL (Real.rpow_nonneg (Nat.cast_nonneg d) _))]
  calc
    |f x - f y| ≤ L * Convex.lpNorm q (x - y) := hf x y
    _ ≤ L * ((d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (lpNorm_le_rpow_mul_norm (x - y)) hL
    _ = L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ)) * ‖x - y‖ := by ring

theorem IsLpLipschitz.continuous {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) :
    Continuous f :=
  (hf.lipschitzWith_euclidean hL).continuous

/-! ### Componentwise Sign Function ($\mathrm{sign}(0) = 1$) -/

/-- Scalar sign function taking value `1` on `[0, ∞)` and `-1` on `(-∞, 0)`, matching the paper's
convention $\mathrm{sign}(0) = 1$. -/
noncomputable def signReal (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

theorem signReal_def (t : ℝ) : signReal t = if 0 ≤ t then 1 else -1 := by
  rfl

@[simp]
theorem signReal_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signReal t = 1 := by
  simp [signReal, ht]

@[simp]
theorem signReal_of_neg {t : ℝ} (ht : t < 0) : signReal t = -1 := by
  simp [signReal, not_le.mpr ht]

@[simp]
theorem abs_signReal (t : ℝ) : |signReal t| = 1 := by
  by_cases ht : 0 ≤ t <;> simp [signReal, ht]

@[simp]
theorem signReal_sq (t : ℝ) : signReal t ^ 2 = 1 := by
  by_cases ht : 0 ≤ t <;> simp [signReal, ht]

@[simp]
theorem signReal_mul_self (t : ℝ) : signReal t * t = |t| := by
  by_cases ht : 0 ≤ t
  · simp [signReal, ht, abs_of_nonneg ht]
  · have hlt : t < 0 := not_le.mp ht
    simp [signReal, ht, abs_of_neg hlt]

theorem signReal_neg_of_ne_zero {t : ℝ} (ht : t ≠ 0) : signReal (-t) = -signReal t := by
  rcases lt_or_gt_of_ne ht with h | h
  · simp [signReal, not_le.mpr h, le_of_lt (neg_pos.mpr h)]
  · simp [signReal, h.le, not_le.mpr (neg_lt_zero.mpr h)]

theorem measurable_signReal : Measurable signReal :=
  Measurable.ite isClosed_Ici.measurableSet measurable_const measurable_const

/-- Componentwise sign vector in `EuclideanSpace ℝ (Fin d)` with $\mathrm{sign}(0) = 1$. -/
noncomputable def signVec (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ signReal (x i))

theorem signVec_def (x : EuclideanSpace ℝ (Fin d)) :
    signVec x = WithLp.toLp 2 (fun i : Fin d ↦ signReal (x i)) := by
  rfl

@[simp]
theorem signVec_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    signVec x i = signReal (x i) := by
  rfl

theorem abs_signVec_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |signVec x i| = 1 :=
  abs_signReal (x i)

@[simp]
theorem inner_signVec_self (x : EuclideanSpace ℝ (Fin d)) :
    ⟪signVec x, x⟫ = Convex.lpNorm 1 x := by
  simp only [PiLp.inner_apply, Convex.lpNorm_one_eq, signVec_apply, RCLike.inner_apply,
    conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, signReal_mul_self]

theorem signVec_neg_of_forall_ne_zero {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i, x i ≠ 0) :
    signVec (-x) = -signVec x := by
  ext i
  simp [signVec_apply, signReal_neg_of_ne_zero (hx i)]

theorem lpNorm_signVec {p : ℝ≥0∞} [Fact (1 ≤ p)] (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm p (signVec x) = (d : ℝ) ^ (p⁻¹.toReal) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · simp [Convex.lpNorm_top_eq]
  · have hp_ge1 : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hp_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp_ge1
    rw [← ENNReal.ofReal_toReal hp_top, Convex.lpNorm_ofReal_eq_sum hp_pos]
    simp [ENNReal.toReal_inv, one_div]

theorem lpNorm_signVec_sq {p pStar : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ pStar)]
    (hpq : p.HolderConjugate pStar) (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    Convex.lpNorm pStar (signVec x) ^ 2 = (d : ℝ) ^ (2 - 2 * p⁻¹.toReal) := by
  rw [lpNorm_signVec hd x, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg d)]
  congr 1
  have hinv_add : p⁻¹ + pStar⁻¹ = 1 := hpq.inv_add_inv_eq_one
  have hp_inv_ne : p⁻¹ ≠ ⊤ := by
    intro h
    have hp0 : p = 0 := by simpa using h
    have h1 : (1 : ℝ≥0∞) ≤ 0 := hp0 ▸ (Fact.out : (1 : ℝ≥0∞) ≤ p)
    exact not_le_of_gt zero_lt_one h1
  have hps_inv_ne : pStar⁻¹ ≠ ⊤ := by
    intro h
    have hp0 : pStar = 0 := by simpa using h
    have h1 : (1 : ℝ≥0∞) ≤ 0 := hp0 ▸ (Fact.out : (1 : ℝ≥0∞) ≤ pStar)
    exact not_le_of_gt zero_lt_one h1
  have hreal : p⁻¹.toReal + pStar⁻¹.toReal = 1 := by
    rw [← ENNReal.toReal_add hp_inv_ne hps_inv_ne, hinv_add, ENNReal.toReal_one]
  push_cast
  linarith

theorem norm_signVec (x : EuclideanSpace ℝ (Fin d)) :
    ‖signVec x‖ = Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  simp

theorem measurable_signVec : Measurable (signVec (d := d)) := by
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  exact Measurable.of_eval fun i ↦
    measurable_signReal.comp ((PiLp.continuous_apply 2 _ i).measurable)

/-! ### Dimension-Dependent Scaling Sequences -/

/-- The sequence $\mathrm{b}_q(d)$ from Section 4 of `arXiv:2205.13910`:
$\mathrm{b}_q(d) = \frac{1}{d+1} \cdot \begin{cases} q d^{1/q} & q \in [1, \log d) \\
e \log d & q \ge \log d. \end{cases}$ -/
noncomputable def bSeq (q : ℝ≥0∞) (d : ℕ) : ℝ :=
  ((d : ℝ) + 1)⁻¹ *
    if q < ENNReal.ofReal (Real.log d) then
      q.toReal * (d : ℝ) ^ (q⁻¹.toReal)
    else
      Real.exp 1 * Real.log d

theorem bSeq_def (q : ℝ≥0∞) (d : ℕ) :
    bSeq q d = ((d : ℝ) + 1)⁻¹ *
      if q < ENNReal.ofReal (Real.log d) then
        q.toReal * (d : ℝ) ^ (q⁻¹.toReal)
      else
        Real.exp 1 * Real.log d := by
  rfl

theorem bSeq_of_lt_log {q : ℝ≥0∞} {d : ℕ} (hq : q < ENNReal.ofReal (Real.log d)) :
    bSeq q d = ((d : ℝ) + 1)⁻¹ * (q.toReal * (d : ℝ) ^ (q⁻¹.toReal)) := by
  simp [bSeq, hq]

theorem bSeq_of_log_le {q : ℝ≥0∞} {d : ℕ} (hq : ENNReal.ofReal (Real.log d) ≤ q) :
    bSeq q d = ((d : ℝ) + 1)⁻¹ * (Real.exp 1 * Real.log d) := by
  simp [bSeq, not_lt.mpr hq]

theorem one_le_log_of_three_le {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ) ≤ Real.log d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have he : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (le_trans he hd3)

theorem bSeq_pos {q : ℝ≥0∞} [Fact (1 ≤ q)] {d : ℕ} (hd : 3 ≤ d) : 0 < bSeq q d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlog : (1 : ℝ) ≤ Real.log d := one_le_log_of_three_le hd
  rw [bSeq]
  apply mul_pos (by positivity)
  split_ifs with hlt
  · have hq_top : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
    have hq_ge1 : (1 : ℝ) ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq_top (Fact.out : (1 : ℝ≥0∞) ≤ q)
    have hq_pos : 0 < q.toReal := lt_of_lt_of_le zero_lt_one hq_ge1
    exact mul_pos hq_pos (Real.rpow_pos_of_pos hd_pos _)
  · exact mul_pos (Real.exp_pos 1) (lt_of_lt_of_le zero_lt_one hlog)

theorem bSeq_one {d : ℕ} (hd : 3 ≤ d) : bSeq 1 d = (d : ℝ) / ((d : ℝ) + 1) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hlt_log : (1 : ℝ) < Real.log d := by
    have he : Real.exp 1 < 3 := lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le he hd3)
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal (Real.log d) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans zero_lt_one hlt_log)).mpr hlt_log
  rw [bSeq_of_lt_log hlt]
  simp [div_eq_inv_mul]

/-- The piecewise dimension/norm factor appearing in the adversarial-noise regret bounds
(Theorems 2 and 4 of `arXiv:2205.13910`). -/
noncomputable def regretRateFactor (p q : ℝ≥0∞) (d : ℕ) : ℝ :=
  if q < ENNReal.ofReal (Real.log d) then
    Real.sqrt (q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal))
  else
    Real.sqrt (Real.exp 1 * Real.log d * (d : ℝ) ^ (1 - p⁻¹.toReal))

theorem regretRateFactor_def (p q : ℝ≥0∞) (d : ℕ) :
    regretRateFactor p q d =
      if q < ENNReal.ofReal (Real.log d) then
        Real.sqrt (q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal))
      else
        Real.sqrt (Real.exp 1 * Real.log d * (d : ℝ) ^ (1 - p⁻¹.toReal)) := by
  rfl

theorem sqrt_bSeq_mul_rpow_le_regretRateFactor {p q : ℝ≥0∞} {d : ℕ} (hd : 3 ≤ d) :
    Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2) ≤ regretRateFactor p q d := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hfrac_le : (d : ℝ) / ((d : ℝ) + 1) ≤ 1 := (div_le_one hd1_pos).mpr (by linarith)
  have hrpow_sq : ((d : ℝ) ^ (1 - p⁻¹.toReal / 2)) ^ 2 = (d : ℝ) ^ (2 - p⁻¹.toReal) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]
    congr 1; push_cast; ring
  have hmul : Real.sqrt (bSeq q d) * (d : ℝ) ^ (1 - p⁻¹.toReal / 2) =
      Real.sqrt (bSeq q d * (d : ℝ) ^ (2 - p⁻¹.toReal)) := by
    rw [Real.sqrt_mul (by
      rw [bSeq]
      apply mul_nonneg (by positivity)
      split_ifs with hlt
      · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hd_pos.le _)
      · exact mul_nonneg (Real.exp_pos 1).le
          (le_trans zero_le_one (one_le_log_of_three_le hd))),
      ← hrpow_sq, Real.sqrt_sq (Real.rpow_nonneg hd_pos.le _)]
  rw [hmul, bSeq, regretRateFactor]
  split_ifs with hlt
  · apply Real.sqrt_le_sqrt
    have hpow' : (d : ℝ) ^ q⁻¹.toReal * (d : ℝ) ^ (2 - p⁻¹.toReal) =
        (d : ℝ) * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal) := by
      have h1 : (d : ℝ) ^ q⁻¹.toReal * (d : ℝ) ^ (2 - p⁻¹.toReal) =
          (d : ℝ) ^ (1 : ℝ) * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal) := by
        rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]
        congr 1; ring
      simpa [Real.rpow_one] using h1
    have hrew : ((d : ℝ) + 1)⁻¹ * (q.toReal * (d : ℝ) ^ q⁻¹.toReal) * (d : ℝ) ^ (2 - p⁻¹.toReal) =
        ((d : ℝ) / ((d : ℝ) + 1)) * (q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal)) := by
      calc
        ((d : ℝ) + 1)⁻¹ * (q.toReal * (d : ℝ) ^ q⁻¹.toReal) * (d : ℝ) ^ (2 - p⁻¹.toReal)
            = ((d : ℝ) + 1)⁻¹ *
                (q.toReal * ((d : ℝ) ^ q⁻¹.toReal * (d : ℝ) ^ (2 - p⁻¹.toReal))) := by ring
        _ = ((d : ℝ) + 1)⁻¹ *
              (q.toReal * ((d : ℝ) * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal))) := by rw [hpow']
        _ = ((d : ℝ) / ((d : ℝ) + 1)) *
              (q.toReal * (d : ℝ) ^ (1 + q⁻¹.toReal - p⁻¹.toReal)) := by ring
    rw [hrew]
    exact mul_le_of_le_one_left
      (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hd_pos.le _)) hfrac_le
  · apply Real.sqrt_le_sqrt
    have hpow' : (d : ℝ) ^ (2 - p⁻¹.toReal) = (d : ℝ) * (d : ℝ) ^ (1 - p⁻¹.toReal) := by
      conv_lhs => rw [show (2 - p⁻¹.toReal : ℝ) = 1 + (1 - p⁻¹.toReal) by ring]
      rw [Real.rpow_add hd_pos, Real.rpow_one]
    have hrew : ((d : ℝ) + 1)⁻¹ * (Real.exp 1 * Real.log d) * (d : ℝ) ^ (2 - p⁻¹.toReal) =
        ((d : ℝ) / ((d : ℝ) + 1)) * (Real.exp 1 * Real.log d * (d : ℝ) ^ (1 - p⁻¹.toReal)) := by
      rw [hpow']; ring
    rw [hrew]
    exact mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg (Real.exp_pos 1).le
        (le_trans zero_le_one (one_le_log_of_three_le hd)))
        (Real.rpow_nonneg hd_pos.le _)) hfrac_le

/-! ### Strong Convexity and Online Dual Averaging (Algorithm 1) -/

/-- A function $V : \mathbb{R}^d \to \mathbb{R}$ is $1$-strongly convex with respect to the
$\ell_p$-norm on $\Theta$ if it is convex on $\Theta$ and for all $x, y \in \Theta$ and every
subgradient $w \in \partial(V + \iota_\Theta)(x)$,
$V(y) \ge V(x) + \langle w, y - x \rangle + \frac{1}{2}\|x - y\|_p^2$. -/
def IsOneStronglyConvexOn (p : ℝ≥0∞) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Θ V ∧
    ∀ x ∈ Θ, ∀ w : EuclideanSpace ℝ (Fin d),
      (∀ y ∈ Θ, V x + ⟪w, y - x⟫ ≤ V y) →
        ∀ y ∈ Θ, V x + ⟪w, y - x⟫ + (1 / 2 : ℝ) * Convex.lpNorm p (x - y) ^ 2 ≤ V y

theorem isOneStronglyConvexOn_iff (p : ℝ≥0∞) (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOneStronglyConvexOn p Θ V ↔
      ConvexOn ℝ Θ V ∧
        ∀ x ∈ Θ, ∀ w : EuclideanSpace ℝ (Fin d),
          (∀ y ∈ Θ, V x + ⟪w, y - x⟫ ≤ V y) →
            ∀ y ∈ Θ, V x + ⟪w, y - x⟫ + (1 / 2 : ℝ) * Convex.lpNorm p (x - y) ^ 2 ≤ V y := by
  rfl

/-- Bridge expressing `IsOneStronglyConvexOn` via `TauCeti.subdifferential` of $V + \iota_\Theta$.
-/
theorem isOneStronglyConvexOn_iff_subdifferential (p : ℝ≥0∞)
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsOneStronglyConvexOn p Θ V ↔
      ConvexOn ℝ Θ V ∧
        ∀ x ∈ Θ, ∀ w : EuclideanSpace ℝ (Fin d),
          w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
            (fun z ↦ by classical exact if z ∈ Θ then (V z : EReal) else ⊤) x →
            ∀ y ∈ Θ, V x + ⟪w, y - x⟫ + (1 / 2 : ℝ) * Convex.lpNorm p (x - y) ^ 2 ≤ V y := by
  classical
  constructor <;> rintro ⟨hconv, hsc⟩ <;> refine ⟨hconv, fun x hx w hw y hy ↦ ?_⟩
  · have hw' : ∀ y' ∈ Θ, V x + ⟪w, y' - x⟫ ≤ V y' := by
      rw [TauCeti.mem_subdifferential_ite_iff (innerₗ _) hx] at hw
      intro y' hy'
      simpa [innerₗ_apply_apply, real_inner_comm, inner_sub_right] using hw y' hy'
    exact hsc x hx w hw' y hy
  · have hw' : w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun z ↦ if z ∈ Θ then (V z : EReal) else ⊤) x := by
      rw [TauCeti.mem_subdifferential_ite_iff (innerₗ _) hx]
      intro y' hy'
      simpa [innerₗ_apply_apply, real_inner_comm, inner_sub_right] using hw y' hy'
    exact hsc x hx w hw' y hy

/-- The mirror/dual-averaging maximization operator
$\arg\max_{x \in \Theta} \{\langle y, x \rangle - V(x)\}$.
When a maximizer exists on $\Theta$, `daArgmax Θ V y` selects it (and it is unique whenever $V$ is
$1$-strongly convex on $\Theta$); otherwise it defaults to `0`. -/
noncomputable def daArgmax (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ x ∈ Θ, IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ x then h.choose else 0

theorem daArgmax_spec {Θ : Set (EuclideanSpace ℝ (Fin d))} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {y : EuclideanSpace ℝ (Fin d)}
    (h : ∃ x ∈ Θ, IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ x) :
    daArgmax Θ V y ∈ Θ ∧ IsMaxOn (fun u ↦ ⟪y, u⟫ - V u) Θ (daArgmax Θ V y) := by
  classical
  simp only [daArgmax]
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

/-- The two-point $\ell_1$-randomized gradient estimator of Algorithm 1:
$\mathbf{g}_t = \frac{d}{2 h_t} (y_t' - y_t'') \mathrm{sign}(\boldsymbol{\zeta}_t)$, where
$y_t' = f_t(\mathbf{x}_t + h_t \boldsymbol{\zeta}_t) + \xi_t'$ and
$y_t'' = f_t(\mathbf{x}_t - h_t \boldsymbol{\zeta}_t) + \xi_t''$. -/
noncomputable def l1TwoPointEst (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (((d : ℝ) / (2 * h)) * ((f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ''))) • signVec ζ

theorem l1TwoPointEst_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) :
    l1TwoPointEst f h x ζ ξ' ξ'' =
      (((d : ℝ) / (2 * h)) * ((f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ''))) • signVec ζ := by
  rfl

/-- History of the first $t$ gradient estimates produced by Algorithm 1 (Zero-Order
$\ell_1$-Randomized Online Dual Averaging) with causal step-size rule `ηRule`. -/
noncomputable def daGradHistory (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) :
    ∀ t : ℕ, Fin t → EuclideanSpace ℝ (Fin d)
  | 0 => Fin.elim0
  | t + 1 =>
    let prev := daGradHistory Θ V f ηRule h ζ ξ' ξ'' t
    let z := -(∑ k : Fin t, prev k)
    let η := ηRule t prev
    let x := daArgmax Θ V (η • z)
    let g := l1TwoPointEst (f t) (h t) x (ζ t) (ξ' t) (ξ'' t)
    Fin.snoc prev g

/-- The dual accumulator $\mathbf{z}_t = -\sum_{k < t} \mathbf{g}_k$ at round $t$ (with
$\mathbf{z}_0 = 0$). -/
noncomputable def daDual (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  -(∑ k : Fin t, daGradHistory Θ V f ηRule h ζ ξ' ξ'' t k)

/-- The step size $\eta_t$ at round $t$ in Algorithm 1. -/
noncomputable def daStepSize (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) : ℝ :=
  ηRule t (daGradHistory Θ V f ηRule h ζ ξ' ξ'' t)

/-- The primal iterate $\mathbf{x}_t = \arg\max_{\mathbf{x} \in \Theta}
\{\eta_t \langle \mathbf{z}_t, \mathbf{x} \rangle - V(\mathbf{x})\}$ at round $t$ in Algorithm 1.
-/
noncomputable def daIter (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  daArgmax Θ V (daStepSize Θ V f ηRule h ζ ξ' ξ'' t • daDual Θ V f ηRule h ζ ξ' ξ'' t)

/-- The gradient estimator $\mathbf{g}_t$ computed at round $t$ in Algorithm 1. -/
noncomputable def daGrad (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  l1TwoPointEst (f t) (h t) (daIter Θ V f ηRule h ζ ξ' ξ'' t) (ζ t) (ξ' t) (ξ'' t)

theorem daGradHistory_zero (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' 0 = Fin.elim0 := by
  rfl

theorem daGradHistory_succ (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' (t + 1) =
      Fin.snoc (daGradHistory Θ V f ηRule h ζ ξ' ξ'' t)
        (daGrad Θ V f ηRule h ζ ξ' ξ'' t) := by
  rfl

theorem daGradHistory_apply_castSucc (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ)
    (t : ℕ) (k : Fin t) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' (t + 1) k.castSucc =
      daGradHistory Θ V f ηRule h ζ ξ' ξ'' t k := by
  simp [daGradHistory, Fin.snoc_castSucc]

theorem daGradHistory_apply_last (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' (t + 1) (Fin.last t) =
      daGrad Θ V f ηRule h ζ ξ' ξ'' t := by
  simp [daGradHistory, daGrad, daIter, daStepSize, daDual, Fin.snoc_last]

theorem daGradHistory_apply (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ)
    {t : ℕ} (k : Fin t) :
    daGradHistory Θ V f ηRule h ζ ξ' ξ'' t k =
      daGrad Θ V f ηRule h ζ ξ' ξ'' k.val := by
  induction t with
  | zero => exact k.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simpa using daGradHistory_apply_last Θ V f ηRule h ζ ξ' ξ'' n
    · rw [daGradHistory_apply_castSucc, ih j]
      rfl

theorem daDual_def (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daDual Θ V f ηRule h ζ ξ' ξ'' t =
      -(∑ k : Fin t, daGradHistory Θ V f ηRule h ζ ξ' ξ'' t k) := by
  rfl

@[simp]
theorem daDual_zero (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) :
    daDual Θ V f ηRule h ζ ξ' ξ'' 0 = 0 := by
  simp [daDual]

theorem daDual_succ (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daDual Θ V f ηRule h ζ ξ' ξ'' (t + 1) =
      daDual Θ V f ηRule h ζ ξ' ξ'' t - daGrad Θ V f ηRule h ζ ξ' ξ'' t := by
  simp only [daDual, Fin.sum_univ_castSucc, daGradHistory_apply_castSucc,
    daGradHistory_apply_last, neg_add, sub_eq_add_neg]

theorem daDual_eq_neg_sum (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daDual Θ V f ηRule h ζ ξ' ξ'' t =
      -(∑ k ∈ Finset.range t, daGrad Θ V f ηRule h ζ ξ' ξ'' k) := by
  rw [daDual, ← Fin.sum_univ_eq_sum_range]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ daGradHistory_apply Θ V f ηRule h ζ ξ' ξ'' k

theorem daStepSize_def (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daStepSize Θ V f ηRule h ζ ξ' ξ'' t =
      ηRule t (daGradHistory Θ V f ηRule h ζ ξ' ξ'' t) := by
  rfl

theorem daIter_eq (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daIter Θ V f ηRule h ζ ξ' ξ'' t =
      daArgmax Θ V (daStepSize Θ V f ηRule h ζ ξ' ξ'' t • daDual Θ V f ηRule h ζ ξ' ξ'' t) := by
  rfl

theorem daGrad_eq (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ηRule : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daGrad Θ V f ηRule h ζ ξ' ξ'' t =
      l1TwoPointEst (f t) (h t) (daIter Θ V f ηRule h ζ ξ' ξ'' t) (ζ t) (ξ' t) (ξ'' t) := by
  rfl

/-- Constant (non-adaptive) step-size rule $\eta_t \equiv \eta$ for Theorems 1 and 2. -/
def constStepRule (η : ℝ) : ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ :=
  fun _ _ ↦ η

@[simp]
theorem constStepRule_apply (η : ℝ) (t : ℕ) (gs : Fin t → EuclideanSpace ℝ (Fin d)) :
    constStepRule η t gs = η := by
  rfl

@[simp]
theorem daStepSize_constStepRule (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (h : ℕ → ℝ) (ζ : ℕ → EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℕ → ℝ) (t : ℕ) :
    daStepSize Θ V f (constStepRule η) h ζ ξ' ξ'' t = η := by
  rfl

/-- Adaptive step-size rule of Theorems 3 and 4:
$\eta_t = R / \sqrt{2.75 \sum_{k < t} \|\mathbf{g}_k\|_{p^*}^2}$ with convention $\eta_t = 1$
when $\sum_{k < t} \|\mathbf{g}_k\|_{p^*}^2 = 0$. -/
noncomputable def adaptiveStepRule (pStar : ℝ≥0∞) (R : ℝ) :
    ∀ t : ℕ, (Fin t → EuclideanSpace ℝ (Fin d)) → ℝ :=
  fun _ gs ↦
    let S := ∑ k, Convex.lpNorm pStar (gs k) ^ 2
    if S = 0 then 1 else R / Real.sqrt ((11 / 4 : ℝ) * S)

theorem adaptiveStepRule_def (pStar : ℝ≥0∞) (R : ℝ) (t : ℕ)
    (gs : Fin t → EuclideanSpace ℝ (Fin d)) :
    adaptiveStepRule pStar R t gs =
      if ∑ k, Convex.lpNorm pStar (gs k) ^ 2 = 0 then 1
      else R / Real.sqrt ((11 / 4 : ℝ) * ∑ k, Convex.lpNorm pStar (gs k) ^ 2) := by
  rfl

/-- Constant $\mathtt{A} = (\sqrt{6} + \sqrt{12})^{-1}$ in Theorem 1. -/
noncomputable def constA1 : ℝ := (Real.sqrt 6 + Real.sqrt 12)⁻¹

theorem constA1_def : constA1 = (Real.sqrt 6 + Real.sqrt 12)⁻¹ := by
  rfl

/-- Constant $\mathtt{A} = 6(1 + \sqrt{2})^2$ in Theorem 2. -/
noncomputable def constA2 : ℝ := 6 * (1 + Real.sqrt 2) ^ 2

theorem constA2_def : constA2 = 6 * (1 + Real.sqrt 2) ^ 2 := by
  rfl

end

end Papers.arxiv_2205_13910
