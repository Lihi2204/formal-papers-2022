module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Diffusion Approximation for Transport Equations with Dissipative Drifts for Time
   Dependent Coefficients", arXiv:2211.03839, https://arxiv.org/abs/2211.03839. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
public import Papers.arxiv_2211_03839.DissipativeWellPosedness
public import Papers.arxiv_2211_03839.ZerothOrderLipschitz

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.Martingale.ConvexComposition
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Counterexample to Literal Theorem 4.3 Part 1 for Unbounded Initial Data

This module establishes a self-contained, `sorry`-free counterexample on the canonical filtered
product probability space `ℕ × MultiWienerSpace (Fin 1)` showing why the literal statement of
Theorem 4.3 Part 1 (`\label{Theorem 1.2.2}`, `main.tex`, lines 436–464) in Luca Di Persio,
Yuri Kondratiev, and Viktorya Vardanyan, *Diffusion Approximation for Transport Equations with
Dissipative Drifts for Time Dependent Coefficients* (`arXiv:2211.03839v1`), fails for an unbounded
$L^2$ initial condition under inhomogeneous difference dissipativity (15).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_03839.counterexample_theorem_4_3_part1_unbounded_init`:
  counterexample to literal Theorem 4.3 Part 1 for an unbounded $L^2$ initial condition.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03839

open MeasureTheory ProbabilityTheory Filter Set Finset Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Counterexample 1: Literal Theorem 4.3 Part 1 Fails for Unbounded $L^2$ Initial Data -/

section Theorem43Counterexample

/-! #### 1.1. Piecewise-linear bump drift with rapidly growing local slopes -/

private def ce1Bump (k : ℕ) (u : ℝ) : ℝ :=
  max 0 (min (min ((2 : ℝ) ^ (k + 1) * (u - 4 * ((k : ℝ) + 1))) 1)
    (4 * ((k : ℝ) + 1) + 2 - u))

private def ce1Scalar (u : ℝ) : ℝ :=
  if 4 ≤ u then ce1Bump (Nat.floor (u / 4) - 1) u else 0

private lemma ce1Bump_nonneg (k : ℕ) (u : ℝ) : 0 ≤ ce1Bump k u := le_max_left _ _

private lemma ce1Bump_le_one (k : ℕ) (u : ℝ) : ce1Bump k u ≤ 1 :=
  max_le zero_le_one ((min_le_left _ _).trans (min_le_right _ _))

private lemma ce1Bump_zero_of_le (k : ℕ) {u : ℝ} (hu : u ≤ 4 * ((k : ℝ) + 1)) :
    ce1Bump k u = 0 :=
  max_eq_left ((min_le_left _ _).trans ((min_le_left _ _).trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))))

private lemma ce1Bump_zero_of_ge (k : ℕ) {u : ℝ} (hu : 4 * ((k : ℝ) + 1) + 2 ≤ u) :
    ce1Bump k u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private lemma ce1Bump_eq_one (k : ℕ) {u : ℝ}
    (hlo : 4 * ((k : ℝ) + 1) + (2⁻¹ : ℝ) ^ (k + 1) ≤ u)
    (hhi : u ≤ 4 * ((k : ℝ) + 1) + 1) : ce1Bump k u = 1 := by
  dsimp only [ce1Bump]
  have h1 : 1 ≤ (2 : ℝ) ^ (k + 1) * (u - 4 * ((k : ℝ) + 1)) := by
    have hmul : (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left (show (2⁻¹ : ℝ) ^ (k + 1) ≤ u - 4 * ((k : ℝ) + 1) by
      linarith) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
  rw [min_eq_right h1, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma abs_ce1Bump_sub_le (k : ℕ) (u v : ℝ) :
    |ce1Bump k u - ce1Bump k v| ≤ (2 : ℝ) ^ (k + 1) * |u - v| := by
  have hM : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hmax (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
    have h1 : a - b ≤ |a - b| := le_abs_self _
    have h2 : b - a ≤ |a - b| := by rw [← neg_sub]; exact neg_le_abs _
    rw [abs_le]
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_right ha, max_eq_left hb]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left ha, max_eq_right hb]; exact ⟨by linarith, by linarith⟩
    · rw [max_eq_left ha, max_eq_left hb]
      exact ⟨by linarith [abs_nonneg (a - b)], by linarith [abs_nonneg (a - b)]⟩
  have hmin (a₁ a₂ b₁ b₂ : ℝ) : |min a₁ a₂ - min b₁ b₂| ≤ max |a₁ - b₁| |a₂ - b₂| := by
    have h1 : a₁ - b₁ ≤ max |a₁ - b₁| |a₂ - b₂| := (le_abs_self _).trans (le_max_left _ _)
    have h2 : b₁ - a₁ ≤ max |a₁ - b₁| |a₂ - b₂| :=
      ((le_abs_self (b₁ - a₁)).trans_eq (abs_sub_comm b₁ a₁)).trans (le_max_left _ _)
    have h3 : a₂ - b₂ ≤ max |a₁ - b₁| |a₂ - b₂| := (le_abs_self _).trans (le_max_right _ _)
    have h4 : b₂ - a₂ ≤ max |a₁ - b₁| |a₂ - b₂| :=
      ((le_abs_self (b₂ - a₂)).trans_eq (abs_sub_comm b₂ a₂)).trans (le_max_right _ _)
    rw [abs_le]
    constructor
    · simp only [neg_le_sub_iff_le_add, min_le_iff]
      rcases le_total a₁ a₂ with h | h
      · rw [min_eq_left h]; left; linarith
      · rw [min_eq_right h]; right; linarith
    · simp only [sub_le_iff_le_add]
      rcases le_total b₁ b₂ with h | h
      · rw [min_eq_left h]; linarith [min_le_left a₁ a₂]
      · rw [min_eq_right h]; linarith [min_le_right a₁ a₂]
  have hlin1 :
      |(2 : ℝ) ^ (k + 1) * (u - 4 * ((k : ℝ) + 1)) -
        (2 : ℝ) ^ (k + 1) * (v - 4 * ((k : ℝ) + 1))| = (2 : ℝ) ^ (k + 1) * |u - v| := by
    rw [show (2 : ℝ) ^ (k + 1) * (u - 4 * ((k : ℝ) + 1)) -
        (2 : ℝ) ^ (k + 1) * (v - 4 * ((k : ℝ) + 1)) = (2 : ℝ) ^ (k + 1) * (u - v) by ring,
      abs_mul, abs_of_pos (by positivity)]
  have hlin2 : |(4 * ((k : ℝ) + 1) + 2 - u) - (4 * ((k : ℝ) + 1) + 2 - v)| ≤
      (2 : ℝ) ^ (k + 1) * |u - v| := by
    rw [show (4 * ((k : ℝ) + 1) + 2 - u) - (4 * ((k : ℝ) + 1) + 2 - v) = -(u - v) by ring,
      abs_neg]
    nlinarith [abs_nonneg (u - v)]
  dsimp only [ce1Bump]
  refine (hmax _ _).trans ((hmin _ _ _ _).trans (max_le ?_ hlin2))
  refine (hmin _ _ _ _).trans ?_
  rw [hlin1, sub_self, abs_zero]
  exact max_le le_rfl (by positivity)

private lemma ce1Scalar_nonneg (u : ℝ) : 0 ≤ ce1Scalar u := by
  dsimp only [ce1Scalar]; split_ifs; exacts [ce1Bump_nonneg _ _, le_rfl]

private lemma ce1Scalar_le_one (u : ℝ) : ce1Scalar u ≤ 1 := by
  dsimp only [ce1Scalar]; split_ifs; exacts [ce1Bump_le_one _ _, zero_le_one]

private lemma ce1Scalar_eq_ce1Bump {k : ℕ} {u : ℝ}
    (hlo : 4 * ((k : ℝ) + 1) ≤ u) (hhi : u < 4 * ((k : ℝ) + 1) + 4) :
    ce1Scalar u = ce1Bump k u := by
  have h4 : 4 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfl : Nat.floor (u / 4) = k + 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; constructor <;> (push_cast; linarith)
  simp [ce1Scalar, h4, hfl]

private lemma ce1Scalar_anchor (k : ℕ) : ce1Scalar (4 * ((k : ℝ) + 1)) = 0 := by
  rw [ce1Scalar_eq_ce1Bump le_rfl (by linarith)]; exact ce1Bump_zero_of_le k le_rfl

private lemma ce1Scalar_plateau (k : ℕ) {y : ℝ}
    (hlo : (2⁻¹ : ℝ) ^ (k + 1) ≤ y) (hhi : y ≤ 1) :
    ce1Scalar (4 * ((k : ℝ) + 1) + y) = 1 := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hlo
  rw [ce1Scalar_eq_ce1Bump (by linarith) (by linarith)]
  exact ce1Bump_eq_one k (by linarith) (by linarith)

private lemma abs_ce1Scalar_sub_le_of_le {N u v : ℝ} (_hN : 0 ≤ N)
    (hvN : v ≤ N) (huv : u ≤ v) :
    |ce1Scalar u - ce1Scalar v| ≤ (2 : ℝ) ^ (Nat.floor (N / 4) + 1) * (v - u) := by
  let L : ℝ := (2 : ℝ) ^ (Nat.floor (N / 4) + 1)
  have hL_pos : 0 ≤ L := by positivity
  by_cases hv4 : 4 ≤ v
  · have hnv_pos : 1 ≤ Nat.floor (v / 4) := Nat.le_floor (by norm_num; linarith)
    let k₂ : ℕ := Nat.floor (v / 4) - 1
    have hk₂_eq : k₂ + 1 = Nat.floor (v / 4) := Nat.sub_add_cancel hnv_pos
    have hM₂_le : (2 : ℝ) ^ (k₂ + 1) ≤ L := pow_le_pow_right₀ (by norm_num) (by
      rw [hk₂_eq]
      exact (Nat.floor_mono (div_le_div_of_nonneg_right hvN (by norm_num))).trans (Nat.le_succ _))
    have hv_lo : 4 * ((k₂ : ℝ) + 1) ≤ v := by
      have hfl : (Nat.floor (v / 4) : ℝ) ≤ v / 4 := Nat.floor_le (by linarith)
      have hcast : ((k₂ : ℝ) + 1) = (Nat.floor (v / 4) : ℝ) := by exact_mod_cast hk₂_eq
      linarith
    have hv_val : ce1Scalar v = ce1Bump k₂ v := by simp [ce1Scalar, hv4, k₂]
    have h2 : |ce1Bump k₂ v| ≤ L * (v - 4 * ((k₂ : ℝ) + 1)) := by
      calc |ce1Bump k₂ v| = |ce1Bump k₂ v - ce1Bump k₂ (4 * ((k₂ : ℝ) + 1))| := by
            rw [ce1Bump_zero_of_le k₂ le_rfl, sub_zero]
        _ ≤ (2 : ℝ) ^ (k₂ + 1) * |v - 4 * ((k₂ : ℝ) + 1)| := abs_ce1Bump_sub_le _ _ _
        _ = (2 : ℝ) ^ (k₂ + 1) * (v - 4 * ((k₂ : ℝ) + 1)) := by rw [abs_of_nonneg (by linarith)]
        _ ≤ L * (v - 4 * ((k₂ : ℝ) + 1)) := mul_le_mul_of_nonneg_right hM₂_le (by linarith)
    by_cases hu4 : 4 ≤ u
    · have hnu_pos : 1 ≤ Nat.floor (u / 4) := Nat.le_floor (by norm_num; linarith)
      let k₁ : ℕ := Nat.floor (u / 4) - 1
      have hk₁_eq : k₁ + 1 = Nat.floor (u / 4) := Nat.sub_add_cancel hnu_pos
      have hk₁_le_k₂ : k₁ ≤ k₂ := Nat.sub_le_sub_right
        (Nat.floor_mono (div_le_div_of_nonneg_right huv (by norm_num))) 1
      have hM₁_le : (2 : ℝ) ^ (k₁ + 1) ≤ L :=
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hk₁_le_k₂ 1)).trans hM₂_le
      have hu_val : ce1Scalar u = ce1Bump k₁ u := by simp [ce1Scalar, hu4, k₁]
      rcases eq_or_lt_of_le hk₁_le_k₂ with hk_eq | hk_lt
      · rw [hu_val, hv_val, hk_eq]
        calc |ce1Bump k₂ u - ce1Bump k₂ v|
            ≤ (2 : ℝ) ^ (k₂ + 1) * |u - v| := abs_ce1Bump_sub_le k₂ u v
          _ = (2 : ℝ) ^ (k₂ + 1) * (v - u) := by
              rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
          _ ≤ L * (v - u) := mul_le_mul_of_nonneg_right hM₂_le (sub_nonneg.mpr huv)
      · have hu_hi : u < 4 * ((k₁ : ℝ) + 2) := by
          have hfl : u / 4 < (Nat.floor (u / 4) : ℝ) + 1 := Nat.lt_floor_add_one (u / 4)
          have hcast : ((k₁ : ℝ) + 1) = (Nat.floor (u / 4) : ℝ) := by exact_mod_cast hk₁_eq
          linarith
        have hmid : 4 * ((k₁ : ℝ) + 2) ≤ 4 * ((k₂ : ℝ) + 1) := by
          have : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 1 := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.add_lt_add_right hk_lt 1)
          linarith
        have h1 : |ce1Bump k₁ u| ≤ L * (4 * ((k₁ : ℝ) + 2) - u) := by
          have hzero : ce1Bump k₁ (4 * ((k₁ : ℝ) + 2)) = 0 := ce1Bump_zero_of_ge k₁ (by linarith)
          calc |ce1Bump k₁ u| = |ce1Bump k₁ u - ce1Bump k₁ (4 * ((k₁ : ℝ) + 2))| := by
                rw [hzero, sub_zero]
            _ ≤ (2 : ℝ) ^ (k₁ + 1) * |u - 4 * ((k₁ : ℝ) + 2)| := abs_ce1Bump_sub_le _ _ _
            _ = (2 : ℝ) ^ (k₁ + 1) * (4 * ((k₁ : ℝ) + 2) - u) := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
            _ ≤ L * (4 * ((k₁ : ℝ) + 2) - u) := mul_le_mul_of_nonneg_right hM₁_le (by linarith)
        rw [hu_val, hv_val]
        calc |ce1Bump k₁ u - ce1Bump k₂ v|
            ≤ |ce1Bump k₁ u| + |ce1Bump k₂ v| := abs_sub _ _
          _ ≤ L * (4 * ((k₁ : ℝ) + 2) - u) + L * (v - 4 * ((k₂ : ℝ) + 1)) := add_le_add h1 h2
          _ ≤ L * (v - u) := by nlinarith
    · have hu_val : ce1Scalar u = 0 := by simp [ce1Scalar, hu4]
      have h4_le : 4 ≤ 4 * ((k₂ : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k₂]
      rw [hu_val, hv_val, zero_sub, abs_neg]
      exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) hL_pos)
  · have hu4 : ¬ (4 ≤ u) := fun h ↦ hv4 (h.trans huv)
    simp only [ce1Scalar, hu4, hv4, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg hL_pos (sub_nonneg.mpr huv)

private lemma abs_ce1Scalar_sub_le {N u v : ℝ} (hN : 0 ≤ N) (hu : |u| ≤ N) (hv : |v| ≤ N) :
    |ce1Scalar u - ce1Scalar v| ≤ (2 : ℝ) ^ (Nat.floor (N / 4) + 1) * |u - v| := by
  rcases le_total u v with huv | hvu
  · rw [abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact abs_ce1Scalar_sub_le_of_le hN ((le_abs_self v).trans hv) huv
  · rw [abs_sub_comm (ce1Scalar u), abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact abs_ce1Scalar_sub_le_of_le hN ((le_abs_self u).trans hu) hvu

private lemma continuous_ce1Scalar : Continuous ce1Scalar := by
  rw [Metric.continuous_iff]
  intro u ε hε
  let N : ℝ := |u| + 1
  let L : ℝ := (2 : ℝ) ^ (Nat.floor (N / 4) + 1)
  have hL_pos : 0 < L := by positivity
  refine ⟨min 1 (ε / (2 * L)), lt_min one_pos (div_pos hε (by positivity)), fun v hv ↦ ?_⟩
  have hdist : |v - u| < min 1 (ε / (2 * L)) := by simpa [Real.dist_eq] using hv
  have hvN : |v| ≤ N := by
    have h1 : |v - u| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have h2 : |v| ≤ |v - u| + |u| := by simpa using abs_add_le (v - u) u
    linarith
  have h2 : |v - u| < ε / (2 * L) := lt_of_lt_of_le hdist (min_le_right _ _)
  rw [Real.dist_eq]
  calc |ce1Scalar v - ce1Scalar u| ≤ L * |v - u| :=
        abs_ce1Scalar_sub_le (by positivity) hvN (by linarith)
    _ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left h2 hL_pos
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private def ce1Drift (_t : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![ce1Scalar (x.ofLp 0)]

private def ce1Diff (_k : Fin 1) (_t : ℝ≥0) (_x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![1]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

private lemma inner_fin1_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 := by
  rw [PiLp.inner_apply]; simp [mul_comm]

private lemma ce1Drift_measurable : Measurable (Function.uncurry ce1Drift) := by
  have hcont : Continuous (Function.uncurry ce1Drift) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    exact continuous_ce1Scalar.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)
  exact hcont.measurable

private lemma ce1Diff_measurable (k : Fin 1) : Measurable (Function.uncurry (ce1Diff k)) :=
  measurable_const

private lemma ce1_hasDissipativeCoeff (T : ℝ≥0) : HasDissipativeCoeff T 2 ce1Drift ce1Diff := by
  rw [hasDissipativeCoeff_iff]
  refine ⟨by norm_num, fun _ _ x ↦ ?_⟩
  rw [inner_fin1_eq, diffusionNormSq_apply, Fin.sum_univ_one, norm_fin1_eq_abs, norm_fin1_eq_abs]
  simp only [ce1Drift, ce1Diff, WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_one, one_pow]
  have h1 : x.ofLp 0 * ce1Scalar (x.ofLp 0) ≤ |x.ofLp 0| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (ce1Scalar_nonneg _)).trans
      (by simpa using mul_le_mul_of_nonneg_left (ce1Scalar_le_one _) (abs_nonneg (x.ofLp 0)))
  nlinarith [sq_nonneg (|x.ofLp 0| - 1), abs_nonneg (x.ofLp 0)]

private lemma ce1_hasDifferenceDissipativeDrift (T : ℝ≥0) :
    HasDifferenceDissipativeDrift T 2 ce1Drift := by
  rw [hasDifferenceDissipativeDrift_iff]
  refine ⟨by norm_num, fun _ _ x y ↦ ?_⟩
  rw [inner_fin1_eq, norm_fin1_eq_abs]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, ce1Drift, Matrix.cons_val_zero]
  have hdiff : |ce1Scalar (x.ofLp 0) - ce1Scalar (y.ofLp 0)| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [ce1Scalar_nonneg (x.ofLp 0), ce1Scalar_le_one (y.ofLp 0)],
      by linarith [ce1Scalar_le_one (x.ofLp 0), ce1Scalar_nonneg (y.ofLp 0)]⟩
  have h1 : (x.ofLp 0 - y.ofLp 0) * (ce1Scalar (x.ofLp 0) - ce1Scalar (y.ofLp 0)) ≤
      |x.ofLp 0 - y.ofLp 0| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left hdiff (abs_nonneg (x.ofLp 0 - y.ofLp 0)))
  nlinarith [sq_nonneg (|x.ofLp 0 - y.ofLp 0| - 1), abs_nonneg (x.ofLp 0 - y.ofLp 0)]

private lemma ce1_diffusionNormSq_le (t : ℝ≥0) (z : EuclideanSpace ℝ (Fin 1)) :
    diffusionNormSq ce1Diff t z ≤ (2 : ℝ) ^ 2 * (1 + ‖z‖ ^ 2) := by
  rw [diffusionNormSq_apply, Fin.sum_univ_one, norm_fin1_eq_abs]
  simp only [ce1Diff, WithLp.ofLp_toLp, Matrix.cons_val_zero, abs_one, one_pow]
  nlinarith [sq_nonneg ‖z‖]

private lemma ce1_hasLocalLipschitzCoeff (T : ℝ≥0) {N : ℝ} (hN : 0 ≤ N) :
    HasLocalLipschitzCoeff T N ((2 : ℝ) ^ (Nat.floor (N / 4) + 1)) ce1Drift ce1Diff := by
  rw [hasLocalLipschitzCoeff_iff]
  refine ⟨by positivity, fun t _ x y hx hy ↦ ?_⟩
  have hσ0 : diffusionDistSq ce1Diff ce1Diff t x y = 0 := by simp [diffusionDistSq_apply, ce1Diff]
  rw [hσ0, Real.sqrt_zero, add_zero, norm_fin1_eq_abs, norm_fin1_eq_abs]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, ce1Drift, Matrix.cons_val_zero]
  rw [norm_fin1_eq_abs] at hx hy
  exact abs_ce1Scalar_sub_le hN hx hy

/-! #### 1.2. Product probability space `ℕ × MultiWienerSpace (Fin 1)` -/

private def geomWeight (k : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)

private def geomProb : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ geomWeight k • Measure.dirac k

private lemma isProbabilityMeasure_geomProb : IsProbabilityMeasure geomProb := by
  refine ⟨?_⟩
  rw [geomProb, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (k : ℕ) : (geomWeight k • Measure.dirac k) Set.univ = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    simp [geomWeight]
  simp_rw [hterm, pow_succ', ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_inv_of_pos
      (by norm_num : (0 : ℝ) < 2), ← ENNReal.ofReal_sub _ (by norm_num)]
    congr 1; norm_num
  rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma geomProb_real_singleton (k : ℕ) : geomProb.real {k} = (2⁻¹ : ℝ) ^ (k + 1) := by
  have hsing : geomProb {k} = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
    rw [geomProb, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
    · simp [geomWeight]
    · intro j hjk
      have hnot : j ∉ ({k} : Set ℕ) := by simpa using hjk
      simp [Measure.dirac_apply' _ (measurableSet_singleton k), Set.indicator_of_notMem hnot]
  rw [Measure.real, hsing, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]

private abbrev CE1Omega : Type := ℕ × MultiWienerSpace (Fin 1)

private def ce1Measure : Measure CE1Omega :=
  geomProb.prod (multiWienerMeasure (Fin 1))

private lemma isProbabilityMeasure_ce1Measure : IsProbabilityMeasure ce1Measure := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  dsimp only [ce1Measure]; infer_instance

private lemma measurePreserving_fst_ce1 :
    MeasurePreserving (Prod.fst : CE1Omega → ℕ) ce1Measure geomProb := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  exact ⟨measurable_fst, by simp [ce1Measure]⟩

private lemma measurePreserving_snd_ce1 :
    MeasurePreserving (Prod.snd : CE1Omega → MultiWienerSpace (Fin 1))
      ce1Measure (multiWienerMeasure (Fin 1)) := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  exact ⟨measurable_snd, by simp [ce1Measure]⟩

private def ce1Filtration : Filtration ℝ≥0 (inferInstance : MeasurableSpace CE1Omega) where
  seq s := (⊤ : MeasurableSpace ℕ).prod (multiWienerFiltration (Fin 1) s)
  mono' _ _ hst :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 1)).mono hst))
  le' s :=
    sup_le_sup le_rfl (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 1)).le s))

private def ce1Brownian (k : Fin 1) (t : ℝ≥0) (p : CE1Omega) : ℝ :=
  multiWienerCoord k t p.2

private lemma ce1_isFilteredIndepPreBrownian :
    IsFilteredIndepPreBrownian ce1Filtration ce1Brownian ce1Measure := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  have hW_base := isFilteredIndepPreBrownian_multiWiener (Fin 1)
  rw [isFilteredIndepPreBrownian_iff]
  refine ⟨inferInstance, fun k ↦ ⟨fun I ↦ ((hW_base.2.1 k).hasLaw I).comp
    measurePreserving_snd_ce1.hasLaw⟩, fun k t ↦ ?_, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · have hm : @Measurable CE1Omega (MultiWienerSpace (Fin 1))
        (ce1Filtration t) (multiWienerFiltration (Fin 1) t) Prod.snd :=
      @measurable_snd ℕ (MultiWienerSpace (Fin 1)) ⊤ (multiWienerFiltration (Fin 1) t)
    exact (hW_base.2.2.1 k t).comp hm
  · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hS : S = ∅
    · subst hS; simp [measure_univ]
    · have hS1 : S = {0} := by
        ext i; fin_cases i
        obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        have h0 : (0 : Fin 1) = j := Subsingleton.elim _ _
        simp [h0, hj]
      subst hS1; simp
  · let fInc : MultiWienerSpace (Fin 1) → (Fin 1 → ℝ) :=
      fun ω i ↦ multiWienerCoord i t ω - multiWienerCoord i s ω
    have hind_base : Indep (MeasurableSpace.comap fInc inferInstance)
        (multiWienerFiltration (Fin 1) s) (multiWienerMeasure (Fin 1)) :=
      (hW_base.2.2.2 hst).2
    have hmA_le : MeasurableSpace.comap fInc inferInstance ≤
        (inferInstance : MeasurableSpace (MultiWienerSpace (Fin 1))) := by
      have hm : Measurable fInc :=
        Measurable.of_eval fun i ↦
          ((hW_base.2.2.1 i t).mono ((multiWienerFiltration (Fin 1)).le t) le_rfl).sub
            ((hW_base.2.2.1 i s).mono ((multiWienerFiltration (Fin 1)).le s) le_rfl)
      exact hm.comap_le
    have hcomap_eq :
        MeasurableSpace.comap (fun p : CE1Omega ↦ fun i : Fin 1 ↦
          ce1Brownian i t p - ce1Brownian i s p) inferInstance =
          (MeasurableSpace.comap fInc inferInstance).comap Prod.snd := by
      rw [MeasurableSpace.comap_comp]; rfl
    rw [hcomap_eq]
    let S₁ : Set (Set CE1Omega) := {E | ∃ C : Set (MultiWienerSpace (Fin 1)),
      MeasurableSet[MeasurableSpace.comap fInc inferInstance] C ∧ E = Set.univ ×ˢ C}
    let S₂ : Set (Set CE1Omega) := {E | ∃ A : Set ℕ, ∃ B : Set (MultiWienerSpace (Fin 1)),
      MeasurableSet[multiWienerFiltration (Fin 1) s] B ∧ E = A ×ˢ B}
    have hpi₁ : IsPiSystem S₁ := by
      rintro _ ⟨C₁, hC₁, rfl⟩ _ ⟨C₂, hC₂, rfl⟩ _
      exact ⟨C₁ ∩ C₂, hC₁.inter hC₂, by ext ⟨n, ω⟩; simp⟩
    have hpi₂ : IsPiSystem S₂ := by
      rintro _ ⟨A₁, B₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hB₂, rfl⟩ _
      exact ⟨A₁ ∩ A₂, B₁ ∩ B₂, hB₁.inter hB₂, by ext ⟨n, ω⟩; simp [and_left_comm, and_assoc]⟩
    have hgen₁ : (MeasurableSpace.comap fInc inferInstance).comap Prod.snd =
        MeasurableSpace.generateFrom S₁ := by
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · rintro _ ⟨C, hC, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨C, hC, by ext ⟨n, ω⟩; simp⟩
      · rintro _ ⟨C, hC, rfl⟩
        exact ⟨C, hC, by ext ⟨n, ω⟩; simp⟩
    have hgen₂ : ce1Filtration s = MeasurableSpace.generateFrom S₂ := by
      change (⊤ : MeasurableSpace ℕ).prod (multiWienerFiltration (Fin 1) s) =
        MeasurableSpace.generateFrom S₂
      refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
      · refine sup_le ?_ ?_
        · rintro _ ⟨A, _, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨A, Set.univ, @MeasurableSet.univ _ (multiWienerFiltration (Fin 1) s),
              by ext ⟨n, ω⟩; simp⟩
        · rintro _ ⟨B, hB, rfl⟩
          exact MeasurableSpace.measurableSet_generateFrom ⟨Set.univ, B, hB, by ext ⟨n, ω⟩; simp⟩
      · rintro _ ⟨A, B, hB, rfl⟩
        exact @MeasurableSet.prod ℕ (MultiWienerSpace (Fin 1)) ⊤
          (multiWienerFiltration (Fin 1) s) A B (by trivial) hB
    have hle₁ : (MeasurableSpace.comap fInc inferInstance).comap Prod.snd ≤
        (inferInstance : MeasurableSpace CE1Omega) :=
      (MeasurableSpace.comap_mono hmA_le).trans measurable_snd.comap_le
    refine IndepSets.indep hle₁ (ce1Filtration.le s) hpi₁ hpi₂ hgen₁ hgen₂ ?_
    rw [IndepSets_iff]
    rintro _ _ ⟨C, hC, rfl⟩ ⟨A, B, hB, rfl⟩
    have hinter : (Set.univ ×ˢ C) ∩ (A ×ˢ B) = A ×ˢ (C ∩ B) := by
      ext ⟨n, ω⟩; simp [and_left_comm]
    rw [hinter, ce1Measure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, one_mul, (Indep_iff _ _ _).mp hind_base C B hC hB]
    ring

private def ce1Init (p : CE1Omega) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![4 * ((p.1 : ℝ) + 1)]

private lemma ce1Init_stronglyMeasurable : StronglyMeasurable[ce1Filtration 0] ce1Init := by
  have hm : @Measurable CE1Omega ℕ (ce1Filtration 0) ⊤ Prod.fst :=
    @measurable_fst ℕ (MultiWienerSpace (Fin 1)) ⊤ (multiWienerFiltration (Fin 1) 0)
  have hf : Measurable (fun n : ℕ ↦ (WithLp.toLp 2 ![4 * ((n : ℝ) + 1)] :
      EuclideanSpace ℝ (Fin 1))) := measurable_of_countable _
  exact (hf.comp hm).stronglyMeasurable

private lemma ce1Init_memLp : MemLp ce1Init 2 ce1Measure := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  rw [memLp_two_iff_integrable_sq_norm
    (ce1Init_stronglyMeasurable.mono (ce1Filtration.le 0)).aestronglyMeasurable]
  have hcomp : (fun p : CE1Omega ↦ ‖ce1Init p‖ ^ 2) =
      (fun n : ℕ ↦ (4 * ((n : ℝ) + 1)) ^ 2) ∘ Prod.fst := by
    ext p
    rw [norm_fin1_eq_abs, sq_abs]
    simp [ce1Init]
  rw [hcomp]
  refine measurePreserving_fst_ce1.integrable_comp_of_integrable ?_
  have hsum : Summable (fun k : ℕ ↦ (4 * ((k : ℝ) + 1)) ^ 2 * (2⁻¹ : ℝ) ^ (k + 1)) := by
    have heq : (fun k : ℕ ↦ (4 * ((k : ℝ) + 1)) ^ 2 * (2⁻¹ : ℝ) ^ (k + 1)) =
        fun k : ℕ ↦ 8 * ((k : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ k) +
          16 * ((k : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ k) + 8 * (2⁻¹ : ℝ) ^ k := by
      ext k; rw [pow_succ]; ring
    rw [heq]
    have hnorm : ‖(2⁻¹ : ℝ)‖ < 1 := by norm_num
    have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * (2⁻¹ : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
    have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 1 * (2⁻¹ : ℝ) ^ k) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
    have hs0 : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact ((hs2.mul_left 8).add (hs1.mul_left 16)).add (hs0.mul_left 8)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _), geomProb,
    lintegral_sum_measure]
  have hterm (k : ℕ) :
      ∫⁻ n, ENNReal.ofReal ((4 * ((n : ℝ) + 1)) ^ 2) ∂(geomWeight k • Measure.dirac k) =
        ENNReal.ofReal ((4 * ((k : ℝ) + 1)) ^ 2 * (2⁻¹ : ℝ) ^ (k + 1)) := by
    rw [lintegral_smul_measure, lintegral_dirac, geomWeight, smul_eq_mul,
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
    congr 1
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
  exact ENNReal.ofReal_lt_top

private lemma ce1Init_indep_brownian :
    Indep (MeasurableSpace.comap ce1Init inferInstance)
      (⨆ t : ℝ≥0, MeasurableSpace.comap (ce1Brownian 0 t) inferInstance) ce1Measure := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  have hind : Indep (MeasurableSpace.comap (Prod.fst : CE1Omega → ℕ) inferInstance)
      (MeasurableSpace.comap (Prod.snd : CE1Omega → MultiWienerSpace (Fin 1)) inferInstance)
      ce1Measure := by
    rw [Indep_iff]
    rintro _ _ ⟨A, _, rfl⟩ ⟨B, _, rfl⟩
    have h1 : (Prod.fst : CE1Omega → ℕ) ⁻¹' A = A ×ˢ Set.univ := by ext ⟨n, ω⟩; simp
    have h2 : (Prod.snd : CE1Omega → MultiWienerSpace (Fin 1)) ⁻¹' B = Set.univ ×ˢ B := by
      ext ⟨n, ω⟩; simp
    have h12 : (A ×ˢ Set.univ) ∩ (Set.univ ×ˢ B) = A ×ˢ B := by ext ⟨n, ω⟩; simp
    rw [h1, h2, h12, ce1Measure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · refine iSup_le fun t ↦ ?_
    have hcomp : ce1Brownian 0 t = (multiWienerCoord (κ := Fin 1) 0 t) ∘ Prod.snd := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((adapted_multiWienerCoord (κ := Fin 1) 0 t).mono
        ((multiWienerFiltration (Fin 1)).le t) le_rfl).comap_le
  · have hcomp : ce1Init = (fun n : ℕ ↦ WithLp.toLp 2 ![4 * ((n : ℝ) + 1)]) ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le

private lemma ce1_isODESolution_const :
    IsODESolution ce1Filtration ce1Measure ce1Drift ce1Init (fun _ p ↦ ce1Init p) := by
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  rw [isODESolution_iff]
  intro i; fin_cases i
  have hsm0 : StronglyMeasurable[ce1Filtration 0] (fun p : CE1Omega ↦ (ce1Init p).ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_stronglyMeasurable
      ce1Init_stronglyMeasurable
  have hlp0 : MemLp (fun p : CE1Omega ↦ (ce1Init p).ofLp 0) 2 ce1Measure :=
    ce1Init_memLp.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp_aestronglyMeasurable
        ce1Init_memLp.aestronglyMeasurable)
      (.of_forall fun p ↦ PiLp.norm_apply_le (ce1Init p) 0)
  have hb_eq : (fun (s : ℝ≥0) (p : CE1Omega) ↦ (ce1Drift s (ce1Init p)).ofLp 0) = 0 := by
    ext s p; simp [ce1Drift, ce1Init, ce1Scalar_anchor]
  have hbi : BrownianIntegrable ce1Filtration ce1Measure
      (fun (s : ℝ≥0) (p : CE1Omega) ↦ (ce1Drift s (ce1Init p)).ofLp 0) := by
    rw [hb_eq]
    refine ⟨stronglyMeasurable_zero, fun T ↦ ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
    have hu0 : Function.uncurry (0 : ℝ≥0 → CE1Omega → ℝ) = 0 := by ext ⟨_, _⟩; rfl
    rw [hu0]; exact MemLp.zero
  refine ⟨hsm0, hlp0,
    ((locallyBrownianIntegrable_const_iff (P := ce1Measure)).mpr hsm0).isStronglyPredictable,
    .of_forall fun _ ↦ continuous_const, fun _ ↦ hlp0, hbi, fun t ↦ .of_forall fun p ↦ ?_⟩
  have hzero (s : ℝ≥0) : (ce1Drift s (ce1Init p)).ofLp 0 = 0 := by
    simp [ce1Drift, ce1Init, ce1Scalar_anchor]
  simp [hzero]

private lemma ce1_exists_perturbed_sde_sol (ε : ℝ) :
    ∃ X : ℝ≥0 → CE1Omega → EuclideanSpace ℝ (Fin 1),
      IsPerturbedSDESolution ce1Filtration ce1Brownian ce1Measure
        ce1_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
        ce1Drift ce1Diff ε ce1Init X := by
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  let σ_ε : Fin 1 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun k t x ↦ ε • ce1Diff k t x
  have hσ_ε_meas (k : Fin 1) : Measurable (Function.uncurry (σ_ε k)) := by
    have heq : Function.uncurry (σ_ε k) = fun _ ↦ ε • WithLp.toLp 2 ![1] := rfl
    rw [heq]; exact measurable_const
  have hdiss (T : ℝ≥0) : ∃ K_T : ℝ, HasDissipativeCoeff T K_T ce1Drift σ_ε := by
    refine ⟨|ε| + 2, hasDissipativeCoeff_iff.mpr ⟨by positivity, fun _ _ x ↦ ?_⟩⟩
    rw [inner_fin1_eq, diffusionNormSq_apply, Fin.sum_univ_one, norm_fin1_eq_abs, norm_fin1_eq_abs]
    simp only [ce1Drift, ce1Diff, σ_ε, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, mul_one]
    have h1 : x.ofLp 0 * ce1Scalar (x.ofLp 0) ≤ |x.ofLp 0| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (ce1Scalar_nonneg _)).trans
        (by simpa using mul_le_mul_of_nonneg_left (ce1Scalar_le_one _) (abs_nonneg (x.ofLp 0)))
    nlinarith [sq_nonneg (|x.ofLp 0| - 1), abs_nonneg (x.ofLp 0), abs_nonneg ε]
  have hloc (T : ℝ≥0) (N : ℝ) (hN : 0 ≤ N) :
      ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT ce1Drift σ_ε := by
    refine ⟨(2 : ℝ) ^ (Nat.floor (N / 4) + 1), hasLocalLipschitzCoeff_iff.mpr
      ⟨by positivity, fun t _ x y hx hy ↦ ?_⟩⟩
    have hσ0 : diffusionDistSq σ_ε σ_ε t x y = 0 := by simp [diffusionDistSq_apply, σ_ε, ce1Diff]
    rw [hσ0, Real.sqrt_zero, add_zero, norm_fin1_eq_abs, norm_fin1_eq_abs]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, ce1Drift, Matrix.cons_val_zero]
    rw [norm_fin1_eq_abs] at hx hy
    exact abs_ce1Scalar_sub_le hN hx hy
  obtain ⟨X, hX_loc⟩ := exists_isLocalPerturbedSDESolution_dissipative
    ce1_isFilteredIndepPreBrownian
    (fun k ↦ .of_forall fun p ↦ continuous_multiWienerCoord k p.2)
    ce1Drift_measurable hσ_ε_meas hdiss hloc (ε := 1) (by norm_num) ce1Init_stronglyMeasurable
  have hX_loc' : IsLocalPerturbedSDESolution ce1Filtration ce1Brownian ce1Measure
      ce1_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal
      ce1Drift ce1Diff ε ce1Init X := by
    rw [isLocalPerturbedSDESolution_iff] at hX_loc ⊢
    simpa only [σ_ε, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, one_mul] using hX_loc
  refine ⟨X, hX_loc'.isPerturbedSDESolution_of_bounded
    (fun k ↦ .of_forall fun p ↦ continuous_multiWienerCoord k p.2)
    ce1Init_memLp ce1Drift_measurable
    (fun _ ↦ ⟨1, fun _ _ x ↦ by
      rw [norm_fin1_eq_abs]; simp only [ce1Drift, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      rw [abs_of_nonneg (ce1Scalar_nonneg _)]; exact ce1Scalar_le_one _⟩)
    (fun _ ↦ ⟨1, fun _ _ _ _ ↦ by rw [norm_fin1_eq_abs]; simp [ce1Diff]⟩)⟩

/-! #### 1.3. Wiener-space positive-probability event `E_W` -/

private lemma exists_wiener_good_event :
    ∃ h : ℝ≥0, 0 < (h : ℝ) ∧ (h : ℝ) ≤ 1 / 2 ∧
      MeasurableSet {ω : MultiWienerSpace (Fin 1) |
        1 ≤ multiWienerCoord 0 (1 - h) ω ∧
        ∀ s ∈ Set.Icc ((1 : ℝ≥0) - h) 1,
          |multiWienerCoord 0 s ω - multiWienerCoord 0 (1 - h) ω| ≤ 1 / 2} ∧
      0 < (multiWienerMeasure (Fin 1)).real
        {ω : MultiWienerSpace (Fin 1) |
          1 ≤ multiWienerCoord 0 (1 - h) ω ∧
          ∀ s ∈ Set.Icc ((1 : ℝ≥0) - h) 1,
            |multiWienerCoord 0 s ω - multiWienerCoord 0 (1 - h) ω| ≤ 1 / 2} := by
  let P_W := multiWienerMeasure (Fin 1)
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-4)
  have hc₀_pos : 0 < c₀ := by positivity
  -- Uniform lower bound on `P_W {1 ≤ W(t₀)}` for `t₀ ∈ [1/2, 1]`.
  have hgauss_lb : ∀ t₀ : ℝ≥0, (1 / 2 : ℝ) ≤ (t₀ : ℝ) → (t₀ : ℝ) ≤ 1 →
      c₀ ≤ P_W.real {ω | 1 ≤ multiWienerCoord 0 t₀ ω} := by
    intro t₀ ht₀_lo ht₀_hi
    have ht₀_ne : t₀ ≠ 0 := by intro h0; rw [h0, NNReal.coe_zero] at ht₀_lo; linarith
    have hlaw : HasLaw (multiWienerCoord (κ := Fin 1) 0 t₀) (gaussianReal 0 t₀) P_W := by
      simpa only [tsub_zero, Pi.sub_def, multiWienerCoord_zero, sub_zero] using
        hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : (0 : ℝ≥0) ≤ t₀)
    have hmeasW : Measurable (multiWienerCoord (κ := Fin 1) 0 t₀) :=
      (adapted_multiWienerCoord (κ := Fin 1) 0 t₀).mono
        ((multiWienerFiltration (Fin 1)).le t₀) le_rfl
    have hmeas_eq :
        P_W {ω | 1 ≤ multiWienerCoord 0 t₀ ω} = gaussianReal 0 t₀ (Set.Ici (1 : ℝ)) := by
      change P_W (multiWienerCoord (κ := Fin 1) 0 t₀ ⁻¹' Set.Ici (1 : ℝ)) = _
      rw [← hlaw.map_eq, Measure.map_apply hmeasW measurableSet_Ici]
    have hge_enn : ENNReal.ofReal c₀ ≤ P_W {ω | 1 ≤ multiWienerCoord 0 t₀ ω} := by
      rw [hmeas_eq]
      calc ENNReal.ofReal c₀
          = ∫⁻ _x in Set.Icc (1 : ℝ) 2, ENNReal.ofReal c₀ := by
            rw [setLIntegral_const, Real.volume_Icc]; norm_num
        _ ≤ ∫⁻ x in Set.Icc (1 : ℝ) 2, gaussianPDF 0 t₀ x := by
            refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
            rw [gaussianPDF, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg _ _ _),
              gaussianPDFReal_def]
            dsimp only [c₀]
            have hinv : (Real.sqrt (2 * Real.pi))⁻¹ ≤
                (Real.sqrt (2 * Real.pi * (t₀ : ℝ)))⁻¹ :=
              inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
            have hexp : Real.exp (-4) ≤ Real.exp (-(x - 0) ^ 2 / (2 * (t₀ : ℝ))) :=
              Real.exp_le_exp.mpr (by
                rw [sub_zero, le_div_iff₀ (by linarith)]; nlinarith [hx.1, hx.2])
            exact mul_le_mul hinv hexp (Real.exp_pos _).le (by positivity)
        _ = gaussianReal 0 t₀ (Set.Icc (1 : ℝ) 2) := (gaussianReal_apply 0 ht₀_ne _).symm
        _ ≤ gaussianReal 0 t₀ (Set.Ici (1 : ℝ)) := measure_mono fun _ hx ↦ hx.1
    rw [Measure.real]
    simpa [ENNReal.toReal_ofReal hc₀_pos.le] using
      ENNReal.toReal_mono (measure_ne_top P_W _) hge_enn
  let h : ℝ≥0 := ⟨min (1 / 4) (c₀ / 16), le_min (by norm_num) (by positivity)⟩
  have hh_pos : 0 < (h : ℝ) := lt_min (by norm_num) (by positivity)
  have hh_le_half : (h : ℝ) ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hh_le_c0 : 4 * (h : ℝ) ≤ c₀ / 4 := by
    have hh_le : (h : ℝ) ≤ c₀ / 16 := min_le_right (1 / 4 : ℝ) (c₀ / 16)
    linarith
  let t₀ : ℝ≥0 := 1 - h
  have ht₀_add : t₀ + h = 1 := tsub_add_cancel_of_le (NNReal.coe_le_coe.mp (hh_le_half.trans
    (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  have ht₀_add_real : (t₀ : ℝ) + (h : ℝ) = 1 := by exact_mod_cast ht₀_add
  let 𝒢 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (MultiWienerSpace (Fin 1))) :=
    { seq := fun u ↦ multiWienerFiltration (Fin 1) (t₀ + u)
      mono' := fun _ _ huv ↦ (multiWienerFiltration (Fin 1)).mono (add_le_add le_rfl huv)
      le' := fun u ↦ (multiWienerFiltration (Fin 1)).le (t₀ + u) }
  let M : ℝ≥0 → MultiWienerSpace (Fin 1) → ℝ :=
    fun u ω ↦ multiWienerCoord 0 (t₀ + u) ω - multiWienerCoord 0 t₀ ω
  have hW_mart :
      Martingale (multiWienerCoord (κ := Fin 1) 0) (multiWienerFiltration (Fin 1)) P_W := by
    have hW0_pre := isFilteredPreBrownianReal_multiWienerCoord (κ := Fin 1) 0
    have hc0 : ∀ᵐ ω ∂P_W, Continuous (fun t ↦ multiWienerCoord (κ := Fin 1) 0 t ω) :=
      .of_forall fun ω ↦ continuous_multiWienerCoord 0 ω
    have h1 : BrownianIntegrable (multiWienerFiltration (Fin 1)) P_W 1 :=
      brownianIntegrable_of_bound stronglyMeasurable_const (K := 1) fun _ _ ↦ by norm_num
    have hmart_ito := hW0_pre.martingale_itoIntegral hc0 h1
    have hindist := hW0_pre.itoIntegral_one_indist hc0
    refine ⟨fun t ↦ (adapted_multiWienerCoord (κ := Fin 1) 0 t).stronglyMeasurable,
      fun s t hst ↦ ?_⟩
    have h_t : hW0_pre.itoIntegral 1 t =ᵐ[P_W] multiWienerCoord (κ := Fin 1) 0 t := by
      filter_upwards [hindist] with ω hω; exact hω t
    have h_s : hW0_pre.itoIntegral 1 s =ᵐ[P_W] multiWienerCoord (κ := Fin 1) 0 s := by
      filter_upwards [hindist] with ω hω; exact hω s
    exact (condExp_congr_ae h_t.symm).trans ((hmart_ito.condExp_ae_eq hst).trans h_s)
  have hM_mart : Martingale M 𝒢 P_W := by
    refine ⟨fun u ↦ (hW_mart.stronglyAdapted (t₀ + u)).sub
      ((hW_mart.stronglyAdapted t₀).mono
        ((multiWienerFiltration (Fin 1)).mono (le_self_add))), fun u v huv ↦ ?_⟩
    have hcond_sub := condExp_sub (hW_mart.integrable (t₀ + v)) (hW_mart.integrable t₀) (𝒢 u)
    have hcond_W : P_W[multiWienerCoord (κ := Fin 1) 0 (t₀ + v) | 𝒢 u] =ᵐ[P_W]
        multiWienerCoord (κ := Fin 1) 0 (t₀ + u) :=
      hW_mart.condExp_ae_eq (add_le_add le_rfl huv)
    have hcond_W0 : P_W[multiWienerCoord (κ := Fin 1) 0 t₀ | 𝒢 u] =ᵐ[P_W]
        multiWienerCoord (κ := Fin 1) 0 t₀ :=
      (condExp_of_stronglyMeasurable (𝒢.le u)
        ((hW_mart.stronglyAdapted t₀).mono ((multiWienerFiltration (Fin 1)).mono le_self_add))
        (hW_mart.integrable t₀)).eventuallyEq
    filter_upwards [hcond_sub, hcond_W, hcond_W0] with ω h1 h2 h3
    change P_W[multiWienerCoord (κ := Fin 1) 0 (t₀ + v) -
      multiWienerCoord (κ := Fin 1) 0 t₀ | 𝒢 u] ω = _
    rw [h1, Pi.sub_apply, h2, h3]
  have hS_sub : Submartingale (fun u ω ↦ (M u ω) ^ 2) 𝒢 P_W :=
    hM_mart.submartingale_convex_comp (Even.convexOn_pow (by decide : Even 2))
      (continuous_pow 2) fun u ↦
        (memLp_sub_multiWienerCoord (κ := Fin 1) 0 le_self_add 2).integrable_sq
  have hS_cont : ∀ᵐ ω ∂P_W, ∀ u < h,
      ContinuousWithinAt (fun r ↦ (M r ω) ^ 2) (Set.Ioi u) u := .of_forall fun ω _ _ ↦
    ((((continuous_multiWienerCoord 0 ω).comp (continuous_const.add continuous_id)).sub
      continuous_const).pow 2).continuousWithinAt
  let c₄ : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hdoob := hS_sub.mul_measure_exists_le_lt_le (fun _ _ ↦ sq_nonneg _) hS_cont c₄
  have hint_Mh : ∫ ω, (M h ω) ^ 2 ∂P_W = (h : ℝ) := by
    have h1 := integral_pow_two_mul_sub_multiWienerCoord (κ := Fin 1) 0
      (le_self_add (a := t₀) (b := h)) 1
    have h2 : ((2 * 1 - 1).doubleFactorial : ℝ) = 1 := by simp [Nat.doubleFactorial]
    simpa only [M, mul_one, pow_one, NNReal.coe_add, add_sub_cancel_left, h2] using h1
  let A : Set (MultiWienerSpace (Fin 1)) := {ω | 1 ≤ multiWienerCoord 0 t₀ ω}
  let B : Set (MultiWienerSpace (Fin 1)) :=
    {ω | ∃ s ∈ Set.Icc t₀ 1, (1 / 2 : ℝ) < |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω|}
  let E : Set (MultiWienerSpace (Fin 1)) :=
    {ω | 1 ≤ multiWienerCoord 0 t₀ ω ∧
      ∀ s ∈ Set.Icc t₀ 1, |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2}
  have hB_sub : B ⊆ {ω | ∃ u ≤ h, (c₄ : ℝ) < (M u ω) ^ 2} := by
    rintro ω ⟨s, ⟨hs1, hs2⟩, hlt⟩
    refine ⟨s - t₀, by rw [tsub_le_iff_right, add_comm, ht₀_add]; exact hs2, ?_⟩
    have hsq : (1 / 2 : ℝ) ^ 2 < |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by decide)
    rw [sq_abs] at hsq
    change (1 / 4 : ℝ) < (M (s - t₀) ω) ^ 2
    simpa only [M, add_tsub_cancel_of_le hs1, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] using hsq
  have hB_le : P_W.real B ≤ 4 * (h : ℝ) := by
    have h1 : (c₄ : ℝ≥0∞) * P_W B ≤ ENNReal.ofReal (h : ℝ) := by
      calc (c₄ : ℝ≥0∞) * P_W B
          ≤ (c₄ : ℝ≥0∞) * P_W {ω | ∃ u ≤ h, (c₄ : ℝ) < (M u ω) ^ 2} := by gcongr
        _ ≤ ENNReal.ofReal (∫ ω, (M h ω) ^ 2 ∂P_W) := hdoob
        _ = ENNReal.ofReal (h : ℝ) := by rw [hint_Mh]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal h.coe_nonneg] at hto
    change (1 / 4 : ℝ) * P_W.real B ≤ (h : ℝ) at hto
    linarith
  have hE_meas : MeasurableSet E := by
    have hA_meas : MeasurableSet A :=
      measurableSet_Ici.preimage ((adapted_multiWienerCoord (κ := Fin 1) 0 t₀).mono
        ((multiWienerFiltration (Fin 1)).le t₀) le_rfl)
    have hC_eq : {ω : MultiWienerSpace (Fin 1) |
        ∀ s ∈ Set.Icc t₀ 1, |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2} =
        ⋂ q : ℚ, {ω | (q : ℝ).toNNReal ∈ Set.Icc t₀ 1 →
          |multiWienerCoord 0 (q : ℝ).toNNReal ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine ⟨fun h q hq ↦ h _ hq, fun h s hs ↦ ?_⟩
      have hcont : Continuous (fun r : ℝ≥0 ↦ |multiWienerCoord 0 r ω - multiWienerCoord 0 t₀ ω|) :=
        ((continuous_multiWienerCoord 0 ω).sub continuous_const).abs
      have hmem_cl : s ∈ closure {r : ℝ≥0 | r ∈ Set.Icc t₀ 1 ∧ ∃ q : ℚ, (q : ℝ).toNNReal = r} := by
        rw [Metric.mem_closure_iff]
        intro δ hδ
        by_cases hs1 : s = 1
        · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (show max (t₀ : ℝ) (1 - δ) < 1 from max_lt (by linarith) (by linarith))
          have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal _ (t₀.coe_nonneg.trans ((le_max_left _ _).trans hq1.le))
          have hmem : (q : ℝ).toNNReal ∈ Set.Icc t₀ 1 :=
            ⟨NNReal.coe_le_coe.mp (hcoe.symm ▸ (le_max_left _ _).trans hq1.le),
              NNReal.coe_le_coe.mp (hcoe.symm ▸ hq2.le)⟩
          refine ⟨(q : ℝ).toNNReal, ⟨hmem, q, rfl⟩, ?_⟩
          rw [hs1, NNReal.dist_eq, hcoe, NNReal.coe_one, abs_of_nonneg (by linarith)]
          linarith [le_max_right (t₀ : ℝ) (1 - δ)]
        · have hs_lt : (s : ℝ) < 1 := lt_of_le_of_ne (NNReal.coe_le_coe.mpr hs.2)
            (fun h' ↦ hs1 (NNReal.coe_injective (by simpa using h')))
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (show (s : ℝ) < min 1 ((s : ℝ) + δ) from lt_min hs_lt (by linarith))
          have hcoe : (((q : ℝ).toNNReal : ℝ≥0) : ℝ) = (q : ℝ) :=
            Real.coe_toNNReal _ (s.coe_nonneg.trans hq1.le)
          have hmem : (q : ℝ).toNNReal ∈ Set.Icc t₀ 1 :=
            ⟨NNReal.coe_le_coe.mp (hcoe.symm ▸ (NNReal.coe_le_coe.mpr hs.1).trans hq1.le),
              NNReal.coe_le_coe.mp (hcoe.symm ▸ hq2.le.trans (min_le_left _ _))⟩
          refine ⟨(q : ℝ).toNNReal, ⟨hmem, q, rfl⟩, ?_⟩
          rw [NNReal.dist_eq, hcoe, abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith [hq2.trans_le (min_le_right 1 ((s : ℝ) + δ))]
      exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr
        (by rintro _ ⟨hr, q, rfl⟩; exact h q hr) hmem_cl
    have hE_eq : E = A ∩ {ω : MultiWienerSpace (Fin 1) |
        ∀ s ∈ Set.Icc t₀ 1, |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2} := rfl
    rw [hE_eq]
    refine hA_meas.inter ?_
    rw [hC_eq]
    refine MeasurableSet.iInter fun q ↦ ?_
    by_cases hq : (q : ℝ).toNNReal ∈ Set.Icc t₀ 1
    · simp only [hq, forall_const]
      have hsub : Measurable (fun ω : MultiWienerSpace (Fin 1) ↦
          multiWienerCoord 0 (q : ℝ).toNNReal ω - multiWienerCoord 0 t₀ ω) :=
        ((adapted_multiWienerCoord (κ := Fin 1) 0 (q : ℝ).toNNReal).mono
          ((multiWienerFiltration (Fin 1)).le _) le_rfl).sub
          ((adapted_multiWienerCoord (κ := Fin 1) 0 t₀).mono
            ((multiWienerFiltration (Fin 1)).le t₀) le_rfl)
      exact measurableSet_Iic.preimage (continuous_abs.measurable.comp hsub)
    · simp [hq]
  have hA_sub : A ⊆ E ∪ B := fun ω hω ↦ by
    by_cases hball : ∀ s ∈ Set.Icc t₀ 1,
        |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2
    · exact Or.inl ⟨hω, hball⟩
    · push Not at hball; exact Or.inr hball
  have hE_pos : 0 < P_W.real E := by
    have hsub_meas := (measureReal_mono (μ := P_W) hA_sub (measure_ne_top P_W _)).trans
      (measureReal_union_le (μ := P_W) E B)
    have hA_lb := hgauss_lb t₀ (by linarith) (NNReal.coe_le_coe.mpr tsub_le_self)
    linarith
  exact ⟨h, hh_pos, hh_le_half, hE_meas, hE_pos⟩

/-! #### 1.4. Main Counterexample 1 Theorem -/

/-- **Counterexample to literal Theorem 4.3 Part 1 (`\label{Theorem 1.2.2}`, `main.tex`,
lines 436–464) for unbounded $L^2$ random initial data**:
on `Ω = ℕ × MultiWienerSpace (Fin 1)` with geometric initial distribution and bounded
piecewise-linear bump drift, every standing hypothesis of Theorem 4.3 holds—including
`MemLp x₀ 2 P`, independence of `x₀` from `W`, dissipativity (14), inhomogeneous difference
dissipativity (15), quadratic diffusion growth, local Lipschitz continuity (16) on every ball, and
global strong $L^2$ SDE and ODE solutions—yet there is no finite constant `a 1` such that
$\mathbb{E}[\|X^\varepsilon(1) - x(1)\|^2] \le \varepsilon^2 a(1)$ for all $\varepsilon \in (0, 1]$.
-/
theorem counterexample_theorem_4_3_part1_unbounded_init :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : Fin 1 → ℝ≥0 → Ω → ℝ) (hW : IsFilteredIndepPreBrownian ℱ W P)
      (b : ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (σ : Fin 1 → ℝ≥0 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : Ω → EuclideanSpace ℝ (Fin 1))
      (X : ℝ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ k : Fin 1, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω)) ∧
      Measurable (Function.uncurry b) ∧
      (∀ k : Fin 1, Measurable (Function.uncurry (σ k))) ∧
      StronglyMeasurable[ℱ 0] x₀ ∧
      MemLp x₀ 2 P ∧
      Indep (MeasurableSpace.comap x₀ inferInstance)
        (⨆ t : ℝ≥0, MeasurableSpace.comap (W 0 t) inferInstance) P ∧
      (∀ T : ℝ≥0, ∃ K_T : ℝ,
        HasDissipativeCoeff T K_T b σ ∧
        HasDifferenceDissipativeDrift T K_T b ∧
        ∀ t ≤ T, ∀ z : EuclideanSpace ℝ (Fin 1),
          diffusionNormSq σ t z ≤ K_T ^ 2 * (1 + ‖z‖ ^ 2)) ∧
      (∀ T : ℝ≥0, ∀ N : ℝ, 0 ≤ N → ∃ L_NT : ℝ, HasLocalLipschitzCoeff T N L_NT b σ) ∧
      (∀ ε : ℝ, IsPerturbedSDESolution ℱ W P hW.coord_isFilteredPreBrownianReal
        b σ ε x₀ (X ε)) ∧
      IsODESolution ℱ P b x₀ x ∧
      ¬ ∃ a : ℝ≥0 → ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ ω, ‖X ε 1 ω - x 1 ω‖ ^ 2 ∂P ≤ ε ^ 2 * a 1 := by
  have : IsProbabilityMeasure geomProb := isProbabilityMeasure_geomProb
  have : IsProbabilityMeasure ce1Measure := isProbabilityMeasure_ce1Measure
  choose X hX using ce1_exists_perturbed_sde_sol
  refine ⟨CE1Omega, inferInstance, ce1Measure, ce1Filtration, ce1Brownian,
    ce1_isFilteredIndepPreBrownian, ce1Drift, ce1Diff, ce1Init, X, (fun _ p ↦ ce1Init p),
    fun k ↦ .of_forall fun p ↦ continuous_multiWienerCoord k p.2,
    ce1Drift_measurable, ce1Diff_measurable, ce1Init_stronglyMeasurable, ce1Init_memLp,
    ce1Init_indep_brownian,
    fun T ↦ ⟨2, ce1_hasDissipativeCoeff T, ce1_hasDifferenceDissipativeDrift T,
      fun t _ z ↦ ce1_diffusionNormSq_le t z⟩,
    fun T N hN ↦ ⟨(2 : ℝ) ^ (Nat.floor (N / 4) + 1), ce1_hasLocalLipschitzCoeff T hN⟩,
    hX, ce1_isODESolution_const, ?_⟩
  rintro ⟨a, ha⟩
  obtain ⟨h, hh_pos, hh_le_half, hE_meas, hE_pos⟩ := exists_wiener_good_event
  let t₀ : ℝ≥0 := 1 - h
  have ht₀_le : t₀ ≤ 1 := tsub_le_self
  have ht₀_add : t₀ + h = 1 :=
    tsub_add_cancel_of_le (NNReal.coe_le_coe.mp (hh_le_half.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
  let E_W : Set (MultiWienerSpace (Fin 1)) :=
    {ω | 1 ≤ multiWienerCoord 0 t₀ ω ∧
      ∀ s ∈ Set.Icc t₀ 1, |multiWienerCoord 0 s ω - multiWienerCoord 0 t₀ ω| ≤ 1 / 2}
  have hlower (k : ℕ) (hk : 1 ≤ k) :
      (2⁻¹ : ℝ) ^ (k + 1) * (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2 ≤
        ∫ p, ‖X ((2⁻¹ : ℝ) ^ k) 1 p - ce1Init p‖ ^ 2 ∂ce1Measure := by
    let ε : ℝ := (2⁻¹ : ℝ) ^ k
    have hε_pos : 0 < ε := by positivity
    have hε_le_half : ε ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk).trans_eq (by norm_num)
    have hXε := hX ε
    have hW0 := ce1_isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal 0
    have hito_const := hW0.itoIntegral_const_indist
      (.of_forall fun p ↦ continuous_multiWienerCoord 0 p.2) (ξ := fun _ ↦ ε)
      stronglyMeasurable_const (memLp_const ε)
    have hdense : DenseRange (fun q : ℚ ↦ (q : ℝ).toNNReal) :=
      (Function.Surjective.denseRange fun r : ℝ≥0 ↦ ⟨(r : ℝ), Real.toNNReal_coe⟩).comp
        Rat.denseRange_cast continuous_real_toNNReal
    have hpath_eq : ∀ᵐ p ∂ce1Measure, ∀ t : ℝ≥0,
        (X ε t p).ofLp 0 = (ce1Init p).ofLp 0 +
          (∫ s in Set.Ioc 0 t, ce1Scalar ((X ε s p).ofLp 0) ∂nnvolume) +
          ε * ce1Brownian 0 t p := by
      have hrat : ∀ᵐ p ∂ce1Measure, ∀ q : ℚ,
          (X ε (q : ℝ).toNNReal p).ofLp 0 = (ce1Init p).ofLp 0 +
            (∫ s in Set.Ioc 0 (q : ℝ).toNNReal, ce1Scalar ((X ε s p).ofLp 0) ∂nnvolume) +
            ε * ce1Brownian 0 (q : ℝ).toNNReal p := by
        filter_upwards [ae_all_iff.mpr fun q : ℚ ↦ hXε.ae_eq_coord (q : ℝ).toNNReal 0,
          hito_const] with p hq hc q
        have h1 := hq q
        rw [Fin.sum_univ_one] at h1
        have hfn : (fun s p' ↦ ε * (ce1Diff 0 s (X ε s p')).ofLp 0) = fun _ _ ↦ ε := by
          ext s p'; simp [ce1Diff]
        rw [hfn, hc (q : ℝ).toNNReal] at h1
        have hW0z : ce1Brownian 0 0 p = 0 := multiWienerCoord_zero 0 p.2
        simpa only [ce1Drift, WithLp.ofLp_toLp, Matrix.cons_val_zero, hW0z, sub_zero] using h1
      filter_upwards [(hXε.coord 0).ae_continuous_X, hrat] with p hcX hq
      have hb_int (T : ℝ≥0) : IntegrableOn (fun s ↦ ce1Scalar ((X ε s p).ofLp 0))
          (Set.Ioc 0 T) nnvolume :=
        ((continuous_ce1Scalar.comp hcX).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hRHS_cont : Continuous (fun t : ℝ≥0 ↦ (ce1Init p).ofLp 0 +
          (∫ s in Set.Ioc 0 t, ce1Scalar ((X ε s p).ofLp 0) ∂nnvolume) +
          ε * ce1Brownian 0 t p) :=
        (continuous_const.add (continuous_integral_Ioc_of_forall_integrable hb_int)).add
          (continuous_const.mul (continuous_multiWienerCoord 0 p.2))
      exact fun t ↦ congrFun (hdense.equalizer hcX hRHS_cont (funext hq)) t
    have hpt : ∀ᵐ p ∂ce1Measure, p ∈ ({k} : Set ℕ) ×ˢ E_W →
        (h : ℝ) ^ 2 ≤ ‖X ε 1 p - ce1Init p‖ ^ 2 := by
      filter_upwards [hpath_eq, (hXε.coord 0).ae_continuous_X] with p hpeq hcX hp
      rcases p with ⟨m, ω⟩
      rcases hp with ⟨hm, hω1, hω2⟩
      simp only [Set.mem_singleton_iff] at hm
      rcases hm with rfl
      let Y (s : ℝ≥0) : ℝ := (X ε s (m, ω)).ofLp 0 - 4 * ((m : ℝ) + 1)
      have hY_eq (s : ℝ≥0) :
          Y s = (∫ u in Set.Ioc 0 s, ce1Scalar (4 * ((m : ℝ) + 1) + Y u) ∂nnvolume) +
            ε * multiWienerCoord 0 s ω := by
        have h1 := hpeq s
        have hinit : (ce1Init (m, ω)).ofLp 0 = 4 * ((m : ℝ) + 1) := by simp [ce1Init]
        have hrew (u : ℝ≥0) : (X ε u (m, ω)).ofLp 0 = 4 * ((m : ℝ) + 1) + Y u := by
          dsimp only [Y]; ring
        change (X ε s (m, ω)).ofLp 0 - 4 * ((m : ℝ) + 1) = _
        rw [h1, hinit]
        simp_rw [hrew]
        simp only [ce1Brownian]; ring
      have hY_int : IntegrableOn (fun u ↦ ce1Scalar (4 * ((m : ℝ) + 1) + Y u))
          (Set.Ioc 0 1) nnvolume :=
        ((continuous_ce1Scalar.comp (continuous_const.add
          (hcX.sub continuous_const))).continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have hY1_ge_h : (h : ℝ) ≤ Y 1 := by
        by_cases hstay : ∀ s ∈ Set.Icc t₀ 1, Y s ≤ 1
        · have hI_ge : (h : ℝ) ≤
              ∫ u in Set.Ioc 0 1, ce1Scalar (4 * ((m : ℝ) + 1) + Y u) ∂nnvolume := by
            have hmono := setIntegral_mono_set hY_int (.of_forall fun _ ↦ ce1Scalar_nonneg _)
              (.of_forall (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t₀)))
            have hcongr : ∫ u in Set.Ioc t₀ 1, ce1Scalar (4 * ((m : ℝ) + 1) + Y u) ∂nnvolume =
                ∫ _u in Set.Ioc t₀ 1, (1 : ℝ) ∂nnvolume := by
              refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
              have hu_icc : u ∈ Set.Icc t₀ 1 := ⟨hu.1.le, hu.2⟩
              have hWu : (1 / 2 : ℝ) ≤ multiWienerCoord 0 u ω := by
                have := (abs_le.mp (hω2 u hu_icc)).1; linarith
              have hYu_lo : (2⁻¹ : ℝ) ^ (m + 1) ≤ Y u := by
                have h1 : (2⁻¹ : ℝ) ^ (m + 1) = ε * (1 / 2) := by
                  dsimp only [ε]; rw [pow_succ]; ring
                have hY_ge : ε * multiWienerCoord 0 u ω ≤ Y u := by
                  rw [hY_eq u]
                  have hint_nn : 0 ≤
                      ∫ r in Set.Ioc 0 u, ce1Scalar (4 * ((m : ℝ) + 1) + Y r) ∂nnvolume :=
                    setIntegral_nonneg measurableSet_Ioc fun r _ ↦ ce1Scalar_nonneg _
                  linarith
                rw [h1]
                exact (mul_le_mul_of_nonneg_left hWu hε_pos.le).trans hY_ge
              exact ce1Scalar_plateau m hYu_lo (hstay u hu_icc)
            have hlen : ∫ _u in Set.Ioc t₀ 1, (1 : ℝ) ∂nnvolume = (h : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, nnvolume_Ioc,
                ENNReal.coe_toReal]
              have hsub_eq : (1 : ℝ≥0) - t₀ = h := by
                simpa [add_tsub_cancel_left] using (congrArg (fun z : ℝ≥0 ↦ z - t₀) ht₀_add).symm
              rw [hsub_eq]
            linarith [hmono, hcongr, hlen]
          have hW1 : (1 / 2 : ℝ) ≤ multiWienerCoord 0 1 ω := by
            have := (abs_le.mp (hω2 1 ⟨ht₀_le, le_rfl⟩)).1; linarith
          rw [hY_eq 1]; nlinarith
        · push Not at hstay
          obtain ⟨s₁, hs₁_mem, hs₁_gt⟩ := hstay
          have hI_mono := setIntegral_mono_set hY_int (.of_forall fun _ ↦ ce1Scalar_nonneg _)
            (.of_forall (Set.Ioc_subset_Ioc_right hs₁_mem.2))
          have h1 := abs_le.mp (hω2 1 ⟨ht₀_le, le_rfl⟩)
          have h2 := abs_le.mp (hω2 s₁ hs₁_mem)
          have hY1_sub : Y 1 - Y s₁ ≥ -ε := by
            rw [hY_eq 1, hY_eq s₁]
            nlinarith
          linarith
      have hnorm : ‖X ε 1 (m, ω) - ce1Init (m, ω)‖ = |Y 1| := by
        rw [norm_fin1_eq_abs]; simp [Y, ce1Init]
      rw [hnorm, sq_abs]
      exact pow_le_pow_left₀ hh_pos.le hY1_ge_h 2
    have hdiff_int : Integrable (fun p : CE1Omega ↦ ‖X ε 1 p - ce1Init p‖ ^ 2) ce1Measure := by
      have hmem : MemLp (fun p : CE1Omega ↦ (X ε 1 p - ce1Init p).ofLp 0) 2 ce1Measure :=
        ((hXε.coord 0).memLp_X 1).sub ((isODESolution_iff.mp ce1_isODESolution_const 0).2.2.2.2.1 1)
      have hrew : (fun p : CE1Omega ↦ ‖X ε 1 p - ce1Init p‖ ^ 2) =
          fun p ↦ ((X ε 1 p - ce1Init p).ofLp 0) ^ 2 := by
        ext p; rw [norm_fin1_eq_abs, sq_abs]
      rw [hrew]; exact hmem.integrable_sq
    let S : Set CE1Omega := ({k} : Set ℕ) ×ˢ E_W
    have hS_meas : MeasurableSet S := (measurableSet_singleton k).prod hE_meas
    calc (2⁻¹ : ℝ) ^ (k + 1) * (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2
        = ce1Measure.real S * (h : ℝ) ^ 2 := by
          dsimp only [S]
          have hprod : ce1Measure.real (({k} : Set ℕ) ×ˢ E_W) =
              geomProb.real ({k} : Set ℕ) * (multiWienerMeasure (Fin 1)).real E_W := by
            simp only [ce1Measure, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
          rw [hprod, geomProb_real_singleton]
      _ = ∫ _p in S, (h : ℝ) ^ 2 ∂ce1Measure := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ p in S, ‖X ε 1 p - ce1Init p‖ ^ 2 ∂ce1Measure := by
          refine setIntegral_mono_ae_restrict (integrableOn_const (by simp))
            hdiff_int.integrableOn ?_
          filter_upwards [ae_restrict_of_ae hpt, ae_restrict_mem hS_meas] with p hp hpS
          exact hp hpS
      _ ≤ ∫ p, ‖X ε 1 p - ce1Init p‖ ^ 2 ∂ce1Measure :=
          setIntegral_le_integral hdiff_int (.of_forall fun _ ↦ sq_nonneg _)
  let c : ℝ := (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2 / 2
  have hc_pos : 0 < c := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (a 1 / c)
  let k : ℕ := max 1 K
  have hbound := (hlower k (le_max_left 1 K)).trans
    (ha ((2⁻¹ : ℝ) ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
  have hscale : (2 : ℝ) ^ k * c ≤ a 1 := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k))
    have hc1 : (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hc2 : (2 : ℝ) ^ (2 * k) * ((2⁻¹ : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm k 2, ← mul_pow]; norm_num
    have hL : (2 : ℝ) ^ (2 * k) *
        ((2⁻¹ : ℝ) ^ (k + 1) * (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2) =
        (2 : ℝ) ^ k * c := by
      dsimp only [c]; rw [two_mul, pow_add, pow_succ]
      calc (2 : ℝ) ^ k * (2 : ℝ) ^ k *
            ((2⁻¹ : ℝ) ^ k * 2⁻¹ * (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2)
          = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ k) *
            (2⁻¹ * (multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2) := by ring
        _ = (2 : ℝ) ^ k * ((multiWienerMeasure (Fin 1)).real E_W * (h : ℝ) ^ 2 / 2) := by
            rw [hc1]; ring
    have hR : (2 : ℝ) ^ (2 * k) * (((2⁻¹ : ℝ) ^ k) ^ 2 * a 1) = a 1 := by
      calc (2 : ℝ) ^ (2 * k) * (((2⁻¹ : ℝ) ^ k) ^ 2 * a 1)
          = ((2 : ℝ) ^ (2 * k) * ((2⁻¹ : ℝ) ^ k) ^ 2) * a 1 := by ring
        _ = a 1 := by rw [hc2, one_mul]
    linarith
  have hk_lt_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hlt : a 1 < (2 : ℝ) ^ k * c :=
    (div_lt_iff₀ hc_pos).mp (hK.trans_le ((Nat.cast_le.mpr (le_max_right 1 K)).trans hk_lt_pow.le))
  linarith

end Theorem43Counterexample

end Papers.arxiv_2211_03839

end
end
