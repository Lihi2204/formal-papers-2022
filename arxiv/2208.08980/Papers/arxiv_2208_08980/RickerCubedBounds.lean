module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.BlockDeterministic
public import Papers.arxiv_2208_08980.Examples

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Analytical Bounds, Derivative Identities, and Interval Helpers for $f_{7/2}^3$

This module establishes the analytical foundation for the third iterate of the Ricker map
$f_{7/2}(x) = x e^{(7/2)(1 - x)}$ used in Example `\label{ex:Ricker3}` of Elena Braverman and
Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy prediction-based
control* (`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».ricker35Deriv`,
  `Papers.«arxiv-2208.08980».hasDerivAt_ricker35Cube`,
  `Papers.«arxiv-2208.08980».ricker35Cube_deriv_eq_mul_div`: exact chain-rule derivative and
  telescoping factored derivative identity for $(f_{7/2})^3$.
* `Papers.«arxiv-2208.08980».strictMonoOn_ricker35`,
  `Papers.«arxiv-2208.08980».strictAntiOn_ricker35`,
  `Papers.«arxiv-2208.08980».strictAntiOn_ricker35_one_sub_mul`: monotonicity of $f_{7/2}$ and of
  $z \mapsto (1 - \frac{7}{2} z) f_{7/2}(z)$ on $[7 / 50, 2 / 7]$.
* `Papers.«arxiv-2208.08980».ricker35_le_max`, `Papers.«arxiv-2208.08980».ricker35Cube_le_max`,
  `Papers.«arxiv-2208.08980».ricker35_two_div_seven_gt_three`,
  `Papers.«arxiv-2208.08980».ricker35Cube_lipschitz`: global value and Lipschitz bounds.
* `Papers.«arxiv-2208.08980».Ricker35PtOrbit`, `Papers.«arxiv-2208.08980».ricker35_exp_iv_pos`,
  `Papers.«arxiv-2208.08980».ricker35_exp_iv_neg`,
  `Papers.«arxiv-2208.08980».ricker35Cube_deriv_ge_case3`,
  `Papers.«arxiv-2208.08980».strictMonoOn_ricker35Cube_sub_of_deriv_gt_one`,
  `Papers.«arxiv-2208.08980».ricker35Cube_sub_le_mul_of_deriv_ge`,
  `Papers.«arxiv-2208.08980».ricker35Cube_deriv_ge_on_one_107`: certified interval-arithmetic,
  mean-value, and local derivative lower-bound helpers.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Exponential Brackets, Ricker Derivative, and Global Bounds -/

/-- Exact derivative $f'_{7/2}(x) = (1 - \frac{7}{2} x) e^{(7/2)(1 - x)}$ of `rickerMap (7 / 2)`. -/
noncomputable def ricker35Deriv (x : ℝ) : ℝ :=
  (1 - 7 / 2 * x) * Real.exp (7 / 2 * (1 - x))

/-- Unapplied definitional unfolding of `ricker35Deriv`. -/
lemma ricker35Deriv_def :
    ricker35Deriv = fun x ↦ (1 - 7 / 2 * x) * Real.exp (7 / 2 * (1 - x)) := by rfl

@[simp, grind =]
lemma ricker35Deriv_apply (x : ℝ) :
    ricker35Deriv x = (1 - 7 / 2 * x) * Real.exp (7 / 2 * (1 - x)) := by rfl

/-- Exact chain-rule derivative of `(rickerMap (7 / 2))^[3]` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_ricker35Cube (x : ℝ) :
    HasDerivAt (rickerMap (7 / 2))^[3]
      (ricker35Deriv ((rickerMap (7 / 2))^[2] x) * ricker35Deriv (rickerMap (7 / 2) x) *
        ricker35Deriv x) x := by
  have h1 : HasDerivAt (rickerMap (7 / 2)) (ricker35Deriv x) x := hasDerivAt_rickerMap (7 / 2) x
  have h2 : HasDerivAt (rickerMap (7 / 2))^[2]
      (ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x) x := by
    have heq : (rickerMap (7 / 2))^[2] = (rickerMap (7 / 2)) ∘ (rickerMap (7 / 2)) := rfl
    rw [heq]
    exact (hasDerivAt_rickerMap (7 / 2) (rickerMap (7 / 2) x)).comp x h1
  have heq3 : (rickerMap (7 / 2))^[3] = (rickerMap (7 / 2)) ∘ (rickerMap (7 / 2))^[2] :=
    funext (Function.iterate_succ_apply' (rickerMap (7 / 2)) 2)
  rw [heq3, mul_assoc]
  exact (hasDerivAt_rickerMap (7 / 2) ((rickerMap (7 / 2))^[2] x)).comp x h2

/-- Telescoping identity expressing $(f_{7/2}^3)'(x)$ as a product of the three linear factors
$1 - \frac{7}{2} f_{7/2}^k(x)$ ($k = 0, 1, 2$) times $f_{7/2}^3(x) / x$ for $x > 0$. -/
theorem ricker35Cube_deriv_eq_mul_div {x : ℝ} (hx : 0 < x) :
    ricker35Deriv ((rickerMap (7 / 2))^[2] x) * ricker35Deriv (rickerMap (7 / 2) x) *
        ricker35Deriv x =
      (1 - 7 / 2 * (rickerMap (7 / 2))^[2] x) * (1 - 7 / 2 * rickerMap (7 / 2) x) *
        (1 - 7 / 2 * x) * ((rickerMap (7 / 2))^[3] x / x) := by
  have hx0 : x ≠ 0 := hx.ne'
  have h1 : rickerMap (7 / 2) x ≠ 0 := (rickerMap_pos (7 / 2) hx).ne'
  have h2 : (rickerMap (7 / 2))^[2] x ≠ 0 := by
    have hp : 0 < (rickerMap (7 / 2))^[2] x := by
      simpa [Function.iterate_succ_apply'] using
        rickerMap_pos (7 / 2) (rickerMap_pos (7 / 2) hx)
    exact hp.ne'
  have hstep : ∀ t : ℝ, t ≠ 0 →
      ricker35Deriv t = (1 - 7 / 2 * t) * (rickerMap (7 / 2) t / t) := fun t ht ↦ by
    rw [ricker35Deriv_apply, rickerMap_apply]
    field_simp [ht]
  have hf2 : rickerMap (7 / 2) (rickerMap (7 / 2) x) = (rickerMap (7 / 2))^[2] x := rfl
  have hf3 : rickerMap (7 / 2) ((rickerMap (7 / 2))^[2] x) = (rickerMap (7 / 2))^[3] x := by
    simp [Function.iterate_succ_apply']
  rw [hstep _ h2, hstep _ h1, hstep _ hx0, hf2, hf3]
  field_simp [hx0, h1, h2]

/-- Continuity of `(rickerMap (7 / 2))^[3]`. -/
theorem continuous_ricker35Cube : Continuous (rickerMap (7 / 2))^[3] :=
  ((continuous_rickerMap (7 / 2)).comp (continuous_rickerMap (7 / 2))).comp
    (continuous_rickerMap (7 / 2))

/-- Positivity of `(rickerMap (7 / 2))^[3] x` for $x > 0$. -/
lemma ricker35Cube_pos {x : ℝ} (hx : 0 < x) : 0 < (rickerMap (7 / 2))^[3] x := by
  simpa [Function.iterate_succ_apply'] using
    rickerMap_pos (7 / 2) (rickerMap_pos (7 / 2) (rickerMap_pos (7 / 2) hx))

/-- Nonnegativity of `(rickerMap (7 / 2))^[3] x` for $x \ge 0$. -/
lemma ricker35Cube_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (rickerMap (7 / 2))^[3] x := by
  simpa [Function.iterate_succ_apply'] using
    rickerMap_nonneg (7 / 2) (rickerMap_nonneg (7 / 2) (rickerMap_nonneg (7 / 2) hx))

/-- Strict monotonicity of `rickerMap (7 / 2)` on $(-\infty, 2 / 7]$. -/
theorem strictMonoOn_ricker35 : StrictMonoOn (rickerMap (7 / 2)) (Set.Iic (2 / 7)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic (2 / 7))
    (continuous_rickerMap (7 / 2)).continuousOn (f' := ricker35Deriv) ?_ ?_
  · intro x _
    exact (hasDerivAt_rickerMap (7 / 2) x).hasDerivWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    exact mul_pos (by linarith [Set.mem_Iio.mp hx]) (Real.exp_pos _)

/-- Strict antitonicity of `rickerMap (7 / 2)` on $[2 / 7, \infty)$. -/
theorem strictAntiOn_ricker35 : StrictAntiOn (rickerMap (7 / 2)) (Set.Ici (2 / 7)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (2 / 7))
    (continuous_rickerMap (7 / 2)).continuousOn (f' := ricker35Deriv) ?_ ?_
  · intro x _
    exact (hasDerivAt_rickerMap (7 / 2) x).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact mul_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.mp hx]) (Real.exp_pos _)

/-- Strict antitonicity of $z \mapsto (1 - \frac{7}{2} z) f_{7/2}(z)$ on $[7 / 50, 2 / 7]$. -/
theorem strictAntiOn_ricker35_one_sub_mul :
    StrictAntiOn (fun z : ℝ ↦ (1 - 7 / 2 * z) * rickerMap (7 / 2) z)
      (Set.Icc (7 / 50 : ℝ) (2 / 7)) := by
  have hcont : Continuous (fun z : ℝ ↦ (1 - 7 / 2 * z) * rickerMap (7 / 2) z) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).mul (continuous_rickerMap (7 / 2))
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont.continuousOn
    (f' := fun z ↦ (1 - 21 / 2 * z + 49 / 4 * z ^ 2) * Real.exp (7 / 2 * (1 - z))) ?_ ?_
  · intro z _
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 7 / 2 * t) (-7 / 2) z := by
      have h0 := (hasDerivAt_const z (1 : ℝ)).fun_sub ((hasDerivAt_id' z).const_mul (7 / 2 : ℝ))
      convert h0 using 1
      ring
    have hmul := hlin.fun_mul (hasDerivAt_rickerMap (7 / 2) z)
    convert hmul.hasDerivWithinAt using 1
    rw [rickerMap_apply]
    ring
  · intro z hz
    rw [interior_Icc] at hz
    have hquad : 1 - 21 / 2 * z + 49 / 4 * z ^ 2 < 0 := by
      nlinarith [hz.1, hz.2]
    exact mul_neg_of_neg_of_pos hquad (Real.exp_pos _)

private lemma exp_quarter_mem_Icc :
    Real.exp (1 / 4) ∈ Set.Icc (128402541 / 100000000 : ℝ) (128402542 / 100000000) := by
  have hexp : Real.exp (1 / 4 : ℝ) = Real.exp (1 / 16 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hlo16 : (1064494458 / 1000000000 : ℝ) ≤ Real.exp (1 / 16) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) 6
    have hnum : (1064494458 / 1000000000 : ℝ) ≤
        ∑ i ∈ Finset.range 6, (1 / 16 : ℝ) ^ i / i.factorial := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hhi16 : Real.exp (1 / 16) ≤ (1064494459 / 1000000000 : ℝ) := by
    have hbd := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) ≤ 1)
      (n := 6) (by omega)
    have hnum : ∑ m ∈ Finset.range 6, (1 / 16 : ℝ) ^ m / m.factorial +
        (1 / 16 : ℝ) ^ 6 * (↑(6 : ℕ) + 1) / (↑(Nat.factorial 6) * ↑(6 : ℕ)) ≤
        (1064494459 / 1000000000 : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  rw [hexp]
  constructor
  · have hpow : (1064494458 / 1000000000 : ℝ) ^ 4 ≤ Real.exp (1 / 16) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hlo16 4
    have hnum : (128402541 / 100000000 : ℝ) ≤ (1064494458 / 1000000000 : ℝ) ^ 4 := by norm_num
    linarith
  · have hpow : Real.exp (1 / 16) ^ 4 ≤ (1064494459 / 1000000000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hhi16 4
    have hnum : (1064494459 / 1000000000 : ℝ) ^ 4 ≤ (128402542 / 100000000 : ℝ) := by norm_num
    linarith

private lemma exp_neg_quarter_mem_Icc :
    Real.exp (-1 / 4) ∈ Set.Icc (77880078 / 100000000 : ℝ) (77880079 / 100000000) := by
  have hq := exp_quarter_mem_Icc
  rw [show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.exp_neg]
  constructor
  · rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact le_trans hq.2 (by norm_num)
  · rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) hq.1

private lemma exp_Icc_of_base {q b_lo b_hi t_lo t_hi a b δ_lo δ_hi : ℝ} (m : ℕ)
    (hb0 : 0 ≤ b_lo) (hbq : Real.exp q ∈ Set.Icc b_lo b_hi)
    (ht_lo : t_lo = (m : ℝ) * q + δ_lo) (ht_hi : t_hi = (m : ℝ) * q + δ_hi)
    (hδ0 : 0 ≤ δ_lo) (hδ_le : δ_lo ≤ δ_hi) (hδ1 : δ_hi ≤ 1 / 2)
    (ha : a ≤ b_lo ^ m * (∑ i ∈ Finset.range 5, δ_lo ^ i / i.factorial))
    (hb : b_hi ^ m * (∑ i ∈ Finset.range 5, δ_hi ^ i / i.factorial + δ_hi ^ 5 / 100) ≤ b) :
    a ≤ Real.exp t_lo ∧ Real.exp t_hi ≤ b := by
  have hδ_hi_nn : 0 ≤ δ_hi := le_trans hδ0 hδ_le
  constructor
  · rw [ht_lo, Real.exp_add, Real.exp_nat_mul]
    have hp := pow_le_pow_left₀ hb0 hbq.1 m
    have hs := Real.sum_le_exp_of_nonneg hδ0 5
    have hmul := mul_le_mul hp hs
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (pow_nonneg hδ0 i) (Nat.cast_nonneg _))
      (pow_nonneg (Real.exp_pos _).le m)
    linarith
  · rw [ht_hi, Real.exp_add, Real.exp_nat_mul]
    have hp := pow_le_pow_left₀ (Real.exp_pos _).le hbq.2 m
    have hs : Real.exp δ_hi ≤ ∑ i ∈ Finset.range 5, δ_hi ^ i / i.factorial + δ_hi ^ 5 / 100 := by
      have hbd := Real.exp_bound' hδ_hi_nn (by linarith) (n := 5) (by omega)
      have hconst : δ_hi ^ 5 * (↑(5 : ℕ) + 1) / (↑(Nat.factorial 5) * ↑(5 : ℕ)) =
          δ_hi ^ 5 / 100 := by norm_num [Nat.factorial]; ring
      rwa [hconst] at hbd
    have hmul := mul_le_mul hp hs (Real.exp_pos _).le
      (pow_nonneg (le_trans hb0 (le_trans hbq.1 hbq.2)) m)
    linarith

private lemma exp_Icc_pos {t_lo t_hi a b δ_lo δ_hi : ℝ} (m : ℕ)
    (ht_lo : t_lo = (m : ℝ) * (1 / 4) + δ_lo) (ht_hi : t_hi = (m : ℝ) * (1 / 4) + δ_hi)
    (hδ0 : 0 ≤ δ_lo) (hδ_le : δ_lo ≤ δ_hi) (hδ1 : δ_hi ≤ 1 / 2)
    (ha : a ≤ (128402541 / 100000000 : ℝ) ^ m *
      (∑ i ∈ Finset.range 5, δ_lo ^ i / i.factorial))
    (hb : (128402542 / 100000000 : ℝ) ^ m *
      (∑ i ∈ Finset.range 5, δ_hi ^ i / i.factorial + δ_hi ^ 5 / 100) ≤ b) :
    a ≤ Real.exp t_lo ∧ Real.exp t_hi ≤ b :=
  exp_Icc_of_base m (by norm_num) exp_quarter_mem_Icc ht_lo ht_hi hδ0 hδ_le hδ1 ha hb

private lemma exp_Icc_neg {t_lo t_hi a b δ_lo δ_hi : ℝ} (m : ℕ)
    (ht_lo : t_lo = (m : ℝ) * (-1 / 4) + δ_lo) (ht_hi : t_hi = (m : ℝ) * (-1 / 4) + δ_hi)
    (hδ0 : 0 ≤ δ_lo) (hδ_le : δ_lo ≤ δ_hi) (hδ1 : δ_hi ≤ 1 / 2)
    (ha : a ≤ (77880078 / 100000000 : ℝ) ^ m *
      (∑ i ∈ Finset.range 5, δ_lo ^ i / i.factorial))
    (hb : (77880079 / 100000000 : ℝ) ^ m *
      (∑ i ∈ Finset.range 5, δ_hi ^ i / i.factorial + δ_hi ^ 5 / 100) ≤ b) :
    a ≤ Real.exp t_lo ∧ Real.exp t_hi ≤ b :=
  exp_Icc_of_base m (by norm_num) exp_neg_quarter_mem_Icc ht_lo ht_hi hδ0 hδ_le hδ1 ha hb

/-- Global upper bound `rickerMap (7 / 2) x ≤ 3481 / 1000` for every $x \in \mathbb{R}$. -/
theorem ricker35_le_max (x : ℝ) : rickerMap (7 / 2) x ≤ 3481 / 1000 := by
  have hmax : rickerMap (7 / 2) x ≤ Real.exp (7 / 2 - 1) / (7 / 2) :=
    rickerMap_le_max (by norm_num) x
  have hexp : Real.exp (5 / 2 : ℝ) ≤ 12183 / 1000 :=
    (exp_Icc_pos (t_lo := 5 / 2) (t_hi := 5 / 2) (a := 0) (b := 12183 / 1000) 10
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
      (by positivity) (by norm_num [Finset.sum_range_succ, Nat.factorial])).2
  have h52 : (7 / 2 - 1 : ℝ) = 5 / 2 := by norm_num
  rw [h52] at hmax
  linarith

/-- Global upper bound `(rickerMap (7 / 2))^[3] x ≤ 3481 / 1000` for every $x \in \mathbb{R}$. -/
theorem ricker35Cube_le_max (x : ℝ) : (rickerMap (7 / 2))^[3] x ≤ 3481 / 1000 := by
  simpa [Function.iterate_succ_apply'] using ricker35_le_max ((rickerMap (7 / 2))^[2] x)

/-- Lower bound `3 < rickerMap (7 / 2) (2 / 7)` on the peak of $f_{7/2}$. -/
theorem ricker35_two_div_seven_gt_three : (3 : ℝ) < rickerMap (7 / 2) (2 / 7) := by
  rw [rickerMap_apply]
  have hexp : (12 : ℝ) ≤ Real.exp (5 / 2 : ℝ) :=
    (exp_Icc_pos (t_lo := 5 / 2) (t_hi := 5 / 2) (a := 12) (b := 13) 10
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (by norm_num [Finset.sum_range_succ, Nat.factorial])).1
  have h52 : (7 / 2 * (1 - 2 / 7) : ℝ) = 5 / 2 := by norm_num
  rw [h52]
  linarith

private lemma exp_seven_halves_le : Real.exp (7 / 2 : ℝ) ≤ 34 :=
  (exp_Icc_pos (t_lo := 7 / 2) (t_hi := 7 / 2) (a := 0) (b := 34) 14
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num)
    (by positivity) (by norm_num [Finset.sum_range_succ, Nat.factorial])).2

/-- Global derivative bound $|f'_{7/2}(x)| \le 34$ for every $x \ge 0$. -/
theorem ricker35Deriv_abs_le {x : ℝ} (hx : 0 ≤ x) : |ricker35Deriv x| ≤ 34 := by
  rw [ricker35Deriv_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt x (2 / 7) with hle | hgt
  · have h1 : |1 - 7 / 2 * x| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : Real.exp (7 / 2 * (1 - x)) ≤ 34 := by
      have harg : 7 / 2 * (1 - x) ≤ 7 / 2 := by linarith
      exact le_trans (Real.exp_le_exp.mpr harg) exp_seven_halves_le
    calc |1 - 7 / 2 * x| * Real.exp (7 / 2 * (1 - x))
        ≤ 1 * 34 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 34 := one_mul 34
  · have hlin : 0 ≤ 7 / 2 * x - 1 := by linarith
    have habs : |1 - 7 / 2 * x| = 7 / 2 * x - 1 := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hexp_lin : 7 / 2 * x - 1 ≤ Real.exp (7 / 2 * x - 2) := by
      linarith [Real.add_one_le_exp (7 / 2 * x - 2)]
    have hmul : (7 / 2 * x - 1) * Real.exp (7 / 2 * (1 - x)) ≤
        Real.exp (7 / 2 * x - 2) * Real.exp (7 / 2 * (1 - x)) :=
      mul_le_mul_of_nonneg_right hexp_lin (Real.exp_pos _).le
    rw [← Real.exp_add, show (7 / 2 * x - 2) + 7 / 2 * (1 - x) = 3 / 2 by ring] at hmul
    have h32 : Real.exp (3 / 2 : ℝ) ≤ 34 :=
      le_trans (Real.exp_le_exp.mpr (by norm_num)) exp_seven_halves_le
    rw [habs]; linarith

/-- Global Lipschitz bound `|(rickerMap (7 / 2))^[3] x - (rickerMap (7 / 2))^[3] y| ≤
50000 * |x - y|` for all $x, y \ge 0$. -/
theorem ricker35Cube_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |(rickerMap (7 / 2))^[3] x - (rickerMap (7 / 2))^[3] y| ≤ 50000 * |x - y| := by
  have hderiv : ∀ z : ℝ, 0 ≤ z →
      |ricker35Deriv ((rickerMap (7 / 2))^[2] z) * ricker35Deriv (rickerMap (7 / 2) z) *
        ricker35Deriv z| ≤ 50000 := fun z hz ↦ by
    have hz1 : 0 ≤ rickerMap (7 / 2) z := rickerMap_nonneg (7 / 2) hz
    have hz2 : 0 ≤ (rickerMap (7 / 2))^[2] z := by
      simpa [Function.iterate_succ_apply'] using rickerMap_nonneg (7 / 2) hz1
    have ha := ricker35Deriv_abs_le hz
    have hb := ricker35Deriv_abs_le hz1
    have hc := ricker35Deriv_abs_le hz2
    rw [abs_mul, abs_mul]
    have hmul : |ricker35Deriv ((rickerMap (7 / 2))^[2] z)| *
        |ricker35Deriv (rickerMap (7 / 2) z)| * |ricker35Deriv z| ≤ 34 * 34 * 34 := by
      exact mul_le_mul (mul_le_mul hc hb (abs_nonneg _) (by norm_num)) ha (abs_nonneg _)
        (by norm_num)
    linarith
  have hmvt : ∀ u v : ℝ, 0 ≤ u → u < v →
      |(rickerMap (7 / 2))^[3] v - (rickerMap (7 / 2))^[3] u| ≤ 50000 * (v - u) := by
    intro u v hu huv
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (rickerMap (7 / 2))^[3]
      (fun w ↦ ricker35Deriv ((rickerMap (7 / 2))^[2] w) * ricker35Deriv (rickerMap (7 / 2) w) *
        ricker35Deriv w)
      huv continuous_ricker35Cube.continuousOn (fun w _ ↦ hasDerivAt_ricker35Cube w)
    have hcd : |ricker35Deriv ((rickerMap (7 / 2))^[2] c) * ricker35Deriv (rickerMap (7 / 2) c) *
        ricker35Deriv c| ≤ 50000 := hderiv c (le_trans hu hc.1.le)
    rw [hslope, abs_div, abs_of_pos (sub_pos.mpr huv), div_le_iff₀ (sub_pos.mpr huv)] at hcd
    exact hcd
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [abs_sub_comm ((rickerMap (7 / 2))^[3] x), abs_sub_comm x y, abs_of_pos (sub_pos.mpr hlt)]
    exact hmvt x y hx hlt
  · simp
  · rw [abs_of_pos (sub_pos.mpr hgt)]
    exact hmvt y x hy hgt

/-! ### 2. Interval Arithmetic, MVT Partition Helpers, and `[1, 107/100]` Bound -/

private def mulLo (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  min (min (a₁ * b₁) (a₁ * b₂)) (min (a₂ * b₁) (a₂ * b₂))

private def mulHi (a₁ a₂ b₁ b₂ : ℝ) : ℝ :=
  max (max (a₁ * b₁) (a₁ * b₂)) (max (a₂ * b₁) (a₂ * b₂))

private lemma mul_mem_Icc {x y a₁ a₂ b₁ b₂ : ℝ} (hx : x ∈ Set.Icc a₁ a₂)
    (hy : y ∈ Set.Icc b₁ b₂) :
    x * y ∈ Set.Icc (mulLo a₁ a₂ b₁ b₂) (mulHi a₁ a₂ b₁ b₂) := by
  have hrow : ∀ c : ℝ, min (c * b₁) (c * b₂) ≤ c * y ∧ c * y ≤ max (c * b₁) (c * b₂) := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 hc),
        le_trans (mul_le_mul_of_nonneg_left hy.2 hc) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 hc),
        le_trans (mul_le_mul_of_nonpos_left hy.1 hc) (le_max_left _ _)⟩
  have hcol : min (a₁ * y) (a₂ * y) ≤ x * y ∧ x * y ≤ max (a₁ * y) (a₂ * y) := by
    rcases le_total 0 y with hy0 | hy0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 hy0),
        le_trans (mul_le_mul_of_nonneg_right hx.2 hy0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 hy0),
        le_trans (mul_le_mul_of_nonpos_right hx.1 hy0) (le_max_left _ _)⟩
  refine ⟨?_, ?_⟩
  · exact le_trans (min_le_min (hrow a₁).1 (hrow a₂).1) hcol.1
  · exact le_trans hcol.2 (max_le_max (hrow a₁).2 (hrow a₂).2)

/-- Certified three-step orbit enclosure for `rickerMap (7 / 2)` starting at `a`. -/
def Ricker35PtOrbit (a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ : ℝ) : Prop :=
  Real.exp (7 / 2 * (1 - a)) ∈ Set.Icc ea₁ ea₂ ∧
  rickerMap (7 / 2) a ∈ Set.Icc y₁ y₂ ∧
  ey₁ ≤ Real.exp (7 / 2 * (1 - y₂)) ∧ Real.exp (7 / 2 * (1 - y₁)) ≤ ey₂ ∧
  (rickerMap (7 / 2))^[2] a ∈ Set.Icc z₁ z₂ ∧
  ez₁ ≤ Real.exp (7 / 2 * (1 - z₂)) ∧ Real.exp (7 / 2 * (1 - z₁)) ≤ ez₂

/-- Definitional unfolding of `Ricker35PtOrbit`. -/
lemma ricker35PtOrbit_def (a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ : ℝ) :
    Ricker35PtOrbit a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ =
      (Real.exp (7 / 2 * (1 - a)) ∈ Set.Icc ea₁ ea₂ ∧
      rickerMap (7 / 2) a ∈ Set.Icc y₁ y₂ ∧
      ey₁ ≤ Real.exp (7 / 2 * (1 - y₂)) ∧ Real.exp (7 / 2 * (1 - y₁)) ≤ ey₂ ∧
      (rickerMap (7 / 2))^[2] a ∈ Set.Icc z₁ z₂ ∧
      ez₁ ≤ Real.exp (7 / 2 * (1 - z₂)) ∧ Real.exp (7 / 2 * (1 - z₁)) ≤ ez₂) := by rfl

/-- Enclosure of `rickerMap (7 / 2) x` from a bracket on `Real.exp (7 / 2 * (1 - x))`. -/
lemma ricker35_mem_of_exp {x e₁ e₂ : ℝ} (hx0 : 0 ≤ x)
    (he : Real.exp (7 / 2 * (1 - x)) ∈ Set.Icc e₁ e₂) :
    rickerMap (7 / 2) x ∈ Set.Icc (x * e₁) (x * e₂) := by
  rw [rickerMap_apply]
  exact ⟨mul_le_mul_of_nonneg_left he.1 hx0, mul_le_mul_of_nonneg_left he.2 hx0⟩

private lemma ricker35_Icc_mem_of_le {a b ea₁ eb₂ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 2 / 7) (hea : ea₁ ≤ Real.exp (7 / 2 * (1 - a)))
    (heb : Real.exp (7 / 2 * (1 - b)) ≤ eb₂) :
    ∀ x ∈ Set.Icc a b, rickerMap (7 / 2) x ∈ Set.Icc (a * ea₁) (b * eb₂) := fun x hx ↦ by
  have h1 := strictMonoOn_ricker35.monotoneOn (le_trans hab hb) (le_trans hx.2 hb) hx.1
  have h2 := strictMonoOn_ricker35.monotoneOn (le_trans hx.2 hb) hb hx.2
  simp only [rickerMap_apply] at h1 h2
  rw [Set.mem_Icc, rickerMap_apply]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left hea ha0) h1,
    le_trans h2 (mul_le_mul_of_nonneg_left heb (le_trans ha0 hab))⟩

private lemma ricker35_Icc_mem_of_ge {a b eb₁ ea₂ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (ha : 2 / 7 ≤ a) (heb : eb₁ ≤ Real.exp (7 / 2 * (1 - b)))
    (hea : Real.exp (7 / 2 * (1 - a)) ≤ ea₂) :
    ∀ x ∈ Set.Icc a b, rickerMap (7 / 2) x ∈ Set.Icc (b * eb₁) (a * ea₂) := fun x hx ↦ by
  have h1 := strictAntiOn_ricker35.antitoneOn (le_trans ha hx.1) (le_trans ha hab) hx.2
  have h2 := strictAntiOn_ricker35.antitoneOn ha (le_trans ha hx.1) hx.1
  simp only [rickerMap_apply] at h1 h2
  rw [Set.mem_Icc, rickerMap_apply]
  exact ⟨le_trans (mul_le_mul_of_nonneg_left heb (le_trans ha0 hab)) h1,
    le_trans h2 (mul_le_mul_of_nonneg_left hea ha0)⟩

private lemma mk_ptOrbit {a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ : ℝ}
    (ha0 : 0 ≤ a) (hea : Real.exp (7 / 2 * (1 - a)) ∈ Set.Icc ea₁ ea₂)
    (hy1 : y₁ ≤ a * ea₁) (hy2 : a * ea₂ ≤ y₂) (hy_nn : 0 ≤ y₁) (hy_le : y₁ ≤ y₂)
    (hy_side : y₂ ≤ 2 / 7 ∨ 2 / 7 ≤ y₁) (hey0 : 0 ≤ ey₁)
    (hey : ey₁ ≤ Real.exp (7 / 2 * (1 - y₂)) ∧ Real.exp (7 / 2 * (1 - y₁)) ≤ ey₂)
    (hz1 : z₁ ≤ y₁ * ey₁) (hz2 : y₂ * ey₂ ≤ z₂)
    (hez : ez₁ ≤ Real.exp (7 / 2 * (1 - z₂)) ∧ Real.exp (7 / 2 * (1 - z₁)) ≤ ez₂) :
    Ricker35PtOrbit a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ := by
  have hfa : rickerMap (7 / 2) a ∈ Set.Icc y₁ y₂ := by
    have hf := ricker35_mem_of_exp ha0 hea
    exact ⟨le_trans hy1 hf.1, le_trans hf.2 hy2⟩
  have hf2a : (rickerMap (7 / 2))^[2] a ∈ Set.Icc z₁ z₂ := by
    change rickerMap (7 / 2) (rickerMap (7 / 2) a) ∈ Set.Icc z₁ z₂
    rcases hy_side with hyle | hyge
    · have hm := ricker35_Icc_mem_of_le hy_nn hy_le hyle
        (le_trans hey.1 (Real.exp_le_exp.mpr (by linarith)))
        (le_trans (Real.exp_le_exp.mpr (by linarith)) hey.2) _ hfa
      exact ⟨le_trans hz1 hm.1, le_trans hm.2 hz2⟩
    · have hm := ricker35_Icc_mem_of_ge hy_nn hy_le hyge hey.1 hey.2 _ hfa
      have hmin1 : y₁ * ey₁ ≤ y₂ * ey₁ := mul_le_mul_of_nonneg_right hy_le hey0
      have hmax2 : y₁ * ey₂ ≤ y₂ * ey₂ :=
        mul_le_mul_of_nonneg_right hy_le (le_trans (Real.exp_pos _).le hey.2)
      exact ⟨le_trans hz1 (le_trans hmin1 hm.1), le_trans hm.2 (le_trans hmax2 hz2)⟩
  exact ⟨hea, hfa, hey.1, hey.2, hf2a, hez.1, hez.2⟩

/-- Certified rational bracket for `Real.exp (7 / 2 * (1 - x))` on `[x₁, x₂]` with positive base
step `m / 4`. -/
lemma ricker35_exp_iv_pos {x₁ x₂ a b : ℝ} (m : ℕ)
    (h : (x₁ ≤ x₂ ∧ 0 ≤ 7 / 2 * (1 - x₂) - (m : ℝ) * (1 / 4) ∧
        7 / 2 * (1 - x₁) - (m : ℝ) * (1 / 4) ≤ 1 / 2) ∧
      a ≤ (128402541 / 100000000 : ℝ) ^ m *
        (∑ i ∈ Finset.range 5, (7 / 2 * (1 - x₂) - (m : ℝ) * (1 / 4)) ^ i / i.factorial) ∧
      (128402542 / 100000000 : ℝ) ^ m *
        (∑ i ∈ Finset.range 5, (7 / 2 * (1 - x₁) - (m : ℝ) * (1 / 4)) ^ i / i.factorial +
          (7 / 2 * (1 - x₁) - (m : ℝ) * (1 / 4)) ^ 5 / 100) ≤ b) :
    a ≤ Real.exp (7 / 2 * (1 - x₂)) ∧ Real.exp (7 / 2 * (1 - x₁)) ≤ b :=
  exp_Icc_pos m (by ring) (by ring) h.1.2.1 (by linarith [h.1.1]) h.1.2.2 h.2.1 h.2.2

/-- Certified rational bracket for `Real.exp (7 / 2 * (1 - x))` on `[x₁, x₂]` with negative base
step `-m / 4`. -/
lemma ricker35_exp_iv_neg {x₁ x₂ a b : ℝ} (m : ℕ)
    (h : (x₁ ≤ x₂ ∧ 0 ≤ 7 / 2 * (1 - x₂) - (m : ℝ) * (-1 / 4) ∧
        7 / 2 * (1 - x₁) - (m : ℝ) * (-1 / 4) ≤ 1 / 2) ∧
      a ≤ (77880078 / 100000000 : ℝ) ^ m *
        (∑ i ∈ Finset.range 5, (7 / 2 * (1 - x₂) - (m : ℝ) * (-1 / 4)) ^ i / i.factorial) ∧
      (77880079 / 100000000 : ℝ) ^ m *
        (∑ i ∈ Finset.range 5, (7 / 2 * (1 - x₁) - (m : ℝ) * (-1 / 4)) ^ i / i.factorial +
          (7 / 2 * (1 - x₁) - (m : ℝ) * (-1 / 4)) ^ 5 / 100) ≤ b) :
    a ≤ Real.exp (7 / 2 * (1 - x₂)) ∧ Real.exp (7 / 2 * (1 - x₁)) ≤ b :=
  exp_Icc_neg m (by ring) (by ring) h.1.2.1 (by linarith [h.1.1]) h.1.2.2 h.2.1 h.2.2

/-- Constructor for `Ricker35PtOrbit` bundling the rational arithmetic checks into a single
conjunction. -/
lemma mk_ricker35PtOrbit {a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ : ℝ}
    (hea : Real.exp (7 / 2 * (1 - a)) ∈ Set.Icc ea₁ ea₂)
    (hey : ey₁ ≤ Real.exp (7 / 2 * (1 - y₂)) ∧ Real.exp (7 / 2 * (1 - y₁)) ≤ ey₂)
    (hez : ez₁ ≤ Real.exp (7 / 2 * (1 - z₂)) ∧ Real.exp (7 / 2 * (1 - z₁)) ≤ ez₂)
    (hnum : 0 ≤ a ∧ y₁ ≤ a * ea₁ ∧ a * ea₂ ≤ y₂ ∧ 0 ≤ y₁ ∧ y₁ ≤ y₂ ∧
      (y₂ ≤ 2 / 7 ∨ 2 / 7 ≤ y₁) ∧ 0 ≤ ey₁ ∧ z₁ ≤ y₁ * ey₁ ∧ y₂ * ey₂ ≤ z₂) :
    Ricker35PtOrbit a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ :=
  mk_ptOrbit hnum.1 hea hnum.2.1 hnum.2.2.1 hnum.2.2.2.1 hnum.2.2.2.2.1
    hnum.2.2.2.2.2.1 hnum.2.2.2.2.2.2.1 hey hnum.2.2.2.2.2.2.2.1 hnum.2.2.2.2.2.2.2.2 hez

/-- Enclosure of `(rickerMap (7 / 2))^[3] a` extracted from a `Ricker35PtOrbit` certificate. -/
lemma f3_mem_of_ricker35PtOrbit {a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂ : ℝ}
    (hp : Ricker35PtOrbit a ea₁ ea₂ y₁ y₂ ey₁ ey₂ z₁ z₂ ez₁ ez₂)
    (hz0 : 0 ≤ z₁) (hez0 : 0 ≤ ez₁) :
    (rickerMap (7 / 2))^[3] a ∈ Set.Icc (z₁ * ez₁) (z₂ * ez₂) := by
  have hz := hp.2.2.2.2.1
  have hez1 := hp.2.2.2.2.2.1
  have hez2 := hp.2.2.2.2.2.2
  have he : Real.exp (7 / 2 * (1 - (rickerMap (7 / 2))^[2] a)) ∈ Set.Icc ez₁ ez₂ :=
    ⟨le_trans hez1 (Real.exp_le_exp.mpr (by linarith [hz.2])),
      le_trans (Real.exp_le_exp.mpr (by linarith [hz.1])) hez2⟩
  change rickerMap (7 / 2) ((rickerMap (7 / 2))^[2] a) ∈ Set.Icc (z₁ * ez₁) (z₂ * ez₂)
  rw [rickerMap_apply]
  exact ⟨mul_le_mul hz.1 he.1 hez0 (le_trans hz0 hz.1),
    mul_le_mul hz.2 he.2 (Real.exp_pos _).le (le_trans hz0 (le_trans hz.1 hz.2))⟩

private lemma ricker35Deriv_mem_Icc_of {t t₁ t₂ e₁ e₂ d₁ d₂ : ℝ}
    (ht : t ∈ Set.Icc t₁ t₂) (he1 : e₁ ≤ Real.exp (7 / 2 * (1 - t₂)))
    (he2 : Real.exp (7 / 2 * (1 - t₁)) ≤ e₂)
    (h1 : d₁ ≤ (1 - 7 / 2 * t₂) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₂) * e₂ ∧
      d₁ ≤ (1 - 7 / 2 * t₁) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₁) * e₂)
    (h2 : (1 - 7 / 2 * t₂) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₂) * e₂ ≤ d₂ ∧
      (1 - 7 / 2 * t₁) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₁) * e₂ ≤ d₂) :
    ricker35Deriv t ∈ Set.Icc d₁ d₂ := by
  rw [ricker35Deriv_apply]
  have hm := mul_mem_Icc (x := 1 - 7 / 2 * t) (y := Real.exp (7 / 2 * (1 - t)))
    (a₁ := 1 - 7 / 2 * t₂) (a₂ := 1 - 7 / 2 * t₁) (b₁ := e₁) (b₂ := e₂)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
    ⟨le_trans he1 (Real.exp_le_exp.mpr (by linarith [ht.2])),
      le_trans (Real.exp_le_exp.mpr (by linarith [ht.1])) he2⟩
  dsimp only [mulLo, mulHi] at hm
  exact ⟨le_trans (le_min (le_min h1.1 h1.2.1) (le_min h1.2.2.1 h1.2.2.2)) hm.1,
    le_trans hm.2 (max_le (max_le h2.1 h2.2.1) (max_le h2.2.2.1 h2.2.2.2))⟩

private lemma prod3_ge_of_mem_Icc {u v w u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c : ℝ}
    (hu : u ∈ Set.Icc u₁ u₂) (hv : v ∈ Set.Icc v₁ v₂) (hw : w ∈ Set.Icc w₁ w₂)
    (huv1 : uv₁ ≤ u₁ * v₁ ∧ uv₁ ≤ u₁ * v₂ ∧ uv₁ ≤ u₂ * v₁ ∧ uv₁ ≤ u₂ * v₂)
    (huv2 : u₁ * v₁ ≤ uv₂ ∧ u₁ * v₂ ≤ uv₂ ∧ u₂ * v₁ ≤ uv₂ ∧ u₂ * v₂ ≤ uv₂)
    (hc : c ≤ uv₁ * w₁ ∧ c ≤ uv₁ * w₂ ∧ c ≤ uv₂ * w₁ ∧ c ≤ uv₂ * w₂) :
    c ≤ u * v * w := by
  have huv_raw := mul_mem_Icc hu hv
  dsimp only [mulLo, mulHi] at huv_raw
  have huv : u * v ∈ Set.Icc uv₁ uv₂ :=
    ⟨le_trans (le_min (le_min huv1.1 huv1.2.1) (le_min huv1.2.2.1 huv1.2.2.2)) huv_raw.1,
      le_trans huv_raw.2 (max_le (max_le huv2.1 huv2.2.1) (max_le huv2.2.2.1 huv2.2.2.2))⟩
  have h12 := mul_mem_Icc huv hw
  dsimp only [mulLo] at h12
  exact le_trans (le_min (le_min hc.1 hc.2.1) (le_min hc.2.2.1 hc.2.2.2)) h12.1

/-- Corner-inequality certificate enclosing `ricker35Deriv` on `[t₁, t₂]` inside `[d₁, d₂]`. -/
def Ricker35BoxIcc (t₁ t₂ e₁ e₂ d₁ d₂ : ℝ) : Prop :=
  (d₁ ≤ (1 - 7 / 2 * t₂) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₂) * e₂ ∧
    d₁ ≤ (1 - 7 / 2 * t₁) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₁) * e₂) ∧
  ((1 - 7 / 2 * t₂) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₂) * e₂ ≤ d₂ ∧
    (1 - 7 / 2 * t₁) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₁) * e₂ ≤ d₂)

/-- Definitional unfolding of `Ricker35BoxIcc`. -/
lemma ricker35BoxIcc_def (t₁ t₂ e₁ e₂ d₁ d₂ : ℝ) :
    Ricker35BoxIcc t₁ t₂ e₁ e₂ d₁ d₂ =
      ((d₁ ≤ (1 - 7 / 2 * t₂) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₂) * e₂ ∧
        d₁ ≤ (1 - 7 / 2 * t₁) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₁) * e₂) ∧
      ((1 - 7 / 2 * t₂) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₂) * e₂ ≤ d₂ ∧
        (1 - 7 / 2 * t₁) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₁) * e₂ ≤ d₂)) := by rfl

@[simp, grind =]
lemma ricker35BoxIcc_iff {t₁ t₂ e₁ e₂ d₁ d₂ : ℝ} :
    Ricker35BoxIcc t₁ t₂ e₁ e₂ d₁ d₂ ↔
      (d₁ ≤ (1 - 7 / 2 * t₂) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₂) * e₂ ∧
        d₁ ≤ (1 - 7 / 2 * t₁) * e₁ ∧ d₁ ≤ (1 - 7 / 2 * t₁) * e₂) ∧
      ((1 - 7 / 2 * t₂) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₂) * e₂ ≤ d₂ ∧
        (1 - 7 / 2 * t₁) * e₁ ≤ d₂ ∧ (1 - 7 / 2 * t₁) * e₂ ≤ d₂) := by rfl

/-- Corner-inequality certificate lower-bounding a three-factor interval product by `c`. -/
def Ricker35Prod3Lo (u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c : ℝ) : Prop :=
  (uv₁ ≤ u₁ * v₁ ∧ uv₁ ≤ u₁ * v₂ ∧ uv₁ ≤ u₂ * v₁ ∧ uv₁ ≤ u₂ * v₂) ∧
  (u₁ * v₁ ≤ uv₂ ∧ u₁ * v₂ ≤ uv₂ ∧ u₂ * v₁ ≤ uv₂ ∧ u₂ * v₂ ≤ uv₂) ∧
  (c ≤ uv₁ * w₁ ∧ c ≤ uv₁ * w₂ ∧ c ≤ uv₂ * w₁ ∧ c ≤ uv₂ * w₂)

/-- Definitional unfolding of `Ricker35Prod3Lo`. -/
lemma ricker35Prod3Lo_def (u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c : ℝ) :
    Ricker35Prod3Lo u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c =
      ((uv₁ ≤ u₁ * v₁ ∧ uv₁ ≤ u₁ * v₂ ∧ uv₁ ≤ u₂ * v₁ ∧ uv₁ ≤ u₂ * v₂) ∧
      (u₁ * v₁ ≤ uv₂ ∧ u₁ * v₂ ≤ uv₂ ∧ u₂ * v₁ ≤ uv₂ ∧ u₂ * v₂ ≤ uv₂) ∧
      (c ≤ uv₁ * w₁ ∧ c ≤ uv₁ * w₂ ∧ c ≤ uv₂ * w₁ ∧ c ≤ uv₂ * w₂)) := by rfl

@[simp, grind =]
lemma ricker35Prod3Lo_iff {u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c : ℝ} :
    Ricker35Prod3Lo u₁ u₂ v₁ v₂ w₁ w₂ uv₁ uv₂ c ↔
      (uv₁ ≤ u₁ * v₁ ∧ uv₁ ≤ u₁ * v₂ ∧ uv₁ ≤ u₂ * v₁ ∧ uv₁ ≤ u₂ * v₂) ∧
      (u₁ * v₁ ≤ uv₂ ∧ u₁ * v₂ ≤ uv₂ ∧ u₂ * v₁ ≤ uv₂ ∧ u₂ * v₂ ≤ uv₂) ∧
      (c ≤ uv₁ * w₁ ∧ c ≤ uv₁ * w₂ ∧ c ≤ uv₂ * w₁ ∧ c ≤ uv₂ * w₂) := by rfl

/-- Interval lower bound for $(f_{7/2}^3)'$ on `[a, b]` when $2 / 7 \le a$ and $f_{7/2}(a) \le
2 / 7$. -/
lemma ricker35Cube_deriv_ge_case3 {a ea₁ ea₂ ya₁ ya₂ eya₁ eya₂ za₁ za₂ eza₁ eza₂
    b eb₁ eb₂ yb₁ yb₂ eyb₁ eyb₂ zb₁ zb₂ ezb₁ ezb₂
    d2₁ d2₂ d1₁ d1₂ d0₁ d0₂ d21₁ d21₂ c : ℝ}
    (pa : Ricker35PtOrbit a ea₁ ea₂ ya₁ ya₂ eya₁ eya₂ za₁ za₂ eza₁ eza₂)
    (pb : Ricker35PtOrbit b eb₁ eb₂ yb₁ yb₂ eyb₁ eyb₂ zb₁ zb₂ ezb₁ ezb₂)
    (hnum : a ≤ b ∧ 2 / 7 ≤ a ∧ ya₂ ≤ 2 / 7 ∧
      Ricker35BoxIcc a b eb₁ ea₂ d0₁ d0₂ ∧ Ricker35BoxIcc yb₁ ya₂ eya₁ eyb₂ d1₁ d1₂ ∧
      Ricker35BoxIcc zb₁ za₂ eza₁ ezb₂ d2₁ d2₂ ∧
      Ricker35Prod3Lo d2₁ d2₂ d1₁ d1₂ d0₁ d0₂ d21₁ d21₂ c) :
    ∀ x ∈ Set.Icc a b, c ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x := fun x hx ↦ by
  have hfx_b : rickerMap (7 / 2) b ≤ rickerMap (7 / 2) x :=
    strictAntiOn_ricker35.antitoneOn (le_trans hnum.2.1 hx.1) (le_trans hnum.2.1 hnum.1) hx.2
  have hfx_a : rickerMap (7 / 2) x ≤ rickerMap (7 / 2) a :=
    strictAntiOn_ricker35.antitoneOn hnum.2.1 (le_trans hnum.2.1 hx.1) hx.1
  have hfx : rickerMap (7 / 2) x ∈ Set.Icc yb₁ ya₂ :=
    ⟨le_trans pb.2.1.1 hfx_b, le_trans hfx_a pa.2.1.2⟩
  have hfx_le : rickerMap (7 / 2) a ≤ 2 / 7 := le_trans pa.2.1.2 hnum.2.2.1
  have hf2_b : (rickerMap (7 / 2))^[2] b ≤ (rickerMap (7 / 2))^[2] x :=
    strictMonoOn_ricker35.monotoneOn (le_trans (le_trans hfx_b hfx_a) hfx_le)
      (le_trans hfx_a hfx_le) hfx_b
  have hf2_a : (rickerMap (7 / 2))^[2] x ≤ (rickerMap (7 / 2))^[2] a :=
    strictMonoOn_ricker35.monotoneOn (le_trans hfx_a hfx_le) hfx_le hfx_a
  have hf2 : (rickerMap (7 / 2))^[2] x ∈ Set.Icc zb₁ za₂ :=
    ⟨le_trans pb.2.2.2.2.1.1 hf2_b, le_trans hf2_a pa.2.2.2.2.1.2⟩
  exact prod3_ge_of_mem_Icc
    (ricker35Deriv_mem_Icc_of hf2 pa.2.2.2.2.2.1 pb.2.2.2.2.2.2
      hnum.2.2.2.2.2.1.1 hnum.2.2.2.2.2.1.2)
    (ricker35Deriv_mem_Icc_of hfx pa.2.2.1 pb.2.2.2.1 hnum.2.2.2.2.1.1 hnum.2.2.2.2.1.2)
    (ricker35Deriv_mem_Icc_of hx pb.1.1 pa.1.2 hnum.2.2.2.1.1 hnum.2.2.2.1.2)
    hnum.2.2.2.2.2.2.1 hnum.2.2.2.2.2.2.2.1 hnum.2.2.2.2.2.2.2.2

/-- Strict monotonicity of $x \mapsto f_{7/2}^3(x) - x$ on `[a, b]` when $(f_{7/2}^3)' > 1$ on
`[a, b]`. -/
lemma strictMonoOn_ricker35Cube_sub_of_deriv_gt_one {a b : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, 1 < ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x) :
    StrictMonoOn (fun x : ℝ ↦ (rickerMap (7 / 2))^[3] x - x) (Set.Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    (continuous_ricker35Cube.sub continuous_id).continuousOn
    (f' := fun x ↦ ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x - 1) ?_ ?_
  · intro x _
    exact ((hasDerivAt_ricker35Cube x).sub (hasDerivAt_id' x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    linarith [hd x ⟨hx.1.le, hx.2.le⟩]

/-- Mean-value one-sided Lipschitz estimate on `[a, b]` from a lower bound $(f_{7/2}^3)' \ge -L$. -/
lemma ricker35Cube_sub_le_mul_of_deriv_ge {a b L : ℝ}
    (hd : ∀ x ∈ Set.Icc a b, -L ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x)
    {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) (huv : u < v) :
    (rickerMap (7 / 2))^[3] u - (rickerMap (7 / 2))^[3] v ≤ L * (v - u) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (rickerMap (7 / 2))^[3]
    (fun w ↦ ricker35Deriv ((rickerMap (7 / 2))^[2] w) * ricker35Deriv (rickerMap (7 / 2) w) *
      ricker35Deriv w)
    huv continuous_ricker35Cube.continuousOn (fun w _ ↦ hasDerivAt_ricker35Cube w)
  have hcd := hd c ⟨le_trans hu.1 hc.1.le, le_trans hc.2.le hv.2⟩
  rw [hslope, le_div_iff₀ (sub_pos.mpr huv)] at hcd
  linarith

private lemma neg_ricker35Deriv_one_add_le {u : ℝ} (hu : 2 / 7 < 1 + u) :
    0 < -ricker35Deriv (1 + u) ∧ -ricker35Deriv (1 + u) ≤ (5 / 2) * Real.exp (-21 / 10 * u) := by
  rw [ricker35Deriv_apply]
  have hpos_lin : 0 < 5 / 2 + 7 / 2 * u := by linarith
  have hval : -((1 - 7 / 2 * (1 + u)) * Real.exp (7 / 2 * (1 - (1 + u)))) =
      (5 / 2 + 7 / 2 * u) * Real.exp (-7 / 2 * u) := by ring_nf
  rw [hval]
  refine ⟨mul_pos hpos_lin (Real.exp_pos _), ?_⟩
  have hexp : 1 + 7 / 5 * u ≤ Real.exp (7 / 5 * u) := by linarith [Real.add_one_le_exp (7 / 5 * u)]
  have hmul : (5 / 2 + 7 / 2 * u) * Real.exp (-7 / 2 * u) ≤
      ((5 / 2) * Real.exp (7 / 5 * u)) * Real.exp (-7 / 2 * u) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add, show 7 / 5 * u + -7 / 2 * u = -21 / 10 * u by ring] at hmul
  exact hmul

/-- Analytic bound $(f_{7/2}^3)'(x) \ge -125 / 8$ on $[1, 107 / 100]$. -/
theorem ricker35Cube_deriv_ge_on_one_107 {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) (107 / 100)) :
    -125 / 8 ≤ ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
      ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x := by
  set t : ℝ := x - 1
  have ht_mem : t ∈ Set.Icc (0 : ℝ) (7 / 100) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hx_eq : x = 1 + t := by dsimp [t]; ring
  have hfx_le1 : rickerMap (7 / 2) x ≤ 1 := by
    have h := strictAntiOn_ricker35.antitoneOn (Set.mem_Ici.mpr (by norm_num))
      (Set.mem_Ici.mpr (by linarith [hx.1])) hx.1
    simpa using h
  have hfx_ge : 4 / 5 ≤ rickerMap (7 / 2) x := by
    have h1 := strictAntiOn_ricker35.antitoneOn (Set.mem_Ici.mpr (by linarith [hx.1]))
      (Set.mem_Ici.mpr (by norm_num)) hx.2
    have h2 : (107 / 100 : ℝ) * (1 - 7 / 2 * (7 / 100)) ≤ rickerMap (7 / 2) (107 / 100) := by
      rw [rickerMap_apply]
      have hexp : 1 - 7 / 2 * (7 / 100 : ℝ) ≤ Real.exp (7 / 2 * (1 - 107 / 100)) := by
        linarith [Real.add_one_le_exp (7 / 2 * (1 - 107 / 100 : ℝ))]
      exact mul_le_mul_of_nonneg_left hexp (by norm_num)
    linarith
  set s : ℝ := 1 - rickerMap (7 / 2) x
  have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / 5) := ⟨by linarith, by linarith⟩
  have hfx_eq : rickerMap (7 / 2) x = 1 + (-s) := by dsimp [s]; ring
  have hf2_ge : 1 + s ≤ (rickerMap (7 / 2))^[2] x := by
    change 1 + s ≤ rickerMap (7 / 2) (rickerMap (7 / 2) x)
    rw [show rickerMap (7 / 2) x = 1 - s by dsimp [s]; ring, rickerMap_apply,
      show 7 / 2 * (1 - (1 - s)) = 7 / 2 * s by ring]
    have hexp : 1 + 7 / 2 * s ≤ Real.exp (7 / 2 * s) := by
      linarith [Real.add_one_le_exp (7 / 2 * s)]
    have hmul : (1 - s) * (1 + 7 / 2 * s) ≤ (1 - s) * Real.exp (7 / 2 * s) :=
      mul_le_mul_of_nonneg_left hexp (by linarith [hs_mem.2])
    have hquad : 0 ≤ s * (3 / 2 - 7 / 2 * s) :=
      mul_nonneg hs_mem.1 (by linarith [hs_mem.2])
    linarith
  set w : ℝ := (rickerMap (7 / 2))^[2] x - 1
  have hw_ge : s ≤ w := by have hw_eq : w = (rickerMap (7 / 2))^[2] x - 1 := rfl; linarith [hf2_ge]
  have hf2_eq : (rickerMap (7 / 2))^[2] x = 1 + w := by dsimp [w]; ring
  obtain ⟨hd0_pos, hd0_le⟩ := neg_ricker35Deriv_one_add_le (u := t) (by linarith [hx.1, hx_eq])
  obtain ⟨hd1_pos, hd1_le⟩ := neg_ricker35Deriv_one_add_le (u := -s) (by linarith [hfx_ge, hfx_eq])
  obtain ⟨hd2_pos, hd2_le⟩ :=
    neg_ricker35Deriv_one_add_le (u := w) (by linarith [hs_mem.1, hw_ge, hf2_eq])
  rw [← hx_eq] at hd0_pos hd0_le
  rw [← hfx_eq] at hd1_pos hd1_le
  rw [← hf2_eq] at hd2_pos hd2_le
  have hprod : (-ricker35Deriv ((rickerMap (7 / 2))^[2] x)) *
      (-ricker35Deriv (rickerMap (7 / 2) x)) * (-ricker35Deriv x) ≤
      (5 / 2 * Real.exp (-21 / 10 * w)) * (5 / 2 * Real.exp (-21 / 10 * (-s))) *
        (5 / 2 * Real.exp (-21 / 10 * t)) :=
    mul_le_mul (mul_le_mul hd2_le hd1_le hd1_pos.le (by positivity))
      hd0_le hd0_pos.le (by positivity)
  have hrhs : (5 / 2 * Real.exp (-21 / 10 * w)) * (5 / 2 * Real.exp (-21 / 10 * (-s))) *
      (5 / 2 * Real.exp (-21 / 10 * t)) ≤ 125 / 8 := by
    have hexp_sum : Real.exp (-21 / 10 * w) * Real.exp (-21 / 10 * (-s)) *
        Real.exp (-21 / 10 * t) ≤ 1 := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [ht_mem.1, hw_ge])
    have hcoeff : (5 / 2 * Real.exp (-21 / 10 * w)) * (5 / 2 * Real.exp (-21 / 10 * (-s))) *
        (5 / 2 * Real.exp (-21 / 10 * t)) = (125 / 8) *
        (Real.exp (-21 / 10 * w) * Real.exp (-21 / 10 * (-s)) * Real.exp (-21 / 10 * t)) := by
      ring
    rw [hcoeff]
    linarith
  linarith [show (-ricker35Deriv ((rickerMap (7 / 2))^[2] x)) *
      (-ricker35Deriv (rickerMap (7 / 2) x)) * (-ricker35Deriv x) =
      -(ricker35Deriv ((rickerMap (7 / 2))^[2] x) *
        ricker35Deriv (rickerMap (7 / 2) x) * ricker35Deriv x) by ring]

end Papers.arxiv_2208_08980
