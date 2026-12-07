module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akanksha Saxena, J. P. Jaiswal, K. R.
   Pardasani, "Convergence Criteria of a Three Step Scheme under generalized Lipschitz Condition
   in Banach Spaces", arXiv:2203.00240 (v1), https://arxiv.org/abs/2203.00240. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2203_00240.Defs
public import Papers.arxiv_2203_00240.RayAverage
public import Papers.arxiv_2203_00240.SpecialKappa
public import Papers.arxiv_2203_00240.WeakAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Oscillatory Counterexample and Non-Affine Special-$\kappa$ Witnesses

This module formalizes Example 6.3 from
`arXiv:2203.00240v1` under standard Lean axioms, together with concrete non-affine witnesses
instantiating the special-$\kappa$ corollaries of Section 5.

## Main declarations

* `Papers.arxiv_2203_00240.example63Integrand`, `Papers.arxiv_2203_00240.example63Op`,
  `Papers.arxiv_2203_00240.isAverageCenterLipschitz_example63Op`,
  `Papers.arxiv_2203_00240.example63_centerOrderFactor_eq`,
  `Papers.arxiv_2203_00240.example63_convergence_ball_sixth`,
  `Papers.arxiv_2203_00240.not_isRayAverageLipschitz_example63Op`,
  `Papers.arxiv_2203_00240.not_isLiteralAverageRadiusLipschitz_example63Op`: the oscillatory
  integral operator $\int_0^x (1 + 2 s \sin(\pi / s))\,ds$ on $\mathbb{R}$, fifth-order local
  convergence on $B(0, 1/6)$ via center $\kappa_0$-average alone, and the impossibility of any
  interval-integrable radius $\kappa$-average function on $B(0, r)$ for any $r > 0$.
* `Papers.arxiv_2203_00240.holderExampleOp`,
  `Papers.arxiv_2203_00240.holderExampleOp_witness_corollary_5_1`,
  `Papers.arxiv_2203_00240.holderExampleOp_witness_corollary_5_2`,
  `Papers.arxiv_2203_00240.wangExampleOp`,
  `Papers.arxiv_2203_00240.wangExampleOp_witness_corollary_5_3`: non-affine $C^{1,1/2}$ and
  quadratic witnesses instantiating `corollary_5_1_repaired`, `corollary_5_2` (at order $11/4$),
  and `corollary_5_3`.

## Source correspondence

* Example 6.3 (`main.tex` lines 921–954) $\leftrightarrow$
  `example63Integrand`, `example63Op`, `example63_centerOrderFactor_eq`,
  `example63_convergence_ball_sixth` (instantiating `theorem_5_2_linear` and `theorem_5_2_order`),
  `not_isRayAverageLipschitz_example63Op`,
  `not_isLiteralAverageRadiusLipschitz_example63Op`.
* Non-degenerate witnesses for Section 5 special-$\kappa$ corollaries $\leftrightarrow$
  `holderExampleOp`,
  `holderExampleOp_witness_corollary_5_1`, `holderExampleOp_witness_corollary_5_2`,
  `wangExampleOp`, `wangExampleOp_witness_corollary_5_3`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter

namespace Papers.arxiv_2203_00240

/-! ### Oscillatory Integral Operator: Center Convergence vs. Radius Impossibility -/

section Example63

/-- Continuous oscillatory integrand $s \mapsto 1 + 2 s \sin(\pi / s)$ (extended by $1$ at
$s = 0$). -/
@[expose] noncomputable def example63Integrand (s : ℝ) : ℝ :=
  if s = 0 then 1 else 1 + 2 * s * Real.sin (Real.pi / s)

theorem example63Integrand_def (s : ℝ) :
    example63Integrand s = if s = 0 then 1 else 1 + 2 * s * Real.sin (Real.pi / s) := rfl

@[simp, grind =]
theorem example63Integrand_zero : example63Integrand 0 = 1 := by
  simp [example63Integrand]

theorem example63Integrand_of_ne_zero {s : ℝ} (hs : s ≠ 0) :
    example63Integrand s = 1 + 2 * s * Real.sin (Real.pi / s) := by
  simp [example63Integrand, hs]

private lemma abs_example63Integrand_sub_one_le (s : ℝ) :
    |example63Integrand s - 1| ≤ 2 * |s| := by
  rw [example63Integrand_def]
  split_ifs with hs
  · simp [hs]
  · rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- `example63Integrand` is continuous everywhere on $\mathbb{R}$. -/
theorem continuous_example63Integrand : Continuous example63Integrand := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun {s} hs ↦ ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs] at hs
    rw [dist_eq_norm, example63Integrand_zero, Real.norm_eq_abs]
    linarith [abs_example63Integrand_sub_one_le s]
  · have hEq : example63Integrand =ᶠ[nhds x] fun s ↦ 1 + 2 * s * Real.sin (Real.pi / s) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with s hs
      exact example63Integrand_of_ne_zero hs
    refine ContinuousAt.congr ?_ hEq.symm
    exact continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul
      (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id hx)))

/-- Oscillatory integral operator $G(x) = \int_0^x (1 + 2 s \sin(\pi / s))\,ds$ on $\mathbb{R}$. -/
@[expose] noncomputable def example63Op (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, example63Integrand s

theorem example63Op_def (x : ℝ) :
    example63Op x = ∫ s in (0 : ℝ)..x, example63Integrand s := rfl

@[simp, grind =]
theorem example63Op_zero : example63Op 0 = 0 :=
  intervalIntegral.integral_same

/-- `example63Op` has derivative `example63Integrand x` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_example63Op (x : ℝ) :
    HasDerivAt example63Op (example63Integrand x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right
    (continuous_example63Integrand.intervalIntegrable 0 x)
    (continuous_example63Integrand.stronglyMeasurableAtFilter volume (nhds x))
    continuous_example63Integrand.continuousAt).hasDerivAt

@[simp]
theorem fderiv_example63Op (x : ℝ) :
    fderiv ℝ example63Op x = example63Integrand x • ContinuousLinearMap.id ℝ ℝ := by
  rw [(hasDerivAt_example63Op x).hasFDerivAt.fderiv]
  ext
  simp

/-- The Fréchet derivative of `example63Op` is continuous on $\mathbb{R}$. -/
theorem continuous_fderiv_example63Op : Continuous (fderiv ℝ example63Op) := by
  rw [funext fderiv_example63Op]
  exact continuous_example63Integrand.smul continuous_const

theorem fderiv_example63Op_zero : fderiv ℝ example63Op 0 = ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_example63Op, example63Integrand_zero, one_smul]

/-- `fderiv ℝ example63Op 0` is invertible as a continuous linear map. -/
theorem isInvertible_fderiv_example63Op_zero : (fderiv ℝ example63Op 0).IsInvertible := by
  rw [fderiv_example63Op_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

/-- The inverse of `fderiv ℝ example63Op 0` is the identity operator. -/
theorem inverse_fderiv_example63Op_zero :
    (fderiv ℝ example63Op 0).inverse = ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_example63Op_zero]
  exact ContinuousLinearMap.inverse_id

/-- For every $\delta > 0$, `example63Op` satisfies `IsAverageCenterLipschitz` on $B(0, \delta)$
with constant center function $\kappa_0 \equiv 1$. -/
theorem isAverageCenterLipschitz_example63Op {δ : ℝ} (hδ : 0 < δ) :
    IsAverageCenterLipschitz example63Op 0 δ (fun _ ↦ 1) := by
  have _ := hδ
  rw [isAverageCenterLipschitz_iff]
  intro x _
  rw [inverse_fderiv_example63Op_zero, ContinuousLinearMap.id_comp, fderiv_example63Op,
    fderiv_example63Op_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    radialDist_def, sub_zero, Real.norm_eq_abs]
  have hclm : example63Integrand x • ContinuousLinearMap.id ℝ ℝ - ContinuousLinearMap.id ℝ ℝ =
      (example63Integrand x - 1) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  exact abs_example63Integrand_sub_one_le x

/-- Exact closed form of the center order factor $F$ for `example63Op` with $\kappa_0 \equiv 1$:
$F = \frac{16 |x_0|^4 (2 |x_0| + 2 |y_0|)}{(1 - 2 |x_0|)^3 |y_0| |z_0|}$. -/
theorem example63_centerOrderFactor_eq (x₀ : ℝ) :
    let y₀ := newtonTraubY example63Op x₀
    let z₀ := newtonTraubZ example63Op x₀
    centerOrderFactor example63Op 0 (fun _ ↦ 1) x₀ =
      16 * |x₀| ^ 4 * (2 * |x₀| + 2 * |y₀|) / ((1 - 2 * |x₀|) ^ 3 * |y₀| * |z₀|) := by
  dsimp only
  rw [centerOrderFactor_def, centerRateQ1_def, centerRateQ2_def]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, radialDist_def,
    Real.norm_eq_abs]
  field_simp
  ring

/-- Local convergence of the three-step Newton–Traub iteration for `example63Op` on
$B(0, 1/6)$ instantiating both `theorem_5_2_linear` and `theorem_5_2_order` ($a = 1$):
$y_0 = 0 \lor z_0 = 0$ gives exact one-step convergence, when $x_0, y_0, z_0 \ne 0$ the guarded
`centerOrderFactor` bound $|x_t| \le F^{5^t - 1}|x_0|$ holds (with $F \ge 1$), and a genuine
contracting fifth-order bound $|x_t| \le E^{5^t - 1}|x_0|$ holds with $0 \le E < 1$. -/
theorem example63_convergence_ball_sixth {x₀ : ℝ} (hx₀ : x₀ ∈ Metric.ball (0 : ℝ) (1 / 6)) :
    let y₀ := newtonTraubY example63Op x₀
    let z₀ := newtonTraubZ example63Op x₀
    let F := 16 * |x₀| ^ 4 * (2 * |x₀| + 2 * |y₀|) / ((1 - 2 * |x₀|) ^ 3 * |y₀| * |z₀|)
    (∀ t : ℕ, newtonTraubIter example63Op x₀ t ∈ Metric.ball (0 : ℝ) (1 / 6)) ∧
      Tendsto (newtonTraubIter example63Op x₀) atTop (nhds (0 : ℝ)) ∧
      (y₀ = 0 ∨ z₀ = 0 → ∀ t : ℕ, 1 ≤ t → newtonTraubIter example63Op x₀ t = 0) ∧
      (x₀ ≠ 0 → y₀ ≠ 0 → z₀ ≠ 0 →
        ∀ t : ℕ, |newtonTraubIter example63Op x₀ t| ≤ F ^ ((5 : ℝ) ^ t - 1) * |x₀|) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ, |newtonTraubIter example63Op x₀ t| ≤ E ^ ((5 : ℝ) ^ t - 1) * |x₀|) := by
  dsimp only
  have hδ : (0 : ℝ) < 1 / 6 := by norm_num
  have hRadius : (∫ _ in (0 : ℝ)..(2 * (1 / 6 : ℝ)), (1 : ℝ)) ≤ 1 / 3 := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  have hDiff : ∀ x ∈ Metric.ball (0 : ℝ) (1 / 6), DifferentiableAt ℝ example63Op x :=
    fun x _ ↦ (hasDerivAt_example63Op x).differentiableAt
  obtain ⟨_, _, _, hMem, _, _, hTendsto⟩ :=
    theorem_5_2_linear hδ example63Op_zero hDiff continuous_fderiv_example63Op.continuousOn
      isInvertible_fderiv_example63Op_zero (isAverageCenterLipschitz_example63Op hδ)
      intervalIntegrable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hRadius hx₀
  have hMono : MonotoneOn (weakAverageFn 1 (fun _ ↦ (1 : ℝ))) (Ioc 0 (2 * (1 / 6))) := by
    intro u _ v _ _
    rw [weakAverageFn_def, weakAverageFn_def]
    simp
  obtain ⟨hFin, hOrd, hContract⟩ := theorem_5_2_order hδ zero_le_one le_rfl example63Op_zero
    hDiff continuous_fderiv_example63Op.continuousOn isInvertible_fderiv_example63Op_zero
    (isAverageCenterLipschitz_example63Op hδ) intervalIntegrable_const
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_lt_one) hMono hRadius hx₀
  have h5 : (1 : ℝ) + 3 * 1 + 1 ^ 2 = 5 := by norm_num
  rw [h5, example63_centerOrderFactor_eq] at hOrd
  simp only [h5, radialDist_def, sub_zero, Real.norm_eq_abs] at hOrd hContract
  exact ⟨hMem, hTendsto, hFin, hOrd, hContract⟩

private lemma telescope_integral_two_div {g : ℝ → ℝ} {R : ℝ} {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hR : 2 / (n₀ : ℝ) ≤ R) (hInt : IntervalIntegrable g volume 0 R) :
    ∀ N : ℕ, n₀ ≤ N →
      (∑ k ∈ Finset.Ico n₀ N, ∫ u in (2 / ((k : ℝ) + 1))..(2 / (k : ℝ)), g u) =
        ∫ u in (2 / (N : ℝ))..(2 / (n₀ : ℝ)), g u := by
  have hR_nn : 0 ≤ R := (by positivity : (0 : ℝ) ≤ 2 / n₀).trans hR
  have hSub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ R → IntervalIntegrable g volume a b := by
    intro a b ha hab hb
    exact hInt.mono_set (by rw [uIcc_of_le hab, uIcc_of_le hR_nn]; exact Icc_subset_Icc ha hb)
  intro N hN
  induction N with
  | zero =>
    have : n₀ = 0 := Nat.eq_zero_of_le_zero hN
    omega
  | succ m ih =>
    rcases eq_or_lt_of_le hN with rfl | hlt
    · simp
    · have hm : n₀ ≤ m := Nat.le_of_lt_succ hlt
      have hm_pos : 0 < (m : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hn₀.trans hm))
      have hn₀_pos : 0 < (n₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn₀)
      have h1 : 2 / ((m : ℝ) + 1) ≤ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two hm_pos (by linarith)
      have h2 : 2 / (m : ℝ) ≤ 2 / (n₀ : ℝ) :=
        div_le_div_of_nonneg_left zero_le_two hn₀_pos (by exact_mod_cast hm)
      rw [Finset.sum_Ico_succ_top hm, ih hm, add_comm]
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_add_one m
      rw [hcast]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hSub _ _ (by positivity) h1 (h2.trans hR))
        (hSub _ _ (by positivity) h2 hR)

private lemma dyadic_block_harmonic_ge_one (m : ℕ) :
    (1 : ℝ) ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), 4 / (2 * (k : ℝ) + 1) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hterm : ∀ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)),
      (1 : ℝ) / (2 : ℝ) ^ m ≤ 4 / (2 * (k : ℝ) + 1) := by
    intro k hk
    have hk_lt : k < 2 ^ (m + 1) := (Finset.mem_Ico.mp hk).2
    have h2k_le : 2 * k + 1 ≤ 4 * 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hcast : 2 * (k : ℝ) + 1 ≤ 4 * (2 : ℝ) ^ m := by exact_mod_cast h2k_le
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      (1 : ℝ) / (2 : ℝ) ^ m = 4 / (4 * (2 : ℝ) ^ m) := by field_simp
      _ ≤ 4 / (2 * (k : ℝ) + 1) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  calc
    (1 : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ m) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, mul_one_div_cancel hpow_pos.ne']
    _ = ∑ _ ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), (1 : ℝ) / (2 : ℝ) ^ m := by
        rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
          rw [pow_succ']; omega, nsmul_eq_mul]
    _ ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m) ((2 : ℕ) ^ (m + 1)), 4 / (2 * (k : ℝ) + 1) :=
        Finset.sum_le_sum hterm

private lemma sum_dyadic_blocks_ge (m₀ M : ℕ) :
    (M : ℝ) ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ m₀) ((2 : ℕ) ^ (m₀ + M)), 4 / (2 * (k : ℝ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h1 : (2 : ℕ) ^ m₀ ≤ (2 : ℕ) ^ (m₀ + M) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
    have h2 : (2 : ℕ) ^ (m₀ + M) ≤ (2 : ℕ) ^ (m₀ + (M + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [← Finset.sum_Ico_consecutive _ h1 h2, Nat.cast_add_one]
    have hblock : (1 : ℝ) ≤
        ∑ k ∈ Finset.Ico ((2 : ℕ) ^ (m₀ + M)) ((2 : ℕ) ^ (m₀ + (M + 1))),
          4 / (2 * (k : ℝ) + 1) := by
      simpa [Nat.add_assoc] using dyadic_block_harmonic_ge_one (m₀ + M)
    linarith

/-- For every radius $r > 0$ and every function $\kappa : \mathbb{R} \to \mathbb{R}$ integrable on
$[0, 2r]$, `example63Op` fails to satisfy `IsRayAverageLipschitz` on $B(0, r)$. -/
theorem not_isRayAverageLipschitz_example63Op {r : ℝ} (hr : 0 < r) {κ : ℝ → ℝ}
    (hInt : IntervalIntegrable κ volume 0 (2 * r)) :
    ¬ IsRayAverageLipschitz example63Op 0 r κ := by
  intro hRay
  have hIntAbs : IntervalIntegrable (fun u ↦ |κ u|) volume 0 (2 * r) := hInt.norm
  have hMonoAbs : ∀ a b c d : ℝ, 0 ≤ a → a ≤ b → b ≤ c → c ≤ d → d ≤ 2 * r →
      (∫ u in b..c, |κ u|) ≤ ∫ u in a..d, |κ u| := by
    intro a b c d ha hab hbc hcd hd
    have hSub : IntervalIntegrable (fun u ↦ |κ u|) volume a d :=
      hIntAbs.mono_set (by
        rw [uIcc_of_le (hab.trans (hbc.trans hcd)), uIcc_of_le (by positivity)]
        exact Icc_subset_Icc ha hd)
    have hae : 0 ≤ᵐ[volume.restrict (Ioc a d)] fun u ↦ |κ u| :=
      Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
    have hae_cb : 0 ≤ᵐ[volume.restrict (Ioc b d)] fun u ↦ |κ u| :=
      Filter.Eventually.of_forall fun _ ↦ abs_nonneg _
    have hInt_bd : IntervalIntegrable (fun u ↦ |κ u|) volume b d :=
      hSub.mono_set (by
        rw [uIcc_of_le (hbc.trans hcd), uIcc_of_le (hab.trans (hbc.trans hcd))]
        exact Icc_subset_Icc_left hab)
    calc
      (∫ u in b..c, |κ u|) ≤ ∫ u in b..d, |κ u| :=
        intervalIntegral.integral_mono_interval le_rfl hbc hcd hae_cb hInt_bd
      _ ≤ ∫ u in a..d, |κ u| :=
        intervalIntegral.integral_mono_interval hab (hbc.trans hcd) le_rfl hae hSub
  have hk_bound : ∀ k : ℕ, 1 ≤ k → 1 / (k : ℝ) < r →
      4 / (2 * (k : ℝ) + 1) ≤ ∫ u in (2 / ((k : ℝ) + 1))..(2 / (k : ℝ)), |κ u| := by
    intro k hk1 hkr
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
    let x : ℝ := 1 / (k : ℝ)
    let τ : ℝ := (2 * (k : ℝ)) / (2 * (k : ℝ) + 1)
    have hx_mem : x ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hkr
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have hbound := (isRayAverageLipschitz_iff.mp hRay) x hx_mem τ hτ_mem
    have hy_eq : rayPoint (0 : ℝ) x τ = 2 / (2 * (k : ℝ) + 1) := by
      rw [rayPoint_def, zero_add, sub_zero, smul_eq_mul]
      dsimp [x, τ]
      field_simp [hk_pos.ne']
    have hx_ne : x ≠ 0 := by dsimp [x]; positivity
    have hy_ne : (2 : ℝ) / (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hGx : example63Integrand x = 1 := by
      rw [example63Integrand_of_ne_zero hx_ne]
      have hpi : Real.pi / x = (k : ℝ) * Real.pi := by dsimp [x]; field_simp [hk_pos.ne']
      rw [hpi, Real.sin_nat_mul_pi, mul_zero, add_zero]
    have hGy : |example63Integrand (2 / (2 * (k : ℝ) + 1)) - 1| = 4 / (2 * (k : ℝ) + 1) := by
      rw [example63Integrand_of_ne_zero hy_ne, add_sub_cancel_left]
      have hpi : Real.pi / (2 / (2 * (k : ℝ) + 1)) = Real.pi / 2 + (k : ℝ) * Real.pi := by
        field_simp; ring
      rw [hpi, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, abs_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos (by positivity : (0 : ℝ) < 2 / (2 * (k : ℝ) + 1))]
      ring
    have hLHS : ‖(fderiv ℝ example63Op 0).inverse.comp
        (fderiv ℝ example63Op x - fderiv ℝ example63Op (rayPoint 0 x τ))‖ =
        4 / (2 * (k : ℝ) + 1) := by
      rw [inverse_fderiv_example63Op_zero, ContinuousLinearMap.id_comp, fderiv_example63Op,
        fderiv_example63Op, hy_eq, hGx]
      have hclm : (1 : ℝ) • ContinuousLinearMap.id ℝ ℝ -
          example63Integrand (2 / (2 * (k : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ =
          (1 - example63Integrand (2 / (2 * (k : ℝ) + 1))) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp
      rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
        abs_sub_comm, hGy]
    have ha_eq : 2 * τ * radialDist 0 x = 4 / (2 * (k : ℝ) + 1) := by
      rw [radialDist_def, sub_zero, Real.norm_eq_abs, abs_of_pos (by dsimp [x]; positivity)]
      dsimp [x, τ]
      field_simp [hk_pos.ne']; ring
    have hb_eq : 2 * radialDist 0 x = 2 / (k : ℝ) := by
      rw [radialDist_def, sub_zero, Real.norm_eq_abs, abs_of_pos (by dsimp [x]; positivity)]
      dsimp [x]; ring
    rw [hLHS, ha_eq, hb_eq] at hbound
    have h_ab : 4 / (2 * (k : ℝ) + 1) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]; linarith
    have h_left : 2 / ((k : ℝ) + 1) ≤ 4 / (2 * (k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc
      4 / (2 * (k : ℝ) + 1)
        ≤ ∫ u in (4 / (2 * (k : ℝ) + 1))..(2 / (k : ℝ)), κ u := hbound
      _ ≤ |∫ u in (4 / (2 * (k : ℝ) + 1))..(2 / (k : ℝ)), κ u| := le_abs_self _
      _ ≤ ∫ u in (4 / (2 * (k : ℝ) + 1))..(2 / (k : ℝ)), |κ u| :=
          intervalIntegral.abs_integral_le_integral_abs h_ab
      _ ≤ ∫ u in (2 / ((k : ℝ) + 1))..(2 / (k : ℝ)), |κ u| :=
          hMonoAbs _ _ _ _ (by positivity) h_left h_ab le_rfl (by
            have : 2 / (k : ℝ) = 2 * x := by dsimp [x]; ring
            linarith)
  obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / r)
  let n₀ : ℕ := max 1 n₁
  have hn₀_ge : 1 ≤ n₀ := le_max_left 1 n₁
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn₀_ge)
  have hn₀_lt_r : 1 / (n₀ : ℝ) < r := by
    have hgt : 1 / r < (n₀ : ℝ) := hn₁.trans_le (by exact_mod_cast le_max_right 1 n₁)
    rwa [div_lt_iff₀ hr, mul_comm, ← div_lt_iff₀ hn₀_pos] at hgt
  have h2n₀_le : 2 / (n₀ : ℝ) ≤ 2 * r := by
    rw [div_eq_mul_one_div]
    linarith [hn₀_lt_r]
  have hn₀_pow : n₀ ≤ 2 ^ n₀ := Nat.lt_two_pow_self.le
  obtain ⟨M, hM⟩ := exists_nat_gt (∫ u in (0 : ℝ)..(2 * r), |κ u|)
  let N : ℕ := 2 ^ (n₀ + M)
  have hN_ge_pow : 2 ^ n₀ ≤ N := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  have hN_ge : n₀ ≤ N := hn₀_pow.trans hN_ge_pow
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hSumLe :
      (∑ k ∈ Finset.Ico ((2 : ℕ) ^ n₀) N, 4 / (2 * (k : ℝ) + 1)) ≤
        ∫ u in (0 : ℝ)..(2 * r), |κ u| := by
    calc
      (∑ k ∈ Finset.Ico ((2 : ℕ) ^ n₀) N, 4 / (2 * (k : ℝ) + 1))
        ≤ ∑ k ∈ Finset.Ico n₀ N, 4 / (2 * (k : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hn₀_pow)
            (fun k _ _ ↦ by positivity)
      _ ≤ ∑ k ∈ Finset.Ico n₀ N, ∫ u in (2 / ((k : ℝ) + 1))..(2 / (k : ℝ)), |κ u| := by
          refine Finset.sum_le_sum fun k hk ↦ hk_bound k ?_ ?_
          · exact hn₀_ge.trans (Finset.mem_Ico.mp hk).1
          · have hk_ge : (n₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
            exact (div_le_div_of_nonneg_left zero_le_one hn₀_pos hk_ge).trans_lt hn₀_lt_r
      _ = ∫ u in (2 / (N : ℝ))..(2 / (n₀ : ℝ)), |κ u| :=
          telescope_integral_two_div hn₀_ge h2n₀_le hIntAbs N hN_ge
      _ ≤ ∫ u in (0 : ℝ)..(2 * r), |κ u| :=
          hMonoAbs 0 (2 / N) (2 / n₀) (2 * r) le_rfl (by positivity)
            (div_le_div_of_nonneg_left zero_le_two hn₀_pos (by exact_mod_cast hN_ge))
            h2n₀_le le_rfl
  have hM_le : (M : ℝ) ≤ ∑ k ∈ Finset.Ico ((2 : ℕ) ^ n₀) N, 4 / (2 * (k : ℝ) + 1) :=
    sum_dyadic_blocks_ge n₀ M
  linarith

/-- For every radius $r > 0$ and every function $\kappa : \mathbb{R} \to \mathbb{R}$ integrable on
$[0, 2r]$, `example63Op` also fails to satisfy `IsLiteralAverageRadiusLipschitz` on $B(0, r)$. -/
theorem not_isLiteralAverageRadiusLipschitz_example63Op {r : ℝ} (hr : 0 < r) {κ : ℝ → ℝ}
    (hInt : IntervalIntegrable κ volume 0 (2 * r)) :
    ¬ IsLiteralAverageRadiusLipschitz example63Op 0 r κ :=
  fun h ↦ not_isRayAverageLipschitz_example63Op hr hInt h.isRayAverageLipschitz

end Example63

/-! ### Non-Affine Witnesses for Special-$\kappa$ Corollaries -/

section SpecialKappaWitnesses

/-- Non-affine $C^{1,1/2}$ operator $G(x) = x + \frac{2\sqrt{2}}{3} x \sqrt{|x|}$ on $\mathbb{R}$,
whose derivative is $1 + \sqrt{2|x|}$ everywhere on $\mathbb{R}$. -/
@[expose] noncomputable def holderExampleOp (x : ℝ) : ℝ :=
  x + (2 * Real.sqrt 2 / 3) * x * Real.sqrt |x|

theorem holderExampleOp_def (x : ℝ) :
    holderExampleOp x = x + (2 * Real.sqrt 2 / 3) * x * Real.sqrt |x| := rfl

@[simp, grind =]
theorem holderExampleOp_zero : holderExampleOp 0 = 0 := by
  simp [holderExampleOp]

private lemma holderExampleOp_neg (x : ℝ) : holderExampleOp (-x) = -holderExampleOp x := by
  simp only [holderExampleOp, abs_neg]
  ring

private lemma hasDerivAt_holderExampleOp_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt holderExampleOp (1 + Real.sqrt (2 * |x|)) x := by
  have hEq : holderExampleOp =ᶠ[nhds x]
      fun y : ℝ ↦ y + (2 * Real.sqrt 2 / 3) * (y ^ (3 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hy32 : y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hy, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    simp only [holderExampleOp, abs_of_pos hy, hy32]
    ring
  have hd_prod : HasDerivAt (fun y : ℝ ↦ y ^ (3 / 2 : ℝ)) ((3 / 2) * Real.sqrt x) x := by
    convert Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne') using 2
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have hd : HasDerivAt (fun y : ℝ ↦ y + (2 * Real.sqrt 2 / 3) * (y ^ (3 / 2 : ℝ)))
      (1 + Real.sqrt (2 * |x|)) x := by
    convert (hasDerivAt_id x).add (hd_prod.const_mul (2 * Real.sqrt 2 / 3)) using 2
    · simp
    · rw [abs_of_pos hx, Real.sqrt_mul zero_le_two]
      ring
  exact hd.congr_of_eventuallyEq hEq

/-- `holderExampleOp` is differentiable at every $x \in \mathbb{R}$ (including $x = 0$) with
derivative $1 + \sqrt{2|x|}$. -/
theorem hasDerivAt_holderExampleOp (x : ℝ) :
    HasDerivAt holderExampleOp (1 + Real.sqrt (2 * |x|)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos := hasDerivAt_holderExampleOp_of_pos (neg_pos.mpr hx)
    have hcomp := (hpos.comp x (hasDerivAt_id x).neg).neg
    have hcomp' : HasDerivAt holderExampleOp (-((1 + Real.sqrt (2 * |(-x)|)) * -1)) x :=
      hcomp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [holderExampleOp_neg])
    rw [abs_neg] at hcomp'
    exact hcomp'.congr_deriv (by ring)
  · simp only [abs_zero, mul_zero, Real.sqrt_zero, add_zero]
    have hd0 : HasDerivAt (fun y : ℝ ↦ (2 * Real.sqrt 2 / 3) * y * Real.sqrt |y|) 0 0 := by
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hlim : Tendsto (fun h : ℝ ↦ (2 * Real.sqrt 2 / 3) * Real.sqrt |h|) (nhds 0)
          (nhds 0) := by
        have hc0 : Continuous (fun h : ℝ ↦ (2 * Real.sqrt 2 / 3) * Real.sqrt |h|) :=
          continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
        simpa using (hc0.continuousAt (x := 0)).tendsto
      filter_upwards [hlim.eventually (gt_mem_nhds hc)] with h hh
      simp only [zero_add, mul_zero, zero_mul, sub_zero, smul_zero, Real.norm_eq_abs]
      calc
        abs ((2 * Real.sqrt 2 / 3) * h * Real.sqrt |h|)
          = ((2 * Real.sqrt 2 / 3) * Real.sqrt |h|) * |h| := by
              rw [abs_mul, abs_mul,
                abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2 / 3),
                abs_of_nonneg (Real.sqrt_nonneg _)]
              ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
    convert (hasDerivAt_id (0 : ℝ)).add hd0 using 2
    · ext y; simp [holderExampleOp]
    · simp
  · exact hasDerivAt_holderExampleOp_of_pos hx

@[simp]
theorem fderiv_holderExampleOp (x : ℝ) :
    fderiv ℝ holderExampleOp x = (1 + Real.sqrt (2 * |x|)) • ContinuousLinearMap.id ℝ ℝ := by
  rw [(hasDerivAt_holderExampleOp x).hasFDerivAt.fderiv]
  ext
  simp

/-- The Fréchet derivative of `holderExampleOp` is continuous on $\mathbb{R}$. -/
theorem continuous_fderiv_holderExampleOp : Continuous (fderiv ℝ holderExampleOp) := by
  rw [funext fderiv_holderExampleOp]
  exact (continuous_const.add
    (Real.continuous_sqrt.comp (continuous_const.mul continuous_abs))).smul continuous_const

theorem fderiv_holderExampleOp_zero :
    fderiv ℝ holderExampleOp 0 = ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_holderExampleOp]
  simp

/-- `fderiv ℝ holderExampleOp 0` is invertible as a continuous linear map. -/
theorem isInvertible_fderiv_holderExampleOp_zero :
    (fderiv ℝ holderExampleOp 0).IsInvertible := by
  rw [fderiv_holderExampleOp_zero]
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩

theorem inverse_fderiv_holderExampleOp_zero :
    (fderiv ℝ holderExampleOp 0).inverse = ContinuousLinearMap.id ℝ ℝ := by
  rw [fderiv_holderExampleOp_zero]
  exact ContinuousLinearMap.inverse_id

private lemma fderiv_holderExampleOp_diff_norm (x y : ℝ) :
    ‖(fderiv ℝ holderExampleOp 0).inverse.comp
        (fderiv ℝ holderExampleOp x - fderiv ℝ holderExampleOp y)‖ =
      |Real.sqrt (2 * |x|) - Real.sqrt (2 * |y|)| := by
  rw [inverse_fderiv_holderExampleOp_zero, ContinuousLinearMap.id_comp,
    fderiv_holderExampleOp, fderiv_holderExampleOp]
  have hclm : (1 + Real.sqrt (2 * |x|)) • ContinuousLinearMap.id ℝ ℝ -
      (1 + Real.sqrt (2 * |y|)) • ContinuousLinearMap.id ℝ ℝ =
      (Real.sqrt (2 * |x|) - Real.sqrt (2 * |y|)) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp
  rw [hclm, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]

/-- `holderExampleOp` satisfies `IsAverageCenterLipschitz` with `holderKappa 1 (1 / 2)` on
$B(0, \delta)$ for every $\delta > 0$. -/
theorem isAverageCenterLipschitz_holderExampleOp {δ : ℝ} (hδ : 0 < δ) :
    IsAverageCenterLipschitz holderExampleOp 0 δ (holderKappa 1 (1 / 2)) := by
  have _ := hδ
  rw [isAverageCenterLipschitz_iff]
  intro x _
  rw [fderiv_holderExampleOp_diff_norm, abs_zero, mul_zero, Real.sqrt_zero, sub_zero,
    abs_of_nonneg (Real.sqrt_nonneg _),
    integral_holderKappa (by norm_num : (0 : ℝ) < 1 / 2)
      (mul_nonneg two_pos.le (radialDist_nonneg 0 x)),
    one_mul, ← Real.sqrt_eq_rpow, radialDist_def, sub_zero, Real.norm_eq_abs]

/-- `holderExampleOp` satisfies `IsRayAverageLipschitz` with `holderKappa 1 (1 / 2)` on
$B(0, \delta)$ for every $\delta > 0$. -/
theorem isRayAverageLipschitz_holderExampleOp {δ : ℝ} (hδ : 0 < δ) :
    IsRayAverageLipschitz holderExampleOp 0 δ (holderKappa 1 (1 / 2)) := by
  have _ := hδ
  rw [isRayAverageLipschitz_iff]
  intro x _ τ hτ
  rw [fderiv_holderExampleOp_diff_norm, rayPoint_def, zero_add, sub_zero, smul_eq_mul,
    abs_mul, abs_of_nonneg hτ.1, radialDist_def, sub_zero, Real.norm_eq_abs]
  have hle : 2 * τ * |x| ≤ 2 * |x| := by nlinarith [abs_nonneg x, hτ.2]
  have hInt1 : IntervalIntegrable (holderKappa 1 (1 / 2)) volume 0 (2 * τ * |x|) := by
    have hb : IntervalIntegrable (fun u : ℝ ↦ (1 * (1 / 2 : ℝ)) * u ^ ((1 / 2 : ℝ) - 1))
        volume 0 (2 * τ * |x|) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by nlinarith [abs_nonneg x, hτ.1])] at hb ⊢
    exact hb.congr_fun (fun u hu ↦ by simp [holderKappa_def, hu.1]) measurableSet_Ioc
  have hInt2 : IntervalIntegrable (holderKappa 1 (1 / 2)) volume (2 * τ * |x|) (2 * |x|) := by
    have hb : IntervalIntegrable (fun u : ℝ ↦ (1 * (1 / 2 : ℝ)) * u ^ ((1 / 2 : ℝ) - 1))
        volume 0 (2 * |x|) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have hb' : IntervalIntegrable (holderKappa 1 (1 / 2)) volume 0 (2 * |x|) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hb ⊢
      exact hb.congr_fun (fun u hu ↦ by simp [holderKappa_def, hu.1]) measurableSet_Ioc
    exact hb'.mono_set (by
      rw [uIcc_of_le hle, uIcc_of_le (by positivity)]
      exact Icc_subset_Icc_left (by nlinarith [abs_nonneg x, hτ.1]))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2
  rw [integral_holderKappa (by norm_num) (by nlinarith [abs_nonneg x, hτ.1]),
    integral_holderKappa (by norm_num) (by positivity), one_mul, one_mul,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hsplit
  have hsqrt_le : Real.sqrt (2 * (τ * |x|)) ≤ Real.sqrt (2 * |x|) :=
    Real.sqrt_le_sqrt (by nlinarith [abs_nonneg x, hτ.2])
  rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_le), show 2 * (τ * |x|) = 2 * τ * |x| by ring]
  linarith

/-- `holderExampleOp` satisfies `IsCrossRayAverageLipschitz` with `holderKappa 1 (1 / 2)` on
$B(0, \delta)$ for every $\delta > 0$. -/
theorem isCrossRayAverageLipschitz_holderExampleOp {δ : ℝ} (hδ : 0 < δ) :
    IsCrossRayAverageLipschitz holderExampleOp 0 δ (holderKappa 1 (1 / 2)) := by
  have _ := hδ
  rw [isCrossRayAverageLipschitz_iff]
  intro x _ y _ τ hτ
  rw [fderiv_holderExampleOp_diff_norm, rayPoint_def, zero_add, sub_zero, smul_eq_mul,
    abs_mul, abs_of_nonneg hτ.1,
    integral_holderKappa (by norm_num : (0 : ℝ) < 1 / 2)
      (by nlinarith [radialDist_nonneg 0 x, radialDist_nonneg 0 y, hτ.1]),
    one_mul, ← Real.sqrt_eq_rpow, radialDist_def, radialDist_def, sub_zero, sub_zero,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hA_nn : 0 ≤ Real.sqrt (2 * |x|) := Real.sqrt_nonneg _
  have hB_nn : 0 ≤ Real.sqrt (2 * (τ * |y|)) := Real.sqrt_nonneg _
  have hA_le : Real.sqrt (2 * |x|) ≤ Real.sqrt (2 * (|x| + τ * |y|)) :=
    Real.sqrt_le_sqrt (by nlinarith [abs_nonneg y, hτ.1])
  have hB_le : Real.sqrt (2 * (τ * |y|)) ≤ Real.sqrt (2 * (|x| + τ * |y|)) :=
    Real.sqrt_le_sqrt (by nlinarith [abs_nonneg x])
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma holderExampleOp_substeps_at_inv32 :
    newtonTraubY holderExampleOp (1 / 32 : ℝ) = 1 / 480 ∧
      newtonTraubY holderExampleOp (1 / 32 : ℝ) ≠ 0 ∧
      newtonTraubZ holderExampleOp (1 / 32 : ℝ) ≠ 0 := by
  have hInv : ∀ c : ℝ, c ≠ 0 → ∀ v : ℝ,
      (c • ContinuousLinearMap.id ℝ ℝ).inverse v = v / c := by
    intro c hc v
    let e : ℝ ≃L[ℝ] ℝ :=
      { toLinearEquiv :=
          { toFun := fun x ↦ c * x
            invFun := fun x ↦ c⁻¹ * x
            map_add' := fun x y ↦ mul_add c x y
            map_smul' := fun r x ↦ by simp [mul_left_comm]
            left_inv := fun x ↦ by simp [inv_mul_cancel_left₀ hc]
            right_inv := fun x ↦ by simp [mul_inv_cancel_left₀ hc] }
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    have he : (e : ℝ →L[ℝ] ℝ) = c • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [e]
    rw [← he, ContinuousLinearMap.inverse_equiv]
    change c⁻¹ * v = v / c
    ring
  have hsqrt16 : Real.sqrt (2 * |(1 / 32 : ℝ)|) = 1 / 4 := by
    have h : 2 * |(1 / 32 : ℝ)| = (1 / 4 : ℝ) ^ 2 := by norm_num
    rw [h, Real.sqrt_sq (by norm_num)]
  have hDeriv32 : fderiv ℝ holderExampleOp (1 / 32) = (5 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    rw [fderiv_holderExampleOp, hsqrt16]
    norm_num
  have hG32 : holderExampleOp (1 / 32) = 7 / 192 := by
    rw [holderExampleOp_def]
    have hprod : (2 * Real.sqrt 2 / 3) * (1 / 32 : ℝ) * Real.sqrt |(1 / 32 : ℝ)| =
        (1 / 48 : ℝ) * Real.sqrt (2 * |(1 / 32 : ℝ)|) := by
      rw [Real.sqrt_mul zero_le_two]
      ring
    rw [hprod, hsqrt16]
    norm_num
  have hy₀ : newtonTraubY holderExampleOp (1 / 32) = 1 / 480 := by
    rw [newtonTraubY_eq_sub, hDeriv32, hInv (5 / 4) (by norm_num), hG32]
    norm_num
  have hz₀_pos : 0 < newtonTraubZ holderExampleOp (1 / 32) := by
    rw [newtonTraubZ_def, hy₀, hDeriv32, hInv (5 / 4) (by norm_num), holderExampleOp_def]
    have habs : |(1 / 480 : ℝ)| = 1 / 480 := by norm_num
    rw [habs]
    have hrad : Real.sqrt 2 * Real.sqrt (1 / 480 : ℝ) < 1 / 10 := by
      rw [← Real.sqrt_mul zero_le_two]
      have h10 : (1 / 10 : ℝ) = Real.sqrt ((1 / 10 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num)).symm
      rw [h10]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  exact ⟨hy₀, by rw [hy₀]; norm_num, hz₀_pos.ne'⟩

/-- Concrete witness instantiating `corollary_5_1_repaired` ($a = 1/2$, $c = c_0 = 1$) on
`holderExampleOp` at $x_0 = 1/32 > 0$, verifying $y_0 \ne 0$, $z_0 \ne 0$, the explicit
`crossRayOrderFactor` bound (note `crossRayOrderFactor ≥ 1`), and a genuine contracting
order-$11/4$ bound $\rho(x_t) \le E^{(11/4)^t - 1} |x_0|$ with $0 \le E < 1$. -/
theorem holderExampleOp_witness_corollary_5_1 :
    let a : ℝ := 1 / 2
    let δ : ℝ := ((a + 1) / (2 ^ a * (1 * (a + 1) + 1 * (2 ^ (a + 1) - 1)))) ^ (1 / a)
    let x₀ : ℝ := 1 / 32
    0 < δ ∧ x₀ ∈ Metric.ball (0 : ℝ) δ ∧
      newtonTraubY holderExampleOp x₀ ≠ 0 ∧
      newtonTraubZ holderExampleOp x₀ ≠ 0 ∧
      Tendsto (newtonTraubIter holderExampleOp x₀) atTop (nhds (0 : ℝ)) ∧
      (∀ t : ℕ,
        radialDist 0 (newtonTraubIter holderExampleOp x₀ t) ≤
          (crossRayOrderFactor holderExampleOp 0 (holderKappa 1 a) (holderKappa 1 a) x₀) ^
            ((11 / 4 : ℝ) ^ t - 1) * radialDist 0 x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ, radialDist 0 (newtonTraubIter holderExampleOp x₀ t) ≤
          E ^ ((11 / 4 : ℝ) ^ t - 1) * radialDist 0 x₀) := by
  dsimp only
  let a : ℝ := 1 / 2
  let δ : ℝ := ((a + 1) / (2 ^ a * (1 * (a + 1) + 1 * (2 ^ (a + 1) - 1)))) ^ (1 / a)
  have h2_half : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have h2_3half : (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) = 2 * Real.sqrt 2 := by
    rw [Real.rpow_add two_pos, Real.rpow_one, h2_half, mul_comm]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have h2 : (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hBase_gt : 3 / 10 < (a + 1) / (2 ^ a * (1 * (a + 1) + 1 * (2 ^ (a + 1) - 1))) := by
    dsimp [a]
    rw [h2_half, h2_3half]
    have hden_pos : 0 < Real.sqrt 2 * (1 * (1 / 2 + 1) + 1 * (2 * Real.sqrt 2 - 1)) := by
      nlinarith
    rw [div_lt_div_iff₀ (by norm_num) hden_pos]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  have hx₀_mem : (1 / 32 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hδ_sq : δ = ((a + 1) / (2 ^ a * (1 * (a + 1) + 1 * (2 ^ (a + 1) - 1)))) ^ (2 : ℕ) := by
      dsimp [δ, a]
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [hδ_sq]
    nlinarith [hBase_gt]
  have hδ_pos_pre : 0 < δ :=
    (by norm_num : (0 : ℝ) < 1 / 32).trans (by simpa using hx₀_mem)
  obtain ⟨_, hy₀_ne, hz₀_ne⟩ := holderExampleOp_substeps_at_inv32
  have hx₀_ne : (1 / 32 : ℝ) ≠ 0 := by norm_num
  obtain ⟨hδ_pos, _, _, _, _, _, _, _, _, hTendsto, _, hOrd, hContract⟩ :=
    corollary_5_1_repaired (by norm_num : (0 : ℝ) < a) (by norm_num : a < 1)
      zero_lt_one zero_lt_one rfl holderExampleOp_zero
      (fun x _ ↦ (hasDerivAt_holderExampleOp x).differentiableAt)
      continuous_fderiv_holderExampleOp.continuousOn isInvertible_fderiv_holderExampleOp_zero
      (isAverageCenterLipschitz_holderExampleOp hδ_pos_pre)
      (isRayAverageLipschitz_holderExampleOp hδ_pos_pre)
      (isCrossRayAverageLipschitz_holderExampleOp hδ_pos_pre) hx₀_mem
  have hexp : 1 + 3 * a + a ^ 2 = 11 / 4 := by dsimp [a]; norm_num
  refine ⟨hδ_pos, hx₀_mem, hy₀_ne, hz₀_ne, hTendsto, fun t ↦ ?_, ?_⟩
  · simpa only [hexp] using hOrd hx₀_ne hy₀_ne hz₀_ne t
  · rcases hContract with ⟨E, hE₀, hE₁, hEt⟩
    exact ⟨E, hE₀, hE₁, fun t ↦ by simpa only [hexp] using hEt t⟩

/-- Concrete witness instantiating `corollary_5_2` ($a = 1/2$, $c_0 = 1$, giving $\delta = 1/18$)
on `holderExampleOp` at $x_0 = 1/32 > 0$, verifying $y_0 \ne 0$, $z_0 \ne 0$, the explicit
`centerOrderFactor` bound (note `centerOrderFactor ≥ 1`), and a genuine center-only contracting
order-$11/4$ bound $\rho(x_t) \le E^{(11/4)^t - 1} |x_0|$ with $0 \le E < 1$. -/
theorem holderExampleOp_witness_corollary_5_2 :
    let a : ℝ := 1 / 2
    let δ : ℝ := (1 / (3 * 1 * 2 ^ a)) ^ (1 / a)
    let x₀ : ℝ := 1 / 32
    δ = 1 / 18 ∧ x₀ ∈ Metric.ball (0 : ℝ) δ ∧
      newtonTraubY holderExampleOp x₀ ≠ 0 ∧
      newtonTraubZ holderExampleOp x₀ ≠ 0 ∧
      Tendsto (newtonTraubIter holderExampleOp x₀) atTop (nhds (0 : ℝ)) ∧
      (∀ t : ℕ,
        radialDist 0 (newtonTraubIter holderExampleOp x₀ t) ≤
          (centerOrderFactor holderExampleOp 0 (holderKappa 1 a) x₀) ^
            ((11 / 4 : ℝ) ^ t - 1) * radialDist 0 x₀) ∧
      (∃ E : ℝ, 0 ≤ E ∧ E < 1 ∧
        ∀ t : ℕ, radialDist 0 (newtonTraubIter holderExampleOp x₀ t) ≤
          E ^ ((11 / 4 : ℝ) ^ t - 1) * radialDist 0 x₀) := by
  dsimp only
  let a : ℝ := 1 / 2
  let δ : ℝ := (1 / (3 * 1 * 2 ^ a)) ^ (1 / a)
  have hδ_val : δ = 1 / 18 := by
    dsimp [δ, a]
    rw [show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
      ← Real.sqrt_eq_rpow, div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    norm_num
  have hx₀_mem : (1 / 32 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [hδ_val, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    norm_num
  have hCenterBound : ∀ x ∈ Metric.ball (0 : ℝ) δ,
      ‖(fderiv ℝ holderExampleOp 0).inverse.comp
        (fderiv ℝ holderExampleOp x - fderiv ℝ holderExampleOp 0)‖ ≤
        1 * 2 ^ a * (radialDist 0 x) ^ a := by
    intro x _
    rw [fderiv_holderExampleOp_diff_norm, abs_zero, mul_zero, Real.sqrt_zero, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _), one_mul,
      ← Real.mul_rpow two_pos.le (radialDist_nonneg _ _),
      ← Real.sqrt_eq_rpow, radialDist_def, sub_zero, Real.norm_eq_abs]
  obtain ⟨_, hy₀_ne, hz₀_ne⟩ := holderExampleOp_substeps_at_inv32
  have hx₀_ne : (1 / 32 : ℝ) ≠ 0 := by norm_num
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hTendsto, _, hOrd, hContract⟩ :=
    corollary_5_2 (by norm_num : (0 : ℝ) < a) (by norm_num : a < 1) zero_lt_one rfl
      holderExampleOp_zero (fun x _ ↦ (hasDerivAt_holderExampleOp x).differentiableAt)
      continuous_fderiv_holderExampleOp.continuousOn isInvertible_fderiv_holderExampleOp_zero
      hCenterBound hx₀_mem
  have hexp : 1 + 3 * a + a ^ 2 = 11 / 4 := by dsimp [a]; norm_num
  refine ⟨hδ_val, hx₀_mem, hy₀_ne, hz₀_ne, hTendsto, fun t ↦ ?_, ?_⟩
  · simpa only [hexp] using hOrd hx₀_ne hy₀_ne hz₀_ne t
  · rcases hContract with ⟨E, hE₀, hE₁, hEt⟩
    exact ⟨E, hE₀, hE₁, fun t ↦ by simpa only [hexp] using hEt t⟩

/-- Nonlinear quadratic operator $G(x) = x + x^2$ on $\mathbb{R}$ witnessing the center-only
rational Wang-type kernel condition at $x^* = 0$. -/
@[expose] def wangExampleOp (x : ℝ) : ℝ := x + x ^ 2

theorem wangExampleOp_def (x : ℝ) : wangExampleOp x = x + x ^ 2 := rfl

@[simp, grind =]
theorem wangExampleOp_zero : wangExampleOp 0 = 0 := by
  simp [wangExampleOp]

/-- Concrete witness instantiating `corollary_5_3` ($\gamma = 1$, $c_0 = 1$) on the nonlinear
quadratic `wangExampleOp` at $x^* = 0$ with $x_0 = 1/20 \in B(0, \delta)$ ($x_0 \ne 0$). -/
theorem wangExampleOp_witness_corollary_5_3 :
    let δ : ℝ := (3 * (1 : ℝ) + 1 - Real.sqrt (3 * (1 : ℝ) * (3 * (1 : ℝ) + 1))) /
      (2 * (1 : ℝ) * (3 * (1 : ℝ) + 1))
    let κ₀ : ℝ → ℝ := fun u ↦ 2 / (1 - u) ^ 3
    let x₀ : ℝ := 1 / 20
    0 < δ ∧ x₀ ≠ 0 ∧ x₀ ∈ Metric.ball (0 : ℝ) δ ∧
      centerRateQ1 0 κ₀ x₀ < 1 ∧
      centerRateQ2 wangExampleOp 0 κ₀ x₀ < 1 ∧
      centerRateQ3 wangExampleOp 0 κ₀ x₀ < 1 ∧
      (∀ t : ℕ, newtonTraubIter wangExampleOp x₀ t ∈ Metric.ball (0 : ℝ) δ) ∧
      Tendsto (newtonTraubIter wangExampleOp x₀) atTop (nhds (0 : ℝ)) := by
  dsimp only
  let δ : ℝ := (3 * (1 : ℝ) + 1 - Real.sqrt (3 * (1 : ℝ) * (3 * (1 : ℝ) + 1))) /
    (2 * (1 : ℝ) * (3 * (1 : ℝ) + 1))
  have h12 : 3 * (1 : ℝ) * (3 * (1 : ℝ) + 1) = 12 := by norm_num
  have hsqrt12_gt : 3 < Real.sqrt 12 := by
    have h3 : (3 : ℝ) = Real.sqrt (3 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h3]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt12_lt : Real.sqrt 12 < 7 / 2 := by
    have h72 : (7 / 2 : ℝ) = Real.sqrt ((7 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h72]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hδ_lt : δ < 1 / 8 := by dsimp [δ]; rw [h12]; linarith
  have hδ_gt : 1 / 16 < δ := by dsimp [δ]; rw [h12]; linarith
  have hx₀_mem : (1 / 20 : ℝ) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith
  have hd : ∀ x : ℝ, HasDerivAt wangExampleOp (1 + 2 * x) x := fun x ↦ by
    convert (hasDerivAt_id x).add (hasDerivAt_pow 2 x) using 1
    · ext y; simp [wangExampleOp]
    · push_cast; ring
  have hfderiv : ∀ x : ℝ, fderiv ℝ wangExampleOp x = (1 + 2 * x) • ContinuousLinearMap.id ℝ ℝ :=
    fun x ↦ by rw [(hd x).hasFDerivAt.fderiv]; ext; simp
  have hfderiv0 : fderiv ℝ wangExampleOp 0 = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv 0]; norm_num
  have hInv0 : (fderiv ℝ wangExampleOp 0).IsInvertible := by
    rw [hfderiv0]; exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hInv0_eq : (fderiv ℝ wangExampleOp 0).inverse = ContinuousLinearMap.id ℝ ℝ := by
    rw [hfderiv0]; exact ContinuousLinearMap.inverse_id
  have hCont : Continuous (fderiv ℝ wangExampleOp) := by
    rw [funext hfderiv]
    exact (continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const
  have hCenterBound : ∀ x ∈ Metric.ball (0 : ℝ) δ,
      ‖(fderiv ℝ wangExampleOp 0).inverse.comp
        (fderiv ℝ wangExampleOp x - fderiv ℝ wangExampleOp 0)‖ ≤
        1 / (1 - 2 * 1 * radialDist 0 x) ^ 2 - 1 := by
    intro x hx
    have hrx_nn : 0 ≤ radialDist 0 x := radialDist_nonneg 0 x
    have hrx_lt : radialDist 0 x < 1 / 8 := (mem_ball_iff_radialDist_lt.mp hx).trans hδ_lt
    have hclm : fderiv ℝ wangExampleOp x - fderiv ℝ wangExampleOp 0 =
        (2 * x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [hfderiv x, hfderiv 0]; ext; simp
    rw [hInv0_eq, ContinuousLinearMap.id_comp, hclm, norm_smul, ContinuousLinearMap.norm_id,
      mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg two_pos.le]
    have hr_eq : |x| = radialDist 0 x := by rw [radialDist_def, sub_zero, Real.norm_eq_abs]
    rw [hr_eq]
    set r := radialDist 0 x
    have hden_pos : 0 < (1 - 2 * 1 * r) ^ 2 := sq_pos_of_pos (by linarith)
    have hrhs : 1 / (1 - 2 * 1 * r) ^ 2 - 1 = (4 * r - 4 * r ^ 2) / (1 - 2 * 1 * r) ^ 2 := by
      rw [div_sub_one hden_pos.ne']
      congr 1
      ring
    rw [hrhs, le_div_iff₀ hden_pos]
    have hdiff : (4 * r - 4 * r ^ 2) - 2 * r * (1 - 2 * 1 * r) ^ 2 =
        2 * r * (1 + 2 * r - 4 * r ^ 2) := by ring
    nlinarith
  obtain ⟨hδ_pos, _, _, _, _, hq₁, hq₂, hq₃, hMem, _, _, hTendsto⟩ :=
    corollary_5_3 zero_lt_one zero_lt_one rfl wangExampleOp_zero
      (fun x _ ↦ (hd x).differentiableAt) hCont.continuousOn hInv0 hCenterBound hx₀_mem
  have hκ₀_eq : (fun u : ℝ ↦ 2 * 1 * 1 / (1 - 1 * u) ^ 3) = fun u ↦ 2 / (1 - u) ^ 3 := by
    ext u; ring
  rw [hκ₀_eq] at hq₁ hq₂ hq₃
  exact ⟨hδ_pos, by norm_num, hx₀_mem, hq₁, hq₂, hq₃, hMem, hTendsto⟩

end SpecialKappaWitnesses

end Papers.arxiv_2203_00240
