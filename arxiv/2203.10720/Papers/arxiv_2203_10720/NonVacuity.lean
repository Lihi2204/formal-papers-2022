module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Linear Convergence of
   Generalized Proximal Point Algorithms for Monotone Inclusion Problems", arXiv:2203.10720,
   https://arxiv.org/abs/2203.10720. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10720.LinearConvergenceGPPA
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Non-Vacuity Witnesses for GPPA

This module constructs genuine, non-degenerate infinite-dimensional witnesses on the real Hilbert
space $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) verifying joint hypothesis
consistency of the main linear-convergence theorems of Hui Ouyang, *Linear Convergence of
Generalized Proximal Point Algorithms for Monotone Inclusion Problems* (`arXiv:2203.10720v2`),
under standard Lean axioms:

- **Infinite dimensionality**: `not_finiteDimensional_lpTwo` proves
  `¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2)`.
- **Genuinely inexact singleton-zero Q-linear witness**: `lpTwoDiagonalOp`
  ($T_{\mathrm{diag}}(x)_n = (1 + 2^{-n}) x_n$) with non-constant step sizes $c_k$, non-constant
  relaxation parameters $\lambda_k$, strictly nonzero step errors $e_k \neq 0$, and $x_k \neq 0$
  for all $k \in \mathbb{N}$ jointly satisfies every hypothesis of
  `gppa_convergesQLinearlyTo_of_metricSub_singleton` and `gppa_convergesQLinearlyTo_of_invLipschitz`
  (`nonvacuity_lpTwo_invLipschitz_inexact_qLinear`, plus exact counterpart `nonvacuity_gppa_lpTwo`).
- **Non-singleton zero-set R-linear witness**: `lpTwoTailOp` ($A_{\mathrm{tail}}(x)_0 = 0$,
  $A_{\mathrm{tail}}(x)_{n+1} = (1 + 2^{-(n+1)}) x_{n+1}$) has the 1-dimensional zero set
  $\mathbb{R} e_0 \subset \ell^2(\mathbb{N}, \mathbb{R})$ and is metrically subregular at $0$ with
  modulus $\kappa = 1$; `nonvacuity_lpTwo_nonSingleton_metricSub_rLinear` instantiates both the
  genuinely inexact ($e_k \neq 0$) distance-squared $R$-linear branch and the exact point-limit
  $R$-linear branch of `gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub` from $x_0 \notin
  \mathrm{zer}\, A_{\mathrm{tail}}$.

## Main declarations

- Infinite dimensionality: `not_finiteDimensional_lpTwo`.
- Diagonal operator on $\ell^2(\mathbb{N}, \mathbb{R})$: `lp_two_diag_memEll2`, `lpTwoDiagonalCLM`,
  `lpTwoDiagonalOp`, `isMaximalMonotone_lpTwoDiagonalOp`, `norm_le_lpTwoDiagonalCLM`,
  `zeroSet_lpTwoDiagonalOp`, `isSubregularAtZeroOnBall_lpTwoDiagonalOp`,
  `isInvLipschitzAtZeroOnBall_lpTwoDiagonalOp`, `nonvacuity_gppa_lpTwo`,
  `nonvacuity_lpTwo_invLipschitz_inexact_qLinear`.
- Non-singleton-zero operator on $\ell^2(\mathbb{N}, \mathbb{R})$: `lp_two_tail_memEll2`,
  `lpTwoTailCLM`, `lpTwoTailOp`, `isMaximalMonotone_lpTwoTailOp`, `mem_zeroSet_lpTwoTailOp_iff`,
  `exists_ne_mem_zeroSet_lpTwoTailOp`, `isSubregularAtZeroOnBall_lpTwoTailOp`,
  `nonvacuity_lpTwo_nonSingleton_metricSub_rLinear`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2203.10720v2`,
, lines 1589–1893): joint intended-domain non-vacuity witnesses on
infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ for ,
, , and
.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2203_10720

section L2NonVacuity

private noncomputable def eSingle (n : ℕ) (a : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 n a

private lemma eSingle_apply (n m : ℕ) (a : ℝ) : eSingle n a m = if m = n then a else 0 := by
  classical
  dsimp [eSingle]; rw [Pi.single_apply]

private lemma eSingle_sub (n : ℕ) (a b : ℝ) : eSingle n a - eSingle n b = eSingle n (a - b) :=
  (lp.single_sub (E := fun _ : ℕ ↦ ℝ) 2 n a b).symm

private lemma norm_eSingle (n : ℕ) (a : ℝ) : ‖eSingle n a‖ = |a| := by
  simp [eSingle, Real.norm_eq_abs]

/-- The real Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) is
infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_lpTwo : ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ eSingle n 1
  have hli : LinearIndependent ℝ v := linearIndependent_iff'.mpr fun s g hsum i hi ↦ by
    have heval : (∑ x ∈ s, g x • v x) i = 0 := by rw [hsum]; rfl
    rw [lp.coeFn_sum, Finset.sum_apply] at heval
    have hsingle : (∑ x ∈ s, (g x • v x) i) = g i := by
      rw [Finset.sum_eq_single i]
      · change g i * eSingle i 1 i = g i; simp [eSingle_apply]
      · intro b _ hbi
        change g b * eSingle b 1 i = 0; simp [eSingle_apply, Ne.symm hbi]
      · intro his; exact absurd hi his
    exact hsingle.symm.trans heval
  intro hfd
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) := inferInstance
  exact Infinite.not_finite (Module.Finite.finite_basis (Module.Basis.span hli))

private lemma lp_two_real_sq_norm (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑' n : ℕ, (x n) ^ 2 := by
  have hre : RCLike.re (inner ℝ x x) = ∑' n : ℕ, (x n) ^ 2 := by
    change inner ℝ x x = ∑' n : ℕ, (x n) ^ 2
    simp only [lp.inner_eq_tsum, RCLike.inner_apply, conj_trivial]
    congr 1; ext n; ring
  exact (norm_sq_eq_re_inner (𝕜 := ℝ) x).trans hre

/-- Membership in $\ell^2(\mathbb{N}, \mathbb{R})$ under diagonal scaling by $1 + 2^{-n}$. -/
lemma lp_two_diag_memEll2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ (1 + (1 / 2 : ℝ) ^ n) * x n) 2 := by
  refine ((lp.memℓp x).const_mul 2).mono' fun n ↦ ?_
  have hcoeff : 0 ≤ 1 + (1 / 2 : ℝ) ^ n := by positivity
  have hle : 1 + (1 / 2 : ℝ) ^ n ≤ 2 := by
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  calc ‖(1 + (1 / 2 : ℝ) ^ n) * x n‖
      = (1 + (1 / 2 : ℝ) ^ n) * ‖x n‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoeff, Real.norm_eq_abs]
    _ ≤ 2 * ‖x n‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ = ‖(2 : ℝ) * x n‖ := by rw [norm_mul, Real.norm_of_nonneg zero_le_two]

/-- Diagonal bounded linear monotone operator $T_{\mathrm{diag}}(x)_n = (1 + 2^{-n}) x_n$ on
$\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def lpTwoDiagonalCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ (1 + (1 / 2 : ℝ) ^ n) * x n, lp_two_diag_memEll2 x⟩
      map_add' := fun x y ↦ by ext n; exact mul_add _ _ _
      map_smul' := fun c x ↦ by
        ext n; change (1 + (1 / 2 : ℝ) ^ n) * (c * x n) = c * _; ring }
    2 fun x ↦ by
      have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hx2 : Summable (fun n ↦ (x n) ^ 2) := by
        simpa [hto, Real.norm_eq_abs, sq_abs] using
          (lp.memℓp x).summable (by rw [hto]; norm_num)
      have hy2 : Summable (fun n ↦ ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2) :=
        ((lp_two_diag_memEll2 x).summable (by rw [hto]; norm_num)).congr fun n ↦ by
          rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (norm_nonneg _))
      rw [lp_two_real_sq_norm, mul_pow, lp_two_real_sq_norm, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hy2 (hx2.mul_left _)
      have hle : 1 + (1 / 2 : ℝ) ^ n ≤ 2 := by
        have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2
          = (1 + (1 / 2 : ℝ) ^ n) ^ 2 * (x n) ^ 2 := by ring
        _ ≤ 2 ^ 2 * (x n) ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hle 2) (sq_nonneg _)

/-- Single-valued maximally monotone operator on $\ell^2(\mathbb{N}, \mathbb{R})$ induced by
`lpTwoDiagonalCLM`. -/
noncomputable def lpTwoDiagonalOp :
    lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  MonotoneOperator.ofFun lpTwoDiagonalCLM

/-- `lpTwoDiagonalOp` is maximally monotone on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isMaximalMonotone_lpTwoDiagonalOp :
    MonotoneOperator.IsMaximalMonotone lpTwoDiagonalOp := by
  refine MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ ?_
  change 0 ≤ ⟪x, lpTwoDiagonalCLM x⟫_ℝ
  rw [lp.inner_eq_tsum]
  refine tsum_nonneg fun n ↦ ?_
  change 0 ≤ ⟪x n, (1 + (1 / 2 : ℝ) ^ n) * x n⟫_ℝ
  rw [RCLike.inner_apply, conj_trivial, mul_assoc]
  exact mul_nonneg (by positivity) (mul_self_nonneg (x n))

/-- Norm coercivity bound: `‖x‖ ≤ ‖lpTwoDiagonalCLM x‖` for all
$x \in \ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem norm_le_lpTwoDiagonalCLM (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖x‖ ≤ ‖lpTwoDiagonalCLM x‖ := by
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hx2 : Summable (fun n ↦ (x n) ^ 2) := by
    simpa [hto, Real.norm_eq_abs, sq_abs] using (lp.memℓp x).summable (by rw [hto]; norm_num)
  have hy2 : Summable (fun n ↦ (lpTwoDiagonalCLM x n) ^ 2) :=
    ((lp.memℓp (lpTwoDiagonalCLM x)).summable (by rw [hto]; norm_num)).congr fun n ↦ by
      rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lp_two_real_sq_norm, lp_two_real_sq_norm]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hx2 hy2
  change (x n) ^ 2 ≤ ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2
  have hge : 1 ≤ 1 + (1 / 2 : ℝ) ^ n := le_add_of_nonneg_right (by positivity)
  calc (x n) ^ 2 = 1 ^ 2 * (x n) ^ 2 := by ring
    _ ≤ (1 + (1 / 2 : ℝ) ^ n) ^ 2 * (x n) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hge 2) (sq_nonneg _)
    _ = ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2 := by ring

/-- The zero set of `lpTwoDiagonalOp` is `{0}`. -/
theorem zeroSet_lpTwoDiagonalOp :
    MonotoneOperator.zeroSet lpTwoDiagonalOp = {(0 : lp (fun _ : ℕ ↦ ℝ) 2)} := by
  ext x
  rw [lpTwoDiagonalOp, MonotoneOperator.zeroSet_ofFun, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_zero lpTwoDiagonalCLM⟩
  have hle := norm_le_lpTwoDiagonalCLM x; rw [hx, norm_zero] at hle
  exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))

/-- `lpTwoDiagonalOp` is globally metrically subregular at $0$ with modulus $\kappa = 1$ on any
closed ball of radius $\delta > 0$. -/
theorem isSubregularAtZeroOnBall_lpTwoDiagonalOp {δ : ℝ} (hδ : 0 < δ) :
    IsSubregularAtZeroOnBall lpTwoDiagonalOp (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 δ := by
  refine ⟨?_, zero_lt_one, hδ, fun x _ _ ↦ ?_⟩
  · change (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ MonotoneOperator.zeroSet lpTwoDiagonalOp
    rw [zeroSet_lpTwoDiagonalOp]; exact Set.mem_singleton 0
  · rw [zeroSet_lpTwoDiagonalOp, Metric.infDist_singleton, dist_zero_right,
      lpTwoDiagonalOp, MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left,
      one_mul]
    exact norm_le_lpTwoDiagonalCLM x

/-- `lpTwoDiagonalOp⁻¹` is globally Lipschitz continuous at $0$ with modulus $\alpha = 1$ on any
ball of radius $\tau > 0$. -/
theorem isInvLipschitzAtZeroOnBall_lpTwoDiagonalOp {τ : ℝ} (hτ : 0 < τ) :
    IsInvLipschitzAtZeroOnBall lpTwoDiagonalOp (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 τ := by
  refine ⟨zeroSet_lpTwoDiagonalOp, zero_le_one, hτ, fun z w hw _ ↦ ?_⟩
  rw [lpTwoDiagonalOp, MonotoneOperator.mem_ofFun_iff] at hw
  rw [sub_zero, one_mul, hw]; exact norm_le_lpTwoDiagonalCLM z

/-- Baseline exact witness on infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$:
`lpTwoDiagonalOp` with $c_k \equiv 1$, $\lambda_k \equiv 1$, $\eta_k \equiv 0$, $e_k \equiv 0$,
$\varepsilon_k \equiv 0$, and $x_0 = e_0$. -/
theorem nonvacuity_gppa_lpTwo :
    let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    let c : ℕ → ℝ := fun _ ↦ 1
    let lam : ℕ → ℝ := fun _ ↦ 1
    let η : ℕ → ℝ := fun _ ↦ 0
    let ε : ℕ → ℝ := fun _ ↦ 0
    let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ 0
    ‖x₀‖ = 1 ∧
      (∃ K₁ : ℕ, ∀ k ≥ K₁,
        ‖gppaIter lpTwoDiagonalOp c lam η e x₀ (k + 1) - 0‖ ≤
          (optimalRho (lam k) (1 / c k) + η k * ε k) / (1 - η k * ε k) *
            ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k - 0‖) ∧
      (∃ μ ∈ Set.Ico (0 : ℝ) 1, ∃ K : ℕ, ∀ k ≥ K,
        ‖gppaIter lpTwoDiagonalOp c lam η e x₀ (k + 1) - 0‖ ≤
          μ * ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k - 0‖ ∧
        μ * ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k - 0‖ ≤
          μ ^ (k - K + 1) * ‖gppaIter lpTwoDiagonalOp c lam η e x₀ K - 0‖) ∧
      ∃ xHat ∈ MonotoneOperator.zeroSet lpTwoDiagonalOp,
        Optimization.ConvergesRLinearlyTo (gppaIter lpTwoDiagonalOp c lam η e x₀) xHat := by
  intro x₀ c lam η ε e
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hA := isMaximalMonotone_lpTwoDiagonalOp
  have hLip := isInvLipschitzAtZeroOnBall_lpTwoDiagonalOp (τ := 1) zero_lt_one
  have hsub := isSubregularAtZeroOnBall_lpTwoDiagonalOp (δ := 2) zero_lt_two
  obtain ⟨hq1, hq2⟩ := gppa_qLinear_of_invLipschitz hA hLip zero_lt_one
    (fun _ ↦ zero_lt_one) (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) (fun _ ↦ le_rfl)
    (by change Summable fun _ : ℕ ↦ (0 : ℝ) * ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖; simp)
    (fun _ ↦ le_rfl) (by change Tendsto (fun _ : ℕ ↦ (0 : ℝ) * 0) atTop (𝓝 0); simp)
    (fun _ ↦ by change ‖(0 : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ _; simp)
    (by change (0 : EReal) < Filter.liminf (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop
        rw [Filter.liminf_const]; exact EReal.coe_pos.mpr zero_lt_one)
    (by change (0 : EReal) < Filter.liminf (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop
        rw [Filter.liminf_const]; exact EReal.coe_pos.mpr zero_lt_one)
    (by change Filter.limsup (fun _ : ℕ ↦ ((1 : ℝ) : EReal)) atTop < 2
        rw [Filter.limsup_const]; exact EReal.coe_lt_coe_iff.mpr (by norm_num))
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
  obtain ⟨_, _, _, hr⟩ := gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub (c := c) (lam := lam)
    (η := η) (e := e) hA hsub (fun _ ↦ zero_lt_one) (fun _ ↦ ⟨zero_le_one, by norm_num⟩)
    (fun _ ↦ le_rfl) (by rw [ciInf_const]; exact zero_lt_one)
    (by dsimp [η, e]; simp) (by dsimp [η, e]; simp) hx₀_ball
  obtain ⟨_, xHat, hxHat_mem, _, hrlin⟩ := hr
    (by dsimp [lam]; rw [ciInf_const]; exact zero_lt_one)
    (by dsimp [lam]; rw [ciSup_const]; norm_num) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact ⟨hx₀_norm, hq1, hq2, xHat, hxHat_mem, hrlin⟩

private lemma resolvent_lpTwoDiagonalOp_single_zero {γ : ℝ} (hγ : 0 < γ) (a : ℝ) :
    MonotoneOperator.resolvent lpTwoDiagonalOp γ (eSingle 0 a) =
      eSingle 0 (a / (1 + 2 * γ)) := by
  refine ((isMaximalMonotone_lpTwoDiagonalOp.eq_resolvent_iff_mem hγ).mpr ?_).symm
  rw [lpTwoDiagonalOp, MonotoneOperator.mem_ofFun_iff]
  ext n
  rcases eq_or_ne n 0 with rfl | hn
  · change γ⁻¹ * (eSingle 0 a 0 - eSingle 0 (a / (1 + 2 * γ)) 0) =
      (1 + (1 / 2 : ℝ) ^ 0) * eSingle 0 (a / (1 + 2 * γ)) 0
    simp only [eSingle_apply, ↓reduceIte, pow_zero]
    field_simp [hγ.ne', show 1 + 2 * γ ≠ 0 by positivity]; ring
  · change γ⁻¹ * (eSingle 0 a n - eSingle 0 (a / (1 + 2 * γ)) n) =
      (1 + (1 / 2 : ℝ) ^ n) * eSingle 0 (a / (1 + 2 * γ)) n
    simp [eSingle_apply, hn]

private lemma nonconstant_c_lam_bounds :
    let c : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
    let lam : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) / ((k : ℝ) + 2)
    c 0 ≠ c 1 ∧ lam 0 ≠ lam 1 ∧ (∀ k, 0 < c k) ∧ 0 < ⨅ k, c k ∧
      (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) ∧ 0 < ⨅ k, lam k ∧ ⨆ k, lam k < 2 ∧
      (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop ∧
      (0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop ∧
      Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2 := by
  intro c lam
  have hc_ge : ∀ k, 1 ≤ c k := fun k ↦ le_add_of_nonneg_right (by positivity)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ zero_lt_one.trans_le (hc_ge k)
  have hc_inf : 0 < ⨅ k, c k := zero_lt_one.trans_le (le_ciInf hc_ge)
  have hlam_lo : ∀ k, 3 / 4 ≤ lam k := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (1 / 2 : ℝ) / ((k : ℝ) + 2) ≤ (1 / 2 : ℝ) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) zero_lt_two hk2
    dsimp only [lam]; linarith
  have hlam_hi : ∀ k, lam k ≤ 1 := fun k ↦ by
    dsimp only [lam]; linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hlam_inf : 0 < ⨅ k, lam k := (by norm_num : (0 : ℝ) < 3 / 4).trans_le (le_ciInf hlam_lo)
  have hlam_sup : ⨆ k, lam k < 2 := (ciSup_le hlam_hi).trans_lt one_lt_two
  obtain ⟨hlam_Ioo, hlam_liminf, hlam_limsup⟩ :=
    iInf_pos_and_iSup_lt_two_iff_mem_Ioo_and_liminf_limsup.mp
      ⟨⟨3 / 4, by rintro _ ⟨k, rfl⟩; exact hlam_lo k⟩,
       ⟨1, by rintro _ ⟨k, rfl⟩; exact hlam_hi k⟩, hlam_inf, hlam_sup⟩
  exact ⟨by dsimp [c]; norm_num, by dsimp [lam]; norm_num, hc_pos, hc_inf, hlam_Ioo, hlam_inf,
    hlam_sup, (ereal_pos_liminf_iff_pos_iInf_of_pos hc_pos).mpr hc_inf, hlam_liminf, hlam_limsup⟩

/-- Genuinely inexact infinite-dimensional witness on $\ell^2(\mathbb{N}, \mathbb{R})$ with
non-constant step sizes $c_k$, non-constant relaxation parameters $\lambda_k$, strictly nonzero
errors $e_k \neq 0$, and $x_k \neq 0$ for every $k \in \mathbb{N}$, jointly instantiating
`gppa_convergesQLinearlyTo_of_invLipschitz` and `gppa_convergesQLinearlyTo_of_metricSub_singleton`.
-/
theorem nonvacuity_lpTwo_invLipschitz_inexact_qLinear :
    ∃ (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (c lam η ε : ℕ → ℝ) (e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      c 0 ≠ c 1 ∧ lam 0 ≠ lam 1 ∧
      (∀ k, 0 < c k) ∧ (∀ k, lam k ∈ Set.Ioo (0 : ℝ) 2) ∧
      (∀ k, 0 < η k) ∧ (∀ k, 0 < ε k) ∧ (∀ k, e k ≠ 0) ∧
      Summable (fun k ↦ η k * ‖e k‖) ∧
      Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0) ∧
      (∀ k, ‖e k‖ ≤ ε k *
        ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k -
          gppaIter lpTwoDiagonalOp c lam η e x₀ (k + 1)‖) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (c k : EReal)) atTop) ∧
      ((0 : EReal) < Filter.liminf (fun k : ℕ ↦ (lam k : EReal)) atTop) ∧
      (Filter.limsup (fun k : ℕ ↦ (lam k : EReal)) atTop < 2) ∧
      (∀ k, gppaIter lpTwoDiagonalOp c lam η e x₀ k ≠ 0) ∧
      ConvergesQLinearlyTo (gppaIter lpTwoDiagonalOp c lam η e x₀) 0 := by
  let c : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  let lam : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) / ((k : ℝ) + 2)
  let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp [ε]; positivity
  have hη_le : ∀ k, η k ≤ 1 / 4 := fun k ↦
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.le_add_left 2 k)).trans_eq (by norm_num)
  have hε_le : ∀ k, ε k ≤ 1 / 2 := fun k ↦
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.le_add_left 1 k)).trans_eq (by norm_num)
  have hηε_le : ∀ k, η k * ε k ≤ 1 / 8 := fun k ↦
    (mul_le_mul (hη_le k) (hε_le k) (hε_pos k).le (by norm_num)).trans_eq (by norm_num)
  obtain ⟨hc_ne, hlam_ne, hc_pos, _, hlam_Ioo, _, _, hc_liminf, hlam_liminf, hlam_limsup⟩ :=
    nonconstant_c_lam_bounds
  let θ : ℕ → ℝ := fun k ↦ (1 - lam k) + lam k / (1 + 2 * c k)
  have hθ_bounds : ∀ k, 0 < θ k ∧ θ k ≤ 1 / 2 := fun k ↦ by
    have hc1 : 1 ≤ c k := le_add_of_nonneg_right (by positivity)
    have hden : 3 ≤ 1 + 2 * c k := by linarith
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hlam_lo : 3 / 4 ≤ lam k := by
      have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1 / 2) zero_lt_two hk2
      dsimp only [lam]; linarith
    have hlam_lt1 : lam k < 1 := by
      dsimp only [lam]
      linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hθ_pos : 0 < θ k := add_pos (sub_pos.mpr hlam_lt1) (div_pos (by linarith) (by linarith))
    have h1_sub : 1 - θ k = lam k * (2 * c k) / (1 + 2 * c k) := by
      dsimp only [θ]; field_simp [show 1 + 2 * c k ≠ 0 by linarith]; ring
    have hge_half : 1 / 2 ≤ 1 - θ k := by
      rw [h1_sub, le_div_iff₀ (by linarith)]; nlinarith
    exact ⟨hθ_pos, by linarith⟩
  let a : ℕ → ℝ := fun k ↦ Nat.rec 1 (fun i ai ↦ (θ i + η i * ε i / 4) * ai) k
  have ha_pos_le : ∀ k, 0 < a k ∧ a k ≤ 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨zero_lt_one, le_rfl⟩
    | succ k ih =>
      have hfac_pos : 0 < θ k + η k * ε k / 4 :=
        add_pos (hθ_bounds k).1 (div_pos (mul_pos (hη_pos k) (hε_pos k)) (by norm_num))
      have hfac_le : θ k + η k * ε k / 4 ≤ 1 := by linarith [(hθ_bounds k).2, hηε_le k]
      exact ⟨mul_pos hfac_pos ih.1, (mul_le_of_le_one_left ih.1.le hfac_le).trans ih.2⟩
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ eSingle 0 (ε k * (1 / 4) * a k)
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := eSingle 0 1
  have hx_eq : ∀ k, gppaIter lpTwoDiagonalOp c lam η e x₀ k = eSingle 0 (a k) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [gppaIter_succ_eq, ih, resolvent_lpTwoDiagonalOp_single_zero (hc_pos k)]
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · change (1 - lam k) * eSingle 0 (a k) 0 +
          lam k * eSingle 0 (a k / (1 + 2 * c k)) 0 +
          η k * eSingle 0 (ε k * (1 / 4) * a k) 0 =
          eSingle 0 ((θ k + η k * ε k / 4) * a k) 0
        simp only [eSingle_apply, ↓reduceIte, θ]; ring
      · change (1 - lam k) * eSingle 0 (a k) n +
          lam k * eSingle 0 (a k / (1 + 2 * c k)) n +
          η k * eSingle 0 (ε k * (1 / 4) * a k) n =
          eSingle 0 ((θ k + η k * ε k / 4) * a k) n
        simp [eSingle_apply, hn]
  have he_norm : ∀ k, ‖e k‖ = ε k * (1 / 4) * a k := fun k ↦ by
    have hnn : 0 ≤ ε k * (1 / 4) * a k :=
      mul_nonneg (mul_nonneg (hε_pos k).le (by norm_num)) (ha_pos_le k).1.le
    dsimp only [e]; rw [norm_eSingle, abs_of_nonneg hnn]
  have he_rel : ∀ k, ‖e k‖ ≤ ε k *
      ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k -
        gppaIter lpTwoDiagonalOp c lam η e x₀ (k + 1)‖ := fun k ↦ by
    rw [he_norm k, hx_eq k, hx_eq (k + 1), eSingle_sub, norm_eSingle]
    have hdiff_ge : (1 / 4) * a k ≤ a k - a (k + 1) := by
      change (1 / 4) * a k ≤ a k - (θ k + η k * ε k / 4) * a k
      nlinarith [(hθ_bounds k).2, hηε_le k, (ha_pos_le k).1]
    rw [abs_of_nonneg (by linarith [(ha_pos_le k).1])]
    exact mul_le_mul_of_nonneg_left hdiff_ge (hε_pos k).le |>.trans_eq' (by ring)
  have he_sum : Summable (fun k ↦ η k * ‖e k‖) := by
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hη_pos k).le (norm_nonneg _))
      (fun k ↦ ?_) (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ 2))
    have hε1 : ε k ≤ 1 := (hε_le k).trans (by norm_num)
    have h1 : ‖e k‖ ≤ 1 := by
      rw [he_norm k]; nlinarith [(ha_pos_le k).2, (ha_pos_le k).1, (hε_pos k).le]
    calc η k * ‖e k‖ ≤ η k * 1 := mul_le_mul_of_nonneg_left h1 (hη_pos k).le
      _ = (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k := by dsimp [η]; rw [pow_add]; ring
  have hηε_lim : Tendsto (fun k ↦ η k * ε k) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun k : ℕ ↦ (1 / 8 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (1 / 8 : ℝ)
    exact hgeom.congr fun k ↦ by
      dsimp [η, ε]
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, ← pow_mul, pow_add, pow_add]
      ring
  have hne_x : ∀ k, gppaIter lpTwoDiagonalOp c lam η e x₀ k ≠ 0 := fun k h0 ↦ by
    have hnorm : ‖gppaIter lpTwoDiagonalOp c lam η e x₀ k‖ = a k := by
      rw [hx_eq k, norm_eSingle, abs_of_nonneg (ha_pos_le k).1.le]
    rw [h0, norm_zero] at hnorm; linarith [(ha_pos_le k).1]
  have hq : ConvergesQLinearlyTo (gppaIter lpTwoDiagonalOp c lam η e x₀) 0 :=
    gppa_convergesQLinearlyTo_of_invLipschitz isMaximalMonotone_lpTwoDiagonalOp
      (isInvLipschitzAtZeroOnBall_lpTwoDiagonalOp (τ := 1) zero_lt_one) zero_lt_one
      hc_pos hlam_Ioo (fun k ↦ (hη_pos k).le) he_sum (fun k ↦ (hε_pos k).le) hηε_lim he_rel
      hc_liminf hlam_liminf hlam_limsup hne_x
  have hJ_lim : Tendsto (fun k ↦ MonotoneOperator.resolvent lpTwoDiagonalOp (c k)
      (gppaIter lpTwoDiagonalOp c lam η e x₀ k)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (tendsto_iff_norm_sub_tendsto_zero.mp hq.1)
    have hfix : MonotoneOperator.resolvent lpTwoDiagonalOp (c k) 0 = 0 :=
      (isMaximalMonotone_lpTwoDiagonalOp.isFixedPt_resolvent_iff (hc_pos k)).mpr
        (zeroSet_lpTwoDiagonalOp ▸ Set.mem_singleton 0)
    have hlip := (isMaximalMonotone_lpTwoDiagonalOp.lipschitzWith_one_resolvent
      (hc_pos k)).dist_le_mul (gppaIter lpTwoDiagonalOp c lam η e x₀ k) 0
    rwa [dist_eq_norm, dist_eq_norm, hfix, NNReal.coe_one, one_mul] at hlip
  have hq_sub : ConvergesQLinearlyTo (gppaIter lpTwoDiagonalOp c lam η e x₀) 0 :=
    gppa_convergesQLinearlyTo_of_metricSub_singleton isMaximalMonotone_lpTwoDiagonalOp
      (isSubregularAtZeroOnBall_lpTwoDiagonalOp (δ := 1) zero_lt_one) zeroSet_lpTwoDiagonalOp
      hc_pos hlam_Ioo (fun k ↦ (hη_pos k).le) (fun k ↦ (hε_pos k).le) hηε_lim he_rel hJ_lim
      hc_liminf hlam_liminf hlam_limsup hne_x
  refine ⟨x₀, c, lam, η, ε, e, not_finiteDimensional_lpTwo, hc_ne, hlam_ne, hc_pos, hlam_Ioo,
    hη_pos, hε_pos, fun k hk0 ↦ ?_, he_sum, hηε_lim, he_rel, hc_liminf, hlam_liminf, hlam_limsup,
    hne_x, hq_sub⟩
  have hn := he_norm k; rw [hk0, norm_zero] at hn
  linarith [mul_pos (mul_pos (hε_pos k) (by norm_num : (0 : ℝ) < 1 / 4)) (ha_pos_le k).1]

/-- Membership in $\ell^2(\mathbb{N}, \mathbb{R})$ when coordinate $0$ is killed and coordinates
$n \ge 1$ are scaled by $1 + 2^{-n}$. -/
lemma lp_two_tail_memEll2 (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) 2 := by
  refine (lp_two_diag_memEll2 x).mono' fun n ↦ ?_
  split_ifs with hn
  · rw [norm_zero]; exact norm_nonneg _
  · exact le_rfl

/-- Diagonal bounded linear operator on $\ell^2(\mathbb{N}, \mathbb{R})$ vanishing on coordinate $0$
and scaling coordinate $n \ge 1$ by $1 + 2^{-n}$. -/
noncomputable def lpTwoTailCLM :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun n ↦ if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * x n,
        lp_two_tail_memEll2 x⟩
      map_add' := fun x y ↦ by
        ext n
        change (if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * (x n + y n)) =
          (if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * x n) +
            (if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * y n)
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext n
        change (if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * (c * x n)) =
          c * (if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * x n)
        split_ifs <;> ring }
    2 fun x ↦ by
      have hle_diag : ‖(⟨fun n ↦ if n = 0 then 0 else (1 + (1 / 2 : ℝ) ^ n) * x n,
          lp_two_tail_memEll2 x⟩ : lp (fun _ : ℕ ↦ ℝ) 2)‖ ≤ ‖lpTwoDiagonalCLM x‖ := by
        have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
        have h1 : Summable (fun n ↦ (if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2) :=
          ((lp_two_tail_memEll2 x).summable (by rw [hto]; norm_num)).congr fun n ↦ by
            rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        have h2 : Summable (fun n ↦ (lpTwoDiagonalCLM x n) ^ 2) :=
          ((lp.memℓp (lpTwoDiagonalCLM x)).summable (by rw [hto]; norm_num)).congr fun n ↦ by
            rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [lp_two_real_sq_norm, lp_two_real_sq_norm]
        refine Summable.tsum_le_tsum (fun n ↦ ?_) h1 h2
        change (if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2 ≤
          ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2
        split_ifs
        · rw [zero_pow two_ne_zero]; exact sq_nonneg _
        · exact le_rfl
      have hop : ‖lpTwoDiagonalCLM‖ ≤ 2 :=
        LinearMap.mkContinuous_norm_le _ zero_le_two _
      exact hle_diag.trans ((lpTwoDiagonalCLM.le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hop (norm_nonneg x)))

/-- Single-valued maximally monotone operator on $\ell^2(\mathbb{N}, \mathbb{R})$ with a
1-dimensional zero set $\mathbb{R} e_0$. -/
noncomputable def lpTwoTailOp :
    lp (fun _ : ℕ ↦ ℝ) 2 → Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  MonotoneOperator.ofFun lpTwoTailCLM

/-- `lpTwoTailOp` is maximally monotone on $\ell^2(\mathbb{N}, \mathbb{R})$. -/
theorem isMaximalMonotone_lpTwoTailOp :
    MonotoneOperator.IsMaximalMonotone lpTwoTailOp := by
  refine MonotoneOperator.isMaximalMonotone_ofFun_continuousLinearMap fun x ↦ ?_
  change 0 ≤ ⟪x, lpTwoTailCLM x⟫_ℝ
  rw [lp.inner_eq_tsum]
  refine tsum_nonneg fun n ↦ ?_
  change 0 ≤ ⟪x n, if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n⟫_ℝ
  rw [RCLike.inner_apply, conj_trivial]
  split_ifs
  · simp
  · rw [mul_assoc]; exact mul_nonneg (by positivity) (mul_self_nonneg (x n))

/-- Characterization of the zero set of `lpTwoTailOp`: `x ∈ zer(lpTwoTailOp) ↔ ∀ n ≠ 0, x n = 0`. -/
theorem mem_zeroSet_lpTwoTailOp_iff (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    x ∈ MonotoneOperator.zeroSet lpTwoTailOp ↔ ∀ n ≠ 0, x n = 0 := by
  rw [lpTwoTailOp, MonotoneOperator.zeroSet_ofFun, Set.mem_ofPred_eq, lp.ext_iff, funext_iff]
  refine ⟨fun h n hn ↦ ?_, fun h n ↦ ?_⟩
  · have hn0 := h n
    change (if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) = 0 at hn0
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hn] at hn0
    exact (mul_eq_zero.mp hn0).resolve_left (by positivity)
  · change (if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) = 0
    split_ifs with hn
    · rfl
    · rw [h n hn, mul_zero]

/-- `lpTwoTailOp` has a genuinely non-singleton zero set containing distinct zeros `0` and `e₀`. -/
theorem exists_ne_mem_zeroSet_lpTwoTailOp :
    ∃ z₁ ∈ MonotoneOperator.zeroSet lpTwoTailOp,
      ∃ z₂ ∈ MonotoneOperator.zeroSet lpTwoTailOp, z₁ ≠ z₂ := by
  refine ⟨0, (mem_zeroSet_lpTwoTailOp_iff 0).mpr fun _ _ ↦ rfl,
    eSingle 0 1, (mem_zeroSet_lpTwoTailOp_iff _).mpr fun n hn ↦
      Pi.single_eq_of_ne hn _, fun h ↦ ?_⟩
  have h1 : ‖eSingle 0 1‖ = 1 := by rw [norm_eSingle]; norm_num
  rw [← h, norm_zero] at h1; norm_num at h1

/-- `lpTwoTailOp` is metrically subregular at $0$ with modulus $\kappa = 1$ on any closed ball of
radius $\delta > 0$, despite having a 1-dimensional (non-singleton) zero set. -/
theorem isSubregularAtZeroOnBall_lpTwoTailOp {δ : ℝ} (hδ : 0 < δ) :
    IsSubregularAtZeroOnBall lpTwoTailOp (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 δ := by
  refine ⟨(mem_zeroSet_lpTwoTailOp_iff 0).mpr fun _ _ ↦ rfl, zero_lt_one, hδ, fun x _ _ ↦ ?_⟩
  rw [lpTwoTailOp, MonotoneOperator.ofFun_def, Metric.infDist_singleton, dist_zero_left, one_mul]
  let z : lp (fun _ : ℕ ↦ ℝ) 2 := eSingle 0 (x 0)
  have hx0_mem : z ∈ MonotoneOperator.zeroSet lpTwoTailOp :=
    (mem_zeroSet_lpTwoTailOp_iff z).mpr fun n hn ↦ Pi.single_eq_of_ne hn _
  refine (Metric.infDist_le_dist_of_mem hx0_mem).trans ?_
  rw [dist_eq_norm]
  have hto : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h1 : Summable (fun n ↦ ((x - z) n) ^ 2) :=
    ((lp.memℓp (x - z)).summable (by rw [hto]; norm_num)).congr fun n ↦ by
      rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have h2 : Summable (fun n ↦ (lpTwoTailCLM x n) ^ 2) :=
    ((lp.memℓp (lpTwoTailCLM x)).summable (by rw [hto]; norm_num)).congr fun n ↦ by
      rw [hto, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [lp_two_real_sq_norm, lp_two_real_sq_norm]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) h1 h2
  rcases eq_or_ne n 0 with rfl | hn
  · change (x 0 - eSingle 0 (x 0) 0) ^ 2 ≤
      (if (0 : ℕ) = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ 0) * x 0) ^ 2
    simp [eSingle_apply]
  · change (x n - eSingle 0 (x 0) n) ^ 2 ≤
      (if n = 0 then (0 : ℝ) else (1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2
    rw [eSingle_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hn, sub_zero,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    have hge : 1 ≤ 1 + (1 / 2 : ℝ) ^ n := le_add_of_nonneg_right (by positivity)
    calc (x n) ^ 2 = 1 ^ 2 * (x n) ^ 2 := by ring
      _ ≤ (1 + (1 / 2 : ℝ) ^ n) ^ 2 * (x n) ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hge 2) (sq_nonneg _)
      _ = ((1 + (1 / 2 : ℝ) ^ n) * x n) ^ 2 := by ring

/-- Non-singleton zero-set witness on infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$
instantiating both the genuinely inexact ($e_k \neq 0$) distance-squared $R$-linear branch and the
exact point-limit $R$-linear branch of `gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub` with
non-constant $c_k$, non-constant $\lambda_k$, and $x_0 \notin \mathrm{zer}\, A_{\mathrm{tail}}$. -/
theorem nonvacuity_lpTwo_nonSingleton_metricSub_rLinear :
    ∃ (x₀ : lp (fun _ : ℕ ↦ ℝ) 2) (c lam η : ℕ → ℝ) (e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2),
      ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∃ z₁ ∈ MonotoneOperator.zeroSet lpTwoTailOp,
        ∃ z₂ ∈ MonotoneOperator.zeroSet lpTwoTailOp, z₁ ≠ z₂) ∧
      x₀ ∉ MonotoneOperator.zeroSet lpTwoTailOp ∧
      c 0 ≠ c 1 ∧ lam 0 ≠ lam 1 ∧ (∀ k, e k ≠ 0) ∧
      Optimization.ConvergesRLinearlyTo
        (fun k ↦ Metric.infDist (gppaIter lpTwoTailOp c lam η e x₀ k)
          (MonotoneOperator.zeroSet lpTwoTailOp) ^ 2) (0 : ℝ) ∧
      ∃ xHat ∈ MonotoneOperator.zeroSet lpTwoTailOp,
        Optimization.ConvergesRLinearlyTo (gppaIter lpTwoTailOp c lam 0 0 x₀) xHat := by
  obtain ⟨hc_ne, hlam_ne, hc_pos, hc_inf, hlam_Ioo, hlam_inf, hlam_sup, _, _, _⟩ :=
    nonconstant_c_lam_bounds
  let c : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  let lam : ℕ → ℝ := fun k ↦ 1 - (1 / 2 : ℝ) / ((k : ℝ) + 2)
  let x₀ : lp (fun _ : ℕ ↦ ℝ) 2 := eSingle 0 1 + eSingle 1 1
  let η : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 2)
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp [η]; positivity
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun _ ↦ eSingle 1 1
  have hx₀_not_mem : x₀ ∉ MonotoneOperator.zeroSet lpTwoTailOp := fun hmem ↦ by
    have h1 := (mem_zeroSet_lpTwoTailOp_iff x₀).mp hmem 1 one_ne_zero
    change eSingle 0 1 1 + eSingle 1 1 1 = 0 at h1
    simp [eSingle_apply] at h1
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x₀‖ ≤ ‖eSingle 0 1‖ + ‖eSingle 1 1‖ := norm_add_le _ _
      _ = 2 := by rw [norm_eSingle, norm_eSingle]; norm_num
  have he_norm : ∀ k, ‖e k‖ = 1 := fun _ ↦ by dsimp [e]; rw [norm_eSingle]; norm_num
  have he_sum : Summable (fun k ↦ η k * ‖e k‖) := by
    have hgeom : Summable (fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 16 : ℝ)
    exact hgeom.congr fun k ↦ by rw [he_norm k, mul_one]; dsimp [η]; rw [pow_add]; norm_num; ring
  have htsum_le : (∑' k, η k * ‖e k‖) ≤ 1 := by
    have htsum_eq : (∑' k : ℕ, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k) = 1 / 12 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    have hcongr : (fun k ↦ η k * ‖e k‖) = fun k : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
      ext k; rw [he_norm k, mul_one]; dsimp [η]; rw [pow_add]; norm_num; ring
    rw [hcongr, htsum_eq]; norm_num
  have hA := isMaximalMonotone_lpTwoTailOp
  have hsub := isSubregularAtZeroOnBall_lpTwoTailOp (δ := 3) (by norm_num)
  have hlam_Icc : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 2 := fun k ↦ ⟨(hlam_Ioo k).1.le, (hlam_Ioo k).2.le⟩
  obtain ⟨hpart1, _, hpart3, _⟩ := gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub
    (c := c) (lam := lam) (η := η) (e := e) (τ := 2) hA hsub hc_pos hlam_Icc
    (fun k ↦ (hη_pos k).le) hc_inf he_sum (by linarith) hx₀_ball
  obtain ⟨_, _, _, _, hrlin_inex⟩ := hpart3 hlam_inf hlam_sup
  have hρ_ge_half : 1 / 2 ≤ ⨆ k, gppaKmRho 1 c lam k := by
    have hρ0_ge : 1 / 2 ≤ gppaKmRho 1 c lam 0 := by
      rw [gppaKmRho_def, gppaKmBeta_def]
      have hc0 : c 0 = 3 / 2 := by dsimp [c]; norm_num
      have hlam0 : lam 0 = 3 / 4 := by dsimp [lam]; norm_num
      rw [hc0, hlam0]; norm_num
    exact hρ0_ge.trans (le_ciSup ⟨1, by rintro _ ⟨k, rfl⟩; exact (hpart1 k).1.2⟩ 0)
  have hε_sum : Summable (fun k ↦ gppaPerturbError lpTwoTailOp c lam η e x₀ k /
      (⨆ i, gppaKmRho 1 c lam i) ^ k) := by
    let x := gppaIter lpTwoTailOp c lam η e x₀
    have h0_mem : (0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ MonotoneOperator.zeroSet lpTwoTailOp :=
      (mem_zeroSet_lpTwoTailOp_iff 0).mpr fun _ _ ↦ rfl
    have hres_le : ∀ k (z : lp (fun _ : ℕ ↦ ℝ) 2),
        ‖MonotoneOperator.resolvent lpTwoTailOp (c k) z‖ ≤ ‖z‖ := fun k z ↦ by
      have hfix : MonotoneOperator.resolvent lpTwoTailOp (c k) 0 = 0 :=
        (hA.isFixedPt_resolvent_iff (hc_pos k)).mpr h0_mem
      have hlip := (hA.lipschitzWith_one_resolvent (hc_pos k)).dist_le_mul z 0
      rwa [dist_eq_norm, dist_eq_norm, hfix, sub_zero, sub_zero, NNReal.coe_one, one_mul] at hlip
    have hlam_le1 : ∀ k, lam k ≤ 1 := fun k ↦ by
      dsimp only [lam]
      linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    have hexact_le : ∀ k, ‖gppaExactStep lpTwoTailOp c lam η e x₀ k‖ ≤ ‖x k‖ := fun k ↦ by
      rw [gppaExactStep_apply]
      calc ‖(1 - lam k) • x k + lam k • MonotoneOperator.resolvent lpTwoTailOp (c k) (x k)‖
          ≤ ‖(1 - lam k) • x k‖ + ‖lam k • MonotoneOperator.resolvent lpTwoTailOp (c k) (x k)‖ :=
            norm_add_le _ _
        _ = (1 - lam k) * ‖x k‖ + lam k * ‖MonotoneOperator.resolvent lpTwoTailOp (c k) (x k)‖ := by
            rw [norm_smul_of_nonneg (sub_nonneg.mpr (hlam_le1 k)),
              norm_smul_of_nonneg (hlam_Ioo k).1.le]
        _ ≤ (1 - lam k) * ‖x k‖ + lam k * ‖x k‖ :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hres_le k (x k)) (hlam_Ioo k).1.le) _
        _ = ‖x k‖ := by ring
    have hx_sum_le : ∀ k, ‖x k‖ ≤ 2 + ∑ i ∈ Finset.range k, η i * ‖e i‖ := fun k ↦ by
      induction k with
      | zero =>
        have hx0_le : ‖x₀‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx₀_ball
        simpa [x] using hx0_le
      | succ k ih =>
        have hsucc : x (k + 1) = gppaExactStep lpTwoTailOp c lam η e x₀ k + η k • e k := by
          dsimp only [x]; rw [gppaIter_succ_eq, gppaExactStep_apply]
        rw [hsucc, Finset.sum_range_succ]
        calc ‖gppaExactStep lpTwoTailOp c lam η e x₀ k + η k • e k‖
            ≤ ‖gppaExactStep lpTwoTailOp c lam η e x₀ k‖ + ‖η k • e k‖ := norm_add_le _ _
          _ ≤ ‖x k‖ + η k * ‖e k‖ :=
              add_le_add (hexact_le k) (norm_smul_of_nonneg (hη_pos k).le (e k)).le
          _ ≤ (2 + ∑ i ∈ Finset.range k, η i * ‖e i‖) + η k * ‖e k‖ := add_le_add ih le_rfl
          _ = 2 + (∑ i ∈ Finset.range k, η i * ‖e i‖ + η k * ‖e k‖) := by ring
    have hx_le3 : ∀ k, ‖x k‖ ≤ 3 := fun k ↦ by
      have hpart_sum := Summable.sum_le_tsum (Finset.range k)
        (fun i _ ↦ mul_nonneg (hη_pos i).le (norm_nonneg _)) he_sum
      linarith [hx_sum_le k]
    refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (gppaPerturbError_nonneg (hη_pos k).le)
      (pow_nonneg (by linarith) _)) (fun k ↦ ?_) (summable_geometric_two.mul_left (19 / 16 : ℝ))
    have hp_le : ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ ≤
        3 := by
      rw [norm_sub_nearestPointProj_zeroSet_eq_infDist hA ⟨0, h0_mem⟩]
      exact (Metric.infDist_le_dist_of_mem h0_mem).trans (by simpa [dist_zero_right] using hx_le3 k)
    have hdiff_le : ‖gppaExactStep lpTwoTailOp c lam η e x₀ k -
        Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ ≤ 9 := by
      have htri : ‖gppaExactStep lpTwoTailOp c lam η e x₀ k -
          Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ ≤
          ‖gppaExactStep lpTwoTailOp c lam η e x₀ k‖ + ‖x k‖ +
            ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ := by
        calc ‖gppaExactStep lpTwoTailOp c lam η e x₀ k -
              Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖
            = ‖gppaExactStep lpTwoTailOp c lam η e x₀ k - x k +
                (x k - Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k))‖ := by
              abel_nf
          _ ≤ ‖gppaExactStep lpTwoTailOp c lam η e x₀ k - x k‖ +
                ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ :=
              norm_add_le _ _
          _ ≤ (‖gppaExactStep lpTwoTailOp c lam η e x₀ k‖ + ‖x k‖) +
                ‖x k - Metric.nearestPointProj (MonotoneOperator.zeroSet lpTwoTailOp) (x k)‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
      linarith [hexact_le k, hx_le3 k]
    have hη_le1 : η k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hε_le : gppaPerturbError lpTwoTailOp c lam η e x₀ k ≤ 19 * η k := by
      rw [gppaPerturbError_eq, he_norm k, mul_one]
      nlinarith [hη_pos k]
    have hpow_ge : (1 / 2 : ℝ) ^ k ≤ (⨆ i, gppaKmRho 1 c lam i) ^ k :=
      pow_le_pow_left₀ (by norm_num) hρ_ge_half k
    calc gppaPerturbError lpTwoTailOp c lam η e x₀ k / (⨆ i, gppaKmRho 1 c lam i) ^ k
        ≤ (19 * η k) / (1 / 2 : ℝ) ^ k :=
          (div_le_div_of_nonneg_left (gppaPerturbError_nonneg (hη_pos k).le)
            (pow_pos (by norm_num) k) hpow_ge).trans
            (div_le_div_of_nonneg_right hε_le (by positivity))
      _ = (19 / 16 : ℝ) * (1 / 2 : ℝ) ^ k := by
          dsimp only [η]
          rw [pow_add, show (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k by
            rw [← mul_pow]; norm_num]
          field_simp [pow_ne_zero k (by norm_num : (1 / 2 : ℝ) ≠ 0)]; ring
  obtain ⟨_, _, _, hpart4⟩ := gppa_rLinear_dist_sq_and_exact_rLinear_of_metricSub
    (c := c) (lam := lam) (η := 0) (e := 0) (τ := 2) hA hsub hc_pos hlam_Icc
    (fun _ ↦ le_rfl) hc_inf (by simp) (by simp; norm_num) hx₀_ball
  obtain ⟨_, xHat, hxHat_mem, _, hrlin_ex⟩ := hpart4 hlam_inf hlam_sup (fun _ ↦ rfl) (fun _ ↦ rfl)
  refine ⟨x₀, c, lam, η, e, not_finiteDimensional_lpTwo, exists_ne_mem_zeroSet_lpTwoTailOp,
    hx₀_not_mem, hc_ne, hlam_ne, fun k hk0 ↦ ?_, hrlin_inex hε_sum, xHat, hxHat_mem, hrlin_ex⟩
  have hn := he_norm k; rw [hk0, norm_zero] at hn; norm_num at hn

end L2NonVacuity

end Papers.arxiv_2203_10720
