module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Zhang, Linglong Dai,
   "Pattern-Division Multiplexing for Continuous-Aperture MIMO", arXiv:2203.14264 (v1),
   https://arxiv.org/abs/2203.14264, DOI: https://doi.org/10.1109/ICC45855.2022.9839220. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14264.ApertureFourier
public import Papers.arxiv_2203_14264.PatternDesign

/-!
# Section III-B.3: Lagrange Multiplier Search, KKT Existence, and Constrained Counterexample

This module formalizes the optimal Lagrange multiplier search of Eq. (27) from Section III-B.3 of
Zijian Zhang and Linglong Dai, "Pattern-Division Multiplexing for Continuous-Aperture MIMO"
(`arXiv:2203.14264v1`), under standard Lean axioms. It proves $O(\zeta^{-2})$ transmit power
decay, nonemptiness and boundedness below of the strictly positive multiplier feasibility set,
monotonicity and strict monotonicity of total transmit power on $(0, \infty)$, continuity of the
WMMSE stationary point and power curve on $(0, \infty)$, intermediate-value existence, uniqueness,
and global constrained KKT optimality of `optLagrangeMultiplier`, a strengthened constrained
counterexample to Eq. (26), and a concrete continuous joint KKT step witness for Algorithm 1 on
`planarAperture2D`.

## Main declarations

- `feasibleMultiplierSet`, `mem_feasibleMultiplierSet_iff`, `optLagrangeMultiplier`,
  `optLagrangeMultiplier_def`: Guarded Lagrange multiplier feasibility set $\{ \zeta > 0 \mid
  \sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}} \}$ and infimum
  multiplier $\zeta^{\mathrm{opt}}$.
- `bddBelow_feasibleMultiplierSet`, `norm_optWmmseFourierVec_le`,
  `qcqpTotalPower_optWmmseFourierVec_le`, `feasibleMultiplierSet_nonempty`,
  `optLagrangeMultiplier_nonneg`, `mem_feasibleMultiplierSet_pos`,
  `isUnit_wmmseQcqpMatrix_of_mem_feasibleMultiplierSet`: Boundedness below, $O(\zeta^{-1})$ vector
  and $O(\zeta^{-2})$ power decay bounds, nonemptiness for $P_{\mathrm{T}} > 0$, nonnegativity,
  and guaranteed positive-definite invertibility on `feasibleMultiplierSet`.
- `qcqpTotalPower_optWmmseFourierVec_antitone`, `qcqpTotalPower_optWmmseFourierVec_strictAntiOn`,
  `continuousOn_optWmmseFourierVec`, `continuousOn_qcqpTotalPower_optWmmseFourierVec`:
  Antitonicity, strict antitonicity under a nontrivial active channel, and continuity of the
  stationary solution and total power curve on $(0, \infty)$.
- `exists_pos_kkt_multiplier_of_lt_power`, `optLagrangeMultiplier_eq_zero_of_forall_pos_le`,
  `zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit`,
  `optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit`: Intermediate-value KKT root existence,
  uniqueness, complementary slackness, and global constrained optimality of `optLagrangeMultiplier`
  in the power-limited regime, vanishing infimum multiplier $\zeta^{\mathrm{opt}} = 0$ in the
  unconstrained regime, totalization trap at $\zeta = 0$ when `wmmseQcqpMatrix N ρ H 0` is singular
  (e.g., $K < 3N_F$), and exact coincidence with the unguarded $\zeta \ge 0$ infimum whenever
  `wmmseQcqpMatrix N ρ H 0` is invertible.
- `errata_eq26_distinct_rho_constrained_counterexample`: Strengthened $K = 2$ distinct-weight
  constrained counterexample to Eq. (26) showing that `optPaperFourierVec` at $\zeta = 1$ is
  power-feasible yet strictly suboptimal relative to `optWmmseFourierVec` at the exact KKT
  multiplier $\zeta^{\mathrm{opt}} = 1$, and remains strictly suboptimal across all feasible
  $\zeta \in \mathbb{R}$.
- `exists_algorithm1_kkt_step_planarAperture2D`,
  `errata_alg1_printed_order_sumRate_decrease_counterexample`: Multi-user, multi-mode continuous
  Algorithm 1 KKT step witness on `(planarAperture2D 1 1, planarApertureMeasure 1 1)` in the
  standard WMMSE order ($\bm{\psi}$ before $\bm{\rho}$), and continuous counterexample showing
  strict sum-rate decrease under the literal printed Algorithm 1 order ($\bm{\rho}$ before
  $\bm{\psi}$).

## Source correspondence

- Section III-B.3, Eq. (27): `feasibleMultiplierSet`,
  `optLagrangeMultiplier`, `exists_pos_kkt_multiplier_of_lt_power`,
  `optLagrangeMultiplier_eq_zero_of_forall_pos_le`,
  `zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit`,
  `optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit`. Note that `feasibleMultiplierSet` guards
  $\zeta > 0$ rather than $\zeta \ge 0$ so that `wmmseQcqpMatrix` is strictly positive definite
  and invertible on the entire feasibility set even when $K < 3N_F$ makes the $\zeta = 0$ Hessian
  singular, avoiding Mathlib's singular-matrix zero inverse while coinciding with the $\zeta \ge 0$
  infimum whenever `wmmseQcqpMatrix N ρ H 0` is invertible and still giving
  `optLagrangeMultiplier = 0` in the unconstrained regime.
- Section III-B.3, Eq. (26):
  `errata_eq26_distinct_rho_constrained_counterexample`.
- Section III-B, Algorithm 1 and Section IV-A:
  `exists_algorithm1_kkt_step_planarAperture2D`,
  `errata_alg1_printed_order_sumRate_decrease_counterexample`.

## Formalization Notes

- **Section III-B, Algorithm 1 (lines 308–309)**: Algorithm 1 prints `Update ρ` before
  `Update ψ`, whereas `exists_algorithm1_kkt_step_planarAperture2D` (via
  `sumRate_le_reconstructOptPattern_of_kkt`) updates $\bm{\psi}$ before $\bm{\rho}$.
  `errata_alg1_printed_order_sumRate_decrease_counterexample` exhibits a continuous $K = 2$,
  $N_F = 2$ system on `(planarAperture2D 1 1, planarApertureMeasure 1 1)` where updating $\bm{\rho}$
  before $\bm{\psi}$ strictly decreases $R_{\mathrm{sum}}$ in a single KKT step
  ($\log_2(1924/625) < \log_2 4 = 2$).
- **Section III-B.3, Eq. (27)**: Whenever `wmmseQcqpMatrix N ρ H 0` is singular (such as
  $K < 3N_F$), Mathlib's totalized `Matrix.inv` evaluates `(wmmseQcqpMatrix N ρ H 0)⁻¹ = 0`, which
  would spuriously place $\zeta = 0$ in $\{\zeta \ge 0 \mid \sum_k \|\mathbf{w}_k(\zeta)\|^2 \le
  P_{\mathrm{T}}\}$ (`zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit`). Guarding $\zeta > 0$
  in `feasibleMultiplierSet` avoids this artifact while agreeing identically with the $\zeta \ge 0$
  infimum whenever `wmmseQcqpMatrix N ρ H 0` is invertible
  (`optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit`).
- **Section III-B.3, Eq. (26)**: Extending
  `errata_eq26_distinct_rho_counterexample` to the power-constrained problem $\mathcal{P}_5$ with
  $K = 2$, $\bm{\rho} = (1, 2)$, $\mathbf{h}_0 = \mathbf{h}_1 = \mathbf{e}_0$, and $P_{\mathrm{T}}
  = 5/16$, the exact KKT multiplier is $\zeta^{\mathrm{opt}} = 1$ with tight power $5/16$ and
  objective $-25/16$, whereas the literal printed update at $\zeta = 1$ is also power-feasible
  ($61/225 \le 5/16$) with strictly worse objective $-327/225$ (and fails to match the true KKT
  optimum for every $\zeta \in \mathbb{R}$).
-/

public section

namespace Papers.arxiv_2203_14264

open MeasureTheory Complex Matrix Set
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Elementwise

/-! ### Section III-B.3: Guarded Lagrange Multiplier Feasibility Set (Eq. (27)) -/

/-- Guarded Lagrange multiplier feasibility set
$\{\zeta > 0 \mid \sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}}\}$
for subproblem $\mathcal{P}_5$ (Eq. (27)), enforcing strict positivity $\zeta > 0$ so that
`wmmseQcqpMatrix N ρ H ζ` is positive definite and invertible throughout the feasibility set. -/
@[nolint defsWithUnderscore]
def feasibleMultiplierSet {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) : Set ℝ :=
  {ζ : ℝ | 0 < ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T}

/-- Membership characterization for `feasibleMultiplierSet`. -/
@[simp, grind =]
theorem mem_feasibleMultiplierSet_iff {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T ζ : ℝ) :
    ζ ∈ feasibleMultiplierSet N ρ H P_T ↔
      0 < ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T :=
  Iff.rfl

/-- Optimal Lagrange multiplier $\zeta^{\mathrm{opt}} = \inf \{ \zeta > 0 \mid
\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}} \}$ of Eq. (27). -/
@[nolint defsWithUnderscore]
noncomputable def optLagrangeMultiplier {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) : ℝ :=
  sInf (feasibleMultiplierSet N ρ H P_T)

/-- Definitional unfolding lemma for `optLagrangeMultiplier`. -/
theorem optLagrangeMultiplier_def {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) :
    optLagrangeMultiplier N ρ H P_T = sInf (feasibleMultiplierSet N ρ H P_T) := by rfl

/-- Any element of `feasibleMultiplierSet` is strictly positive. -/
theorem mem_feasibleMultiplierSet_pos {K : ℕ} {N : Fin 3 → ℕ}
    {ρ : Fin K → ℝ} {H : Fin K → FourierVec N} {P_T ζ : ℝ}
    (hζ : ζ ∈ feasibleMultiplierSet N ρ H P_T) :
    0 < ζ := ((mem_feasibleMultiplierSet_iff N ρ H P_T ζ).mp hζ).1

/-- `feasibleMultiplierSet` is bounded below by $0$. -/
theorem bddBelow_feasibleMultiplierSet {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) :
    BddBelow (feasibleMultiplierSet N ρ H P_T) :=
  ⟨0, fun _ hζ ↦ (mem_feasibleMultiplierSet_pos hζ).le⟩

/-- The optimal Lagrange multiplier `optLagrangeMultiplier` is always nonnegative. -/
theorem optLagrangeMultiplier_nonneg {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ) :
    0 ≤ optLagrangeMultiplier N ρ H P_T := by
  rw [optLagrangeMultiplier_def]
  exact Real.sInf_nonneg fun _ hζ ↦ (mem_feasibleMultiplierSet_pos hζ).le

/-- Every $\zeta \in \mathrm{feasibleMultiplierSet}$ produces an invertible WMMSE Hessian matrix
`wmmseQcqpMatrix N ρ H ζ` when $\rho_j \ge 0$ for all $j$. -/
theorem isUnit_wmmseQcqpMatrix_of_mem_feasibleMultiplierSet {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : ζ ∈ feasibleMultiplierSet N ρ H P_T) :
    IsUnit (wmmseQcqpMatrix N ρ H ζ) :=
  isUnit_wmmseQcqpMatrix N ρ H hρ (mem_feasibleMultiplierSet_pos hζ)

private theorem fourierMatVecMul_sum {ι : Type*} (N : Fin 3 → ℕ)
    (s : Finset ι) (f : ι → FourierMat N) (v : FourierVec N) :
    fourierMatVecMul N (∑ j ∈ s, f j) v = ∑ j ∈ s, fourierMatVecMul N (f j) v := by
  classical
  refine Finset.induction_on s (by simp) fun j t hj ht ↦ ?_
  rw [Finset.sum_insert hj, Finset.sum_insert hj, fourierMatVecMul_add_left, ht]

private theorem re_inner_wmmseQcqpMatrix_self {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ : ℝ) (v : FourierVec N) :
    (⟪v, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) v⟫_ℂ).re =
      (∑ j : Fin K, ρ j * ‖⟪H j, v⟫_ℂ‖ ^ 2) + ζ * ‖v‖ ^ 2 := by
  rw [wmmseQcqpMatrix_def, fourierMatVecMul_add_left, inner_add_right, Complex.add_re,
    fourierMatVecMul_sum, inner_sum, Complex.re_sum, fourierMatVecMul_smul_left,
    fourierMatVecMul_one, inner_smul_right, Complex.re_ofReal_mul]
  have hnorm : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hnorm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fourierMatVecMul_smul_left, inner_smul_right, Complex.re_ofReal_mul,
    fourierMatVecMul_fourierOuterProd, inner_smul_right, ← inner_conj_symm v (H j),
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Pointwise $O(\zeta^{-1})$ Euclidean norm decay bound
$\|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\| \le \rho_k \|\mathbf{h}_k\| / \zeta$ for $\rho_j \ge 0$
and $\zeta > 0$. -/
theorem norm_optWmmseFourierVec_le {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) (k : Fin K) :
    ‖optWmmseFourierVec N ρ H ζ k‖ ≤ ρ k * ‖H k‖ / ζ := by
  let w := optWmmseFourierVec N ρ H ζ k
  have hquad_nonneg : 0 ≤ ∑ j : Fin K, ρ j * ‖⟪H j, w⟫_ℂ‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hρ j) (sq_nonneg _)
  have hlower : ζ * ‖w‖ ^ 2 ≤ (⟪w, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) w⟫_ℂ).re := by
    rw [re_inner_wmmseQcqpMatrix_self]; linarith
  have hupper : (⟪w, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ) w⟫_ℂ).re ≤
      (ρ k * ‖H k‖) * ‖w‖ := by
    rw [fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ k,
      inner_smul_right, Complex.re_ofReal_mul]
    have hre : (⟪w, H k⟫_ℂ).re ≤ ‖w‖ * ‖H k‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm w (H k))
    linarith [mul_le_mul_of_nonneg_left hre (hρ k)]
  have hle : ζ * ‖w‖ ^ 2 ≤ (ρ k * ‖H k‖) * ‖w‖ := hlower.trans hupper
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact div_nonneg (mul_nonneg (hρ k) (norm_nonneg _)) hζ.le
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have hmul : (ζ * ‖w‖) * ‖w‖ ≤ (ρ k * ‖H k‖) * ‖w‖ := by rw [mul_assoc, ← sq]; exact hle
    rw [le_div_iff₀ hζ, mul_comm]; exact le_of_mul_le_mul_right hmul hw_pos

/-- Total transmit power $O(\zeta^{-2})$ decay bound
$\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le
(\sum_{k=1}^K (\rho_k \|\mathbf{h}_k\|)^2) / \zeta^2$ for $\rho_j \ge 0$ and $\zeta > 0$. -/
theorem qcqpTotalPower_optWmmseFourierVec_le {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ : 0 < ζ) :
    qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤
      (∑ k : Fin K, (ρ k * ‖H k‖) ^ 2) / ζ ^ 2 := by
  rw [qcqpTotalPower_def, Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa [div_pow] using pow_le_pow_left₀ (norm_nonneg _)
    (norm_optWmmseFourierVec_le N ρ H hρ hζ k) 2

private theorem div_sq_le_of_sqrt_div_le {C P_T ζ : ℝ}
    (hC : 0 ≤ C) (hP : 0 < P_T) (hζ : 0 < ζ) (hle : Real.sqrt (C / P_T) ≤ ζ) :
    C / ζ ^ 2 ≤ P_T := by
  have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  rw [Real.sq_sqrt (div_nonneg hC hP.le)] at hpow
  have hC_le : C ≤ P_T * ζ ^ 2 := by linarith [(div_le_iff₀ hP).mp hpow]
  exact (div_le_iff₀ (sq_pos_of_pos hζ)).mpr (by linarith)

/-- For nonnegative weights $\rho_j \ge 0$ and strictly positive budget $P_{\mathrm{T}} > 0$,
the guarded feasibility set `feasibleMultiplierSet` is always nonempty. -/
theorem feasibleMultiplierSet_nonempty {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hP : 0 < P_T) :
    (feasibleMultiplierSet N ρ H P_T).Nonempty := by
  let C : ℝ := ∑ k : Fin K, (ρ k * ‖H k‖) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  let ζ : ℝ := Real.sqrt (C / P_T) + 1
  have hζ_pos : 0 < ζ := by positivity
  have hdiv_le := div_sq_le_of_sqrt_div_le hC hP hζ_pos (by simp [ζ])
  exact ⟨ζ, (mem_feasibleMultiplierSet_iff N ρ H P_T ζ).mpr
    ⟨hζ_pos, (qcqpTotalPower_optWmmseFourierVec_le N ρ H hρ hζ_pos).trans hdiv_le⟩⟩

/-! ### Monotonicity, Continuity, and IVT Existence of the KKT Multiplier -/

private theorem wmmseQcqpMatrix_eq_add_sub {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (ζ₁ ζ₂ : ℝ) :
    wmmseQcqpMatrix N ρ H ζ₂ =
      wmmseQcqpMatrix N ρ H ζ₁ + ((ζ₂ - ζ₁ : ℝ) : ℂ) • (1 : FourierMat N) := by
  rw [wmmseQcqpMatrix_def, wmmseQcqpMatrix_def]; ext p q; simp [Complex.ofReal_sub, sub_smul]

private theorem norm_sq_optWmmseFourierVec_sub_eq {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ₁ ζ₂ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ < ζ₂) (k : Fin K) :
    let w₁ := optWmmseFourierVec N ρ H ζ₁ k
    let w₂ := optWmmseFourierVec N ρ H ζ₂ k
    let d := w₁ - w₂
    fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d = ((ζ₂ - ζ₁ : ℝ) : ℂ) • w₂ ∧
      ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 = ‖d‖ ^ 2 + 2 * (ζ₂ - ζ₁)⁻¹ *
        (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d⟫_ℂ).re := by
  have hζ₂ : 0 < ζ₂ := hζ₁.trans hζ₁₂
  have hdiff_ne : ζ₂ - ζ₁ ≠ 0 := sub_ne_zero.mpr hζ₁₂.ne'
  let w₁ := optWmmseFourierVec N ρ H ζ₁ k
  let w₂ := optWmmseFourierVec N ρ H ζ₂ k
  let d := w₁ - w₂
  have h1 := fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ₁ k
  have h2 := fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ₂ k
  have hmat := wmmseQcqpMatrix_eq_add_sub N ρ H ζ₁ ζ₂
  have hAd : fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d = ((ζ₂ - ζ₁ : ℝ) : ℂ) • w₂ := by
    have h2' : fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) w₂ +
        ((ζ₂ - ζ₁ : ℝ) : ℂ) • w₂ = (ρ k : ℂ) • H k := by
      simpa [hmat, fourierMatVecMul_add_left, fourierMatVecMul_smul_left,
        fourierMatVecMul_one] using h2
    calc
      fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) (w₁ - w₂)
          = fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) w₁ -
              fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) w₂ := fourierMatVecMul_sub _ _ _ _
      _ = (ρ k : ℂ) • H k - fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) w₂ := by rw [h1]
      _ = ((ζ₂ - ζ₁ : ℝ) : ℂ) • w₂ := by rw [← h2']; abel
  have hw₂_eq : w₂ = (((ζ₂ - ζ₁)⁻¹ : ℝ) : ℂ) •
      fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d := by
    rw [hAd, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hdiff_ne, Complex.ofReal_one,
      one_smul]
  have hnorm_sq : ‖w₁‖ ^ 2 = ‖d‖ ^ 2 + 2 * (⟪d, w₂⟫_ℂ).re + ‖w₂‖ ^ 2 := by
    have hdw : d + w₂ = w₁ := sub_add_cancel w₁ w₂
    rw [← hdw]; exact norm_add_sq (𝕜 := ℂ) d w₂
  have hinner : (⟪d, w₂⟫_ℂ).re = (ζ₂ - ζ₁)⁻¹ *
      (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d⟫_ℂ).re := by
    rw [hw₂_eq, inner_smul_right, Complex.re_ofReal_mul]
  refine ⟨hAd, ?_⟩; rw [hnorm_sq, hinner]; ring

private theorem mul_re_inner_wmmseQcqpMatrix_nonneg {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ₁ ζ₂ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ < ζ₂) (d : FourierVec N) :
    0 ≤ 2 * (ζ₂ - ζ₁)⁻¹ *
      (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d⟫_ℂ).re := by
  have hquad : 0 ≤ (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ₁) d⟫_ℂ).re := by
    rw [inner_fourierMatVecMul_eq_dotProduct]
    exact (posSemidef_wmmseQcqpMatrix N ρ H hρ hζ₁.le).re_dotProduct_nonneg _
  exact mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_pos.mpr hζ₁₂).le)) hquad

/-- Antitonicity of the optimal QCQP transmit power with respect to the Lagrange multiplier
$\zeta \in (0, \infty)$: for $\rho_j \ge 0$ and $0 < \zeta_1 \le \zeta_2$,
$\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta_2)\|^2 \le
\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta_1)\|^2$. -/
theorem qcqpTotalPower_optWmmseFourierVec_antitone {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {ζ₁ ζ₂ : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hζ₁ : 0 < ζ₁) (hζ₁₂ : ζ₁ ≤ ζ₂) :
    qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₂) ≤
      qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₁) := by
  rcases eq_or_lt_of_le hζ₁₂ with rfl | hlt
  · exact le_rfl
  · rw [qcqpTotalPower_def, qcqpTotalPower_def]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    linarith [(norm_sq_optWmmseFourierVec_sub_eq N ρ H hρ hζ₁ hlt k).2,
      mul_re_inner_wmmseQcqpMatrix_nonneg N ρ H hρ hζ₁ hlt
        (optWmmseFourierVec N ρ H ζ₁ k - optWmmseFourierVec N ρ H ζ₂ k),
      sq_nonneg ‖optWmmseFourierVec N ρ H ζ₁ k - optWmmseFourierVec N ρ H ζ₂ k‖]

/-- `AntitoneOn` formulation of `qcqpTotalPower_optWmmseFourierVec_antitone` on
$\mathrm{Ioi}(0)$. -/
theorem qcqpTotalPower_optWmmseFourierVec_antitoneOn {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (hρ : ∀ j, 0 ≤ ρ j) :
    AntitoneOn (fun ζ ↦ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ)) (Set.Ioi 0) :=
  fun _ hζ₁ _ _ hζ₁₂ ↦ qcqpTotalPower_optWmmseFourierVec_antitone N ρ H hρ hζ₁ hζ₁₂

/-- Strict antitonicity of the optimal QCQP transmit power on $(0, \infty)$ whenever at least one
user has nonzero weight $\rho_k \neq 0$ and nonzero effective channel vector
$\mathbf{h}_k \neq 0$. -/
theorem qcqpTotalPower_optWmmseFourierVec_strictAntiOn {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N)
    (hρ : ∀ j, 0 ≤ ρ j) (hne : ∃ k, ρ k ≠ 0 ∧ H k ≠ 0) :
    StrictAntiOn (fun ζ ↦ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ)) (Set.Ioi 0) := by
  intro ζ₁ hζ₁ ζ₂ _ hζ₁₂
  have hζ₂ : 0 < ζ₂ := hζ₁.trans hζ₁₂
  rcases hne with ⟨k, hρk, hHk⟩
  dsimp only; rw [qcqpTotalPower_def, qcqpTotalPower_def]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · linarith [(norm_sq_optWmmseFourierVec_sub_eq N ρ H hρ hζ₁ hζ₁₂ j).2,
      mul_re_inner_wmmseQcqpMatrix_nonneg N ρ H hρ hζ₁ hζ₁₂
        (optWmmseFourierVec N ρ H ζ₁ j - optWmmseFourierVec N ρ H ζ₂ j),
      sq_nonneg ‖optWmmseFourierVec N ρ H ζ₁ j - optWmmseFourierVec N ρ H ζ₂ j‖]
  · have ⟨hAd, hdiff⟩ := norm_sq_optWmmseFourierVec_sub_eq N ρ H hρ hζ₁ hζ₁₂ k
    have hw₂_ne : optWmmseFourierVec N ρ H ζ₂ k ≠ 0 := by
      intro hw₀
      have hmul := fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ₂ k
      rw [hw₀, fourierMatVecMul_zero] at hmul
      exact absurd hmul.symm (smul_ne_zero (Complex.ofReal_ne_zero.mpr hρk) hHk)
    have hd_ne : optWmmseFourierVec N ρ H ζ₁ k - optWmmseFourierVec N ρ H ζ₂ k ≠ 0 := by
      intro hd₀; rw [hd₀, fourierMatVecMul_zero] at hAd
      exact absurd hAd.symm
        (smul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hζ₁₂).ne') hw₂_ne)
    linarith [sq_pos_of_pos (norm_pos_iff.mpr hd_ne),
      mul_re_inner_wmmseQcqpMatrix_nonneg N ρ H hρ hζ₁ hζ₁₂
        (optWmmseFourierVec N ρ H ζ₁ k - optWmmseFourierVec N ρ H ζ₂ k)]

private theorem continuous_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) :
    Continuous (fun ζ : ℝ ↦ wmmseQcqpMatrix N ρ H ζ) := by
  rw [show (fun ζ : ℝ ↦ wmmseQcqpMatrix N ρ H ζ) = fun ζ : ℝ ↦
    (∑ j : Fin K, (ρ j : ℂ) • fourierOuterProd N (H j) (H j)) + (ζ : ℂ) • (1 : FourierMat N)
    from funext (wmmseQcqpMatrix_def N ρ H)]
  exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)

private theorem continuousOn_inv_wmmseQcqpMatrix {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (hρ : ∀ j, 0 ≤ ρ j) :
    ContinuousOn (fun ζ : ℝ ↦ (wmmseQcqpMatrix N ρ H ζ)⁻¹) (Set.Ioi 0) := by
  have hinv : (fun ζ : ℝ ↦ (wmmseQcqpMatrix N ρ H ζ)⁻¹) =
      fun ζ ↦ (wmmseQcqpMatrix N ρ H ζ).det⁻¹ • (wmmseQcqpMatrix N ρ H ζ).adjugate := by
    ext ζ p q; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hinv]
  have hc := continuous_wmmseQcqpMatrix N ρ H
  exact (hc.matrix_det.continuousOn.inv₀ fun ζ hζ ↦
    (isUnit_det_wmmseQcqpMatrix N ρ H hρ hζ).ne_zero).smul hc.matrix_adjugate.continuousOn

/-- Continuity of the WMMSE stationary-point coefficient map $\zeta \mapsto
\mathbf{w}^{\mathrm{opt}}(\zeta)$ on $(0, \infty)$ for nonnegative weights $\rho_j \ge 0$. -/
theorem continuousOn_optWmmseFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (hρ : ∀ j, 0 ≤ ρ j) :
    ContinuousOn (optWmmseFourierVec N ρ H) (Set.Ioi 0) := by
  rw [continuousOn_pi]; intro k
  rw [show (fun ζ : ℝ ↦ optWmmseFourierVec N ρ H ζ k) = fun ζ ↦
    (ρ k : ℂ) • fourierMatVecMul N (wmmseQcqpMatrix N ρ H ζ)⁻¹ (H k) from
    funext fun ζ ↦ optWmmseFourierVec_def N ρ H ζ k]
  have hmul : Continuous (fun M : FourierMat N ↦ fourierMatVecMul N M (H k)) := by
    rw [show (fun M : FourierMat N ↦ fourierMatVecMul N M (H k)) =
      fun M ↦ WithLp.toLp 2 (M *ᵥ (H k).ofLp) from funext fun M ↦ fourierMatVecMul_def N M _]
    exact (PiLp.continuous_toLp 2 (fun _ ↦ ℂ)).comp
      (Continuous.matrix_mulVec continuous_id continuous_const)
  exact (hmul.comp_continuousOn (continuousOn_inv_wmmseQcqpMatrix N ρ H hρ)).const_smul
    (ρ k : ℂ)

/-- Continuity of the total transmit power $\zeta \mapsto
\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2$ on $(0, \infty)$ for nonnegative weights
$\rho_j \ge 0$. -/
theorem continuousOn_qcqpTotalPower_optWmmseFourierVec {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (hρ : ∀ j, 0 ≤ ρ j) :
    ContinuousOn (fun ζ ↦ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ)) (Set.Ioi 0) := by
  rw [show (fun ζ ↦ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ)) =
    fun ζ ↦ ∑ k : Fin K, ‖optWmmseFourierVec N ρ H ζ k‖ ^ 2 from
    funext fun ζ ↦ qcqpTotalPower_def N _]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦ (((continuous_apply k).comp_continuousOn
    (continuousOn_optWmmseFourierVec N ρ H hρ)).norm).pow 2

/-- **Existence, uniqueness, complementary slackness, and global KKT optimality in the
power-limited regime**: If $\rho_j \ge 0$, $P_{\mathrm{T}} > 0$, and there exists $\zeta_0 > 0$
whose unconstrained WMMSE iterate exceeds the budget $P_{\mathrm{T}}$, then
$\zeta^{\mathrm{opt}} = \mathrm{optLagrangeMultiplier}(N, \rho, H, P_{\mathrm{T}}) > 0$ is the
unique positive multiplier achieving equality $\sum_k \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2
= P_{\mathrm{T}}$, satisfies complementary slackness, and globally minimizes `qcqpObjective`
over all power-feasible $\mathbf{W}$. -/
theorem exists_pos_kkt_multiplier_of_lt_power {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T : ℝ}
    (hρ : ∀ j, 0 ≤ ρ j) (hP : 0 < P_T)
    (h_lt : ∃ ζ₀ > 0, P_T < qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₀)) :
    0 < optLagrangeMultiplier N ρ H P_T ∧
      qcqpTotalPower N (optWmmseFourierVec N ρ H (optLagrangeMultiplier N ρ H P_T)) = P_T ∧
      (∀ ζ > 0, qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) = P_T →
        ζ = optLagrangeMultiplier N ρ H P_T) ∧
      optLagrangeMultiplier N ρ H P_T *
        (qcqpTotalPower N (optWmmseFourierVec N ρ H (optLagrangeMultiplier N ρ H P_T)) - P_T) =
        0 ∧
      (∀ W : Fin K → FourierVec N, qcqpTotalPower N W ≤ P_T →
        qcqpObjective N ρ H (optWmmseFourierVec N ρ H (optLagrangeMultiplier N ρ H P_T)) ≤
          qcqpObjective N ρ H W) := by
  rcases h_lt with ⟨ζ₀, hζ₀_pos, hζ₀_gt⟩
  have hne_active : ∃ k, ρ k ≠ 0 ∧ H k ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hw_zero : ∀ k : Fin K, optWmmseFourierVec N ρ H ζ₀ k = 0 := fun k ↦ by
      by_cases hρk : ρ k = 0
      · simp [optWmmseFourierVec_def, hρk]
      · simp [optWmmseFourierVec_def, hnone k hρk]
    rw [qcqpTotalPower_def] at hζ₀_gt; simp [hw_zero] at hζ₀_gt; linarith
  let C : ℝ := ∑ k : Fin K, (ρ k * ‖H k‖) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  let ζ₁ : ℝ := max (ζ₀ + 1) (Real.sqrt (C / P_T) + 1)
  have hζ₀₁ : ζ₀ ≤ ζ₁ := le_trans (by linarith) (le_max_left _ _)
  have hζ₁_pos : 0 < ζ₁ := lt_of_lt_of_le hζ₀_pos hζ₀₁
  have hdiv_le := div_sq_le_of_sqrt_div_le hC hP hζ₁_pos (le_trans (by simp) (le_max_right _ _))
  have hζ₁_le : qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₁) ≤ P_T :=
    (qcqpTotalPower_optWmmseFourierVec_le N ρ H hρ hζ₁_pos).trans hdiv_le
  have hsub : Set.Icc ζ₀ ζ₁ ⊆ Set.Ioi 0 := fun _ hx ↦ lt_of_lt_of_le hζ₀_pos hx.1
  have hivt := intermediate_value_Icc hζ₀₁
    ((continuousOn_qcqpTotalPower_optWmmseFourierVec N ρ H hρ).mono hsub).neg
  have hmem_Icc : -P_T ∈ Set.Icc (-qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₀))
      (-qcqpTotalPower N (optWmmseFourierVec N ρ H ζ₁)) := ⟨by linarith, by linarith⟩
  rcases hivt hmem_Icc with ⟨ζ_eq, hζ_eq_Icc, hneg_eq⟩
  have hζ_eq_pos : 0 < ζ_eq := lt_of_lt_of_le hζ₀_pos hζ_eq_Icc.1
  have hζ_eq_pow : qcqpTotalPower N (optWmmseFourierVec N ρ H ζ_eq) = P_T := neg_inj.mp hneg_eq
  have hζ_eq_mem : ζ_eq ∈ feasibleMultiplierSet N ρ H P_T :=
    (mem_feasibleMultiplierSet_iff N ρ H P_T ζ_eq).mpr ⟨hζ_eq_pos, hζ_eq_pow.le⟩
  have hstrict := qcqpTotalPower_optWmmseFourierVec_strictAntiOn N ρ H hρ hne_active
  have hmult_eq : optLagrangeMultiplier N ρ H P_T = ζ_eq := by
    rw [optLagrangeMultiplier_def]
    refine le_antisymm (csInf_le (bddBelow_feasibleMultiplierSet N ρ H P_T) hζ_eq_mem)
      (le_csInf ⟨ζ_eq, hζ_eq_mem⟩ fun ζ hζ ↦ ?_)
    have hζ_info := (mem_feasibleMultiplierSet_iff N ρ H P_T ζ).mp hζ
    by_contra hlt
    have hpow_gt := hstrict hζ_info.1 hζ_eq_pos (lt_of_not_ge hlt)
    linarith [hζ_info.2]
  have hopt_pos : 0 < optLagrangeMultiplier N ρ H P_T := hmult_eq.symm ▸ hζ_eq_pos
  have hopt_pow : qcqpTotalPower N (optWmmseFourierVec N ρ H (optLagrangeMultiplier N ρ H P_T)) =
      P_T := hmult_eq.symm ▸ hζ_eq_pow
  have hslack : optLagrangeMultiplier N ρ H P_T *
      (qcqpTotalPower N (optWmmseFourierVec N ρ H (optLagrangeMultiplier N ρ H P_T)) - P_T) = 0 :=
    by rw [hopt_pow, sub_self, mul_zero]
  exact ⟨hopt_pos, hopt_pow, fun ζ hζ_pos hζ_pow ↦
    hstrict.injOn hζ_pos hopt_pos (hζ_pow.trans hopt_pow.symm), hslack,
    fun W hW ↦ qcqpObjective_optWmmseFourierVec_le_of_kkt N ρ H hρ hopt_pos hslack hW⟩

/-- **Unconstrained regime**: If every $\zeta > 0$ already produces a power-feasible stationary
vector $\sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}}$, then the
infimum Lagrange multiplier is $\zeta^{\mathrm{opt}} = 0$. -/
theorem optLagrangeMultiplier_eq_zero_of_forall_pos_le {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T : ℝ}
    (h_all : ∀ ζ > 0, qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T) :
    optLagrangeMultiplier N ρ H P_T = 0 := by
  refine le_antisymm ?_ (optLagrangeMultiplier_nonneg N ρ H P_T)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add, optLagrangeMultiplier_def]
  exact csInf_le (bddBelow_feasibleMultiplierSet N ρ H P_T)
    ((mem_feasibleMultiplierSet_iff N ρ H P_T ε).mpr ⟨hε, h_all ε hε⟩)

/-- When `wmmseQcqpMatrix N ρ H 0` is singular (for instance whenever $K < 3N_F$), Mathlib's
totalized matrix inverse evaluates `(wmmseQcqpMatrix N ρ H 0)⁻¹ = 0`, placing $\zeta = 0$ in the
naive unguarded set $\{\zeta \ge 0 \mid \sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le
P_{\mathrm{T}}\}$ for every $P_{\mathrm{T}} \ge 0$ and collapsing its `sInf` to $0$ (even when
$0 < \mathrm{optLagrangeMultiplier}$). This justifies the strict positivity guard $\zeta > 0$ in
`feasibleMultiplierSet`. -/
theorem zero_mem_nonneg_totalized_multiplierSet_of_not_isUnit {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) {P_T : ℝ}
    (h_sing : ¬ IsUnit (wmmseQcqpMatrix N ρ H 0)) (hP : 0 ≤ P_T) :
    (0 : ℝ) ∈ {ζ : ℝ | 0 ≤ ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T} ∧
      sInf {ζ : ℝ | 0 ≤ ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T} = 0 := by
  have hdet : ¬ IsUnit (wmmseQcqpMatrix N ρ H 0).det :=
    fun h ↦ h_sing ((Matrix.isUnit_iff_isUnit_det _).mpr h)
  have hinv : (wmmseQcqpMatrix N ρ H 0)⁻¹ = 0 := by
    rw [Matrix.inv_def, Ring.inverse_non_unit _ hdet, zero_smul]
  have hvec0 : ∀ k, optWmmseFourierVec N ρ H 0 k = 0 := fun k ↦ by
    rw [optWmmseFourierVec_def, hinv, fourierMatVecMul_zero_left, smul_zero]
  have hpow0 : qcqpTotalPower N (optWmmseFourierVec N ρ H 0) = 0 := by
    simp [qcqpTotalPower_def, hvec0]
  have hmem : (0 : ℝ) ∈
      {ζ : ℝ | 0 ≤ ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T} :=
    ⟨le_rfl, by rw [hpow0]; exact hP⟩
  refine ⟨hmem, le_antisymm ?_ (Real.sInf_nonneg fun _ hx ↦ hx.1)⟩
  exact csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hmem

/-- Whenever `wmmseQcqpMatrix N ρ H 0` is invertible (`IsUnit`) and $\rho_j \ge 0$, the guarded
multiplier `optLagrangeMultiplier` ($\zeta > 0$) coincides identically with the unguarded infimum
$\inf \{ \zeta \ge 0 \mid \sum_{k=1}^K \|\mathbf{w}_k^{\mathrm{opt}}(\zeta)\|^2 \le P_{\mathrm{T}}
\}$ of Eq. (27). -/
theorem optLagrangeMultiplier_eq_sInf_nonneg_of_isUnit {K : ℕ} (N : Fin 3 → ℕ)
    (ρ : Fin K → ℝ) (H : Fin K → FourierVec N) (P_T : ℝ)
    (hρ : ∀ j, 0 ≤ ρ j) (h0 : IsUnit (wmmseQcqpMatrix N ρ H 0)) :
    optLagrangeMultiplier N ρ H P_T =
      sInf {ζ : ℝ | 0 ≤ ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T} := by
  let S_nonneg : Set ℝ :=
    {ζ : ℝ | 0 ≤ ζ ∧ qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤ P_T}
  change optLagrangeMultiplier N ρ H P_T = sInf S_nonneg
  by_cases hmem0 : qcqpTotalPower N (optWmmseFourierVec N ρ H 0) ≤ P_T
  · have hmem : (0 : ℝ) ∈ S_nonneg := ⟨le_rfl, hmem0⟩
    have hsInf0 : sInf S_nonneg = 0 :=
      le_antisymm (csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hmem) (Real.sInf_nonneg fun _ hx ↦ hx.1)
    have hpow_le_0 : ∀ ζ > 0,
        qcqpTotalPower N (optWmmseFourierVec N ρ H ζ) ≤
          qcqpTotalPower N (optWmmseFourierVec N ρ H 0) := by
      intro ζ hζ
      have hdet0 : IsUnit (wmmseQcqpMatrix N ρ H 0).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp h0
      have hmul0 : ∀ k,
          fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) (optWmmseFourierVec N ρ H 0 k) =
            (ρ k : ℂ) • H k := fun k ↦ by
        rw [optWmmseFourierVec_def, fourierMatVecMul_smul, ← fourierMatVecMul_mul,
          Matrix.mul_nonsing_inv _ hdet0, fourierMatVecMul_one]
      have hmat := wmmseQcqpMatrix_eq_add_sub N ρ H 0 ζ
      rw [sub_zero] at hmat
      rw [qcqpTotalPower_def, qcqpTotalPower_def]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      let w₁ := optWmmseFourierVec N ρ H 0 k
      let w₂ := optWmmseFourierVec N ρ H ζ k
      let d := w₁ - w₂
      have h2 := fourierMatVecMul_wmmseQcqpMatrix_optWmmseFourierVec N ρ H hρ hζ k
      rw [hmat, fourierMatVecMul_add_left, fourierMatVecMul_smul_left,
        fourierMatVecMul_one] at h2
      have hAd : fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) d = (ζ : ℂ) • w₂ := by
        calc
          fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) (w₁ - w₂)
              = fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) w₁ -
                  fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) w₂ := fourierMatVecMul_sub _ _ _ _
          _ = (ρ k : ℂ) • H k - fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) w₂ := by rw [hmul0]
          _ = (ζ : ℂ) • w₂ := by rw [← h2]; abel
      have hw₂_eq : w₂ = ((ζ⁻¹ : ℝ) : ℂ) •
          fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) d := by
        rw [hAd, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hζ.ne', Complex.ofReal_one,
          one_smul]
      have hnorm_sq : ‖w₁‖ ^ 2 = ‖d‖ ^ 2 + 2 * (⟪d, w₂⟫_ℂ).re + ‖w₂‖ ^ 2 := by
        have hdw : d + w₂ = w₁ := sub_add_cancel w₁ w₂
        rw [← hdw]; exact norm_add_sq (𝕜 := ℂ) d w₂
      have hinner : (⟪d, w₂⟫_ℂ).re =
          ζ⁻¹ * (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) d⟫_ℂ).re := by
        rw [hw₂_eq, inner_smul_right, Complex.re_ofReal_mul]
      have hquad : 0 ≤ (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) d⟫_ℂ).re := by
        rw [inner_fourierMatVecMul_eq_dotProduct]
        exact (posSemidef_wmmseQcqpMatrix N ρ H hρ le_rfl).re_dotProduct_nonneg _
      have hterm : 0 ≤ 2 * ζ⁻¹ *
          (⟪d, fourierMatVecMul N (wmmseQcqpMatrix N ρ H 0) d⟫_ℂ).re :=
        mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hζ.le)) hquad
      linarith [sq_nonneg ‖d‖]
    rw [hsInf0]
    exact optLagrangeMultiplier_eq_zero_of_forall_pos_le N ρ H fun ζ hζ ↦
      (hpow_le_0 ζ hζ).trans hmem0
  · have hset_eq : S_nonneg = feasibleMultiplierSet N ρ H P_T := by
      ext ζ
      simp only [S_nonneg, mem_feasibleMultiplierSet_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hζ_ge, hpow⟩
        refine ⟨lt_of_le_of_ne hζ_ge ?_, hpow⟩
        rintro rfl
        exact hmem0 hpow
      · rintro ⟨hζ_pos, hpow⟩
        exact ⟨hζ_pos.le, hpow⟩
    rw [hset_eq, optLagrangeMultiplier_def]

/-! ### Strengthened Constrained Counterexample to Eq. (26) -/

private theorem fourierMatVecMul_inv_eigenvec {N : Fin 3 → ℕ} (A : FourierMat N)
    (hdet : IsUnit A.det) (v : FourierVec N) {c : ℂ} (hc : c ≠ 0)
    (hAv : fourierMatVecMul N A v = c • v) :
    fourierMatVecMul N A⁻¹ v = c⁻¹ • v := by
  have hmul := congrArg (fourierMatVecMul N A⁻¹) hAv
  rw [← fourierMatVecMul_mul, Matrix.nonsing_inv_mul _ hdet, fourierMatVecMul_one,
    fourierMatVecMul_smul] at hmul
  have hs := congrArg (fun w : FourierVec N ↦ c⁻¹ • w) hmul.symm
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hs

/-- **Strengthened constrained $K = 2$ distinct-weight counterexample for Eq. (26)**:
With $K = 2$, weights $\bm{\rho} = (1, 2)$, unit channels $\mathbf{h}_0 = \mathbf{h}_1 =
\mathbf{e}_0$, and power budget $P_{\mathrm{T}} = 5/16$:
- the exact KKT multiplier is $\zeta^{\mathrm{opt}} = 1$, where `optWmmseFourierVec` is
  budget-tight with power $5/16$ and objective $-25/16$;
- the literal printed formula `optPaperFourierVec` at $\zeta = 1$ is also strictly power-feasible
  ($61/225 \le 5/16$), yet achieves a strictly worse constrained objective $-327/225 > -25/16$;
- moreover, for **every** $\zeta \in \mathbb{R}$ making `optPaperFourierVec` power-feasible
  ($\le 5/16$), `optPaperFourierVec` has strictly worse QCQP objective than
  `optWmmseFourierVec` at $\zeta^{\mathrm{opt}} = 1$. -/
theorem errata_eq26_distinct_rho_constrained_counterexample :
    let N : Fin 3 → ℕ := ![0, 0, 0]
    let p₀ : FourierVecIdx N := (⟨0, zero_mem_modeBox3D N⟩, 0)
    let e₀ : FourierVec N := EuclideanSpace.single p₀ (1 : ℂ)
    let ρ : Fin 2 → ℝ := ![1, 2]
    let H : Fin 2 → FourierVec N := fun _ ↦ e₀
    (∀ k : Fin 2, 0 < ρ k) ∧
      optLagrangeMultiplier N ρ H (5 / 16) = 1 ∧
      qcqpTotalPower N (optWmmseFourierVec N ρ H 1) = 5 / 16 ∧
      qcqpTotalPower N (optPaperFourierVec N ρ H 1) = 61 / 225 ∧
      (61 / 225 : ℝ) ≤ 5 / 16 ∧
      qcqpObjective N ρ H (optWmmseFourierVec N ρ H 1) = -25 / 16 ∧
      qcqpObjective N ρ H (optPaperFourierVec N ρ H 1) = -327 / 225 ∧
      (-25 / 16 : ℝ) < -327 / 225 ∧
      (∀ ζ : ℝ, qcqpTotalPower N (optPaperFourierVec N ρ H ζ) ≤ 5 / 16 →
        qcqpObjective N ρ H (optWmmseFourierVec N ρ H 1) <
          qcqpObjective N ρ H (optPaperFourierVec N ρ H ζ)) := by
  dsimp only
  let N : Fin 3 → ℕ := ![0, 0, 0]
  let p₀ : FourierVecIdx N := (⟨0, zero_mem_modeBox3D N⟩, 0)
  let e₀ : FourierVec N := EuclideanSpace.single p₀ (1 : ℂ)
  let ρ : Fin 2 → ℝ := ![1, 2]
  let H : Fin 2 → FourierVec N := fun _ ↦ e₀
  have hρ_pos : ∀ k : Fin 2, 0 < ρ k := fun k ↦ by fin_cases k <;> norm_num [ρ]
  have hρ_nonneg : ∀ k : Fin 2, 0 ≤ ρ k := fun k ↦ (hρ_pos k).le
  have hζ1 : (0 : ℝ) < 1 := zero_lt_one
  have he₀_apply : e₀ p₀ = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₀_inner : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he₀_norm]; norm_num
  have hOuter_e₀ : fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ = e₀ := by
    rw [fourierMatVecMul_fourierOuterProd, he₀_inner, one_smul]
  have hWmmse_e₀ : fourierMatVecMul N (wmmseQcqpMatrix N ρ H 1) e₀ = (4 : ℂ) • e₀ := by
    rw [wmmseQcqpMatrix_def, fourierMatVecMul_add_left, fourierMatVecMul_sum, Fin.sum_univ_two,
      fourierMatVecMul_smul_left, fourierMatVecMul_smul_left, fourierMatVecMul_smul_left,
      fourierMatVecMul_one]
    change ((1 : ℝ) : ℂ) • fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      ((2 : ℝ) : ℂ) • fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      ((1 : ℝ) : ℂ) • e₀ = (4 : ℂ) • e₀
    rw [hOuter_e₀, ← add_smul, ← add_smul]; norm_num
  have hinvW := fourierMatVecMul_inv_eigenvec (wmmseQcqpMatrix N ρ H 1)
    (isUnit_det_wmmseQcqpMatrix N ρ H hρ_nonneg hζ1) e₀ (by norm_num) hWmmse_e₀
  have hW0_val : optWmmseFourierVec N ρ H 1 0 = ((1 / 4 : ℝ) : ℂ) • e₀ := by
    rw [optWmmseFourierVec_def, show ρ 0 = 1 from rfl, Complex.ofReal_one, one_smul, hinvW]
    congr 1; norm_num
  have hW1_val : optWmmseFourierVec N ρ H 1 1 = ((1 / 2 : ℝ) : ℂ) • e₀ := by
    rw [optWmmseFourierVec_def, show ρ 1 = 2 from rfl, hinvW, smul_smul]; congr 1; norm_num
  have hPaper_e₀ : ∀ (ζ : ℝ) (k : Fin 2),
      fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k) e₀ = ((2 * ρ k + ζ : ℝ) : ℂ) • e₀ := by
    intro ζ k
    rw [paperQcqpMatrix_def, fourierMatVecMul_add_left, fourierMatVecMul_smul_left,
      fourierMatVecMul_sum, Fin.sum_univ_two, fourierMatVecMul_smul_left, fourierMatVecMul_one]
    change (ρ k : ℂ) • (fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀ +
      fourierMatVecMul N (fourierOuterProd N e₀ e₀) e₀) + (ζ : ℂ) • e₀ =
      ((2 * ρ k + ζ : ℝ) : ℂ) • e₀
    rw [hOuter_e₀]; ext p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hP0_val : optPaperFourierVec N ρ H 1 0 = ((1 / 3 : ℝ) : ℂ) • e₀ := by
    have hPe : fourierMatVecMul N (paperQcqpMatrix N ρ H 1 0) e₀ = (3 : ℂ) • e₀ := by
      rw [hPaper_e₀ 1 0]; congr 1; norm_num [ρ]
    have hinvP := fourierMatVecMul_inv_eigenvec (paperQcqpMatrix N ρ H 1 0)
      (isUnit_det_paperQcqpMatrix N ρ H 0 (hρ_nonneg 0) hζ1) e₀ (by norm_num) hPe
    rw [optPaperFourierVec_def, show ρ 0 = 1 from rfl, Complex.ofReal_one, one_smul, hinvP]
    congr 1; norm_num
  have hP1_val : optPaperFourierVec N ρ H 1 1 = ((2 / 5 : ℝ) : ℂ) • e₀ := by
    have hPe : fourierMatVecMul N (paperQcqpMatrix N ρ H 1 1) e₀ = (5 : ℂ) • e₀ := by
      rw [hPaper_e₀ 1 1]; congr 1; norm_num [ρ]
    have hinvP := fourierMatVecMul_inv_eigenvec (paperQcqpMatrix N ρ H 1 1)
      (isUnit_det_paperQcqpMatrix N ρ H 1 (hρ_nonneg 1) hζ1) e₀ (by norm_num) hPe
    rw [optPaperFourierVec_def, show ρ 1 = 2 from rfl, hinvP, smul_smul]; congr 1; norm_num
  have hpow_eval : ∀ (c₀ c₁ : ℝ),
      qcqpTotalPower N ![((c₀ : ℝ) : ℂ) • e₀, ((c₁ : ℝ) : ℂ) • e₀] = c₀ ^ 2 + c₁ ^ 2 := by
    intro c₀ c₁; rw [qcqpTotalPower_def, Fin.sum_univ_two]; simp [norm_smul, he₀_norm]
  have hobj_eval : ∀ (c₀ c₁ : ℝ),
      qcqpObjective N ρ H ![((c₀ : ℝ) : ℂ) • e₀, ((c₁ : ℝ) : ℂ) • e₀] =
        3 * (c₀ ^ 2 + c₁ ^ 2) - 2 * c₀ - 4 * c₁ := by
    intro c₀ c₁; rw [qcqpObjective_def, Fin.sum_univ_two]
    simp only [qcqpUserObj_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      inner_smul_right, H, he₀_inner, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.ofReal_re, ρ]
    ring
  have hvec_wmmse : optWmmseFourierVec N ρ H 1 =
      ![((1 / 4 : ℝ) : ℂ) • e₀, ((1 / 2 : ℝ) : ℂ) • e₀] := by
    ext k p; fin_cases k <;> simp [hW0_val, hW1_val]
  have hvec_paper : optPaperFourierVec N ρ H 1 =
      ![((1 / 3 : ℝ) : ℂ) • e₀, ((2 / 5 : ℝ) : ℂ) • e₀] := by
    ext k p; fin_cases k <;> simp [hP0_val, hP1_val]
  have hpow_wmmse : qcqpTotalPower N (optWmmseFourierVec N ρ H 1) = 5 / 16 := by
    rw [hvec_wmmse, hpow_eval]; norm_num
  have hpow_paper : qcqpTotalPower N (optPaperFourierVec N ρ H 1) = 61 / 225 := by
    rw [hvec_paper, hpow_eval]; norm_num
  have hobj_wmmse : qcqpObjective N ρ H (optWmmseFourierVec N ρ H 1) = -25 / 16 := by
    rw [hvec_wmmse, hobj_eval]; norm_num
  have hobj_paper : qcqpObjective N ρ H (optPaperFourierVec N ρ H 1) = -327 / 225 := by
    rw [hvec_paper, hobj_eval]; norm_num
  have hmult_eq : optLagrangeMultiplier N ρ H (5 / 16) = 1 := by
    have hstrict := qcqpTotalPower_optWmmseFourierVec_strictAntiOn N ρ H hρ_nonneg
      ⟨0, by norm_num [ρ], by intro h0; have := congrArg norm h0; simp [H, he₀_norm] at this⟩
    have h1_mem : (1 : ℝ) ∈ feasibleMultiplierSet N ρ H (5 / 16) :=
      (mem_feasibleMultiplierSet_iff N ρ H (5 / 16) 1).mpr ⟨hζ1, hpow_wmmse.le⟩
    rw [optLagrangeMultiplier_def]
    refine le_antisymm (csInf_le (bddBelow_feasibleMultiplierSet N ρ H (5 / 16)) h1_mem)
      (le_csInf ⟨1, h1_mem⟩ fun ζ hζ ↦ ?_)
    have hζ_info := (mem_feasibleMultiplierSet_iff N ρ H (5 / 16) ζ).mp hζ
    by_contra hlt
    have hpow_gt := hstrict hζ_info.1 hζ1 (lt_of_not_ge hlt)
    linarith [hζ_info.2, hpow_wmmse]
  have hslack : (1 : ℝ) * (qcqpTotalPower N (optWmmseFourierVec N ρ H 1) - 5 / 16) = 0 := by
    rw [hpow_wmmse, sub_self, mul_zero]
  have huniv : ∀ ζ : ℝ, qcqpTotalPower N (optPaperFourierVec N ρ H ζ) ≤ 5 / 16 →
      qcqpObjective N ρ H (optWmmseFourierVec N ρ H 1) <
        qcqpObjective N ρ H (optPaperFourierVec N ρ H ζ) := by
    intro ζ hζ_feas
    refine lt_of_le_of_ne
      (qcqpObjective_optWmmseFourierVec_le_of_kkt N ρ H hρ_nonneg hζ1 hslack hζ_feas) ?_
    intro heq_obj
    have hL_le : qcqpLagrangian N ρ H (5 / 16) 1 (optPaperFourierVec N ρ H ζ) ≤
        qcqpLagrangian N ρ H (5 / 16) 1 (optWmmseFourierVec N ρ H 1) := by
      rw [qcqpLagrangian_def, qcqpLagrangian_def, hslack, add_zero, ← heq_obj]; linarith
    have hW_eq := (qcqpLagrangian_eq_optWmmseFourierVec_iff N ρ H (5 / 16) hρ_nonneg hζ1
      (optPaperFourierVec N ρ H ζ)).mp (le_antisymm hL_le
        (qcqpLagrangian_optWmmseFourierVec_le N ρ H (5 / 16) hρ_nonneg hζ1 _))
    have hcoeff : ∀ (k : Fin 2) (c : ℝ), c ≠ 0 →
        optPaperFourierVec N ρ H ζ k = (c : ℂ) • e₀ → (2 * ρ k + ζ) * c = ρ k := by
      intro k c hc heq_k
      have hH : H k = e₀ := rfl
      by_cases hdet : IsUnit (paperQcqpMatrix N ρ H ζ k).det
      · have hmul := congrArg (fourierMatVecMul N (paperQcqpMatrix N ρ H ζ k)) heq_k
        rw [optPaperFourierVec_def, hH, fourierMatVecMul_smul, ← fourierMatVecMul_mul,
          Matrix.mul_nonsing_inv _ hdet, fourierMatVecMul_one, fourierMatVecMul_smul,
          hPaper_e₀ ζ k, smul_smul] at hmul
        have hp := congrArg (fun v : FourierVec N ↦ (v p₀).re) hmul
        simp only [PiLp.smul_apply, he₀_apply, smul_eq_mul, mul_one, Complex.ofReal_re,
          ← Complex.ofReal_mul] at hp
        linarith
      · rw [optPaperFourierVec_def, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
          fourierMatVecMul_zero_left, smul_zero] at heq_k
        have hp := congrArg (fun v : FourierVec N ↦ (v p₀).re) heq_k
        simp only [PiLp.zero_apply, Complex.zero_re, PiLp.smul_apply, he₀_apply, smul_eq_mul,
          mul_one, Complex.ofReal_re] at hp
        exact absurd hp.symm hc
    have hc0 := hcoeff 0 (1 / 4) (by norm_num) (by rw [congrFun hW_eq 0, hW0_val])
    have hc1 := hcoeff 1 (1 / 2) (by norm_num) (by rw [congrFun hW_eq 1, hW1_val])
    rw [show ρ 0 = 1 from rfl] at hc0; rw [show ρ 1 = 2 from rfl] at hc1; linarith
  exact ⟨hρ_pos, hmult_eq, hpow_wmmse, hpow_paper, by norm_num, hobj_wmmse, hobj_paper,
    by norm_num, huniv⟩

/-! ### Continuous Joint KKT Witness on `planarAperture2D` -/

private theorem integrableOn_fourierBasis3D_smul_const
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (hμ : μ S_T ≠ ⊤) {A_T : ℝ} (hA : 0 < A_T) (L : Fin 3 → ℝ) (n : Fin 3 → ℤ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    IntegrableOn (fun s ↦ fourierBasis3D A_T L n s • M) S_T μ := by
  have hcont_basis : Continuous (fourierBasis3D A_T L n) := by
    have hfun : fourierBasis3D A_T L n = fun s ↦
        (1 / (Real.sqrt A_T : ℂ)) * Complex.exp
          (Complex.I * 2 * (Real.pi : ℂ) * ∑ i : Fin 3, ((n i : ℝ) / L i * s i : ℂ)) :=
      funext (fourierBasis3D_def A_T L n)
    rw [hfun]
    refine continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul ?_))
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact continuous_const.mul
      (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i))
  have hcont : Continuous (fun s ↦ fourierBasis3D A_T L n s • M) :=
    hcont_basis.smul continuous_const
  have hbound : ∀ s, ‖fourierBasis3D A_T L n s • M‖ ≤ (1 / Real.sqrt A_T) * ‖M‖ := fun s ↦ by
    rw [norm_smul, norm_fourierBasis3D hA]
  have : IsFiniteMeasure (μ.restrict S_T) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  exact (memLp_two_of_continuous_bound hμ hcont _ hbound).integrable one_le_two

private theorem greenFourierCoeff_const_planar2D (L_z : ℝ) {n : Fin 3 → ℤ} (hn : n 2 = 0)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    greenFourierCoeff (planarApertureMeasure 1 1) (planarAperture2D 1 1) 1 ![1, 1, L_z]
      (fun _ ↦ M) n = (if (0 : Fin 3 → ℤ) = n then (1 : ℂ) else 0) • M := by
  rw [greenFourierCoeff_def,
    integral_smul_const (fun s ↦ fourierBasis3D 1 ![1, 1, L_z] n s) M]
  have hbasis0 : ∀ s, star (fourierBasis3D 1 ![1, 1, L_z] 0 s) = 1 := fun s ↦ by
    simp [fourierBasis3D_def]
  have hint_eq : (∫ s in planarAperture2D 1 1,
      fourierBasis3D 1 ![1, 1, L_z] n s ∂(planarApertureMeasure 1 1)) =
      ∫ s in planarAperture2D 1 1,
        star (fourierBasis3D 1 ![1, 1, L_z] 0 s) * fourierBasis3D 1 ![1, 1, L_z] n s
        ∂(planarApertureMeasure 1 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
      dsimp only
      rw [hbasis0 s, one_mul])
  rw [hint_eq, (isOrthonormalModeSet_def _ _ _ _ _).mp
    (isOrthonormalModeSet_planarApertureMeasure (L_z := L_z) one_pos one_pos (mul_one 1).symm)
    0 rfl n hn]

private theorem greenFourierCoeff_const_planar2D_zero (L_z : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    greenFourierCoeff (planarApertureMeasure 1 1) (planarAperture2D 1 1) 1 ![1, 1, L_z]
      (fun _ ↦ M) 0 = M := by
  rw [greenFourierCoeff_const_planar2D L_z rfl M]; simp

private theorem greenFourierCoeff_const_planar2D_of_ne_zero (L_z : ℝ) {n : Fin 3 → ℤ}
    (hn : n 2 = 0) (hn0 : n ≠ 0) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    greenFourierCoeff (planarApertureMeasure 1 1) (planarAperture2D 1 1) 1 ![1, 1, L_z]
      (fun _ ↦ M) n = 0 := by
  rw [greenFourierCoeff_const_planar2D L_z hn M]; simp [hn0.symm]

private theorem channelGainVec_const_planar2D (N_x N_y : ℕ) (L_z : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (w : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hInt : ∀ n ∈ modeBox3D ![N_x, N_y, 0], IntegrableOn
      (fun s ↦ fourierBasis3D 1 ![1, 1, L_z] n s • M) (planarAperture2D 1 1)
      (planarApertureMeasure 1 1)) :
    channelGainVec (planarApertureMeasure 1 1) (planarAperture2D 1 1) (fun _ ↦ M)
      (truncatedPattern 1 ![1, 1, L_z] ![N_x, N_y, 0]
        (unpackFourierVec ![N_x, N_y, 0] (packFourierVec ![N_x, N_y, 0] w))) =
      matVecMul M (w 0) := by
  rw [channelGainVec_truncatedPattern_eq _ _ 1 ![1, 1, L_z] ![N_x, N_y, 0] (fun _ ↦ M) _ hInt,
    truncatedChannelGain_def]
  have hsingle : (∑ n ∈ modeBox3D ![N_x, N_y, 0],
      matVecMul (greenFourierCoeff (planarApertureMeasure 1 1) (planarAperture2D 1 1)
        1 ![1, 1, L_z] (fun _ ↦ M) n) (unpackFourierVec ![N_x, N_y, 0]
        (packFourierVec ![N_x, N_y, 0] w) n)) =
      matVecMul (greenFourierCoeff (planarApertureMeasure 1 1) (planarAperture2D 1 1)
        1 ![1, 1, L_z] (fun _ ↦ M) 0) (unpackFourierVec ![N_x, N_y, 0]
        (packFourierVec ![N_x, N_y, 0] w) 0) := by
    refine Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D ![N_x, N_y, 0]) fun n hn hn0 ↦ ?_
    rw [greenFourierCoeff_const_planar2D_of_ne_zero L_z (mem_modeBox3D_xy_eq_zero hn) hn0 M,
      matVecMul_zero_left]
  rw [hsingle, greenFourierCoeff_const_planar2D_zero L_z M,
    unpackFourierVec_packFourierVec_of_mem ![N_x, N_y, 0] w (zero_mem_modeBox3D ![N_x, N_y, 0])]

private theorem channelGainVec_const_reconstruct_planar2D {K : ℕ}
    (W : Fin K → FourierVec ![1, 0, 0]) (k : Fin K)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (w : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3))
    (hWk : W k = packFourierVec ![1, 0, 0] w)
    (hInt : ∀ n ∈ modeBox3D ![1, 0, 0], IntegrableOn
      (fun s ↦ fourierBasis3D 1 ![1, 1, 1] n s • M) (planarAperture2D 1 1)
      (planarApertureMeasure 1 1)) :
    channelGainVec (planarApertureMeasure 1 1) (planarAperture2D 1 1) (fun _ ↦ M)
      (reconstructOptPattern 1 ![1, 1, 1] ![1, 0, 0] W k) =
      matVecMul M (w 0) := by
  have hfun : reconstructOptPattern 1 ![1, 1, 1] ![1, 0, 0] W k =
      truncatedPattern 1 ![1, 1, 1] ![1, 0, 0]
        (unpackFourierVec ![1, 0, 0] (packFourierVec ![1, 0, 0] w)) := by
    rw [← hWk]; exact funext fun s ↦ reconstructOptPattern_def 1 ![1, 1, 1] ![1, 0, 0] W k s
  rw [hfun]
  exact channelGainVec_const_planar2D 1 0 1 M w hInt

private theorem planar2D_e0_e1_facts :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
    ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₀⟫_ℂ = 1 ∧ ⟪e₁, e₁⟫_ℂ = 1 ∧
      ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₁, e₀⟫_ℂ = 0 := by
  intro e₀ e₁
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  refine ⟨he₀, he₁, by rw [inner_self_eq_norm_sq_to_K, he₀]; norm_num,
    by rw [inner_self_eq_norm_sq_to_K, he₁]; norm_num, by simp [e₀, e₁, PiLp.inner_apply],
    by simp [e₀, e₁, PiLp.inner_apply]⟩

private theorem integrableOn_planar2D_const_mat (M₀ M₁ : Matrix (Fin 3) (Fin 3) ℂ)
    (k : Fin 2) {n : Fin 3 → ℤ} (_hn : n ∈ modeBox3D ![1, 0, 0]) :
    IntegrableOn (fun s ↦ fourierBasis3D 1 ![1, 1, 1] n s •
      (![fun _ ↦ M₀, fun _ ↦ M₁] k s)) (planarAperture2D 1 1) (planarApertureMeasure 1 1) := by
  fin_cases k
  · exact integrableOn_fourierBasis3D_smul_const _ _ (measure_ne_top _ _) one_pos _ n M₀
  · exact integrableOn_fourierBasis3D_smul_const _ _ (measure_ne_top _ _) one_pos _ n M₁

private theorem qcqpTotalPower_two_single_eq_half :
    let N : Fin 3 → ℕ := ![1, 0, 0]
    let w₀ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • EuclideanSpace.single 0 (1 : ℂ) else 0
    let w₁ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • EuclideanSpace.single 1 (1 : ℂ) else 0
    qcqpTotalPower N ![packFourierVec N w₀, packFourierVec N w₁] = 1 / 2 := by
  intro N w₀ w₁
  have ⟨he₀, he₁, _⟩ := planar2D_e0_e1_facts
  have hpt : ∀ v : EuclideanSpace ℂ (Fin 3), ‖v‖ = 1 →
      ‖packFourierVec N (fun n ↦ if n = 0 then (1 / 2 : ℂ) • v else 0)‖ ^ 2 = 1 / 4 := by
    intro v hv
    rw [norm_packFourierVec_sq, truncatedPower_def,
      Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [hn]]
    simp [norm_smul, hv]; norm_num
  rw [qcqpTotalPower_def, Fin.sum_univ_two]
  change ‖packFourierVec N w₀‖ ^ 2 + ‖packFourierVec N w₁‖ ^ 2 = 1 / 2
  rw [hpt _ he₀, hpt _ he₁]; norm_num

/-- **Continuous Joint KKT Step Witness on `planarAperture2D` (Standard WMMSE Order)**:
Instantiates `sumRate_le_reconstructOptPattern_of_kkt` on the genuine 2D planar Lebesgue aperture
`(planarAperture2D 1 1, planarApertureMeasure 1 1)` for a non-degenerate $K = 2$ multi-user,
$N_F = 2$ multi-mode (`N = ![1, 0, 0]`) CAP-MIMO system with $P_{\mathrm{T}} = 1/2$ and
$\sigma = 1$, using the standard WMMSE update order ($\bm{\psi}^{\mathrm{next}}$ before
$\bm{\rho}^{\mathrm{next}}$, swapping Algorithm 1 lines 308–309), proving existence of a strictly
positive KKT multiplier $\zeta^{\mathrm{opt}} = \mathrm{optLagrangeMultiplier}(N,
\bm{\rho}^{\mathrm{next}}, \mathbf{H}, P_{\mathrm{T}}) > 0$ via
`exists_pos_kkt_multiplier_of_lt_power` such that the reconstructed pattern `reconstructOptPattern`
is power-feasible and achieves nondecreasing sum-rate
$R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}}) \le
R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}})$. -/
theorem exists_algorithm1_kkt_step_planarAperture2D :
    ∃ (K : ℕ) (N : Fin 3 → ℕ)
      (G : Fin K → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ)
      (σ P_T : ℝ) (W_curr : Fin K → FourierVec N),
      1 < K ∧ 1 < numFourierModes N ∧ σ ≠ 0 ∧ 0 < P_T ∧
        0 < qcqpTotalPower N W_curr ∧ qcqpTotalPower N W_curr ≤ P_T ∧
        let μ := planarApertureMeasure 1 1
        let S_T := planarAperture2D 1 1
        let L : Fin 3 → ℝ := ![1, 1, 1]
        let θ_curr := reconstructOptPattern 1 L N W_curr
        let ψ_next := mmseCombiner μ S_T G θ_curr σ
        let ρ_next := optWeight μ S_T G θ_curr σ ψ_next
        let H := fun k ↦ packFourierVec N (effChannelMode μ S_T 1 L G ψ_next k)
        let ζ_opt := optLagrangeMultiplier N ρ_next H P_T
        let θ_next := reconstructOptPattern 1 L N (optWmmseFourierVec N ρ_next H ζ_opt)
        0 < ζ_opt ∧
          qcqpTotalPower N (optWmmseFourierVec N ρ_next H ζ_opt) = P_T ∧
          IsPowerFeasible μ S_T P_T θ_next ∧
          sumRate μ S_T G θ_curr σ ≤ sumRate μ S_T G θ_next σ := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
  let N : Fin 3 → ℕ := ![1, 0, 0]
  let M₀ : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • outerProd e₀ e₀
  let M₁ : Matrix (Fin 3) (Fin 3) ℂ := (3 : ℂ) • outerProd e₁ e₁
  let G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ := ![fun _ ↦ M₀, fun _ ↦ M₁]
  let w₀ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) := fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₀ else 0
  let w₁ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) := fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₁ else 0
  let W_curr : Fin 2 → FourierVec N := ![packFourierVec N w₀, packFourierVec N w₁]
  let μ := planarApertureMeasure 1 1
  let S_T := planarAperture2D 1 1
  let L : Fin 3 → ℝ := ![1, 1, 1]
  have hμ : μ S_T ≠ ⊤ := measure_ne_top _ _
  have hOrtho : IsOrthonormalModeSet μ S_T 1 L (modeBox3D N : Set (Fin 3 → ℤ)) :=
    isOrthonormalModeSet_planarApertureMeasure_modeBox3D one_pos one_pos (mul_one 1).symm 1 0
  have hIntBasis : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D 1 L m s) * fourierBasis3D 1 L n s) S_T μ :=
    fun m _ n _ ↦ integrableOn_star_fourierBasis3D_mul μ S_T one_pos L m n
  have hIntGreen : ∀ k : Fin 2, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D 1 L n s • G k s) S_T μ :=
    fun k _ hn ↦ integrableOn_planar2D_const_mat M₀ M₁ k hn
  have ⟨he₀_norm, _, he₀_inner, _, he₀e₁, he₁e₀⟩ :=
    (show ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₀⟫_ℂ = 1 ∧ ⟪e₁, e₁⟫_ℂ = 1 ∧
      ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₁, e₀⟫_ℂ = 0 from planar2D_e0_e1_facts)
  have hpow_curr : qcqpTotalPower N W_curr = 1 / 2 := qcqpTotalPower_two_single_eq_half
  let θ_curr := reconstructOptPattern 1 L N W_curr
  let ψ_next := mmseCombiner μ S_T G θ_curr 1
  let ρ_next := optWeight μ S_T G θ_curr 1 ψ_next
  let H := fun k ↦ packFourierVec N (effChannelMode μ S_T 1 L G ψ_next k)
  have hM0_mul_e0 : matVecMul M₀ ((1 / 2 : ℂ) • e₀) = e₀ := by
    dsimp only [M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀_inner, one_smul, smul_smul]
    norm_num
  have hgain00 : channelGainVec μ S_T (G 0) (θ_curr 0) = e₀ := by
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 0 M₀ w₀
      (by simp [W_curr, N]) (hIntGreen 0)]
    simpa [w₀] using hM0_mul_e0
  have hgain01 : channelGainVec μ S_T (G 0) (θ_curr 1) = 0 := by
    have hw₁0 : w₁ 0 = (1 / 2 : ℂ) • e₁ := by simp [w₁]
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 1 M₀ w₁
      (by simp [W_curr, N]) (hIntGreen 0), hw₁0]
    dsimp only [M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀e₁, zero_smul, smul_zero,
      smul_zero]
  have hψ0 : ψ_next 0 = (1 / 2 : ℂ) • e₀ := by
    have hcov_mul : matVecMul (totalCovMatrix μ S_T G θ_curr 1 0) ((1 / 2 : ℂ) • e₀) = e₀ := by
      rw [totalCovMatrix_def, Fin.sum_univ_two, hgain00, hgain01, outerProd_zero_left, add_zero,
        matVecMul_add_left, matVecMul_outerProd, matVecMul_smul_left, matVecMul_one,
        inner_smul_right, he₀_inner, mul_one, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one,
        one_pow, one_mul]; ring
    have hmul := congrArg (matVecMul (totalCovMatrix μ S_T G θ_curr 1 0)⁻¹) hcov_mul
    rw [← matVecMul_mul, Matrix.nonsing_inv_mul _ (isUnit_det_totalCovMatrix μ S_T G θ_curr
      one_ne_zero 0), matVecMul_one] at hmul
    change mmseCombiner μ S_T G θ_curr 1 0 = _
    rw [mmseCombiner_def, alphaVec_def, hgain00, ← hmul]
  have hmse0 : userMSE μ S_T G θ_curr 1 ψ_next 0 = 1 / 2 := by
    have hinner0 : ⟪ψ_next 0, e₀⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
      rw [hψ0, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, inner_smul_left,
        Complex.conj_ofReal, he₀_inner, mul_one]
    have hnorm0 : ‖ψ_next 0‖ = 1 / 2 := by rw [hψ0, norm_smul, he₀_norm]; norm_num
    have h0_erase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [userMSE_def, h0_erase, Finset.sum_singleton, hgain00, hgain01, hinner0, hnorm0,
      inner_zero_right, norm_zero,
      show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
    norm_num
  have hρ0 : ρ_next 0 = 2 := by
    change optWeight μ S_T G θ_curr 1 ψ_next 0 = 2; rw [optWeight_def, hmse0]; norm_num
  have hM0_conj : M₀.conjTranspose = M₀ := by
    simp [M₀, conjTranspose_smul, outerProd_conjTranspose]
  have hM1_conj : M₁.conjTranspose = M₁ := by
    simp [M₁, conjTranspose_smul, outerProd_conjTranspose]
  let h₀_mode : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) := fun n ↦ if n = 0 then e₀ else 0
  have hH0_eq : H 0 = packFourierVec N h₀_mode := by
    ext ⟨⟨n, hn⟩, i⟩
    simp only [H, packFourierVec_apply, effChannelMode_def]
    change (matVecMul (greenFourierCoeff μ S_T 1 L (fun _ ↦ M₀) n).conjTranspose (ψ_next 0)) i =
      h₀_mode n i
    by_cases hn0 : n = 0
    · subst hn0
      rw [greenFourierCoeff_const_planar2D_zero 1 M₀, hM0_conj, hψ0, hM0_mul_e0]; simp [h₀_mode]
    · rw [greenFourierCoeff_const_planar2D_of_ne_zero 1 (mem_modeBox3D_xy_eq_zero hn) hn0 M₀,
        conjTranspose_zero, matVecMul_zero_left]; simp [h₀_mode, hn0]
  have hH0_norm : ‖H 0‖ = 1 := by
    have hsq : ‖H 0‖ ^ 2 = 1 := by
      rw [hH0_eq, norm_packFourierVec_sq, truncatedPower_def,
        Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₀_mode, hn]]
      simp [h₀_mode, he₀_norm]
    nlinarith [norm_nonneg (H 0)]
  have hH0_inner : ⟪H 0, H 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hH0_norm]; norm_num
  have hH1_inner : ⟪H 1, H 0⟫_ℂ = 0 := by
    rw [hH0_eq, show H 1 = packFourierVec N (effChannelMode μ S_T 1 L G ψ_next 1) from rfl,
      inner_packFourierVec, modeInner_def,
      Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₀_mode, hn]]
    simp only [h₀_mode, ↓reduceIte, effChannelMode_def]
    change ⟪matVecMul (greenFourierCoeff μ S_T 1 L (fun _ ↦ M₁) 0).conjTranspose (ψ_next 1),
      e₀⟫_ℂ = 0
    rw [greenFourierCoeff_const_planar2D_zero 1 M₁, hM1_conj]
    dsimp only [M₁]
    rw [matVecMul_smul_left, matVecMul_outerProd, smul_smul, inner_smul_left, he₁e₀, mul_zero]
  have hρ_nonneg : ∀ j : Fin 2, 0 ≤ ρ_next j :=
    fun j ↦ (optWeight_pos μ S_T G θ_curr one_ne_zero ψ_next j).le
  have hW_half_0 : optWmmseFourierVec N ρ_next H (1 / 2) 0 = (4 / 5 : ℂ) • H 0 := by
    have hmat_mul : fourierMatVecMul N (wmmseQcqpMatrix N ρ_next H (1 / 2)) (H 0) =
        (5 / 2 : ℂ) • H 0 := by
      rw [wmmseQcqpMatrix_def, fourierMatVecMul_add_left, fourierMatVecMul_sum, Fin.sum_univ_two,
        fourierMatVecMul_smul_left, fourierMatVecMul_smul_left, fourierMatVecMul_fourierOuterProd,
        fourierMatVecMul_fourierOuterProd, fourierMatVecMul_smul_left, fourierMatVecMul_one,
        hH0_inner, hH1_inner, hρ0, one_smul, zero_smul, smul_zero, add_zero, ← add_smul]
      norm_num
    have hinv := fourierMatVecMul_inv_eigenvec (wmmseQcqpMatrix N ρ_next H (1 / 2))
      (isUnit_det_wmmseQcqpMatrix N ρ_next H hρ_nonneg (by norm_num)) (H 0) (by norm_num) hmat_mul
    rw [optWmmseFourierVec_def, hρ0, hinv, smul_smul]; congr 1; norm_num
  have hlt_pow : (1 / 2 : ℝ) < qcqpTotalPower N (optWmmseFourierVec N ρ_next H (1 / 2)) := by
    have h0 : ‖optWmmseFourierVec N ρ_next H (1 / 2) 0‖ ^ 2 = 16 / 25 := by
      rw [hW_half_0, norm_smul, hH0_norm]; norm_num
    rw [qcqpTotalPower_def, Fin.sum_univ_two, h0]
    linarith [sq_nonneg ‖optWmmseFourierVec N ρ_next H (1 / 2) 1‖]
  have hkkt := exists_pos_kkt_multiplier_of_lt_power N ρ_next H hρ_nonneg (by norm_num)
    ⟨1 / 2, by norm_num, hlt_pow⟩
  have hstep := sumRate_le_reconstructOptPattern_of_kkt μ S_T 1 L N G one_ne_zero W_curr
    hpow_curr.le hμ hOrtho hIntBasis hIntGreen hkkt.1 hkkt.2.1.le hkkt.2.2.2.1
  exact ⟨2, N, G, 1, 1 / 2, W_curr, by norm_num, by simp [N, numFourierModes_apply], one_ne_zero,
    by norm_num, by rw [hpow_curr]; norm_num, hpow_curr.le, hkkt.1, hkkt.2.1, hstep.1, hstep.2⟩

private theorem sumRate_two_ortho_planar2D
    (μ : Measure (EuclideanSpace ℝ (Fin 3))) (S_T : Set (EuclideanSpace ℝ (Fin 3)))
    (M₀ M₁ : Matrix (Fin 3) (Fin 3) ℂ)
    (e₀ e₁ : EuclideanSpace ℂ (Fin 3)) (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1)
    (θ : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3))
    (c₀ c₁ : ℝ)
    (hg00 : channelGainVec μ S_T (fun _ ↦ M₀) (θ 0) = (c₀ : ℂ) • e₀)
    (hg01 : channelGainVec μ S_T (fun _ ↦ M₀) (θ 1) = 0)
    (hg11 : channelGainVec μ S_T (fun _ ↦ M₁) (θ 1) = (c₁ : ℂ) • e₁)
    (hg10 : channelGainVec μ S_T (fun _ ↦ M₁) (θ 0) = 0) :
    sumRate μ S_T ![fun _ ↦ M₀, fun _ ↦ M₁] θ 1 =
      Real.logb 2 ((1 + c₀ ^ 2) * (1 + c₁ ^ 2)) := by
  let G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
    ![fun _ ↦ M₀, fun _ ↦ M₁]
  have hsinr : ∀ (k : Fin 2) (c : ℝ) (v : EuclideanSpace ℂ (Fin 3)), ‖v‖ = 1 →
      alphaVec μ S_T G θ k = (c : ℂ) • v →
      (∀ j ∈ Finset.univ.erase k, channelGainVec μ S_T (G k) (θ j) = 0) →
      userRate μ S_T G θ 1 k = Real.logb 2 (1 + c ^ 2) := by
    intro k c v hv hα hinter
    rw [userRate_eq_logb_one_add_userSINR μ S_T G θ one_ne_zero k, userSINR_def]
    have hJ : interferenceNoiseCov μ S_T G θ 1 k = 1 := by
      rw [interferenceNoiseCov_def, Finset.sum_eq_zero (fun j hj ↦ by
        rw [hinter j hj, outerProd_zero_left]), zero_add]
      simp
    rw [hJ, inv_one, matVecMul_one, hα, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hv, Complex.conj_ofReal]
    simp [← pow_two, ← Complex.ofReal_pow]
  have h0_erase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have h1_erase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hr0 := hsinr 0 c₀ e₀ he₀ (by rw [alphaVec_def]; exact hg00)
    (fun j hj ↦ by rw [h0_erase, Finset.mem_singleton] at hj; subst hj; exact hg01)
  have hr1 := hsinr 1 c₁ e₁ he₁ (by rw [alphaVec_def]; exact hg11)
    (fun j hj ↦ by rw [h1_erase, Finset.mem_singleton] at hj; subst hj; exact hg10)
  rw [sumRate_def, Fin.sum_univ_two]
  change userRate μ S_T G θ 1 0 + userRate μ S_T G θ 1 1 = _
  rw [hr0, hr1, ← Real.logb_mul (by positivity) (by positivity)]

private theorem alg1_counterexample_kkt_aux :
    let N : Fin 3 → ℕ := ![1, 0, 0]
    let μ := planarApertureMeasure 1 1
    let S_T := planarAperture2D 1 1
    let L : Fin 3 → ℝ := ![1, 1, 1]
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
    let M₀ : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • outerProd e₀ e₀
    let M₁ : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • outerProd e₁ e₁
    let G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
      ![fun _ ↦ M₀, fun _ ↦ M₁]
    let w₀ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₀ else 0
    let w₁ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₁ else 0
    let W_curr : Fin 2 → FourierVec N := ![packFourierVec N w₀, packFourierVec N w₁]
    let θ_curr := reconstructOptPattern 1 L N W_curr
    let ψ_curr : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![((-2 + 2 * Complex.I) : ℂ) • e₀, 0]
    let ρ_next := optWeight μ S_T G θ_curr 1 ψ_curr
    let ψ_next := mmseCombiner μ S_T G θ_curr 1
    let H := fun k ↦ packFourierVec N (effChannelMode μ S_T 1 L G ψ_next k)
    let ζ_opt := optLagrangeMultiplier N ρ_next H (1 / 2)
    let w₀_next : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 10 : ℂ) • e₀ else 0
    let w₁_next : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (7 / 10 : ℂ) • e₁ else 0
    ζ_opt = 3 / 7 ∧
      qcqpTotalPower N (optWmmseFourierVec N ρ_next H ζ_opt) ≤ 1 / 2 ∧
      optWmmseFourierVec N ρ_next H ζ_opt 0 = packFourierVec N w₀_next ∧
      optWmmseFourierVec N ρ_next H ζ_opt 1 = packFourierVec N w₁_next := by
  intro N μ S_T L e₀ e₁ M₀ M₁ G w₀ w₁ W_curr θ_curr ψ_curr ρ_next ψ_next H ζ_opt w₀_next w₁_next
  have hIntGreen : ∀ k : Fin 2, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D 1 L n s • G k s) S_T μ :=
    fun k _ hn ↦ integrableOn_planar2D_const_mat M₀ M₁ k hn
  have ⟨he₀_norm, he₁_norm, he₀_inner, he₁_inner, he₀e₁, he₁e₀⟩ :=
    (show ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₀⟫_ℂ = 1 ∧ ⟪e₁, e₁⟫_ℂ = 1 ∧
      ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₁, e₀⟫_ℂ = 0 from planar2D_e0_e1_facts)
  have hM0_mul_e0 : matVecMul M₀ ((1 / 2 : ℂ) • e₀) = e₀ := by
    dsimp only [M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀_inner, one_smul, smul_smul]
    norm_num
  have hM1_mul_e1 : matVecMul M₁ ((1 / 2 : ℂ) • e₁) = e₁ := by
    dsimp only [M₁]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁_inner, one_smul, smul_smul]
    norm_num
  have hgain00 : channelGainVec μ S_T (G 0) (θ_curr 0) = e₀ := by
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 0 M₀ w₀
      (by simp [W_curr, N]) (hIntGreen 0)]
    simpa [w₀] using hM0_mul_e0
  have hgain01 : channelGainVec μ S_T (G 0) (θ_curr 1) = 0 := by
    have hw₁0 : w₁ 0 = (1 / 2 : ℂ) • e₁ := by simp [w₁]
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 1 M₀ w₁
      (by simp [W_curr, N]) (hIntGreen 0), hw₁0]
    dsimp only [M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀e₁, zero_smul, smul_zero,
      smul_zero]
  have hgain11 : channelGainVec μ S_T (G 1) (θ_curr 1) = e₁ := by
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 1 M₁ w₁
      (by simp [W_curr, N]) (hIntGreen 1)]
    simpa [w₁] using hM1_mul_e1
  have hgain10 : channelGainVec μ S_T (G 1) (θ_curr 0) = 0 := by
    have hw₀0 : w₀ 0 = (1 / 2 : ℂ) • e₀ := by simp [w₀]
    dsimp only [G, θ_curr, L]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [channelGainVec_const_reconstruct_planar2D W_curr 0 M₁ w₀
      (by simp [W_curr, N]) (hIntGreen 1), hw₀0]
    dsimp only [M₁]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁e₀, zero_smul, smul_zero,
      smul_zero]
  have hmse_curr_0 : userMSE μ S_T G θ_curr 1 ψ_curr 0 = 21 := by
    have hc_norm : ‖((-2 + 2 * Complex.I) : ℂ)‖ ^ 2 = 8 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    have h1mc : ‖(1 : ℂ) - starRingEnd ℂ ((-2 + 2 * Complex.I) : ℂ)‖ ^ 2 = 13 := by
      have hre : ((1 : ℂ) - starRingEnd ℂ ((-2 + 2 * Complex.I) : ℂ)).re = 3 := by
        simp; norm_num
      have him : ((1 : ℂ) - starRingEnd ℂ ((-2 + 2 * Complex.I) : ℂ)).im = 2 := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; norm_num
    have h0_erase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [userMSE_def, h0_erase, Finset.sum_singleton, hgain00, hgain01]
    change ‖(1 : ℂ) - ⟪((-2 + 2 * Complex.I) : ℂ) • e₀, e₀⟫_ℂ‖ ^ 2 +
        ‖⟪((-2 + 2 * Complex.I) : ℂ) • e₀, 0⟫_ℂ‖ ^ 2 +
        1 ^ 2 * ‖((-2 + 2 * Complex.I) : ℂ) • e₀‖ ^ 2 = 21
    rw [inner_smul_left, he₀_inner, mul_one, inner_zero_right, norm_zero, norm_smul, he₀_norm,
      mul_one, hc_norm, h1mc]
    norm_num
  have hmse_curr_1 : userMSE μ S_T G θ_curr 1 ψ_curr 1 = 1 := by
    have h1_erase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
    rw [userMSE_def, h1_erase, Finset.sum_singleton, hgain11, hgain10]
    change ‖(1 : ℂ) - ⟪(0 : EuclideanSpace ℂ (Fin 3)), e₁⟫_ℂ‖ ^ 2 +
        ‖⟪(0 : EuclideanSpace ℂ (Fin 3)), 0⟫_ℂ‖ ^ 2 +
        1 ^ 2 * ‖(0 : EuclideanSpace ℂ (Fin 3))‖ ^ 2 = 1
    simp
  have hρ0 : ρ_next 0 = 1 / 21 := by
    change optWeight μ S_T G θ_curr 1 ψ_curr 0 = 1 / 21
    rw [optWeight_def, hmse_curr_0]; norm_num
  have hρ1 : ρ_next 1 = 1 := by
    change optWeight μ S_T G θ_curr 1 ψ_curr 1 = 1; rw [optWeight_def, hmse_curr_1]; norm_num
  have hψ0 : ψ_next 0 = (1 / 2 : ℂ) • e₀ := by
    have hcov_mul : matVecMul (totalCovMatrix μ S_T G θ_curr 1 0) ((1 / 2 : ℂ) • e₀) = e₀ := by
      rw [totalCovMatrix_def, Fin.sum_univ_two, hgain00, hgain01, outerProd_zero_left, add_zero,
        matVecMul_add_left, matVecMul_outerProd, matVecMul_smul_left, matVecMul_one,
        inner_smul_right, he₀_inner, mul_one, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one,
        one_pow, one_mul]; ring
    have hmul := congrArg (matVecMul (totalCovMatrix μ S_T G θ_curr 1 0)⁻¹) hcov_mul
    rw [← matVecMul_mul, Matrix.nonsing_inv_mul _ (isUnit_det_totalCovMatrix μ S_T G θ_curr
      one_ne_zero 0), matVecMul_one] at hmul
    change mmseCombiner μ S_T G θ_curr 1 0 = _
    rw [mmseCombiner_def, alphaVec_def, hgain00, ← hmul]
  have hψ1 : ψ_next 1 = (1 / 2 : ℂ) • e₁ := by
    have hcov_mul : matVecMul (totalCovMatrix μ S_T G θ_curr 1 1) ((1 / 2 : ℂ) • e₁) = e₁ := by
      rw [totalCovMatrix_def, Fin.sum_univ_two, hgain10, hgain11, outerProd_zero_left, zero_add,
        matVecMul_add_left, matVecMul_outerProd, matVecMul_smul_left, matVecMul_one,
        inner_smul_right, he₁_inner, mul_one, smul_smul]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_one,
        one_pow, one_mul]; ring
    have hmul := congrArg (matVecMul (totalCovMatrix μ S_T G θ_curr 1 1)⁻¹) hcov_mul
    rw [← matVecMul_mul, Matrix.nonsing_inv_mul _ (isUnit_det_totalCovMatrix μ S_T G θ_curr
      one_ne_zero 1), matVecMul_one] at hmul
    change mmseCombiner μ S_T G θ_curr 1 1 = _
    rw [mmseCombiner_def, alphaVec_def, hgain11, ← hmul]
  have hM0_conj : M₀.conjTranspose = M₀ := by
    simp [M₀, conjTranspose_smul, outerProd_conjTranspose]
  have hM1_conj : M₁.conjTranspose = M₁ := by
    simp [M₁, conjTranspose_smul, outerProd_conjTranspose]
  let h₀_mode : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) := fun n ↦ if n = 0 then e₀ else 0
  let h₁_mode : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) := fun n ↦ if n = 0 then e₁ else 0
  have hH0_eq : H 0 = packFourierVec N h₀_mode := by
    ext ⟨⟨n, hn⟩, i⟩
    simp only [H, packFourierVec_apply, effChannelMode_def]
    change (matVecMul (greenFourierCoeff μ S_T 1 L (fun _ ↦ M₀) n).conjTranspose (ψ_next 0)) i =
      h₀_mode n i
    by_cases hn0 : n = 0
    · subst hn0
      rw [greenFourierCoeff_const_planar2D_zero 1 M₀, hM0_conj, hψ0, hM0_mul_e0]; simp [h₀_mode]
    · rw [greenFourierCoeff_const_planar2D_of_ne_zero 1 (mem_modeBox3D_xy_eq_zero hn) hn0 M₀,
        conjTranspose_zero, matVecMul_zero_left]; simp [h₀_mode, hn0]
  have hH1_eq : H 1 = packFourierVec N h₁_mode := by
    ext ⟨⟨n, hn⟩, i⟩
    simp only [H, packFourierVec_apply, effChannelMode_def]
    change (matVecMul (greenFourierCoeff μ S_T 1 L (fun _ ↦ M₁) n).conjTranspose (ψ_next 1)) i =
      h₁_mode n i
    by_cases hn0 : n = 0
    · subst hn0
      rw [greenFourierCoeff_const_planar2D_zero 1 M₁, hM1_conj, hψ1, hM1_mul_e1]; simp [h₁_mode]
    · rw [greenFourierCoeff_const_planar2D_of_ne_zero 1 (mem_modeBox3D_xy_eq_zero hn) hn0 M₁,
        conjTranspose_zero, matVecMul_zero_left]; simp [h₁_mode, hn0]
  have hH0_norm : ‖H 0‖ = 1 := by
    have hsq : ‖H 0‖ ^ 2 = 1 := by
      rw [hH0_eq, norm_packFourierVec_sq, truncatedPower_def,
        Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₀_mode, hn]]
      simp [h₀_mode, he₀_norm]
    nlinarith [norm_nonneg (H 0)]
  have hH1_norm : ‖H 1‖ = 1 := by
    have hsq : ‖H 1‖ ^ 2 = 1 := by
      rw [hH1_eq, norm_packFourierVec_sq, truncatedPower_def,
        Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₁_mode, hn]]
      simp [h₁_mode, he₁_norm]
    nlinarith [norm_nonneg (H 1)]
  have hH0_inner : ⟪H 0, H 0⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hH0_norm]; norm_num
  have hH1_inner : ⟪H 1, H 1⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hH1_norm]; norm_num
  have hH01_inner : ⟪H 0, H 1⟫_ℂ = 0 := by
    rw [hH0_eq, hH1_eq, inner_packFourierVec, modeInner_def,
      Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₀_mode, hn]]
    simp [h₀_mode, h₁_mode, he₀e₁]
  have hH10_inner : ⟪H 1, H 0⟫_ℂ = 0 := by
    rw [hH0_eq, hH1_eq, inner_packFourierVec, modeInner_def,
      Finset.sum_eq_single_of_mem 0 (zero_mem_modeBox3D N) fun n _ hn ↦ by simp [h₁_mode, hn]]
    simp [h₀_mode, h₁_mode, he₁e₀]
  have hρ_nonneg : ∀ j : Fin 2, 0 ≤ ρ_next j :=
    fun j ↦ (optWeight_pos μ S_T G θ_curr one_ne_zero ψ_curr j).le
  have hW_at (ζ : ℝ) (hζ : 0 < ζ) :
      optWmmseFourierVec N ρ_next H ζ 0 = (((1 / 21) / (1 / 21 + ζ) : ℝ) : ℂ) • H 0 ∧
      optWmmseFourierVec N ρ_next H ζ 1 = ((1 / (1 + ζ) : ℝ) : ℂ) • H 1 := by
    have hdet := isUnit_det_wmmseQcqpMatrix N ρ_next H hρ_nonneg hζ
    have hm0 : fourierMatVecMul N (wmmseQcqpMatrix N ρ_next H ζ) (H 0) =
        ((1 / 21 + ζ : ℝ) : ℂ) • H 0 := by
      rw [wmmseQcqpMatrix_def, fourierMatVecMul_add_left, fourierMatVecMul_sum, Fin.sum_univ_two,
        fourierMatVecMul_smul_left, fourierMatVecMul_smul_left, fourierMatVecMul_fourierOuterProd,
        fourierMatVecMul_fourierOuterProd, fourierMatVecMul_smul_left, fourierMatVecMul_one,
        hH0_inner, hH10_inner, hρ0, hρ1, one_smul, zero_smul, smul_zero, add_zero, ← add_smul]
      congr 1; push_cast; ring
    have hm1 : fourierMatVecMul N (wmmseQcqpMatrix N ρ_next H ζ) (H 1) =
        ((1 + ζ : ℝ) : ℂ) • H 1 := by
      rw [wmmseQcqpMatrix_def, fourierMatVecMul_add_left, fourierMatVecMul_sum, Fin.sum_univ_two,
        fourierMatVecMul_smul_left, fourierMatVecMul_smul_left, fourierMatVecMul_fourierOuterProd,
        fourierMatVecMul_fourierOuterProd, fourierMatVecMul_smul_left, fourierMatVecMul_one,
        hH01_inner, hH1_inner, hρ0, hρ1, zero_smul, smul_zero, one_smul, zero_add, ← add_smul]
      congr 1; push_cast; ring
    have hinv0 := fourierMatVecMul_inv_eigenvec (wmmseQcqpMatrix N ρ_next H ζ) hdet (H 0)
      (Complex.ofReal_ne_zero.mpr (by linarith)) hm0
    have hinv1 := fourierMatVecMul_inv_eigenvec (wmmseQcqpMatrix N ρ_next H ζ) hdet (H 1)
      (Complex.ofReal_ne_zero.mpr (by linarith)) hm1
    refine ⟨?_, ?_⟩
    · rw [optWmmseFourierVec_def, hρ0, hinv0, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]; rfl
    · rw [optWmmseFourierVec_def, hρ1, hinv1, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]; rfl
  have hpow_at_1_7 : (1 / 2 : ℝ) < qcqpTotalPower N (optWmmseFourierVec N ρ_next H (1 / 7)) := by
    have ⟨hw0, hw1⟩ := hW_at (1 / 7) (by norm_num)
    rw [qcqpTotalPower_def, Fin.sum_univ_two, hw0, hw1, norm_smul, norm_smul, hH0_norm, hH1_norm]
    simp only [Complex.norm_real, mul_one, Real.norm_eq_abs]; norm_num
  have hkkt := exists_pos_kkt_multiplier_of_lt_power N ρ_next H hρ_nonneg (by norm_num)
    ⟨1 / 7, by norm_num, hpow_at_1_7⟩
  have hpow_at_3_7 : qcqpTotalPower N (optWmmseFourierVec N ρ_next H (3 / 7)) = 1 / 2 := by
    have ⟨hw0, hw1⟩ := hW_at (3 / 7) (by norm_num)
    rw [qcqpTotalPower_def, Fin.sum_univ_two, hw0, hw1, norm_smul, norm_smul, hH0_norm, hH1_norm]
    simp only [Complex.norm_real, mul_one, Real.norm_eq_abs]; norm_num
  have hζ_eq : ζ_opt = 3 / 7 := (hkkt.2.2.1 (3 / 7) (by norm_num) hpow_at_3_7).symm
  have hW_opt := hW_at (3 / 7) (by norm_num)
  have hW0_opt : optWmmseFourierVec N ρ_next H ζ_opt 0 = (1 / 10 : ℂ) • H 0 := by
    rw [hζ_eq, hW_opt.1]; congr 1; push_cast; norm_num
  have hW1_opt : optWmmseFourierVec N ρ_next H ζ_opt 1 = (7 / 10 : ℂ) • H 1 := by
    rw [hζ_eq, hW_opt.2]; congr 1; push_cast; norm_num
  refine ⟨hζ_eq, hkkt.2.1.le, ?_, ?_⟩
  · ext ⟨⟨n, hn⟩, i⟩
    simp only [hW0_opt, hH0_eq, PiLp.smul_apply, packFourierVec_apply, smul_eq_mul]
    by_cases hn0 : n = 0 <;> simp [h₀_mode, w₀_next, hn0]
  · ext ⟨⟨n, hn⟩, i⟩
    simp only [hW1_opt, hH1_eq, PiLp.smul_apply, packFourierVec_apply, smul_eq_mul]
    by_cases hn0 : n = 0 <;> simp [h₁_mode, w₁_next, hn0]

/-- **Counterexample to Single-Step Sum-Rate Monotonicity in Literal Printed Algorithm 1 Order**:
On the genuine 2D planar Lebesgue aperture `(planarAperture2D 1 1, planarApertureMeasure 1 1)` with
$K = 2$, $N_F = 2$ (`N = ![1, 0, 0]`), $\sigma = 1$, $P_{\mathrm{T}} = 1/2$, initial
power-feasible pattern $\bm{\theta}^{\mathrm{curr}}$, and initial combiner
$\bm{\psi}^{\mathrm{curr}} = ((-2 + 2\mathrm{i})\mathbf{e}_0, 0)$, executing the literal printed
update order of Algorithm 1 (`CAP-MIMO-conference.tex`, lines 308–311)—updating
$\bm{\rho}^{\mathrm{next}} = \bm{\rho}^{\mathrm{opt}}(\bm{\theta}^{\mathrm{curr}},
\bm{\psi}^{\mathrm{curr}}) = (1/21, 1)$ **before** updating
$\bm{\psi}^{\mathrm{next}} = \bm{\psi}^{\mathrm{mmse}}(\bm{\theta}^{\mathrm{curr}})$, and then
solving the KKT subproblem $\mathcal{P}_5$ at the exact multiplier $\zeta^{\mathrm{opt}} = 3/7$—
yields a power-feasible iterate $\bm{\theta}^{\mathrm{next}}$ whose true sum-rate **strictly
decreases**: $R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{next}}) = \log_2(1924/625) < \log_2 4 =
R_{\mathrm{sum}}(\bm{\theta}^{\mathrm{curr}})$. This demonstrates why
`sumRate_le_of_alternating_step` and `sumRate_le_reconstructOptPattern_of_kkt` update $\bm{\psi}$
before $\bm{\rho}$. -/
theorem errata_alg1_printed_order_sumRate_decrease_counterexample :
    let N : Fin 3 → ℕ := ![1, 0, 0]
    let μ := planarApertureMeasure 1 1
    let S_T := planarAperture2D 1 1
    let L : Fin 3 → ℝ := ![1, 1, 1]
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 (1 : ℂ)
    let M₀ : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • outerProd e₀ e₀
    let M₁ : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • outerProd e₁ e₁
    let G : Fin 2 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℂ :=
      ![fun _ ↦ M₀, fun _ ↦ M₁]
    let w₀ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₀ else 0
    let w₁ : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
      fun n ↦ if n = 0 then (1 / 2 : ℂ) • e₁ else 0
    let W_curr : Fin 2 → FourierVec N := ![packFourierVec N w₀, packFourierVec N w₁]
    let θ_curr := reconstructOptPattern 1 L N W_curr
    let ψ_curr : Fin 2 → EuclideanSpace ℂ (Fin 3) := ![((-2 + 2 * Complex.I) : ℂ) • e₀, 0]
    let ρ_next := optWeight μ S_T G θ_curr 1 ψ_curr
    let ψ_next := mmseCombiner μ S_T G θ_curr 1
    let H := fun k ↦ packFourierVec N (effChannelMode μ S_T 1 L G ψ_next k)
    let ζ_opt := optLagrangeMultiplier N ρ_next H (1 / 2)
    let θ_next := reconstructOptPattern 1 L N (optWmmseFourierVec N ρ_next H ζ_opt)
    IsPowerFeasible μ S_T (1 / 2) θ_curr ∧
      IsPowerFeasible μ S_T (1 / 2) θ_next ∧
      ζ_opt = 3 / 7 ∧
      sumRate μ S_T G θ_curr 1 = Real.logb 2 4 ∧
      sumRate μ S_T G θ_next 1 = Real.logb 2 (1924 / 625) ∧
      sumRate μ S_T G θ_next 1 < sumRate μ S_T G θ_curr 1 := by
  intro N μ S_T L e₀ e₁ M₀ M₁ G w₀ w₁ W_curr θ_curr ψ_curr ρ_next ψ_next H ζ_opt θ_next
  let w₀_next : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
    fun n ↦ if n = 0 then (1 / 10 : ℂ) • e₀ else 0
  let w₁_next : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 3) :=
    fun n ↦ if n = 0 then (7 / 10 : ℂ) • e₁ else 0
  have ⟨hζ_eq, hkkt_le, hW0_pack, hW1_pack⟩ := alg1_counterexample_kkt_aux
  have hμ : μ S_T ≠ ⊤ := measure_ne_top _ _
  have hOrtho : IsOrthonormalModeSet μ S_T 1 L (modeBox3D N : Set (Fin 3 → ℤ)) :=
    isOrthonormalModeSet_planarApertureMeasure_modeBox3D one_pos one_pos (mul_one 1).symm 1 0
  have hIntBasis : ∀ m ∈ modeBox3D N, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ star (fourierBasis3D 1 L m s) * fourierBasis3D 1 L n s) S_T μ :=
    fun m _ n _ ↦ integrableOn_star_fourierBasis3D_mul μ S_T one_pos L m n
  have hIntGreen : ∀ k : Fin 2, ∀ n ∈ modeBox3D N,
      IntegrableOn (fun s ↦ fourierBasis3D 1 L n s • G k s) S_T μ :=
    fun k _ hn ↦ integrableOn_planar2D_const_mat M₀ M₁ k hn
  have ⟨he₀_norm, he₁_norm, he₀_inner, he₁_inner, he₀e₁, he₁e₀⟩ :
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₀⟫_ℂ = 1 ∧ ⟪e₁, e₁⟫_ℂ = 1 ∧
        ⟪e₀, e₁⟫_ℂ = 0 ∧ ⟪e₁, e₀⟫_ℂ = 0 := planar2D_e0_e1_facts
  have hpow_curr : qcqpTotalPower N W_curr = 1 / 2 := qcqpTotalPower_two_single_eq_half
  have hfeas_curr : IsPowerFeasible μ S_T (1 / 2) θ_curr :=
    (isPowerFeasible_reconstructOptPattern_iff μ S_T 1 L N (1 / 2) W_curr hμ hOrtho hIntBasis).mpr
      hpow_curr.le
  have hfeas_next : IsPowerFeasible μ S_T (1 / 2) θ_next :=
    (isPowerFeasible_reconstructOptPattern_iff μ S_T 1 L N (1 / 2) _ hμ hOrtho hIntBasis).mpr
      hkkt_le
  have hgain_c00 : channelGainVec μ S_T (fun _ ↦ M₀) (θ_curr 0) = (1 : ℂ) • e₀ := by
    dsimp only [θ_curr, L]
    rw [channelGainVec_const_reconstruct_planar2D
      W_curr 0 M₀ w₀ (by simp [W_curr, N]) (hIntGreen 0)]
    simp only [w₀, ↓reduceIte, M₀, one_smul]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀_inner, one_smul, smul_smul]
    norm_num
  have hgain_c01 : channelGainVec μ S_T (fun _ ↦ M₀) (θ_curr 1) = 0 := by
    dsimp only [θ_curr, L]
    rw [channelGainVec_const_reconstruct_planar2D
      W_curr 1 M₀ w₁ (by simp [W_curr, N]) (hIntGreen 0)]
    simp only [w₁, ↓reduceIte, M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀e₁, zero_smul, smul_zero,
      smul_zero]
  have hgain_c11 : channelGainVec μ S_T (fun _ ↦ M₁) (θ_curr 1) = (1 : ℂ) • e₁ := by
    dsimp only [θ_curr, L]
    rw [channelGainVec_const_reconstruct_planar2D
      W_curr 1 M₁ w₁ (by simp [W_curr, N]) (hIntGreen 1)]
    simp only [w₁, ↓reduceIte, M₁, one_smul]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁_inner, one_smul, smul_smul]
    norm_num
  have hgain_c10 : channelGainVec μ S_T (fun _ ↦ M₁) (θ_curr 0) = 0 := by
    dsimp only [θ_curr, L]
    rw [channelGainVec_const_reconstruct_planar2D
      W_curr 0 M₁ w₀ (by simp [W_curr, N]) (hIntGreen 1)]
    simp only [w₀, ↓reduceIte, M₁]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁e₀, zero_smul, smul_zero,
      smul_zero]
  have hgain_n00 : channelGainVec μ S_T (fun _ ↦ M₀) (θ_next 0) = ((1 / 5 : ℝ) : ℂ) • e₀ := by
    dsimp only [θ_next, L]
    rw [channelGainVec_const_reconstruct_planar2D _ 0 M₀ w₀_next hW0_pack (hIntGreen 0)]
    simp only [w₀_next, ↓reduceIte, M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀_inner, one_smul, smul_smul]
    congr 1; push_cast; norm_num
  have hgain_n01 : channelGainVec μ S_T (fun _ ↦ M₀) (θ_next 1) = 0 := by
    dsimp only [θ_next, L]
    rw [channelGainVec_const_reconstruct_planar2D _ 1 M₀ w₁_next hW1_pack (hIntGreen 0)]
    simp only [w₁_next, ↓reduceIte, M₀]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₀e₁, zero_smul, smul_zero,
      smul_zero]
  have hgain_n11 : channelGainVec μ S_T (fun _ ↦ M₁) (θ_next 1) = ((7 / 5 : ℝ) : ℂ) • e₁ := by
    dsimp only [θ_next, L]
    rw [channelGainVec_const_reconstruct_planar2D _ 1 M₁ w₁_next hW1_pack (hIntGreen 1)]
    simp only [w₁_next, ↓reduceIte, M₁]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁_inner, one_smul, smul_smul]
    congr 1; push_cast; norm_num
  have hgain_n10 : channelGainVec μ S_T (fun _ ↦ M₁) (θ_next 0) = 0 := by
    dsimp only [θ_next, L]
    rw [channelGainVec_const_reconstruct_planar2D _ 0 M₁ w₀_next hW0_pack (hIntGreen 1)]
    simp only [w₀_next, ↓reduceIte, M₁]
    rw [matVecMul_smul, matVecMul_smul_left, matVecMul_outerProd, he₁e₀, zero_smul, smul_zero,
      smul_zero]
  have hrate_curr : sumRate μ S_T G θ_curr 1 = Real.logb 2 4 := by
    have h := sumRate_two_ortho_planar2D μ S_T M₀ M₁ e₀ e₁ he₀_norm he₁_norm θ_curr 1 1
      hgain_c00 hgain_c01 hgain_c11 hgain_c10
    norm_num at h; exact h
  have hrate_next : sumRate μ S_T G θ_next 1 = Real.logb 2 (1924 / 625) := by
    have h := sumRate_two_ortho_planar2D μ S_T M₀ M₁ e₀ e₁ he₀_norm he₁_norm θ_next (1 / 5) (7 / 5)
      hgain_n00 hgain_n01 hgain_n11 hgain_n10
    norm_num at h; exact h
  have hlt : sumRate μ S_T G θ_next 1 < sumRate μ S_T G θ_curr 1 := by
    rw [hrate_next, hrate_curr]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hfeas_curr, hfeas_next, hζ_eq, hrate_curr, hrate_next, hlt⟩

end Papers.arxiv_2203_14264
