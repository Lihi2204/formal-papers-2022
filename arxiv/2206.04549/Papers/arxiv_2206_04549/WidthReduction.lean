module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Ashwin Sah, Mehtaab Sawhney,
   "Spencer's theorem in nearly input-sparsity time", arXiv:2206.04549 (v1),
   https://arxiv.org/abs/2206.04549. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04549.GaussianStability
public import Papers.arxiv_2206_04549.SublinearMinimax

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Width Reduction and Regularized MWU Oracle

This module formalizes Section 4's width-reduction reduction (`prop:opt-actual` →
`prop:optimization` → `prop:oracle`) and Remark `eq:trivial-bound` of `arXiv:2206.04549v1` under
standard Lean axioms:

1. **Trivial LP bounds (`eq:trivial-bound`)**: `lpMax_div_sqrt_nonneg` and
   `lpMax_div_sqrt_le_two_sqrt`.
2. **Exact greedy linear oracle remark (`main.tex:459-461`)**:
   `linDualObj_argmin_sign` proving that $x_j = -\mathrm{sgn}(-\rho_0 v_j / \sqrt{n} +
   (\rho_+^{\mathsf{T}} A - \rho_-^{\mathsf{T}} A)_j)$ minimizes `linDualObj` over $[-1, 1]^n$.
3. **Penalty minimization (`prop:optimization`, `optimizePenalty`)**: reduction to
   `optimizeMinimax` with $m' = 2m$, sparsity $k' = 2k$, $\varepsilon =
   (2\sqrt{n}(\log n)^4)^{-1}$, and primal rescaling $x = \sqrt{n} \cdot x' \in [-1, 1]^n$.
4. **Independent-trial boosting (`bestOfTrials`, `boostedOptimizePenalty`)**: `argmin` boosting
   over $R + 1$ independent trials reducing failure probability to $p^{R+1}$.
5. **Width-bounded MWU oracle (`prop:oracle`, `regularizedSolve`)**: post-processing
   `optimizePenalty` with $\delta = (\log n)^{-4}$ to obtain either $y \in [-1, 1]^n$ with
   $\|Ay\|_\infty \le 10\sqrt{n}(\log n)^4$ and small dual objective, or an infeasibility
   certificate $\sup_{x \in \Gamma_{A,C}} \langle x, v \rangle < \Lambda \sqrt{n}$.

## Main declarations

- `Papers.arxiv_2206_04549.lpMax_div_sqrt_nonneg`,
  `Papers.arxiv_2206_04549.lpMax_div_sqrt_le_two_sqrt`: trivial LP bounds (`eq:trivial-bound`).
- `Papers.arxiv_2206_04549.linDualObj`, `Papers.arxiv_2206_04549.linDualObj_argmin_sign`,
  `Papers.arxiv_2206_04549.penaltyObj`, `Papers.arxiv_2206_04549.optimizePenalty`,
  `Papers.arxiv_2206_04549.optimizePenalty_spec`: penalized dual objective and Proposition 4.2
  (`prop:optimization`).
- `Papers.arxiv_2206_04549.bestOfTrials`, `Papers.arxiv_2206_04549.boostedOptimizePenalty`:
  `argmin` repetition booster and boosted penalty solver.
- `Papers.arxiv_2206_04549.oracleThresh`, `Papers.arxiv_2206_04549.regularizedPostprocess`,
  `Papers.arxiv_2206_04549.regularizedSolve`, `Papers.arxiv_2206_04549.regularizedSolve_spec`,
  `Papers.arxiv_2206_04549.boostedRegularizedSolve`: Proposition 4.1 (`prop:oracle`).

## Source correspondence

`arXiv:2206.04549v1` (`main.tex`): Remark `eq:trivial-bound`
(lines 283--288), Proposition 4.1 (`prop:oracle`, lines 439--457 and 498--539), Remark
(lines 459--461), Proposition 4.2 (`prop:optimization`, lines 482--495 and 571--580).
-/

public section

open Real Set
open scoped NNReal ENNReal

namespace Papers.arxiv_2206_04549

/-! ### Section 1: Elementary Helper Bounds and Remark `eq:trivial-bound` -/

section HelpersAndTrivialBound

private def rowVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : Fin n → ℝ :=
  fun j ↦ A i j

private lemma dotProd_smul_right {n : ℕ} (u : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    dotProd u (c • x) = c * dotProd u x := by
  simp only [dotProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma vecL2Norm_smul_eq {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    vecL2Norm (c • x) = |c| * vecL2Norm x := by
  rw [vecL2Norm_apply, vecL2Norm_apply, ← Real.sqrt_sq (abs_nonneg c),
    ← Real.sqrt_mul (sq_nonneg _), vecL2NormSq_apply, vecL2NormSq_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs]

private lemma vecL2Norm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    vecL2Norm (x + y) ≤ vecL2Norm x + vecL2Norm y := by
  rw [← Real.sqrt_sq (add_nonneg (vecL2Norm_nonneg x) (vecL2Norm_nonneg y)), vecL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  have hid : vecL2NormSq (x + y) = vecL2NormSq x + 2 * dotProd x y + vecL2NormSq y := by
    simp only [vecL2NormSq_apply, Pi.add_apply, dotProd_apply, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hx2 : vecL2Norm x ^ 2 = vecL2NormSq x := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg x)]
  have hy2 : vecL2Norm y ^ 2 = vecL2NormSq y := by
    rw [vecL2Norm_apply, Real.sq_sqrt (vecL2NormSq_nonneg y)]
  have hcs := (le_abs_self (dotProd x y)).trans (abs_dotProd_le_vecL2Norm x y); nlinarith

private lemma vecL2Norm_sum_le {ι n : ℕ} (s : Finset (Fin ι)) (f : Fin ι → Fin n → ℝ) :
    vecL2Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, vecL2Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecL2Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma vecL2Norm_le_sqrt_of_abs_le_one {n : ℕ} {y : Fin n → ℝ} (hy : ∀ j, |y j| ≤ 1) :
    vecL2Norm y ≤ √(n : ℝ) :=
  (vecL2Norm_le_sqrt_mul_vecLinfNorm y).trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) ((vecLinfNorm_le_iff y zero_le_one).mpr hy))

private lemma dotProd_box_le {n : ℕ} {v y : Fin n → ℝ}
    (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (hy : ∀ j, |y j| ≤ 1) : |dotProd v y| ≤ 2 * (n : ℝ) :=
  (abs_dotProd_le_vecL2Norm v y).trans
    ((mul_le_mul hv (vecL2Norm_le_sqrt_of_abs_le_one hy) (vecL2Norm_nonneg y)
      (by positivity)).trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]))

private lemma four_lt_log_of_hundred_le {n : ℕ} (hn : 100 ≤ n) : (4 : ℝ) < Real.log (n : ℝ) := by
  have he4 : Real.exp 4 < (100 : ℝ) := by
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 4 := by gcongr
      _ < 100 := by norm_num
  exact (Real.lt_log_iff_exp_lt (by positivity : (0 : ℝ) < n)).mpr
    (he4.trans_le (by exact_mod_cast hn))

private lemma log_two_lt_one : Real.log (2 : ℝ) < 1 :=
  (Real.log_lt_iff_lt_exp zero_lt_two).mpr (by linarith [Real.exp_one_gt_d9])

private lemma nat_log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans hab)

private lemma log_nat_le_log2_add_one {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ (Nat.log2 k : ℝ) + 1 := by
  have hlt : (k : ℝ) < (2 : ℝ) ^ (Nat.log2 k + 1) := by exact_mod_cast Nat.lt_log2_self (n := k)
  have hlog : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log2 k + 1)) :=
    Real.log_le_log (Nat.cast_pos.mpr hk) hlt.le
  rw [Real.log_pow] at hlog
  push_cast at hlog
  exact hlog.trans (by simpa using mul_le_mul_of_nonneg_left log_two_lt_one.le (by positivity))

private lemma two_mul_add_lt_pow {m n : ℕ} (hm : m ≤ n ^ 2) :
    2 * m + n + 2 < 2 ^ (2 * Nat.log2 n + 4) := by
  have hsq := Nat.pow_lt_pow_left (Nat.lt_log2_self (n := n)) (by norm_num : 2 ≠ 0)
  have hpow : 4 * (2 ^ (Nat.log2 n + 1)) ^ 2 = 2 ^ (2 * Nat.log2 n + 4) := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; ring_nf
  nlinarith

private lemma spencerThreshold_le_polylog {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3) :
    Discrepancy.spencerThreshold m n C ≤ (√(2 : ℝ) / 3) * √(n : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
  have hm_le : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
  have hdiv : (m : ℝ) / (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have : (m : ℝ) / (n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hn_pos).mpr (by nlinarith)
    nlinarith
  have hlog_m : Real.log ((m : ℝ) / (n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (by positivity) hdiv).trans_eq (by rw [Real.log_pow]; ring)
  have hcmn : Discrepancy.spencerThreshold m n C ≤ C * √(2 * (n : ℝ) * Real.log (n : ℝ)) := by
    rw [Discrepancy.spencerThreshold_apply]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) hC0
  have h1 : Discrepancy.spencerThreshold m n C ≤
      (√(Real.log (n : ℝ)) / 3) * (√(2 : ℝ) * √(n : ℝ) * √(Real.log (n : ℝ))) :=
    (hcmn.trans_eq (by simp [Real.sqrt_mul, mul_assoc])).trans
      (mul_le_mul_of_nonneg_right hC_hi (by positivity))
  exact h1.trans_eq (by
    rw [show (√(Real.log (n : ℝ)) / 3) * (√(2 : ℝ) * √(n : ℝ) * √(Real.log (n : ℝ))) =
      (√(2 : ℝ) / 3) * √(n : ℝ) * (√(Real.log (n : ℝ)) * √(Real.log (n : ℝ))) by ring,
      Real.mul_self_sqrt hlog_pos.le])

private lemma pure_prob_eq_one_of {α : Type*} (x : α) (P : α → Prop) (hx : P x) :
    (RandAlg.pure x).prob P = 1 := by
  rw [RandAlg.prob_def, RandAlg.pure_dist, PMF.toOuterMeasure_pure_apply]; simp [hx]

private lemma opsPad_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 1 ≤ n) (k p : ℕ) :
    8 * (k * n + m + n + 1) ≤ 32 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ p :=
  (by nlinarith : 8 * (k * n + m + n + 1) ≤ 32 * (k * n + n ^ 2)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow p _ (by omega)))

/-- **Remark (`eq:trivial-bound`)**: For $C \ge 0$, $\mathrm{lpMax}\,A\,C\,v / \sqrt{n} \ge 0$. -/
theorem lpMax_div_sqrt_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) (v : Fin n → ℝ) : 0 ≤ lpMax A C v / √(n : ℝ) :=
  div_nonneg (lpMax_nonneg A hC v) (Real.sqrt_nonneg _)

/-- **Remark (`eq:trivial-bound`)**: For $C \ge 0$ and $\|v\|_2 \le 2\sqrt{n}$,
$\mathrm{lpMax}\,A\,C\,v / \sqrt{n} \le 2\sqrt{n}$. -/
theorem lpMax_div_sqrt_le_two_sqrt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {C : ℝ} (hC : 0 ≤ C) {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) :
    lpMax A C v / √(n : ℝ) ≤ 2 * √(n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hlp : lpMax A C v ≤ 2 * (n : ℝ) := lpMax_le_of_forall
      ⟨0, Discrepancy.zero_mem_spencerBody A hC⟩ v fun y hy ↦ (le_abs_self _).trans
        (dotProd_box_le hv ((Discrepancy.mem_spencerBody_iff A C y).mp hy).1)
    exact (div_le_iff₀ hsq_pos).mpr
      (hlp.trans_eq (by rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]))

end HelpersAndTrivialBound

/-! ### Section 2: Penalty Minimization (`prop:optimization`) -/

section OptimizePenalty

/-- Linear dual objective $-\rho_0 \langle v, x \rangle / \sqrt{n} + \langle \rho_+, Ax \rangle
- \langle \rho_-, Ax \rangle$. -/
noncomputable def linDualObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v x : Fin n → ℝ) : ℝ :=
  -ρ₀ * dotProd v x / √(n : ℝ) + dotProd ρPos (matVec A x) - dotProd ρNeg (matVec A x)

/-- Definitional formula for `linDualObj`. -/
lemma linDualObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v x : Fin n → ℝ) :
    linDualObj A ρ₀ ρPos ρNeg v x =
      -ρ₀ * dotProd v x / √(n : ℝ) + dotProd ρPos (matVec A x) - dotProd ρNeg (matVec A x) := by
  rfl

/-- Evaluation lemma for `linDualObj`. -/
@[simp, grind =] lemma linDualObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v x : Fin n → ℝ) :
    linDualObj A ρ₀ ρPos ρNeg v x =
      -ρ₀ * dotProd v x / √(n : ℝ) + dotProd ρPos (matVec A x) - dotProd ρNeg (matVec A x) := by
  rfl

/-- `linDualObj` vanishes at $x = 0$. -/
lemma linDualObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) :
    linDualObj A ρ₀ ρPos ρNeg v 0 = 0 := by simp [dotProd_apply]

/-- Homogeneity of `linDualObj` under scalar multiplication. -/
lemma linDualObj_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    linDualObj A ρ₀ ρPos ρNeg v (c • x) = c * linDualObj A ρ₀ ρPos ρNeg v x := by
  rw [linDualObj_apply, linDualObj_apply, matVec_smul, dotProd_smul_right,
    dotProd_smul_right, dotProd_smul_right]; ring

/-- **Remark (`main.tex:459-461`)**: The coordinatewise negative-sign vector
$x^*_j = -\mathrm{sgn}(-\rho_0 v_j / \sqrt{n} + (\rho_+^{\mathsf{T}} A -
\rho_-^{\mathsf{T}} A)_j)$ minimizes `linDualObj` over $[-1, 1]^n$ (for $n \ge 1$). -/
theorem linDualObj_argmin_sign {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) :
    let w : Fin n → ℝ := fun j ↦
      -(ρ₀ * v j / √(n : ℝ)) + ∑ i : Fin m, (ρPos i - ρNeg i) * A i j
    let xStar : Fin n → ℝ := fun j ↦ if 0 ≤ w j then -1 else 1
    (∀ j : Fin n, |xStar j| = 1) ∧
      ∀ y : Fin n → ℝ, (∀ j : Fin n, |y j| ≤ 1) →
        linDualObj A ρ₀ ρPos ρNeg v xStar ≤ linDualObj A ρ₀ ρPos ρNeg v y := by
  intro w xStar
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hlin_eq : ∀ z : Fin n → ℝ, linDualObj A ρ₀ ρPos ρNeg v z = ∑ j : Fin n, w j * z j :=
    fun z ↦ by
      rw [linDualObj_apply, dotProd_apply, dotProd_apply, dotProd_apply]
      simp_rw [matVec_apply, Finset.mul_sum]
      rw [Finset.sum_div]
      have hswap1 : ∑ i : Fin m, ∑ j : Fin n, ρPos i * (A i j * z j) =
          ∑ j : Fin n, ∑ i : Fin m, ρPos i * (A i j * z j) := Finset.sum_comm
      have hswap2 : ∑ i : Fin m, ∑ j : Fin n, ρNeg i * (A i j * z j) =
          ∑ j : Fin n, ∑ i : Fin m, ρNeg i * (A i j * z j) := Finset.sum_comm
      rw [hswap1, hswap2, add_sub_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [w]
      have hdiv : -ρ₀ * (v j * z j) / √(n : ℝ) = -(ρ₀ * v j / √(n : ℝ)) * z j := by
        field_simp [hsq_pos.ne']
      rw [hdiv, ← Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨fun j ↦ by dsimp [xStar]; split_ifs <;> norm_num, fun y hy ↦ ?_⟩
  rw [hlin_eq xStar, hlin_eq y]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  dsimp [xStar]; split_ifs with hw <;> nlinarith [(abs_le.mp (hy j)).1, (abs_le.mp (hy j)).2]

/-- Penalized dual objective $-\rho_0 \langle v, x \rangle / \sqrt{n} + \langle \rho_+, Ax \rangle
- \langle \rho_-, Ax \rangle + \delta \|Ax\|_\infty$. -/
noncomputable def penaltyObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  linDualObj A ρ₀ ρPos ρNeg v x + δ * vecLinfNorm (matVec A x)

/-- Definitional formula for `penaltyObj`. -/
lemma penaltyObj_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) :
    penaltyObj A ρ₀ ρPos ρNeg v δ x =
      linDualObj A ρ₀ ρPos ρNeg v x + δ * vecLinfNorm (matVec A x) := by rfl

/-- Evaluation lemma for `penaltyObj`. -/
@[simp, grind =] lemma penaltyObj_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) :
    penaltyObj A ρ₀ ρPos ρNeg v δ x =
      -ρ₀ * dotProd v x / √(n : ℝ) + dotProd ρPos (matVec A x) - dotProd ρNeg (matVec A x) +
        δ * vecLinfNorm (matVec A x) := by rfl

/-- `penaltyObj` vanishes at $x = 0$. -/
lemma penaltyObj_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (δ : ℝ) :
    penaltyObj A ρ₀ ρPos ρNeg v δ 0 = 0 := by simp [penaltyObj_apply]

/-- For $\delta \ge 0$, `linDualObj` is bounded above by `penaltyObj`. -/
lemma linDualObj_le_penaltyObj {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin n → ℝ) :
    linDualObj A ρ₀ ρPos ρNeg v x ≤ penaltyObj A ρ₀ ρPos ρNeg v δ x :=
  (penaltyObj_def ..).symm ▸ le_add_of_nonneg_right (mul_nonneg hδ (vecLinfNorm_nonneg _))

private noncomputable def penaltyScaleDenom (n : ℕ) : ℝ := max 2 √(n : ℝ)

private noncomputable def penaltyDualVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) : Fin n → ℝ :=
  (1 / (2 * penaltyScaleDenom n)) •
    (-(ρ₀ / √(n : ℝ)) • v + fun j : Fin n ↦ ∑ i : Fin m, (ρPos i - ρNeg i) * A i j)

private noncomputable def penaltyDirVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (δ : ℝ) : Fin (2 * m) → Fin n → ℝ :=
  fun r ↦ if h : r.1 < m then (δ / (2 * penaltyScaleDenom n)) • rowVec A ⟨r.1, h⟩
    else -(δ / (2 * penaltyScaleDenom n)) • rowVec A ⟨r.1 - m, by omega⟩

private noncomputable def penaltyEpsScaled (S n : ℕ) : ℝ :=
  min (1 / 2) (1 / (2 * (max 1 S : ℝ) * penaltyScaleDenom n * (Real.log (n : ℝ)) ^ 4))

private noncomputable def argmin3Penalty {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin 1 → ℝ) (δ : ℝ) : Fin 1 → ℝ :=
  let xN : Fin 1 → ℝ := fun _ ↦ -1
  let x0 : Fin 1 → ℝ := 0
  let xP : Fin 1 → ℝ := fun _ ↦ 1
  let f := penaltyObj A ρ₀ ρPos ρNeg v δ
  if f xN ≤ f x0 then (if f xN ≤ f xP then xN else xP) else (if f x0 ≤ f xP then x0 else xP)

/-- Scaled version of `optimizePenalty` achieving additive error $\sqrt{n}/(\max(1, S)(\log n)^4)$
for all $m, n \in \mathbb{N}$ in time $\tilde{O}_S(kn + n^2)$. -/
noncomputable def optimizePenaltyScaled (S : ℕ) {m : ℕ} :
    ∀ {n : ℕ}, Matrix (Fin m) (Fin n) ℝ → ℝ → (Fin m → ℝ) → (Fin m → ℝ) →
      (Fin n → ℝ) → ℕ → ℝ → RandAlg (Fin n → ℝ)
  | 0, _, _, _, _, _, _, _ => RandAlg.pure 0
  | 1, A, ρ₀, ρPos, ρNeg, v, _, δ =>
    (RandAlg.pure (argmin3Penalty A ρ₀ ρPos ρNeg v δ)).map id (4 * m + 1)
  | n' + 2, A, ρ₀, ρPos, ρNeg, v, k, δ =>
    let n : ℕ := n' + 2
    if _hm : 1 ≤ m then
      (optimizeMinimax (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ n)
        (penaltyDualVec A ρ₀ ρPos ρNeg v) (penaltyDirVec A δ) (2 * k)
        (penaltyEpsScaled S n)).map (fun x' ↦ √(n : ℝ) • x') (4 * (k * n + m + n))
    else
      (RandAlg.pure (fun j : Fin n ↦ if 0 ≤ ρ₀ * v j then 1 else -1)).map id n

/-- **Algorithm for Proposition 4.2 (`prop:optimization`)**: approximately minimizes `penaltyObj`
over $[-1, 1]^n$ in $\tilde{O}(kn + n^2)$ time by reducing to `optimizeMinimax` on $2m$ signed
rows and rescaling the output by $\sqrt{n}$ (with direct exact evaluation for $n \le 1$). -/
noncomputable def optimizePenalty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (k : ℕ) (δ : ℝ) : RandAlg (Fin n → ℝ) :=
  optimizePenaltyScaled 1 A ρ₀ ρPos ρNeg v k δ

private lemma penaltyDirVec_lt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    {r : Fin (2 * m)} (hr : r.1 < m) :
    penaltyDirVec A δ r = (δ / (2 * penaltyScaleDenom n)) • rowVec A ⟨r.1, hr⟩ := by
  dsimp only [penaltyDirVec]; split_ifs; rfl

private lemma penaltyDirVec_ge {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (δ : ℝ)
    {r : Fin (2 * m)} (hr : ¬ r.1 < m) :
    penaltyDirVec A δ r = -(δ / (2 * penaltyScaleDenom n)) • rowVec A ⟨r.1 - m, by omega⟩ := by
  dsimp only [penaltyDirVec]; split_ifs; rfl

private lemma penaltyScaleDenom_bounds (n : ℕ) :
    2 ≤ penaltyScaleDenom n ∧ √(n : ℝ) ≤ penaltyScaleDenom n :=
  ⟨le_max_left _ _, le_max_right _ _⟩

private lemma penaltyScaleDenom_le_two_sqrt {n : ℕ} (hn : 2 ≤ n) :
    penaltyScaleDenom n ≤ 2 * √(n : ℝ) := by
  have hsq : (1 : ℝ) ≤ √(n : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  exact max_le (by linarith) (by linarith [Real.sqrt_nonneg (n : ℝ)])

private lemma penaltyEpsScaled_mem_Ioo (S : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    penaltyEpsScaled S n ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hD : 2 ≤ penaltyScaleDenom n := (penaltyScaleDenom_bounds n).1
  have hS : (1 : ℝ) ≤ (max 1 S : ℝ) := by exact_mod_cast le_max_left 1 S
  have hpos : 0 < 2 * (max 1 S : ℝ) * penaltyScaleDenom n * (Real.log (n : ℝ)) ^ 4 := by
    positivity
  exact ⟨lt_min (by norm_num) (one_div_pos.mpr hpos), (min_le_left _ _).trans_lt (by norm_num)⟩

private lemma vecL2Norm_penaltyDualVec_le {m n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {ρPos ρNeg : Fin m → ℝ} (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) :
    vecL2Norm (penaltyDualVec A ρ₀ ρPos ρNeg v) ≤ 1 / 2 := by
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  obtain ⟨hD2, hD_sq⟩ := penaltyScaleDenom_bounds n
  have h1 : vecL2Norm (-(ρ₀ / √(n : ℝ)) • v) ≤ ρ₀ * penaltyScaleDenom n := by
    rw [vecL2Norm_smul_eq, abs_neg, abs_of_nonneg (div_nonneg hρ₀ hsq_pos.le)]
    have hmul := mul_le_mul_of_nonneg_left hv (div_nonneg hρ₀ hsq_pos.le)
    rw [show (ρ₀ / √(n : ℝ)) * (2 * √(n : ℝ)) = 2 * ρ₀ by field_simp [hsq_pos.ne']] at hmul
    nlinarith
  let u : Fin n → ℝ := fun j ↦ ∑ i : Fin m, (ρPos i - ρNeg i) * A i j
  have hu_eq : u = ∑ i : Fin m, (ρPos i - ρNeg i) • rowVec A i := by
    ext j; simp [u, rowVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hrow : ∀ i : Fin m, vecL2Norm (rowVec A i) ≤ √(n : ℝ) := fun i ↦
    (rowL2Norm_le_maxRowL2Norm A i).trans (maxRowL2Norm_le_sqrt_of_maxEntryNorm_le_one A hA)
  have h2 : vecL2Norm u ≤ (1 - ρ₀) * penaltyScaleDenom n := by
    rw [hu_eq]
    refine (vecL2Norm_sum_le Finset.univ _).trans ?_
    simp_rw [vecL2Norm_smul_eq]
    refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul ((abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hρPos i), abs_of_nonneg (hρNeg i)]))
      ((hrow i).trans hD_sq) (vecL2Norm_nonneg _)
      (add_nonneg (hρPos i) (hρNeg i))).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib,
      show ∑ i, ρPos i + ∑ i, ρNeg i = 1 - ρ₀ by linarith]
  have hsum : vecL2Norm (-(ρ₀ / √(n : ℝ)) • v + u) ≤ penaltyScaleDenom n :=
    (vecL2Norm_add_le _ _).trans (by linarith)
  rw [penaltyDualVec]
  change vecL2Norm ((1 / (2 * penaltyScaleDenom n)) • (-(ρ₀ / √(n : ℝ)) • v + u)) ≤ 1 / 2
  rw [vecL2Norm_smul_eq, abs_of_pos (div_pos zero_lt_one (by linarith))]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (by field_simp [show penaltyScaleDenom n ≠ 0 by linarith])

private lemma vecL2Norm_penaltyDirVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) (r : Fin (2 * m)) :
    vecL2Norm (penaltyDirVec A δ r) ≤ 1 / 2 := by
  obtain ⟨hD2, hD_sq⟩ := penaltyScaleDenom_bounds n
  have hD_pos : 0 < penaltyScaleDenom n := by linarith
  have hrow : ∀ i : Fin m, vecL2Norm (rowVec A i) ≤ penaltyScaleDenom n := fun i ↦
    ((rowL2Norm_le_maxRowL2Norm A i).trans
      (maxRowL2Norm_le_sqrt_of_maxEntryNorm_le_one A hA)).trans hD_sq
  by_cases hr : r.1 < m
  · rw [penaltyDirVec_lt A δ hr, vecL2Norm_smul_eq, abs_of_pos (div_pos hδ.1 (by positivity))]
    exact (mul_le_mul_of_nonneg_left (hrow _) (div_pos hδ.1 (by positivity)).le).trans
      (by field_simp [hD_pos.ne']; linarith [hδ.2])
  · rw [penaltyDirVec_ge A δ hr, vecL2Norm_smul_eq, abs_neg,
      abs_of_pos (div_pos hδ.1 (by positivity))]
    exact (mul_le_mul_of_nonneg_left (hrow _) (div_pos hδ.1 (by positivity)).le).trans
      (by field_simp [hD_pos.ne']; linarith [hδ.2])

private def shiftFin (m : ℕ) (i : Fin m) : Fin (2 * m) := ⟨m + i.1, by omega⟩

private lemma shiftFin_inj (m : ℕ) : Function.Injective (shiftFin m) := fun a b h ↦
  Fin.ext (by
    have hv : (shiftFin m a).1 = (shiftFin m b).1 := congrArg Fin.val h
    change m + a.1 = m + b.1 at hv; omega)

private lemma colNnz_penaltyDirVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (δ : ℝ) (j : Fin n) :
    (Finset.univ.filter fun r : Fin (2 * m) ↦ penaltyDirVec A δ r j ≠ 0).card ≤ 2 * k := by
  classical
  let S₁ := (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).map
    ⟨fun i : Fin m ↦ (⟨i.1, by omega⟩ : Fin (2 * m)),
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  let S₂ := (Finset.univ.filter fun i : Fin m ↦ A i j ≠ 0).map ⟨shiftFin m, shiftFin_inj m⟩
  have hsub : Finset.univ.filter (fun r : Fin (2 * m) ↦ penaltyDirVec A δ r j ≠ 0) ⊆ S₁ ∪ S₂ := by
    intro r hr; rw [Finset.mem_filter] at hr
    rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
    by_cases hrm : r.1 < m
    · left; refine ⟨⟨r.1, hrm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hz ↦ hr.2 ?_⟩, rfl⟩
      rw [penaltyDirVec_lt A δ hrm]; simp [rowVec, hz]
    · right; refine ⟨⟨r.1 - m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hz ↦ hr.2 ?_⟩, Fin.ext (by change m + (r.1 - m) = r.1; omega)⟩
      rw [penaltyDirVec_ge A δ hrm]; simp [rowVec, hz]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (by simp only [S₁, S₂, Finset.card_map, ← colNnz_apply]; have := hk j; omega)

private lemma penaltyMinimax_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (x' : Fin n → ℝ) :
    Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        (fun r : Fin (2 * m) ↦
          dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v + penaltyDirVec A δ r) x') =
      (1 / (2 * √(n : ℝ) * penaltyScaleDenom n)) *
        penaltyObj A ρ₀ ρPos ρNeg v δ (√(n : ℝ) • x') := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hD_pos : 0 < penaltyScaleDenom n := by linarith [(penaltyScaleDenom_bounds n).1]
  let x : Fin n → ℝ := √(n : ℝ) • x'
  have hv'_eq : dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v) x' =
      (1 / (2 * √(n : ℝ) * penaltyScaleDenom n)) * linDualObj A ρ₀ ρPos ρNeg v x := by
    have hdv : ∑ j : Fin n, v j * x' j = dotProd v x / √(n : ℝ) := by
      rw [dotProd_apply, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change v j * x' j = v j * (√(n : ℝ) * x' j) / √(n : ℝ); field_simp [hsq_pos.ne']
    have hdA : ∑ j : Fin n, (∑ i : Fin m, (ρPos i - ρNeg i) * A i j) * x' j =
        (dotProd ρPos (matVec A x) - dotProd ρNeg (matVec A x)) / √(n : ℝ) := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm, dotProd_apply, dotProd_apply,
        ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [matVec_apply, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (ρPos i - ρNeg i) * A i j * x' j =
          (ρPos i * (A i j * (√(n : ℝ) * x' j)) - ρNeg i * (A i j * (√(n : ℝ) * x' j))) / √(n : ℝ)
        field_simp [hsq_pos.ne']
    rw [dotProd_apply, penaltyDualVec]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have h1 : ∑ j : Fin n, (1 / (2 * penaltyScaleDenom n)) * (-(ρ₀ / √(n : ℝ)) * v j) * x' j =
        (1 / (2 * penaltyScaleDenom n)) * (-(ρ₀ / √(n : ℝ))) * ∑ j : Fin n, v j * x' j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ j : Fin n, (1 / (2 * penaltyScaleDenom n)) *
          (∑ i : Fin m, (ρPos i - ρNeg i) * A i j) * x' j =
        (1 / (2 * penaltyScaleDenom n)) *
          ∑ j : Fin n, (∑ i : Fin m, (ρPos i - ρNeg i) * A i j) * x' j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, hdv, hdA, linDualObj_apply]; field_simp [hsq_pos.ne', hD_pos.ne']; ring
  have hw_lt : ∀ {r : Fin (2 * m)} (hr : r.1 < m), dotProd (penaltyDirVec A δ r) x' =
      (δ / (2 * √(n : ℝ) * penaltyScaleDenom n)) * matVec A x ⟨r.1, hr⟩ := fun {r} hr ↦ by
    rw [penaltyDirVec_lt A δ hr, dotProd_apply, matVec_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      change (δ / (2 * penaltyScaleDenom n) * A ⟨r.1, hr⟩ j) * x' j =
        δ / (2 * √(n : ℝ) * penaltyScaleDenom n) * (A ⟨r.1, hr⟩ j * (√(n : ℝ) * x' j))
      field_simp [hsq_pos.ne', hD_pos.ne']
  have hw_ge : ∀ {r : Fin (2 * m)} (hr : ¬ r.1 < m), dotProd (penaltyDirVec A δ r) x' =
      -(δ / (2 * √(n : ℝ) * penaltyScaleDenom n)) * matVec A x ⟨r.1 - m, by omega⟩ :=
    fun {r} hr ↦ by
      rw [penaltyDirVec_ge A δ hr, dotProd_apply, matVec_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change (-(δ / (2 * penaltyScaleDenom n)) * A ⟨r.1 - m, by omega⟩ j) * x' j =
          -(δ / (2 * √(n : ℝ) * penaltyScaleDenom n)) *
            (A ⟨r.1 - m, by omega⟩ j * (√(n : ℝ) * x' j))
        field_simp [hsq_pos.ne', hD_pos.ne']
  simp_rw [show ∀ r : Fin (2 * m),
    dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v + penaltyDirVec A δ r) x' =
      dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v) x' + dotProd (penaltyDirVec A δ r) x' from fun r ↦
    by simp only [dotProd_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]]
  have hsup_add : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun r : Fin (2 * m) ↦ dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v) x' +
        dotProd (penaltyDirVec A δ r) x') =
      dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v) x' +
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          (fun r : Fin (2 * m) ↦ dotProd (penaltyDirVec A δ r) x') := by
    refine le_antisymm (Finset.sup'_le _ _ fun r _ ↦ add_le_add le_rfl (Finset.le_sup' (fun r ↦
      dotProd (penaltyDirVec A δ r) x') (Finset.mem_univ r))) ?_
    rw [add_comm, ← le_sub_iff_add_le]
    refine Finset.sup'_le _ _ fun r _ ↦ le_sub_iff_add_le.mpr ?_
    rw [add_comm]; exact Finset.le_sup' (fun r ↦ dotProd (penaltyDualVec A ρ₀ ρPos ρNeg v) x' +
      dotProd (penaltyDirVec A δ r) x') (Finset.mem_univ r)
  rw [hsup_add, hv'_eq, penaltyObj_def, mul_add]; congr 1
  let S := Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun r : Fin (2 * m) ↦ dotProd (penaltyDirVec A δ r) x')
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun r _ ↦ ?_
    by_cases hrm : r.1 < m
    · rw [hw_lt hrm]; exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
        (abs_apply_le_vecLinfNorm _ _)) (by positivity)).trans_eq (by ring)
    · rw [hw_ge hrm, neg_mul, ← mul_neg]; exact (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans
        (abs_apply_le_vecLinfNorm _ _)) (by positivity)).trans_eq (by ring)
  · have hpos : ∀ i : Fin m, (δ / (2 * √(n : ℝ) * penaltyScaleDenom n)) * |matVec A x i| ≤ S :=
      fun i ↦ by
        rcases le_total 0 (matVec A x i) with hi | hi
        · rw [abs_of_nonneg hi]
          have hle := Finset.le_sup' (fun r ↦ dotProd (penaltyDirVec A δ r) x')
            (Finset.mem_univ (⟨i.1, by omega⟩ : Fin (2 * m)))
          rwa [hw_lt i.2] at hle
        · rw [abs_of_nonpos hi]
          have hle := Finset.le_sup' (fun r ↦ dotProd (penaltyDirVec A δ r) x')
            (Finset.mem_univ (shiftFin m i))
          have hnot : ¬ (shiftFin m i).1 < m := by change ¬ m + i.1 < m; omega
          rw [hw_ge hnot, show (⟨(shiftFin m i).1 - m, by omega⟩ : Fin m) = i from
            Fin.ext (by change m + i.1 - m = i.1; omega)] at hle; linarith
    have hS_nn : 0 ≤ S := (mul_nonneg (by positivity) (abs_nonneg _)).trans (hpos ⟨0, hm⟩)
    have hnorm : vecLinfNorm (matVec A x) ≤ (2 * √(n : ℝ) * penaltyScaleDenom n / δ) * S := by
      rw [vecLinfNorm_le_iff _ (mul_nonneg (by positivity) hS_nn)]; intro i
      rw [show (2 * √(n : ℝ) * penaltyScaleDenom n / δ) * S =
          S / (δ / (2 * √(n : ℝ) * penaltyScaleDenom n)) by
        field_simp [hδ.ne', hsq_pos.ne', hD_pos.ne']]
      exact (le_div_iff₀' (by positivity)).mpr (hpos i)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm hδ.le)
      (by positivity)).trans_eq ?_
    change (1 / (2 * √(n : ℝ) * penaltyScaleDenom n)) *
      (δ * ((2 * √(n : ℝ) * penaltyScaleDenom n / δ) * S)) = S
    field_simp [hδ.ne', hsq_pos.ne', hD_pos.ne']

private lemma argmin3Penalty_spec {m : ℕ} (A : Matrix (Fin m) (Fin 1) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin 1 → ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    let x := argmin3Penalty A ρ₀ ρPos ρNeg v δ
    (∀ j : Fin 1, |x j| ≤ 1) ∧
      penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
        sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin 1 → ℝ | ∀ j, |y j| ≤ 1}) := by
  dsimp only [argmin3Penalty]
  set xN : Fin 1 → ℝ := fun _ ↦ -1; set x0 : Fin 1 → ℝ := 0; set xP : Fin 1 → ℝ := fun _ ↦ 1
  let f := penaltyObj A ρ₀ ρPos ρNeg v δ
  let opt := if f xN ≤ f x0 then (if f xN ≤ f xP then xN else xP)
    else (if f x0 ≤ f xP then x0 else xP)
  have hopt_box : ∀ j : Fin 1, |opt j| ≤ 1 := by
    intro j; dsimp [opt]; split_ifs <;> norm_num [xN, x0, xP]
  have hleN : f opt ≤ f xN := by dsimp [opt]; split_ifs <;> linarith
  have hle0 : f opt ≤ f x0 := by dsimp [opt]; split_ifs <;> linarith
  have hleP : f opt ≤ f xP := by dsimp [opt]; split_ifs <;> linarith
  have hopt_min : ∀ y : Fin 1 → ℝ, (∀ j : Fin 1, |y j| ≤ 1) → f opt ≤ f y := by
    intro y hy
    let c : ℝ := -ρ₀ * v 0 / √((1 : ℕ) : ℝ) + ∑ i : Fin m, (ρPos i - ρNeg i) * A i 0
    let M : ℝ := vecLinfNorm fun i : Fin m ↦ A i 0
    have hf_eq : ∀ t : ℝ, f (fun _ ↦ t) = t * c + δ * M * |t| := fun t ↦ by
      simp only [f, penaltyObj_apply, dotProd_apply, matVec_apply, Fin.sum_univ_one]
      have hmv : vecLinfNorm (matVec A fun _ ↦ t) = |t| * M := by
        rw [show matVec A (fun _ ↦ t) = t • (fun i ↦ A i 0) by
          ext i; simp [mul_comm], vecLinfNorm_smul]
      have hc_eq : -ρ₀ * (v 0 * t) / √((1 : ℕ) : ℝ) + ∑ i : Fin m, ρPos i * (A i 0 * t) -
            ∑ i : Fin m, ρNeg i * (A i 0 * t) = t * c := by
        dsimp [c]; rw [mul_add, add_sub_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [hmv, hc_eq]; ring
    have hy_eq : y = fun _ ↦ y 0 := by ext j; fin_cases j; rfl
    have ht_bounds : -1 ≤ y 0 ∧ y 0 ≤ 1 := abs_le.mp (hy 0)
    have hfN : f xN = -c + δ * M := by simpa [xN] using hf_eq (-1)
    have hf0 : f x0 = 0 := penaltyObj_zero A ρ₀ ρPos ρNeg v δ
    have hfP : f xP = c + δ * M := by simpa [xP] using hf_eq 1
    rw [hy_eq, hf_eq (y 0)]
    rcases le_total 0 (y 0) with ht0 | ht0
    · rw [abs_of_nonneg ht0]
      nlinarith [mul_le_mul_of_nonneg_left hleP ht0,
        mul_le_mul_of_nonneg_left hle0 (by linarith : 0 ≤ 1 - y 0)]
    · rw [abs_of_nonpos ht0]
      nlinarith [mul_le_mul_of_nonneg_left hleN (by linarith : 0 ≤ -y 0),
        mul_le_mul_of_nonneg_left hle0 (by linarith : 0 ≤ 1 + y 0)]
  exact ⟨hopt_box, le_csInf ⟨f 0, 0, fun _ ↦ by simp, rfl⟩
    (by rintro _ ⟨y, hy, rfl⟩; exact hopt_min y hy)⟩

private lemma optimizePenaltyScaled_of_two_le (S m : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    (k : ℕ) (δ : ℝ) :
    optimizePenaltyScaled S A ρ₀ ρPos ρNeg v k δ =
      if _hm : 1 ≤ m then
        (optimizeMinimax (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ n)
          (penaltyDualVec A ρ₀ ρPos ρNeg v) (penaltyDirVec A δ) (2 * k)
          (penaltyEpsScaled S n)).map (fun x' ↦ √(n : ℝ) • x') (4 * (k * n + m + n))
      else
        (RandAlg.pure (fun j : Fin n ↦ if 0 ≤ ρ₀ * v j then 1 else -1)).map id n := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩; rfl

/-- Worst-case operation count of `optimizePenaltyScaled`: for $m \le n^2$, `maxOps` is
$\le (\max(1, S))^2 \cdot 10^{12} (kn + n^2) (\lfloor \log_2(n + 2) \rfloor + 2)^{10}$. -/
theorem optimizePenaltyScaled_maxOps_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) {δ : ℝ} (_hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (optimizePenaltyScaled S A ρ₀ ρPos ρNeg v k δ).maxOps ≤
      (max 1 S) ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by
  let S₁ : ℕ := max 1 S; have hS₁ : 1 ≤ S₁ := le_max_left 1 S
  let H : ℕ := Nat.log2 (n + 2) + 2; have hH1 : 1 ≤ H := by dsimp [H]; omega
  by_cases hn0 : n = 0
  · subst hn0; simp [optimizePenaltyScaled]
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [optimizePenaltyScaled, RandAlg.map_maxOps, RandAlg.pure_maxOps, zero_add]
      have hm1 : m ≤ 1 := by simpa using hm
      have h4m : 4 * m + 1 ≤ 5 * (k * 1 + 1 ^ 2) := by omega
      have hpow : 5 ≤ S₁ ^ 2 * 10 ^ 12 := Nat.le_trans (by norm_num)
        (Nat.mul_le_mul_right _ (Nat.one_le_pow 2 S₁ hS₁))
      calc 4 * m + 1 ≤ 5 * (k * 1 + 1 ^ 2) := h4m
        _ ≤ S₁ ^ 2 * 10 ^ 12 * (k * 1 + 1 ^ 2) := Nat.mul_le_mul_right _ hpow
        _ ≤ S₁ ^ 2 * 10 ^ 12 * (k * 1 + 1 ^ 2) * H ^ 10 :=
            Nat.le_mul_of_pos_right _ (Nat.one_le_pow 10 H hH1)
    · have hn2 : 2 ≤ n := by omega
      rw [optimizePenaltyScaled_of_two_le S m hn2]; split_ifs with hm1
      · rw [RandAlg.map_maxOps]
        have hopt := optimizeMinimax_maxOps_le (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ n)
          (penaltyDualVec A ρ₀ ρPos ρNeg v) (penaltyDirVec A δ) (2 * k)
          (colNnz_penaltyDirVec_le A hk δ) (penaltyEpsScaled_mem_Ioo S hn2)
        have hlog_n : Real.log (n : ℝ) ≤ (H : ℝ) := by
          have h1 := log_nat_le_log2_add_one (show 1 ≤ n by omega)
          have h2 : (Nat.log2 n : ℝ) ≤ (Nat.log2 (n + 2) : ℝ) :=
            by exact_mod_cast nat_log2_mono (show n ≤ n + 2 by omega)
          dsimp [H]; push_cast; linarith
        have heps_inv : (minimaxInvEps (penaltyEpsScaled S n) : ℝ) ≤
            5 * (S₁ : ℝ) * √(n : ℝ) * (H : ℝ) ^ 4 := by
          have hlog_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hsq1 : (1 : ℝ) ≤ √(n : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
          have hS₁_r : (1 : ℝ) ≤ max 1 (S : ℝ) := le_max_left 1 _
          have hS₁_eq : (S₁ : ℝ) = max 1 (S : ℝ) := by dsimp [S₁]; push_cast; rfl
          have hH4 : (4 : ℝ) ≤ (H : ℝ) := by
            have : 2 ≤ Nat.log2 (n + 2) := (Nat.le_log2 (by omega)).mpr (by omega)
            dsimp [H]; exact_mod_cast (by omega : 4 ≤ Nat.log2 (n + 2) + 2)
          have hH4_pow : (256 : ℝ) ≤ (H : ℝ) ^ 4 :=
            (by norm_num : (256 : ℝ) = 4 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hH4 4)
          have h1_le : (1 : ℝ) ≤ (S₁ : ℝ) * √(n : ℝ) * (H : ℝ) ^ 4 := by
            rw [hS₁_eq]
            have h12 : (1 : ℝ) ≤ max 1 (S : ℝ) * √(n : ℝ) := by nlinarith
            nlinarith
          have hceil : (minimaxInvEps (penaltyEpsScaled S n) : ℝ) <
              (penaltyEpsScaled S n)⁻¹ + 1 := by
            rw [minimaxInvEps_def]
            exact Nat.ceil_lt_add_one (inv_nonneg.mpr (penaltyEpsScaled_mem_Ioo S hn2).1.le)
          have hinv_le : (penaltyEpsScaled S n)⁻¹ ≤ 4 * (S₁ : ℝ) * √(n : ℝ) * (H : ℝ) ^ 4 := by
            dsimp [penaltyEpsScaled]
            rcases min_choice (1 / 2 : ℝ)
                (1 / (2 * (max 1 (S : ℝ)) * penaltyScaleDenom n * (Real.log (n : ℝ)) ^ 4)) with
                hmin | hmin <;> rw [hmin]
            · norm_num; linarith
            · rw [one_div, inv_inv, hS₁_eq]
              have hD_le := penaltyScaleDenom_le_two_sqrt hn2
              have hpow_le : (Real.log (n : ℝ)) ^ 4 ≤ (H : ℝ) ^ 4 :=
                pow_le_pow_left₀ hlog_pos.le hlog_n 4
              calc 2 * max 1 (S : ℝ) * penaltyScaleDenom n * (Real.log (n : ℝ)) ^ 4
                  ≤ 2 * max 1 (S : ℝ) * (2 * √(n : ℝ)) * (H : ℝ) ^ 4 := by gcongr
                _ = 4 * max 1 (S : ℝ) * √(n : ℝ) * (H : ℝ) ^ 4 := by ring
          linarith
        have heps_sq : (minimaxInvEps (penaltyEpsScaled S n)) ^ 2 ≤ 25 * S₁ ^ 2 * n * H ^ 8 := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) heps_inv 2
          have h2 : (5 * (S₁ : ℝ) * √(n : ℝ) * (H : ℝ) ^ 4) ^ 2 =
              ((25 * S₁ ^ 2 * n * H ^ 8 : ℕ) : ℝ) := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← pow_mul]
            push_cast; ring
          exact_mod_cast h1.trans_eq h2
        have hlog2m : Nat.log2 (2 * m + n + 2) + 2 ≤ 3 * H := by
          have hlg := (Nat.log2_lt (by omega)).mpr (two_mul_add_lt_pow hm)
          have := nat_log2_mono (show n ≤ n + 2 by omega); dsimp [H]; omega
        have hH10 : 1 ≤ H ^ 10 := Nat.one_le_pow 10 H hH1
        have hSH1 : 1 ≤ S₁ ^ 2 * H ^ 10 := Nat.mul_pos (Nat.pow_pos hS₁) hH10
        have hn2k : (n + 2 * k) * (minimaxInvEps (penaltyEpsScaled S n)) ^ 2 *
              (Nat.log2 (2 * m + n + 2) + 2) ^ 2 ≤ 450 * S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10 := by
          have hsq_log : (Nat.log2 (2 * m + n + 2) + 2) ^ 2 ≤ 9 * H ^ 2 :=
            (Nat.pow_le_pow_left hlog2m 2).trans_eq (by ring)
          calc (n + 2 * k) * (minimaxInvEps (penaltyEpsScaled S n)) ^ 2 *
                (Nat.log2 (2 * m + n + 2) + 2) ^ 2
              ≤ (2 * (k + n)) * (25 * S₁ ^ 2 * n * H ^ 8) * (9 * H ^ 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) heps_sq) hsq_log
            _ = 450 * S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10 := by ring
        have hkM : k * n + n ^ 2 ≤ S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10 :=
          ((Nat.le_mul_of_pos_left _ hSH1).trans_eq (by ring))
        have h2m : 2 * m ≤ 2 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10) :=
          Nat.mul_le_mul_left 2 ((hm.trans (by omega : n ^ 2 ≤ k * n + n ^ 2)).trans hkM)
        have hsetup : 4 * (k * n + m + n) ≤ 12 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10) :=
          (by nlinarith : 4 * (k * n + m + n) ≤ 12 * (k * n + n ^ 2)).trans
            (Nat.mul_le_mul_left 12 hkM)
        calc (optimizeMinimax (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ n)
                (penaltyDualVec A ρ₀ ρPos ρNeg v) (penaltyDirVec A δ) (2 * k)
                (penaltyEpsScaled S n)).maxOps + 4 * (k * n + m + n)
            ≤ 10 ^ 9 * ((n + 2 * k) * (minimaxInvEps (penaltyEpsScaled S n)) ^ 2 *
                  (Nat.log2 (2 * m + n + 2) + 2) ^ 2 + 2 * m) + 4 * (k * n + m + n) :=
                Nat.add_le_add_right hopt _
          _ ≤ 10 ^ 9 * (450 * S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10 +
                  2 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10)) +
                12 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10) :=
                add_le_add (Nat.mul_le_mul_left _ (add_le_add hn2k h2m)) hsetup
          _ = 452000000012 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10) := by ring
          _ ≤ 10 ^ 12 * (S₁ ^ 2 * (k * n + n ^ 2) * H ^ 10) :=
                Nat.mul_le_mul_right _ (by norm_num)
          _ = S₁ ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 10 := by ring
      · rw [RandAlg.map_maxOps, RandAlg.pure_maxOps, zero_add]
        have hS12 : 1 ≤ S₁ ^ 2 * 10 ^ 12 := Nat.mul_pos (Nat.pow_pos hS₁) (by norm_num)
        calc n ≤ 1 * (k * n + n ^ 2) := by nlinarith
          _ ≤ S₁ ^ 2 * 10 ^ 12 * (k * n + n ^ 2) := Nat.mul_le_mul_right _ hS12
          _ ≤ S₁ ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * H ^ 10 :=
              Nat.le_mul_of_pos_right _ (Nat.one_le_pow 10 H hH1)

/-- Worst-case operation count of `optimizePenalty` (**Proposition 4.2, `prop:optimization`**):
for $m \le n^2$, `maxOps` is $\tilde{O}(kn + n^2)$. -/
theorem optimizePenalty_maxOps_le {m n : ℕ} (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (optimizePenalty A ρ₀ ρPos ρNeg v k δ).maxOps ≤
      10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by
  simpa [optimizePenalty] using optimizePenaltyScaled_maxOps_le 1 hm A ρ₀ ρPos ρNeg v hk hδ

/-- Probabilistic optimality guarantee for `optimizePenaltyScaled` across all $m, n \in \mathbb{N}$
with additive error $\sqrt{n}/(\max(1, S)(\log n)^4)$. -/
theorem optimizePenaltyScaled_prob_spec (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {ρPos ρNeg : Fin m → ℝ} (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 1 / (n : ℝ) ≤
      (optimizePenaltyScaled S A ρ₀ ρPos ρNeg v k δ).prob fun x ↦
        (∀ j : Fin n, |x j| ≤ 1) ∧
          penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
            √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}) := by
  let box : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}
  by_cases hn0 : n = 0
  · subst hn0
    simp only [optimizePenaltyScaled, Nat.cast_zero, div_zero, sub_zero, Real.sqrt_zero, zero_div,
      zero_add]
    have hs : sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) = 0 := by
      have himg : penaltyObj A ρ₀ ρPos ρNeg v δ '' box = {0} := by
        ext r; simp only [Set.mem_image, Set.mem_singleton_iff]; constructor
        · rintro ⟨y, _, rfl⟩
          have hy0 : y = 0 := Subsingleton.elim y 0; rw [hy0, penaltyObj_zero]
        · rintro rfl; exact ⟨0, fun j ↦ Fin.elim0 j, penaltyObj_zero A ρ₀ ρPos ρNeg v δ⟩
      rw [himg, csInf_singleton]
    exact (pure_prob_eq_one_of (0 : Fin 0 → ℝ) _
      ⟨fun j ↦ Fin.elim0 j, by rw [hs, penaltyObj_zero]⟩).symm.le
  · by_cases hn1 : n = 1
    · subst hn1
      simp only [optimizePenaltyScaled, RandAlg.prob_map, Nat.cast_one, div_one, sub_self,
        Real.log_one, zero_pow (by norm_num : 4 ≠ 0), mul_zero, div_zero, zero_add]
      obtain ⟨hbox, hmin⟩ := argmin3Penalty_spec A ρ₀ ρPos ρNeg v hδ.1.le
      exact (by positivity : (0 : ℝ) ≤ 1).trans_eq
        (pure_prob_eq_one_of (argmin3Penalty A ρ₀ ρPos ρNeg v δ) _ ⟨hbox, hmin⟩).symm
    · have hn2 : 2 ≤ n := by omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hD_pos : 0 < penaltyScaleDenom n := by linarith [(penaltyScaleDenom_bounds n).1]
      rw [optimizePenaltyScaled_of_two_le S m hn2]; split_ifs with hm1
      · rw [RandAlg.prob_map]
        let v' := penaltyDualVec A ρ₀ ρPos ρNeg v; let w := penaltyDirVec A δ
        let box' : Set (Fin n → ℝ) := {x' : Fin n → ℝ | ∀ j, |x' j| ≤ 1 / √(n : ℝ)}
        have hv' := vecL2Norm_penaltyDualVec_le (by omega) A hA hρ₀ hρPos hρNeg hρsum hv
        have hw := vecL2Norm_penaltyDirVec_le A hA hδ
        refine (optimizeMinimax_prob_spec (by omega : 1 ≤ 2 * m) (by omega : 1 ≤ n)
          hv' hw (2 * k) (penaltyEpsScaled_mem_Ioo S hn2)).trans
          (RandAlg.prob_mono _ fun x' hx' ↦ ?_)
        refine ⟨fun j ↦ ?_, ?_⟩
        · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hsq_pos]
          exact (mul_le_mul_of_nonneg_left (hx'.1 j) hsq_pos.le).trans_eq
            (mul_one_div_cancel hsq_pos.ne')
        have hbdd : BddBelow ((fun z ↦ Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            (fun r ↦ dotProd (v' + w r) z)) '' box') := by
          refine ⟨-1, ?_⟩; rintro _ ⟨z, hz, rfl⟩
          have hz_l2 : vecL2Norm z ≤ 1 := (vecL2Norm_le_sqrt_mul_vecLinfNorm z).trans
            ((mul_le_mul_of_nonneg_left ((vecLinfNorm_le_iff z (by positivity)).mpr hz)
              hsq_pos.le).trans_eq (mul_one_div_cancel hsq_pos.ne'))
          have hu : vecL2Norm (v' + w ⟨0, by omega⟩) ≤ 1 :=
            (vecL2Norm_add_le _ _).trans (by linarith [hv', hw ⟨0, by omega⟩])
          exact (abs_le.mp ((abs_dotProd_le_vecL2Norm (v' + w ⟨0, by omega⟩) z).trans
            ((mul_le_mul hu hz_l2 (vecL2Norm_nonneg z) zero_le_one).trans_eq (one_mul 1)))).1.trans
            (Finset.le_sup' (fun r ↦ dotProd (v' + w r) z) (Finset.mem_univ ⟨0, by omega⟩))
        have hinf_le : 2 * √(n : ℝ) * penaltyScaleDenom n * sInf ((fun z ↦ Finset.univ.sup'
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun r ↦ dotProd (v' + w r) z)) '' box') ≤
            sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) := by
          refine le_csInf ⟨penaltyObj A ρ₀ ρPos ρNeg v δ 0, 0, fun _ ↦ by simp, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩; let y' : Fin n → ℝ := (1 / √(n : ℝ)) • y
          have hy'_mem : y' ∈ box' := fun j ↦ by
            dsimp [y']; rw [abs_mul, abs_of_pos (by positivity)]
            exact mul_le_of_le_one_right (by positivity) (hy j)
          have hy_eq : √(n : ℝ) • y' = y := by ext j; dsimp [y']; field_simp [hsq_pos.ne']
          have hsup_y' := csInf_le hbdd (Set.mem_image_of_mem _ hy'_mem)
          rw [penaltyMinimax_eq hm1 (by omega) A ρ₀ ρPos ρNeg v hδ.1 y', hy_eq] at hsup_y'
          have hmul := mul_le_mul_of_nonneg_left hsup_y'
            (by positivity : 0 ≤ 2 * √(n : ℝ) * penaltyScaleDenom n)
          rwa [← mul_assoc,
            mul_one_div_cancel (by positivity : 2 * √(n : ℝ) * penaltyScaleDenom n ≠ 0),
            one_mul] at hmul
        have hmul2n := mul_le_mul_of_nonneg_left hx'.2
          (by positivity : 0 ≤ 2 * √(n : ℝ) * penaltyScaleDenom n)
        rw [penaltyMinimax_eq hm1 (by omega) A ρ₀ ρPos ρNeg v hδ.1 x', ← mul_assoc,
          mul_one_div_cancel (by positivity : 2 * √(n : ℝ) * penaltyScaleDenom n ≠ 0),
          one_mul, mul_add] at hmul2n
        have h2neps : 2 * √(n : ℝ) * penaltyScaleDenom n * penaltyEpsScaled S n ≤
            √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
          have hle := min_le_right (1 / 2 : ℝ)
            (1 / (2 * (max 1 S : ℝ) * penaltyScaleDenom n * (Real.log (n : ℝ)) ^ 4))
          have hmul := mul_le_mul_of_nonneg_left hle
            (by positivity : 0 ≤ 2 * √(n : ℝ) * penaltyScaleDenom n)
          have hlog_pos : 0 < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
          refine hmul.trans_eq ?_
          field_simp [hD_pos.ne', hlog_pos.ne', hS_pos.ne']
        linarith
      · have hm0 : m = 0 := by omega
        subst hm0; rw [RandAlg.prob_map]
        let x0 : Fin n → ℝ := fun j ↦ if 0 ≤ ρ₀ * v j then 1 else -1
        have hx0_box : ∀ j : Fin n, |x0 j| ≤ 1 := fun j ↦ by dsimp [x0]; split_ifs <;> norm_num
        have hpen_eq : ∀ y : Fin n → ℝ, penaltyObj A ρ₀ ρPos ρNeg v δ y =
            (∑ j : Fin n, -(ρ₀ * v j * y j)) / √(n : ℝ) := fun y ↦ by
          have hmv : matVec A y = 0 := by ext i; exact Fin.elim0 i
          simp only [penaltyObj_apply, hmv, dotProd_apply, vecLinfNorm_zero,
            mul_zero, add_zero, Fin.sum_univ_zero, sub_zero]
          congr 1; rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hx0_min : penaltyObj A ρ₀ ρPos ρNeg v δ x0 ≤
            sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) := by
          refine le_csInf ⟨penaltyObj A ρ₀ ρPos ρNeg v δ 0, 0, fun _ ↦ by simp, rfl⟩ ?_
          rintro _ ⟨y, hy, rfl⟩; rw [hpen_eq x0, hpen_eq y]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) hsq_pos.le
          dsimp [x0]; split_ifs <;> nlinarith [(abs_le.mp (hy j)).1, (abs_le.mp (hy j)).2]
        have hx0_opt : penaltyObj A ρ₀ ρPos ρNeg v δ x0 ≤
            √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) := by
          linarith [show 0 ≤ √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) by positivity]
        have h1 := pure_prob_eq_one_of x0 (fun x ↦ (∀ j : Fin n, |x j| ≤ 1) ∧
          penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
            √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box)) ⟨hx0_box, hx0_opt⟩
        exact (sub_le_self _ (by positivity)).trans_eq (by simpa [box] using h1.symm)

/-- **Proposition 4.2 (`prop:optimization`)**: With probability at least $1 - 1/n$,
`optimizePenalty` outputs $x \in [-1, 1]^n$ within $\sqrt{n}/(\log n)^4$ of the minimum of
`penaltyObj` over $[-1, 1]^n$. -/
theorem optimizePenalty_prob_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {ρPos ρNeg : Fin m → ℝ} (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - 1 / (n : ℝ) ≤
      (optimizePenalty A ρ₀ ρPos ρNeg v k δ).prob fun x ↦
        (∀ j : Fin n, |x j| ≤ 1) ∧
          penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
            √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}) := by
  simpa [optimizePenalty] using
    optimizePenaltyScaled_prob_spec 1 A hA hρ₀ hρPos hρNeg hρsum hv k hδ

/-- Combined worst-case operation count and probabilistic optimality for `optimizePenalty`
(**Proposition 4.2, `prop:optimization`**). -/
theorem optimizePenalty_spec {m n : ℕ} (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ρPos ρNeg : Fin m → ℝ}
    (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ))
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (optimizePenalty A ρ₀ ρPos ρNeg v k δ).maxOps ≤
        10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 ∧
      1 - 1 / (n : ℝ) ≤
        (optimizePenalty A ρ₀ ρPos ρNeg v k δ).prob fun x ↦
          (∀ j : Fin n, |x j| ≤ 1) ∧
            penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
              √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 +
                sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}) :=
  ⟨optimizePenalty_maxOps_le hm A ρ₀ ρPos ρNeg v hk hδ,
   optimizePenalty_prob_spec A hA hρ₀ hρPos hρNeg hρsum hv k hδ⟩

end OptimizePenalty

/-! ### Section 3: Independent Repetition Boosting via `argmin` -/

section ArgminBoost

/-- Choose the candidate passing `pred` with smaller objective `f`. -/
noncomputable def pickBetter {α : Type*} (pred : α → Bool) (f : α → ℝ) (y x : α) : α :=
  if pred y then if pred x then (if f y < f x then y else x) else y else x

/-- Run `alg` independently `r + 1` times and return a candidate passing `pred` that minimizes
`f` among passing samples. -/
noncomputable def bestOfTrials {α : Type*} (alg : RandAlg α) (pred : α → Bool)
    (f : α → ℝ) (evalOps : ℕ) : ℕ → RandAlg α
  | 0 => alg
  | r + 1 => (bestOfTrials alg pred f evalOps r).bind fun x ↦
      alg.map (fun y ↦ pickBetter pred f y x) evalOps

private lemma pickBetter_good {α : Type*} (pred : α → Bool) (f : α → ℝ) {B : ℝ} {x y : α}
    (h : (pred x = true ∧ f x ≤ B) ∨ (pred y = true ∧ f y ≤ B)) :
    pred (pickBetter pred f y x) = true ∧ f (pickBetter pred f y x) ≤ B := by
  rcases h with ⟨hx, hfx⟩ | ⟨hy, hfy⟩ <;> dsimp [pickBetter] <;> split_ifs <;>
    simp_all <;> linarith

private lemma toOuterMeasure_le_one_aux {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ s)).trans_eq (by simp [PMF.toOuterMeasure_apply])

private lemma prob_bind_le_of_good {α β : Type*} (a : RandAlg α) (f : α → RandAlg β)
    (BadA : α → Prop) (BadB : β → Prop) {p : ℝ} (hp : 0 ≤ p)
    (hgood : ∀ x, ¬ BadA x → (f x).prob BadB = 0)
    (hbad : ∀ x, BadA x → (f x).prob BadB ≤ p) :
    (a.bind f).prob BadB ≤ a.prob BadA * p := by
  classical
  rw [RandAlg.prob_def, RandAlg.prob_def, RandAlg.bind_dist, PMF.toOuterMeasure_bind_apply]
  have hsum : (∑' x, a.dist x * (f x).dist.toOuterMeasure {y | BadB y}) ≤
      a.dist.toOuterMeasure {x | BadA x} * ENNReal.ofReal p := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x ↦ ?_
    have htop : (f x).dist.toOuterMeasure {y | BadB y} ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (toOuterMeasure_le_one_aux _ _) ENNReal.one_lt_top)
    by_cases hx : BadA x
    · rw [Set.indicator_of_mem hx]
      have hf := hbad x hx; rw [RandAlg.prob_def] at hf
      exact mul_le_mul_of_nonneg_left
        ((ENNReal.ofReal_toReal htop).symm.trans_le (ENNReal.ofReal_le_ofReal hf)) (by positivity)
    · rw [Set.indicator_of_notMem hx, zero_mul]
      have hfg := hgood x hx; rw [RandAlg.prob_def] at hfg
      simp [show (f x).dist.toOuterMeasure {y | BadB y} = 0 by
        rw [← ENNReal.ofReal_toReal htop, hfg, ENNReal.ofReal_zero]]
  have hne : a.dist.toOuterMeasure {x | BadA x} * ENNReal.ofReal p ≠ ⊤ := ENNReal.mul_ne_top
    (ne_of_lt (lt_of_le_of_lt (toOuterMeasure_le_one_aux _ _) ENNReal.one_lt_top))
    ENNReal.ofReal_ne_top
  exact (ENNReal.toReal_mono hne hsum).trans_eq
    (by rw [ENNReal.toReal_mul, ← RandAlg.prob_def, ENNReal.toReal_ofReal hp])

/-- Worst-case operation count of `bestOfTrials`. -/
theorem bestOfTrials_maxOps_le {α : Type*} (alg : RandAlg α) (pred : α → Bool)
    (f : α → ℝ) (evalOps r : ℕ) :
    (bestOfTrials alg pred f evalOps r).maxOps ≤ (r + 1) * (alg.maxOps + evalOps) := by
  induction r with
  | zero => simp [bestOfTrials]
  | succ r ih =>
    rw [bestOfTrials]
    refine (RandAlg.bind_maxOps_le _ _ (alg.maxOps + evalOps) fun _ _ ↦ by simp).trans ?_
    nlinarith

/-- Success probability amplification for `bestOfTrials`: if each trial passes `pred` with
`f x ≤ B` with probability at least `1 - p` (`0 ≤ p`), then `r + 1` trials find a passing witness
with `f x ≤ B` with probability at least `1 - p ^ (r + 1)`. -/
theorem bestOfTrials_prob_ge {α : Type*} (alg : RandAlg α) (pred : α → Bool)
    (f : α → ℝ) (evalOps r : ℕ) {B p : ℝ} (hp : 0 ≤ p)
    (halg : 1 - p ≤ alg.prob fun x ↦ pred x = true ∧ f x ≤ B) :
    1 - p ^ (r + 1) ≤
      (bestOfTrials alg pred f evalOps r).prob fun x ↦ pred x = true ∧ f x ≤ B := by
  let Good : α → Prop := fun x ↦ pred x = true ∧ f x ≤ B
  let Bad : α → Prop := fun x ↦ ¬ Good x
  have hbad_alg : alg.prob Bad ≤ p := by rw [RandAlg.prob_compl]; linarith
  have hbad_ind : (bestOfTrials alg pred f evalOps r).prob Bad ≤ p ^ (r + 1) := by
    induction r with
    | zero => simpa [bestOfTrials, pow_one] using hbad_alg
    | succ r ih =>
      rw [bestOfTrials]
      refine (prob_bind_le_of_good _ _ Bad Bad hp (fun x hx ↦ ?_) (fun x _ ↦ ?_)).trans ?_
      · rw [RandAlg.prob_map]
        have hnone : (fun y ↦ Bad (pickBetter pred f y x)) = (fun _ ↦ False) :=
          funext fun y ↦ propext ⟨fun h ↦ h (pickBetter_good pred f (Or.inl (not_not.mp hx))),
            False.elim⟩
        rw [hnone, RandAlg.prob_def, show ({_y : α | False} : Set α) = ∅ from rfl]; simp
      · rw [RandAlg.prob_map]
        exact (alg.prob_mono fun y hy hgy ↦ hy (pickBetter_good pred f (Or.inr hgy))).trans
          hbad_alg
      · rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih hp
  have hcmp := (bestOfTrials alg pred f evalOps r).prob_compl Good
  change (bestOfTrials alg pred f evalOps r).prob Bad = _ at hcmp; linarith

private noncomputable def allAbsLeOne {n : ℕ} (x : Fin n → ℝ) : Bool :=
  if ∀ j : Fin n, |x j| ≤ 1 then true else false

private lemma allAbsLeOne_eq_true {n : ℕ} (x : Fin n → ℝ) :
    allAbsLeOne x = true ↔ ∀ j : Fin n, |x j| ≤ 1 := by
  dsimp [allAbsLeOne]; split_ifs with h <;> simp [h]

/-- Scaled `argmin`-boosted version of `optimizePenaltyScaled` over `R + 1` independent trials. -/
noncomputable def boostedOptimizePenaltyScaled (S : ℕ) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    (k R : ℕ) (δ : ℝ) : RandAlg (Fin n → ℝ) :=
  bestOfTrials (optimizePenaltyScaled S A ρ₀ ρPos ρNeg v k δ) allAbsLeOne
    (penaltyObj A ρ₀ ρPos ρNeg v δ) (if n = 0 then 0 else 8 * (k * n + m + n + 1)) R

/-- `argmin`-boosted version of `optimizePenalty` over `R + 1` independent trials. -/
noncomputable def boostedOptimizePenalty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (k R : ℕ) (δ : ℝ) : RandAlg (Fin n → ℝ) :=
  boostedOptimizePenaltyScaled 1 A ρ₀ ρPos ρNeg v k R δ

private lemma opsPad_scaled_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 1 ≤ n) (k : ℕ) :
    8 * (k * n + m + n + 1) ≤
      (max 1 S) ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by
  have h1 := (opsPad_le hm hn k 10).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by norm_num : 32 ≤ 10 ^ 12)))
  calc 8 * (k * n + m + n + 1)
      ≤ 1 * (10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) := by simpa using h1
    _ ≤ (max 1 S) ^ 2 * (10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) :=
        Nat.mul_le_mul_right _ (Nat.one_le_pow 2 _ (le_max_left 1 S))
    _ = (max 1 S) ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by ring

/-- Worst-case operation count of `boostedOptimizePenaltyScaled`. -/
theorem boostedOptimizePenaltyScaled_maxOps_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (R : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (boostedOptimizePenaltyScaled S A ρ₀ ρPos ρNeg v k R δ).maxOps ≤
      (R + 1) * ((max 1 S) ^ 2 * 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) := by
  rw [boostedOptimizePenaltyScaled]
  refine (bestOfTrials_maxOps_le ..).trans (Nat.mul_le_mul_left _ ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [optimizePenaltyScaled]
  · have hpad : (if n = 0 then 0 else 8 * (k * n + m + n + 1)) ≤
        (max 1 S) ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by
      simp only [Nat.ne_of_gt hn, ↓reduceIte]; exact opsPad_scaled_le S hm hn k
    exact (add_le_add (optimizePenaltyScaled_maxOps_le S hm A ρ₀ ρPos ρNeg v hk hδ) hpad).trans_eq
      (by ring)

/-- Worst-case operation count of `boostedOptimizePenalty`. -/
theorem boostedOptimizePenalty_maxOps_le {m n : ℕ} (hm : m ≤ n ^ 2)
    (A : Matrix (Fin m) (Fin n) ℝ) (ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (R : ℕ) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    (boostedOptimizePenalty A ρ₀ ρPos ρNeg v k R δ).maxOps ≤
      (R + 1) * (2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) := by
  simpa [boostedOptimizePenalty] using
    boostedOptimizePenaltyScaled_maxOps_le 1 hm A ρ₀ ρPos ρNeg v hk R hδ

/-- Boosted success probability `1 - (1 / n) ^ (R + 1)` for `boostedOptimizePenaltyScaled`. -/
theorem boostedOptimizePenaltyScaled_prob_spec (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {ρPos ρNeg : Fin m → ℝ} (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k R : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - (1 / (n : ℝ)) ^ (R + 1) ≤
      (boostedOptimizePenaltyScaled S A ρ₀ ρPos ρNeg v k R δ).prob fun x ↦
        (∀ j : Fin n, |x j| ≤ 1) ∧
          penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
            √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}) := by
  rw [boostedOptimizePenaltyScaled]
  have hprob := bestOfTrials_prob_ge (optimizePenaltyScaled S A ρ₀ ρPos ρNeg v k δ) allAbsLeOne
    (penaltyObj A ρ₀ ρPos ρNeg v δ) (if n = 0 then 0 else 8 * (k * n + m + n + 1)) R
    (B := √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
      sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}))
    (p := 1 / (n : ℝ)) (by positivity)
    ((optimizePenaltyScaled_prob_spec S A hA hρ₀ hρPos hρNeg hρsum hv k hδ).trans
      (RandAlg.prob_mono _ fun x hx ↦ ⟨(allAbsLeOne_eq_true x).mpr hx.1, hx.2⟩))
  exact hprob.trans (RandAlg.prob_mono _ fun x hx ↦ ⟨(allAbsLeOne_eq_true x).mp hx.1, hx.2⟩)

/-- Boosted success probability `1 - (1 / n) ^ (R + 1)` for `boostedOptimizePenalty`. -/
theorem boostedOptimizePenalty_prob_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : maxEntryNorm A ≤ 1) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀)
    {ρPos ρNeg : Fin m → ℝ} (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k R : ℕ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 - (1 / (n : ℝ)) ^ (R + 1) ≤
      (boostedOptimizePenalty A ρ₀ ρPos ρNeg v k R δ).prob fun x ↦
        (∀ j : Fin n, |x j| ≤ 1) ∧
          penaltyObj A ρ₀ ρPos ρNeg v δ x ≤
            √(n : ℝ) / (Real.log (n : ℝ)) ^ 4 +
              sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}) := by
  simpa [boostedOptimizePenalty] using
    boostedOptimizePenaltyScaled_prob_spec 1 A hA hρ₀ hρPos hρNeg hρsum hv k R hδ

end ArgminBoost

/-! ### Section 4: Width-Bounded MWU Oracle (`prop:oracle`) -/

section RegularizedSolve

/-- Scaled target dual threshold for `regularizedPostprocessScaled`. -/
noncomputable def oracleThreshScaled (S m n : ℕ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ)
    (Λ : ℝ) : ℝ :=
  -ρ₀ * Λ + Discrepancy.spencerThreshold m n C * (∑ i, ρPos i + ∑ i, ρNeg i) +
    (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)

/-- Target dual threshold for `regularizedPostprocess`:
$-\rho_0 \Lambda + \mathrm{spencerThreshold}\,m\,n\,C \cdot (\|\rho_+\|_1 + \|\rho_-\|_1)
+ \frac{3}{4} \sqrt{n} / (\log n)^3$. -/
noncomputable def oracleThresh (m n : ℕ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ)
    (Λ : ℝ) : ℝ :=
  oracleThreshScaled 1 m n C ρ₀ ρPos ρNeg Λ

/-- Definitional formula for `oracleThreshScaled`. -/
lemma oracleThreshScaled_def (S m n : ℕ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (Λ : ℝ) :
    oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ =
      -ρ₀ * Λ + Discrepancy.spencerThreshold m n C * (∑ i, ρPos i + ∑ i, ρNeg i) +
        (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by rfl

/-- Definitional formula for `oracleThresh`. -/
lemma oracleThresh_def (m n : ℕ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (Λ : ℝ) :
    oracleThresh m n C ρ₀ ρPos ρNeg Λ =
      -ρ₀ * Λ + Discrepancy.spencerThreshold m n C * (∑ i, ρPos i + ∑ i, ρNeg i) +
        (3 / 4 : ℝ) * √(n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
  simp [oracleThresh, oracleThreshScaled]

/-- Scaled deterministic Case I / Case II post-processing for `boostedRegularizedSolveScaled`. -/
noncomputable def regularizedPostprocessScaled (S : ℕ) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (Λ : ℝ) (x : Fin n → ℝ) :
    Option (Fin n → ℝ) :=
  let δ := 1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)
  let τ := δ * vecLinfNorm (matVec A x)
  if ¬ ∀ j : Fin n, |x j| ≤ 1 then none
  else
    let y := if 10 * √(n : ℝ) ≤ τ then (10 * √(n : ℝ) / τ) • x else x
    if linDualObj A ρ₀ ρPos ρNeg v y ≤ oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ then some y
    else none

/-- Deterministic Case I / Case II post-processing for `regularizedSolve` and
`boostedRegularizedSolve`. -/
noncomputable def regularizedPostprocess {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (Λ : ℝ) (x : Fin n → ℝ) :
    Option (Fin n → ℝ) :=
  regularizedPostprocessScaled 1 A C ρ₀ ρPos ρNeg v Λ x

/-- **Algorithm for Proposition 4.1 (`prop:oracle`)**: single-shot width-bounded MWU oracle. -/
noncomputable def regularizedSolve {m n : ℕ} (_hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (k : ℕ) (Λ : ℝ) :
    RandAlg (Option (Fin n → ℝ)) :=
  (optimizePenalty A ρ₀ ρPos ρNeg v k (1 / (Real.log (n : ℝ)) ^ 4)).map
    (regularizedPostprocess A C ρ₀ ρPos ρNeg v Λ) (8 * (k * n + m + n + 1))

/-- Scaled boosted width-bounded MWU oracle using `R + 1` independent trials. -/
noncomputable def boostedRegularizedSolveScaled (S : ℕ) {m n : ℕ} (_hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    (k R : ℕ) (Λ : ℝ) : RandAlg (Option (Fin n → ℝ)) :=
  (boostedOptimizePenaltyScaled S A ρ₀ ρPos ρNeg v k R
      (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4))).map
    (regularizedPostprocessScaled S A C ρ₀ ρPos ρNeg v Λ) (8 * (k * n + m + n + 1))

/-- Boosted width-bounded MWU oracle using `R + 1` independent trials of `optimizePenalty`. -/
noncomputable def boostedRegularizedSolve {m n : ℕ} (hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (k R : ℕ) (Λ : ℝ) :
    RandAlg (Option (Fin n → ℝ)) :=
  boostedRegularizedSolveScaled 1 hn A C ρ₀ ρPos ρNeg v k R Λ

private lemma oracleDeltaScaled_mem_Ioo (S : ℕ) {n : ℕ} (hn : 100 ≤ n) :
    (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hlog := four_lt_log_of_hundred_le hn
  have h4 : (256 : ℝ) < (Real.log (n : ℝ)) ^ 4 := by
    nlinarith [show (16 : ℝ) < (Real.log (n : ℝ)) ^ 2 by nlinarith]
  have hS : (1 : ℝ) ≤ (max 1 S : ℝ) := by exact_mod_cast le_max_left 1 S
  have hprod : (256 : ℝ) < (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4 := by nlinarith
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma oracle_slack_bound_scaled (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3) :
    (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) * Discrepancy.spencerThreshold m n C +
        √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) ≤
      (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
  have hsq2 : √(2 : ℝ) < 3 / 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  have hlog4 : (Real.log (n : ℝ)) ^ 4 = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by ring
  have h1' : (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) * Discrepancy.spencerThreshold m n C ≤
      (1 / 2 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
    have hst := spencerThreshold_le_polylog hm hn hC0 hC_hi
    have hle : (√(2 : ℝ) / 3) * √(n : ℝ) * Real.log (n : ℝ) ≤
        (1 / 2 : ℝ) * √(n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        hlog_pos.le
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    calc Discrepancy.spencerThreshold m n C * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)
        ≤ ((1 / 2 : ℝ) * √(n : ℝ) * Real.log (n : ℝ)) * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_right (hst.trans hle) (by positivity)
      _ = (1 / 2 : ℝ) * √(n : ℝ) * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) := by rw [hlog4]; ring
  have h2' : √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) ≤
      (1 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) ≤
        (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have := (four_lt_log_of_hundred_le hn).le
      rw [hlog4]; nlinarith [mul_nonneg hS_pos.le (pow_nonneg hlog_pos.le 3)]
    calc √(n : ℝ) * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)
        = (1 / 4 : ℝ) * √(n : ℝ) * (4 * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3)) := by ring
      _ ≤ (1 / 4 : ℝ) * √(n : ℝ) * ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  exact (add_le_add h1' h2').trans_eq (by ring)

private lemma regularizedPostprocessScaled_some_sound (S : ℕ) {m n : ℕ} (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ) (Λ : ℝ)
    {x y : Fin n → ℝ} (hy : regularizedPostprocessScaled S A C ρ₀ ρPos ρNeg v Λ x = some y) :
    (∀ j : Fin n, |y j| ≤ 1) ∧
      vecLinfNorm (matVec A y) ≤ 10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
      linDualObj A ρ₀ ρPos ρNeg v y ≤ oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hS_pos : (0 : ℝ) < (max 1 S : ℝ) := by positivity
  dsimp only [regularizedPostprocessScaled] at hy
  by_cases hnot : ¬ ∀ j : Fin n, |x j| ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnot h] at hy; cases hy
  · have hbox : ∀ j : Fin n, |x j| ≤ 1 := not_not.mp hnot
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hy
    by_cases htau : 10 * √(n : ℝ) ≤
        (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) * vecLinfNorm (matVec A x)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd htau h] at hy; split_ifs at hy with hlin
      obtain rfl := Option.some.inj hy
      have htau_pos : 0 < (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) *
          vecLinfNorm (matVec A x) := lt_of_lt_of_le (by positivity) htau
      have hmv_pos : 0 < vecLinfNorm (matVec A x) := by
        by_contra! hle
        rw [le_antisymm hle (vecLinfNorm_nonneg _), mul_zero] at htau_pos
        exact lt_irrefl 0 htau_pos
      refine ⟨fun j ↦ ?_, ?_, hlin⟩
      · rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (div_pos (by positivity) htau_pos)]
        exact (mul_le_mul ((div_le_one htau_pos).mpr htau) (hbox j) (abs_nonneg _) zero_le_one
          ).trans_eq (one_mul 1)
      · rw [matVec_smul, vecLinfNorm_smul, abs_of_pos (div_pos (by positivity) htau_pos)]
        exact (by field_simp [hS_pos.ne', hlog_pos.ne', hmv_pos.ne'] :
          10 * √(n : ℝ) / ((1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) *
            vecLinfNorm (matVec A x)) * vecLinfNorm (matVec A x) =
            10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4).le
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htau] at hy; split_ifs at hy with hlin
      obtain rfl := Option.some.inj hy; refine ⟨hbox, ?_, hlin⟩
      have hmul := mul_le_mul_of_nonneg_left (not_le.mp htau).le
        (by positivity : 0 ≤ (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)
      rw [show (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4 *
          ((1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) * vecLinfNorm (matVec A x)) =
          vecLinfNorm (matVec A x) by field_simp [hS_pos.ne', hlog_pos.ne']] at hmul
      exact hmul.trans_eq (by ring)

private lemma regularizedPostprocessScaled_good_of_opt (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2)
    (hn : 100 ≤ n) (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ρPos ρNeg : Fin m → ℝ}
    (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ))
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ))) {x : Fin n → ℝ}
    (hx_box : ∀ j : Fin n, |x j| ≤ 1)
    (hx_opt : penaltyObj A ρ₀ ρPos ρNeg v (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) x ≤
      √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) +
        sInf (penaltyObj A ρ₀ ρPos ρNeg v (1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)) ''
          {y : Fin n → ℝ | ∀ j, |y j| ≤ 1})) :
    (∀ y, regularizedPostprocessScaled S A C ρ₀ ρPos ρNeg v Λ x = some y →
      (∀ j : Fin n, |y j| ≤ 1) ∧
        vecLinfNorm (matVec A y) ≤ 10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
        linDualObj A ρ₀ ρPos ρNeg v y ≤ oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ) ∧
      (regularizedPostprocessScaled S A C ρ₀ ρPos ρNeg v Λ x = none →
        lpMax A C v < Λ * √(n : ℝ)) := by
  refine ⟨fun y hy ↦ regularizedPostprocessScaled_some_sound S hn A C ρ₀ ρPos ρNeg v Λ hy,
    fun hnone ↦ ?_⟩
  have hlog := four_lt_log_of_hundred_le hn
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hS1 : (1 : ℝ) ≤ (max 1 S : ℝ) := by exact_mod_cast le_max_left 1 S
  let δ : ℝ := 1 / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4)
  let τ : ℝ := δ * vecLinfNorm (matVec A x)
  let box : Set (Fin n → ℝ) := {y : Fin n → ℝ | ∀ j, |y j| ≤ 1}
  have hP_nn : 0 ≤ ∑ i : Fin m, ρPos i := Finset.sum_nonneg fun i _ ↦ hρPos i
  have hN_nn : 0 ≤ ∑ i : Fin m, ρNeg i := Finset.sum_nonneg fun i _ ↦ hρNeg i
  have hρ01 : ρ₀ ≤ 1 := by linarith
  have hsum1 : ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i ≤ 1 := by linarith
  have hbdd : BddBelow (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) := by
    refine ⟨-(2 * √(n : ℝ) + (n : ℝ)), ?_⟩; rintro _ ⟨y, hy, rfl⟩
    have h1 : -(2 * √(n : ℝ)) ≤ -ρ₀ * dotProd v y / √(n : ℝ) := by
      have habs : |(-ρ₀ * dotProd v y / √(n : ℝ))| ≤ 2 * √(n : ℝ) := by
        rw [abs_div, abs_mul, abs_neg, abs_of_nonneg hρ₀, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
        exact (mul_le_mul hρ01 (dotProd_box_le hv hy) (abs_nonneg _) one_pos.le).trans_eq
          (by rw [one_mul, mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)])
      exact (abs_le.mp habs).1
    have hmv : ∀ i : Fin m, |matVec A y i| ≤ (n : ℝ) := fun i ↦
      (abs_matVec_le_rowL2Norm_mul_vecL2Norm A y i).trans ((mul_le_mul
        ((rowL2Norm_le_maxRowL2Norm A i).trans (maxRowL2Norm_le_sqrt_of_maxEntryNorm_le_one A hA))
        (vecL2Norm_le_sqrt_of_abs_le_one hy) (vecL2Norm_nonneg y)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (Nat.cast_nonneg n)))
    have h2 : -(n : ℝ) ≤ dotProd ρPos (matVec A y) - dotProd ρNeg (matVec A y) := by
      have hp : -(∑ i, ρPos i) * (n : ℝ) ≤ ∑ i, ρPos i * matVec A y i := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hρPos i, (abs_le.mp (hmv i)).1]
      have hn' : ∑ i, ρNeg i * matVec A y i ≤ (∑ i, ρNeg i) * (n : ℝ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hρNeg i, (abs_le.mp (hmv i)).2]
      rw [dotProd_apply, dotProd_apply]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have h3 : 0 ≤ δ * vecLinfNorm (matVec A y) := mul_nonneg (by positivity) (vecLinfNorm_nonneg _)
    rw [penaltyObj_def, linDualObj_apply]; linarith
  have hopt_le0 : sInf (penaltyObj A ρ₀ ρPos ρNeg v δ '' box) ≤ 0 :=
    (csInf_le hbdd ⟨0, fun _ ↦ by simp, rfl⟩).trans_eq (penaltyObj_zero A ρ₀ ρPos ρNeg v δ)
  have hpen_ub : linDualObj A ρ₀ ρPos ρNeg v x + τ ≤
      √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) := by
    rw [← penaltyObj_def]; linarith [hx_opt, hopt_le0]
  have hthresh_lb : -(2 * √(n : ℝ)) ≤ oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ := by
    have := mul_nonneg (Discrepancy.spencerThreshold_nonneg m n hC0) (add_nonneg hP_nn hN_nn)
    have : 0 ≤ (3 / 4 : ℝ) * √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 3) := by positivity
    dsimp only [oracleThreshScaled]; nlinarith [hΛ.1, hΛ.2]
  dsimp only [regularizedPostprocessScaled] at hnone
  rw [ite_eq_right_iff.mpr fun h ↦ absurd hx_box h] at hnone
  by_cases htau : 10 * √(n : ℝ) ≤ τ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd htau h] at hnone; split_ifs at hnone with hlin
    have htau_pos : 0 < τ := lt_of_lt_of_le (by positivity) htau
    have hden1 : (1 : ℝ) ≤ (max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 4 := one_le_pow₀ (by linarith); nlinarith
    have hsq4_le : √(n : ℝ) / ((max 1 S : ℝ) * (Real.log (n : ℝ)) ^ 4) ≤ √(n : ℝ) :=
      div_le_self hsq_pos.le hden1
    have hmul : (10 * √(n : ℝ) / τ) * linDualObj A ρ₀ ρPos ρNeg v x ≤
        (10 * √(n : ℝ) / τ) * √(n : ℝ) - 10 * √(n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : linDualObj A ρ₀ ρPos ρNeg v x ≤ √n - τ)
        (by positivity : 0 ≤ 10 * √(n : ℝ) / τ)
      exact h1.trans_eq (by field_simp [htau_pos.ne'])
    have h1 : (10 * √(n : ℝ) / τ) * √(n : ℝ) ≤ √(n : ℝ) := by
      have : (10 * √(n : ℝ) / τ) * √(n : ℝ) ≤ (10 * √(n : ℝ) / (10 * √(n : ℝ))) * √(n : ℝ) := by
        gcongr
      rwa [div_self (by positivity), one_mul] at this
    rw [linDualObj_smul] at hlin; linarith
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htau] at hnone; split_ifs at hnone with hlin
    have hlin_gt : oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ < linDualObj A ρ₀ ρPos ρNeg v x :=
      lt_of_not_ge hlin
    by_contra! hlp_ge
    obtain ⟨xStar, hxStar_mem, hxStar_eq⟩ := exists_mem_spencerBody_dotProd_eq_lpMax A hC0 v
    rw [Discrepancy.mem_spencerBody_iff] at hxStar_mem
    have hmv_xStar : ∀ i : Fin m, |matVec A xStar i| ≤ Discrepancy.spencerThreshold m n C :=
      fun i ↦ by simpa [matVec_apply] using hxStar_mem.2 i
    have hdotStar : Λ ≤ dotProd v xStar / √(n : ℝ) := (le_div_iff₀ hsq_pos).mpr (by linarith)
    have h1 : -ρ₀ * dotProd v xStar / √(n : ℝ) ≤ -ρ₀ * Λ := by
      rw [neg_mul, neg_div, neg_mul, neg_le_neg_iff, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdotStar hρ₀
    have h2 : dotProd ρPos (matVec A xStar) ≤ Discrepancy.spencerThreshold m n C * ∑ i, ρPos i := by
      rw [dotProd_apply, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hρPos i, (abs_le.mp (hmv_xStar i)).2]
    have h3 : -dotProd ρNeg (matVec A xStar) ≤
        Discrepancy.spencerThreshold m n C * ∑ i, ρNeg i := by
      rw [dotProd_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hρNeg i, (abs_le.mp (hmv_xStar i)).1]
    have h4 : δ * vecLinfNorm (matVec A xStar) ≤ δ * Discrepancy.spencerThreshold m n C :=
      mul_le_mul_of_nonneg_left ((vecLinfNorm_le_iff _
        (Discrepancy.spencerThreshold_nonneg m n hC0)).mpr hmv_xStar) (by positivity)
    have hinf_star := csInf_le hbdd ⟨xStar, hxStar_mem.1, rfl⟩
    have hslack := oracle_slack_bound_scaled S hm hn hC0 hC_hi
    have hlin_le := linDualObj_le_penaltyObj A ρ₀ ρPos ρNeg v (by positivity : 0 ≤ δ) x
    rw [penaltyObj_def, linDualObj_apply] at hinf_star
    dsimp only [oracleThreshScaled] at hlin_gt; linarith

/-- Worst-case operation count of `regularizedSolve` (**Proposition 4.1, `prop:oracle`**). -/
theorem regularizedSolve_maxOps_le {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (Λ : ℝ) :
    (regularizedSolve hn A C ρ₀ ρPos ρNeg v k Λ).maxOps ≤
      2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 := by
  rw [regularizedSolve, RandAlg.map_maxOps]
  have hpad : 8 * (k * n + m + n + 1) ≤ 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 :=
    (opsPad_le hm (by omega : 1 ≤ n) k 10).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by norm_num : 32 ≤ 10 ^ 12)))
  exact (add_le_add (optimizePenalty_maxOps_le hm A ρ₀ ρPos ρNeg v hk
    (by simpa using oracleDeltaScaled_mem_Ioo 1 hn)) hpad).trans_eq (by ring)

/-- **Proposition 4.1 (`prop:oracle`)**: With probability at least $1 - 1/\sqrt{n}$,
`regularizedSolve` outputs either `some y` satisfying the width and linear bounds or `none`
certifying $\mathrm{lpMax}\,A\,C\,v < \Lambda\sqrt{n}$. -/
theorem regularizedSolve_prob_spec {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ρPos ρNeg : Fin m → ℝ}
    (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k : ℕ)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ))) :
    1 - 1 / √(n : ℝ) ≤
      (regularizedSolve hn A C ρ₀ ρPos ρNeg v k Λ).prob fun o ↦
        (∀ y, o = some y →
          (∀ j : Fin n, |y j| ≤ 1) ∧
            vecLinfNorm (matVec A y) ≤ 10 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
            linDualObj A ρ₀ ρPos ρNeg v y ≤
              -ρ₀ * Λ + Discrepancy.spencerThreshold m n C * (∑ i, ρPos i + ∑ i, ρNeg i) +
                √(n : ℝ) / (Real.log (n : ℝ)) ^ 3) ∧
          (o = none → lpMax A C v < Λ * √(n : ℝ)) := by
  rw [regularizedSolve, RandAlg.prob_map]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hsq_le : √(n : ℝ) ≤ (n : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))
  have hcmp : 1 - 1 / √(n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
    linarith [one_div_le_one_div_of_le hsq_pos hsq_le]
  refine hcmp.trans ((optimizePenalty_prob_spec A hA hρ₀ hρPos hρNeg hρsum hv k
    (by simpa using oracleDeltaScaled_mem_Ioo 1 hn)).trans (RandAlg.prob_mono _ fun x hx ↦ ?_))
  have hgood := regularizedPostprocessScaled_good_of_opt 1 hm hn A hA hC0 hC_hi hρ₀ hρPos hρNeg
    hρsum hv hΛ hx.1 (by simpa using hx.2)
  refine ⟨fun y hy ↦ ?_, hgood.2⟩
  obtain ⟨hb, hw, hl⟩ := hgood.1 y (by simpa [regularizedPostprocess] using hy)
  dsimp only [oracleThreshScaled] at hl
  rw [Nat.cast_one, max_self] at hw hl; rw [mul_one] at hw; rw [one_mul] at hl
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith [four_lt_log_of_hundred_le hn]
  exact ⟨hb, hw, hl.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (show (3 / 4 : ℝ) * √(n : ℝ) ≤ √(n : ℝ) by linarith [hsq_pos.le])
    (show (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 by positivity)))⟩

/-- Combined worst-case operation count and probabilistic soundness for `regularizedSolve`
(**Proposition 4.1, `prop:oracle`**). -/
theorem regularizedSolve_spec {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ρPos ρNeg : Fin m → ℝ}
    (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ))
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ))) :
    (regularizedSolve hn A C ρ₀ ρPos ρNeg v k Λ).maxOps ≤
        2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10 ∧
      1 - 1 / √(n : ℝ) ≤
        (regularizedSolve hn A C ρ₀ ρPos ρNeg v k Λ).prob fun o ↦
          (∀ y, o = some y →
            (∀ j : Fin n, |y j| ≤ 1) ∧
              vecLinfNorm (matVec A y) ≤ 10 * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
              linDualObj A ρ₀ ρPos ρNeg v y ≤
                -ρ₀ * Λ + Discrepancy.spencerThreshold m n C * (∑ i, ρPos i + ∑ i, ρNeg i) +
                  √(n : ℝ) / (Real.log (n : ℝ)) ^ 3) ∧
            (o = none → lpMax A C v < Λ * √(n : ℝ)) :=
  ⟨regularizedSolve_maxOps_le hm hn A C ρ₀ ρPos ρNeg v hk Λ,
   regularizedSolve_prob_spec hm hn A hA hC0 hC_hi hρ₀ hρPos hρNeg hρsum hv k hΛ⟩

/-- Worst-case operation count of `boostedRegularizedSolveScaled`. -/
lemma boostedRegularizedSolveScaled_maxOps_le (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (C ρ₀ : ℝ) (ρPos ρNeg : Fin m → ℝ) (v : Fin n → ℝ)
    {k : ℕ} (hk : ∀ j : Fin n, colNnz A j ≤ k) (R : ℕ) (Λ : ℝ) :
    (boostedRegularizedSolveScaled S hn A C ρ₀ ρPos ρNeg v k R Λ).maxOps ≤
      (R + 1) * ((max 1 S) ^ 2 * 3 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) := by
  rw [boostedRegularizedSolveScaled, RandAlg.map_maxOps]
  have hcheck : 8 * (k * n + m + n + 1) ≤
      (R + 1) * ((max 1 S) ^ 2 * 10 ^ 12 * (k * n + n ^ 2) * (Nat.log2 (n + 2) + 2) ^ 10) :=
    (opsPad_scaled_le S hm (by omega) k).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (add_le_add (boostedOptimizePenaltyScaled_maxOps_le S hm A ρ₀ ρPos ρNeg v hk R
    (oracleDeltaScaled_mem_Ioo S hn)) hcheck).trans_eq (by ring)

/-- Scaled boosted probabilistic soundness for `boostedRegularizedSolveScaled`. -/
lemma boostedRegularizedSolveScaled_prob_spec (S : ℕ) {m n : ℕ} (hm : m ≤ n ^ 2) (hn : 100 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : maxEntryNorm A ≤ 1)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_hi : C ≤ √(Real.log (n : ℝ)) / 3)
    {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) {ρPos ρNeg : Fin m → ℝ}
    (hρPos : ∀ i, 0 ≤ ρPos i) (hρNeg : ∀ i, 0 ≤ ρNeg i)
    (hρsum : ρ₀ + ∑ i : Fin m, ρPos i + ∑ i : Fin m, ρNeg i = 1)
    {v : Fin n → ℝ} (hv : vecL2Norm v ≤ 2 * √(n : ℝ)) (k R : ℕ)
    {Λ : ℝ} (hΛ : Λ ∈ Set.Icc (0 : ℝ) (2 * √(n : ℝ))) :
    1 - (1 / (n : ℝ)) ^ (R + 1) ≤
      (boostedRegularizedSolveScaled S hn A C ρ₀ ρPos ρNeg v k R Λ).prob fun o ↦
        (∀ y, o = some y →
          (∀ j : Fin n, |y j| ≤ 1) ∧
            vecLinfNorm (matVec A y) ≤
              10 * (max 1 S : ℝ) * √(n : ℝ) * (Real.log (n : ℝ)) ^ 4 ∧
            linDualObj A ρ₀ ρPos ρNeg v y ≤ oracleThreshScaled S m n C ρ₀ ρPos ρNeg Λ) ∧
          (o = none → lpMax A C v < Λ * √(n : ℝ)) := by
  rw [boostedRegularizedSolveScaled, RandAlg.prob_map]
  exact (boostedOptimizePenaltyScaled_prob_spec S A hA hρ₀ hρPos hρNeg hρsum hv k R
    (oracleDeltaScaled_mem_Ioo S hn)).trans (RandAlg.prob_mono _ fun x hx ↦
    regularizedPostprocessScaled_good_of_opt S hm hn A hA hC0 hC_hi hρ₀ hρPos hρNeg hρsum hv hΛ
      hx.1 hx.2)

end RegularizedSolve

attribute [nolint defsWithUnderscore] linDualObj penaltyObj optimizePenaltyScaled optimizePenalty
attribute [nolint defsWithUnderscore] pickBetter bestOfTrials boostedOptimizePenaltyScaled
attribute [nolint defsWithUnderscore] boostedOptimizePenalty oracleThreshScaled oracleThresh
attribute [nolint defsWithUnderscore] regularizedPostprocessScaled regularizedPostprocess
attribute [nolint defsWithUnderscore] regularizedSolve boostedRegularizedSolveScaled
attribute [nolint defsWithUnderscore] boostedRegularizedSolve

end Papers.arxiv_2206_04549
