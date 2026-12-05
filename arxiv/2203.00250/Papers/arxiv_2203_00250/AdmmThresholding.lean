module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhuang Song, Yanying Wang, Dong Liu, "A
   nonlinear weighted anisotropic total variation regularization for electrical impedance
   tomography", arXiv:2203.00250 (v1), https://arxiv.org/abs/2203.00250. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Sparse.TikhonovLasso
public import Papers.arxiv_2203_00250.WeightedTV

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Soft Thresholding, ADMM Updates, Appendix A Derivation, and Fixed-Weight Convergence

This module formalizes the soft-thresholding operator, the closed-form $\mathbf{z}$-update and its
Appendix A coordinatewise calculus derivation, parameter-ratio scaling invariance from Section VI,
the dual multiplier update, the fixed-weight ADMM saddle-point and residual convergence guarantees,
and the full adaptive NWATV iteration from Section III, Section VI, and Appendix A of Yizhuang
Song, Yanying Wang, and Dong Liu, *A nonlinear weighted anisotropic total variation regularization
for electrical impedance tomography*, `arXiv:2203.00250v1`, under standard Lean axioms.

## Main declarations

- **Soft thresholding, closed-form $\mathbf{z}$-update, Appendix A, and scaling**:
  `softThresholdFormula`, `softThresholdFormula_eq_softThreshold`, `zUpdate`, `coordProxObj`,
  `nwatvAugLag_eq_sum_coordProxObj`, `hasDerivAt_coordProxObj`, `stationary_coordProxObj_eq`,
  `sign_and_lt_abs_of_stationary_coordProxObj`, `not_stationary_coordProxObj_of_abs_le`,
  `coordProxObj_pos_branch_lt_zero`, `coordProxObj_neg_branch_lt_zero`,
  `exists_deadzone_sign_ne_at_minimizer`, `exists_appendix_neg_branch_formula_gt_zero_val`,
  `zUpdate_eq_vecSoftThreshold`, `isMin_nwatvAugLag_z_iff_eq_zUpdate`, `zUpdate_eq_admmStepT`,
  `zUpdate_scale_invariant`.
- **Dual update, fixed-weight ADMM convergence bridge, and adaptive NWATV iteration**:
  `yUpdate`, `yUpdate_eq_admmStepLam`, `fixedWeightAdmmStep`, `fixedWeightAdmmStep_eq_admmStep`,
  `exists_fixedWeight_saddlePoint`, `tendsto_fixedWeightAdmmStep_primal_residual_zero`,
  `tendsto_fixedWeightAdmmStep_dual_step_zero`, `nwatvStep`, `nwatvStep_weight_pos`,
  `nwatvStep_primal_dual_eq_fixedWeightAdmmStep`.

## Source correspondence

Corresponds to `arXiv:2203.00250v1` (`tbme_weighted_anisotropicTV_20220301.tex`):
- `\eqref{a6}`, `\eqref{def:h_g}`, `\eqref{a62}`, Section VI ratio invariance, and Appendix A
  (`\eqref{L1_minimizer1}`, `\eqref{relation:z_and_Q}`, `\eqref{sign_relation_z_and_Q}`):
  `softThresholdFormula`, `softThresholdFormula_eq_softThreshold`, `zUpdate`, `coordProxObj`,
  `nwatvAugLag_eq_sum_coordProxObj`, `hasDerivAt_coordProxObj`, `stationary_coordProxObj_eq`,
  `sign_and_lt_abs_of_stationary_coordProxObj`, `not_stationary_coordProxObj_of_abs_le`,
  `coordProxObj_pos_branch_lt_zero`, `coordProxObj_neg_branch_lt_zero`,
  `isMin_nwatvAugLag_z_iff_eq_zUpdate`, `zUpdate_eq_admmStepT`, `zUpdate_scale_invariant`.
- `\eqref{a7}`, `\eqref{a8}`, and the ADMM iteration `\eqref{a5}`–`\eqref{a8}`:
  `yUpdate`, `yUpdate_eq_admmStepLam`, `fixedWeightAdmmStep`, `fixedWeightAdmmStep_eq_admmStep`,
  `exists_fixedWeight_saddlePoint`, `tendsto_fixedWeightAdmmStep_primal_residual_zero`,
  `tendsto_fixedWeightAdmmStep_dual_step_zero`, `nwatvStep`, `nwatvStep_weight_pos`,
  `nwatvStep_primal_dual_eq_fixedWeightAdmmStep`.

## Formalization notes

In Appendix A of `arXiv:2203.00250v1`:
1. The sign equality `\eqref{sign_relation_z_and_Q}` is stated unconditionally from
   `\eqref{relation:z_and_Q}`, whereas it holds only for nonzero stationary points
   ($z_k \neq 0$); in the deadzone $0 < |Q_k| \le \lambda p_k / \rho$, the unique minimizer
   $z_k^* = 0$ satisfies $\mathrm{sgn}(z_k^*) = 0 \neq \mathrm{sgn}(Q_k)$
   (`exists_deadzone_sign_ne_at_minimizer`, repaired in
   `sign_and_lt_abs_of_stationary_coordProxObj`).
2. In the negative active-branch evaluation ($Q_k < -G$, where $G = \lambda p_k / \rho$), the
   printed algebraic simplification $-2 G Q_k + 3 G^2$ has the wrong sign on $G^2$ and exceeds
   $F_{\rho,\lambda}(0) = Q_k^2$ whenever $-3 G \le Q_k < -G$
   (`exists_appendix_neg_branch_formula_gt_zero_val`). The exact value of
   $F_{\rho,\lambda}(Q_k + G)$ is $-2 G Q_k - G^2 < Q_k^2$ (`coordProxObj_neg_branch_lt_zero`).
-/

public section

noncomputable section

open Filter Matrix PaperLib Set Topology

namespace Papers.arxiv_2203_00250

/-! ### Private algebraic and calculus helpers -/

section PrivateHelpers

private lemma signType_eq_real_sign (x : ℝ) : (SignType.sign x : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg hx, Real.sign_of_neg hx]; rfl
  · simp
  · rw [sign_pos hx, Real.sign_of_pos hx]; rfl

private lemma vecL2NormSq_add_le_two_mul {J : Type*} [Fintype J] (u v : J → ℝ) :
    Matrix.vecL2NormSq (u + v) ≤ 2 * Matrix.vecL2NormSq u + 2 * Matrix.vecL2NormSq v := by
  simp only [Matrix.vecL2NormSq_def, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (u i - v i)]

private lemma norm_sq_le_vecL2NormSq {J : Type*} [Fintype J] (u : J → ℝ) :
    ‖u‖ ^ 2 ≤ Matrix.vecL2NormSq u := by
  have hpi : ‖u‖ ≤ Real.sqrt (Matrix.vecL2NormSq u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [Matrix.vecL2NormSq_def]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (u j)) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ (Real.sqrt (Matrix.vecL2NormSq u)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpi 2
    _ = Matrix.vecL2NormSq u := Real.sq_sqrt (Matrix.vecL2NormSq_nonneg _)

private lemma sign_and_lt_abs_of_stationary_ne_zero {G Q z : ℝ} (hG : 0 ≤ G) (hz : z ≠ 0)
    (hstat : z = Q - G * Real.sign z) :
    Real.sign z = Real.sign Q ∧ G < |Q| := by
  rcases hz.lt_or_gt with hneg | hpos
  · rw [Real.sign_of_neg hneg] at hstat ⊢
    have hQ : Q < -G := by linarith
    have hQneg : Q < 0 := by linarith
    refine ⟨(Real.sign_of_neg hQneg).symm, ?_⟩
    rw [abs_of_neg hQneg]
    linarith
  · rw [Real.sign_of_pos hpos] at hstat ⊢
    have hQ : G < Q := by linarith
    have hQpos : 0 < Q := by linarith
    refine ⟨(Real.sign_of_pos hQpos).symm, ?_⟩
    rw [abs_of_pos hQpos]
    exact hQ

end PrivateHelpers

/-! ### 4. Soft Thresholding, Closed-Form $\mathbf{z}$-Update, Appendix A, and Scaling -/

section SoftThresholdAndAppendixA

/-- Piecewise soft-thresholding formula
$h_g(q) = q - g\,\mathrm{sgn}(q)$ if $|q| > g$, and $0$ otherwise. -/
def softThresholdFormula (g q : ℝ) : ℝ :=
  if g < |q| then q - g * Real.sign q else 0

/-- Definitional equality for `softThresholdFormula`. -/
lemma softThresholdFormula_def (g q : ℝ) :
    softThresholdFormula g q = if g < |q| then q - g * Real.sign q else 0 := by rfl

@[simp, grind =]
lemma softThresholdFormula_zero_right (g : ℝ) :
    softThresholdFormula g 0 = 0 := by
  rw [softThresholdFormula_def]
  split_ifs <;> simp

/-- Equivalence between `softThresholdFormula` and `Real.softThreshold` for all $0 \le g$. -/
theorem softThresholdFormula_eq_softThreshold {g : ℝ} (hg : 0 ≤ g) (q : ℝ) :
    softThresholdFormula g q = Real.softThreshold g q := by
  rw [softThresholdFormula_def]
  split_ifs with hgt
  · rcases lt_abs.mp hgt with hpos | hneg
    · have hq : 0 < q := lt_of_le_of_lt hg hpos
      rw [Real.sign_of_pos hq, mul_one, Real.softThreshold_of_ge hg hpos.le]
    · have hq : q < 0 := by linarith
      rw [Real.sign_of_neg hq, Real.softThreshold_of_le_neg hg (by linarith)]
      ring
  · exact (Real.softThreshold_of_abs_le (not_lt.mp hgt)).symm

/-- Closed-form $\mathbf{z}$-update
$\mathbf{z}_{n+1}[k] = h_{\lambda \mathbf{p}_n[k] / \rho}((\mathbf{D}\delta\sigma_{n+1})_k +
\mathbf{y}_n[k] / \rho)$. -/
def zUpdate {ι K : Type*} [Fintype ι] (D : Matrix K ι ℝ) (lam rho : ℝ)
    (δσNext : ι → ℝ) (p y : K → ℝ) : K → ℝ :=
  fun k ↦ softThresholdFormula (lam * p k / rho) ((D *ᵥ δσNext) k + y k / rho)

/-- Unapplied definitional equality for `zUpdate`. -/
lemma zUpdate_def {ι K : Type*} [Fintype ι] (D : Matrix K ι ℝ) (lam rho : ℝ)
    (δσNext : ι → ℝ) (p y : K → ℝ) :
    zUpdate D lam rho δσNext p y =
      fun k ↦ softThresholdFormula (lam * p k / rho) ((D *ᵥ δσNext) k + y k / rho) := by rfl

@[simp, grind =]
lemma zUpdate_apply {ι K : Type*} [Fintype ι] (D : Matrix K ι ℝ) (lam rho : ℝ)
    (δσNext : ι → ℝ) (p y : K → ℝ) (k : K) :
    zUpdate D lam rho δσNext p y k =
      softThresholdFormula (lam * p k / rho) ((D *ᵥ δσNext) k + y k / rho) := by rfl

/-- Coordinatewise scalar proximal objective
$F_{\rho,\lambda}(z_k) = (z_k - Q)^2 + \frac{2\lambda}{\rho} |p_k z_k|$. -/
def coordProxObj (lam rho pk Q zk : ℝ) : ℝ :=
  (zk - Q) ^ 2 + (2 * lam / rho) * |pk * zk|

/-- Unapplied definitional equality for `coordProxObj`. -/
lemma coordProxObj_def (lam rho pk Q : ℝ) :
    coordProxObj lam rho pk Q = fun zk ↦ (zk - Q) ^ 2 + (2 * lam / rho) * |pk * zk| := by rfl

@[simp, grind =]
lemma coordProxObj_apply (lam rho pk Q zk : ℝ) :
    coordProxObj lam rho pk Q zk = (zk - Q) ^ 2 + (2 * lam / rho) * |pk * zk| := by rfl

/-- Value of `coordProxObj` at $z_k = 0$. -/
lemma coordProxObj_zero (lam rho pk Q : ℝ) :
    coordProxObj lam rho pk Q 0 = Q ^ 2 := by
  simp

/-- Completion-of-squares and coordinatewise separability identity: for $\rho \neq 0$,
$\mathcal{L}_\rho(\delta\sigma, \mathbf{z}, \mathbf{p}; \mathbf{y})$ equals
$\frac{\rho}{2} \sum_k F_{\rho,\lambda}(z_k)$ plus a term independent of $\mathbf{z}$. -/
theorem nwatvAugLag_eq_sum_coordProxObj {m ι K : Type*} [Fintype m] [Fintype ι] [Fintype K]
    (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ) (lam : ℝ) {rho : ℝ} (hrho : rho ≠ 0)
    (δσ : ι → ℝ) (z p y : K → ℝ) :
    nwatvAugLag S D δV lam rho δσ z p y =
      (rho / 2) * (∑ k : K, coordProxObj lam rho (p k) ((D *ᵥ δσ) k + y k / rho) (z k)) +
        ((1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) -
          (rho / 2) * Matrix.vecL2NormSq (fun k ↦ y k / rho)) := by
  rw [nwatvAugLag_apply, weightedL1Norm_def, Matrix.vecL2NormSq_def, Matrix.vecL2NormSq_def,
    Matrix.vecL2NormSq_def, dotProduct, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]
  have hsum :
      (∑ k : K, lam * |p k * z k|) +
        (∑ k : K, (rho / 2) * ((D *ᵥ δσ - z) k) ^ 2) +
        (∑ k : K, y k * (D *ᵥ δσ - z) k) =
      (∑ k : K, (rho / 2) * coordProxObj lam rho (p k) ((D *ᵥ δσ) k + y k / rho) (z k)) -
        (∑ k : K, (rho / 2) * (y k / rho) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coordProxObj_apply, Pi.sub_apply]
    field_simp [hrho]
    ring
  linarith

/-- Differentiability of the scalar coordinatewise proximal objective $F_{\rho,\lambda}$ at every
nonzero point $z \neq 0$ when $0 \le p_k$, with derivative
$2 (z - Q + (\lambda p_k / \rho)\,\mathrm{sgn}(z))$. -/
theorem hasDerivAt_coordProxObj (lam rho : ℝ) {pk : ℝ} (hpk : 0 ≤ pk) (Q : ℝ) {z : ℝ}
    (hz : z ≠ 0) :
    HasDerivAt (coordProxObj lam rho pk Q)
      (2 * (z - Q + (lam * pk / rho) * Real.sign z)) z := by
  have hsq : HasDerivAt (fun t : ℝ ↦ (t - Q) ^ 2) (2 * (z - Q)) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - Q) 1 z := (hasDerivAt_id z).sub_const Q
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - Q) ^ 2) (2 * (z - Q) ^ (2 - 1) * 1) z := h1.pow 2
    simpa only [Nat.add_one_sub_one, pow_one, mul_one] using h2
  have habs : HasDerivAt (fun t : ℝ ↦ (2 * lam / rho) * (pk * |t|))
      ((2 * lam / rho) * (pk * Real.sign z)) z := by
    have hd : HasDerivAt (fun t : ℝ ↦ |t|) (Real.sign z) z := by
      simpa only [signType_eq_real_sign] using hasDerivAt_abs hz
    exact (hd.const_mul pk).const_mul (2 * lam / rho)
  have hfun : coordProxObj lam rho pk Q =
      fun t : ℝ ↦ (t - Q) ^ 2 + (2 * lam / rho) * (pk * |t|) := by
    funext t
    rw [coordProxObj_apply, abs_mul, abs_of_nonneg hpk]
  rw [hfun]
  have hsum := hsq.add habs
  convert hsum using 1
  ring

/-- First-order stationary equation at any nonzero local minimizer $z \neq 0$ of $F_{\rho,\lambda}$:
$z = Q - (\lambda p_k / \rho)\,\mathrm{sgn}(z)$. -/
theorem stationary_coordProxObj_eq (lam rho : ℝ) {pk : ℝ} (hpk : 0 ≤ pk) (Q : ℝ) {z : ℝ}
    (hz : z ≠ 0) (hmin : IsLocalMin (coordProxObj lam rho pk Q) z) :
    z = Q - (lam * pk / rho) * Real.sign z := by
  have h0 := hmin.hasDerivAt_eq_zero (hasDerivAt_coordProxObj lam rho hpk Q hz)
  linarith

/-- Repaired first-order stationary relation and sign identity for nonzero coordinates: when
$0 \le \lambda$, $0 < \rho$, $0 \le p_k$, and $z_k \neq 0$ is a stationary point of
$t \mapsto F_{\rho,\lambda}(t)$ for the shifted iterate $Q_k = (\mathbf{D}\delta\sigma)_k +
y_k / \rho$, the stationary identity $z_k = Q_k - (\lambda p_k / \rho)\,\mathrm{sgn}(z_k)$, the
sign identity $\mathrm{sgn}(z_k) = \mathrm{sgn}(Q_k)$, and $\lambda p_k / \rho < |Q_k|$ all
hold. -/
theorem sign_and_lt_abs_of_stationary_coordProxObj {ι K : Type*} [Fintype ι]
    (D : Matrix K ι ℝ) {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (δσNext : ι → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (y zNext : K → ℝ) (k : K)
    (hz : zNext k ≠ 0)
    (hstat : HasDerivAt
      (coordProxObj lam rho (p k) ((D *ᵥ δσNext) k + y k / rho)) 0 (zNext k)) :
    zNext k =
        (D *ᵥ δσNext) k + y k / rho - (lam * p k / rho) * Real.sign (zNext k) ∧
      Real.sign (zNext k) = Real.sign ((D *ᵥ δσNext) k + y k / rho) ∧
      lam * p k / rho < |(D *ᵥ δσNext) k + y k / rho| := by
  have hd := hasDerivAt_coordProxObj lam rho (hp k) ((D *ᵥ δσNext) k + y k / rho) hz
  have heq0 : 2 * (zNext k - ((D *ᵥ δσNext) k + y k / rho) +
      (lam * p k / rho) * Real.sign (zNext k)) = 0 := hd.unique hstat
  have hrel : zNext k =
      (D *ᵥ δσNext) k + y k / rho - (lam * p k / rho) * Real.sign (zNext k) := by linarith
  have hG : 0 ≤ lam * p k / rho := div_nonneg (mul_nonneg hlam (hp k)) hrho.le
  exact ⟨hrel, sign_and_lt_abs_of_stationary_ne_zero hG hz hrel⟩

/-- Deadzone exclusion for nonzero coordinates: when $0 \le \lambda$, $0 < \rho$, $0 \le p_k$,
and $|(\mathbf{D}\delta\sigma)_k + y_k / \rho| \le \lambda p_k / \rho$, no nonzero coordinate
$z_k \neq 0$ is a stationary point or local minimizer of $F_{\rho,\lambda}$. -/
theorem not_stationary_coordProxObj_of_abs_le {ι K : Type*} [Fintype ι]
    (D : Matrix K ι ℝ) {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (δσNext : ι → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (y zNext : K → ℝ) (k : K)
    (hle : |(D *ᵥ δσNext) k + y k / rho| ≤ lam * p k / rho)
    (hz : zNext k ≠ 0) :
    ¬ HasDerivAt
        (coordProxObj lam rho (p k) ((D *ᵥ δσNext) k + y k / rho)) 0 (zNext k) ∧
      ¬ IsLocalMin
        (coordProxObj lam rho (p k) ((D *ᵥ δσNext) k + y k / rho)) (zNext k) := by
  have hnot_deriv : ¬ HasDerivAt
      (coordProxObj lam rho (p k) ((D *ᵥ δσNext) k + y k / rho)) 0 (zNext k) := fun hstat ↦
    not_lt_of_ge hle
      (sign_and_lt_abs_of_stationary_coordProxObj D hlam hrho δσNext hp y zNext k hz hstat).2.2
  refine ⟨hnot_deriv, fun hmin ↦ hnot_deriv ?_⟩
  have hd := hasDerivAt_coordProxObj lam rho (hp k) ((D *ᵥ δσNext) k + y k / rho) hz
  simpa only [hmin.hasDerivAt_eq_zero hd] using hd

/-- Positive active-branch evaluation: for $0 \le p_k$, writing $G = \lambda p_k / \rho$, when
$G < Q$ the candidate $z = Q - G$ satisfies
$F_{\rho,\lambda}(Q - G) = 2 G Q - G^2 < Q^2 = F_{\rho,\lambda}(0)$. -/
theorem coordProxObj_pos_branch_lt_zero (lam rho : ℝ) {pk Q : ℝ}
    (hpk : 0 ≤ pk) (hQ : lam * pk / rho < Q) :
    let G := lam * pk / rho
    coordProxObj lam rho pk Q (Q - G) = 2 * G * Q - G ^ 2 ∧
      coordProxObj lam rho pk Q (Q - G) < coordProxObj lam rho pk Q 0 := by
  dsimp only
  set G := lam * pk / rho
  have hval : coordProxObj lam rho pk Q (Q - G) = 2 * G * Q - G ^ 2 := by
    rw [coordProxObj_apply, abs_mul, abs_of_nonneg hpk, abs_of_pos (sub_pos.mpr hQ)]
    have h2G : 2 * lam / rho * pk = 2 * G := by dsimp only [G]; ring
    nlinarith
  refine ⟨hval, ?_⟩
  rw [hval, coordProxObj_zero]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hQ)]

/-- Negative active-branch evaluation: for $0 \le p_k$, writing $G = \lambda p_k / \rho$, when
$Q < -G$ the candidate $z = Q + G$ satisfies
$F_{\rho,\lambda}(Q + G) = -2 G Q - G^2 < Q^2 = F_{\rho,\lambda}(0)$. -/
theorem coordProxObj_neg_branch_lt_zero (lam rho : ℝ) {pk Q : ℝ}
    (hpk : 0 ≤ pk) (hQ : Q < -(lam * pk / rho)) :
    let G := lam * pk / rho
    coordProxObj lam rho pk Q (Q + G) = -2 * G * Q - G ^ 2 ∧
      coordProxObj lam rho pk Q (Q + G) < coordProxObj lam rho pk Q 0 := by
  dsimp only
  set G := lam * pk / rho
  have hval : coordProxObj lam rho pk Q (Q + G) = -2 * G * Q - G ^ 2 := by
    rw [coordProxObj_apply, abs_mul, abs_of_nonneg hpk, abs_of_neg (by linarith : Q + G < 0)]
    have h2G : 2 * lam / rho * pk = 2 * G := by dsimp only [G]; ring
    nlinarith
  refine ⟨hval, ?_⟩
  rw [hval, coordProxObj_zero]
  nlinarith [sq_pos_of_neg (by linarith : Q + G < 0)]

/-- Deadzone counterexample for the unconditional sign identity: when $0 < Q \le G$, the unique
minimizer $z^* = h_G(Q) = 0$ satisfies $\mathrm{sgn}(z^*) = 0 \neq 1 = \mathrm{sgn}(Q)$. -/
theorem exists_deadzone_sign_ne_at_minimizer :
    ∃ G Q : ℝ, 0 ≤ G ∧ 0 < Q ∧ Q ≤ G ∧
      (∀ z : ℝ, coordProxObj G 1 1 Q (softThresholdFormula G Q) ≤ coordProxObj G 1 1 Q z) ∧
      Real.sign (softThresholdFormula G Q) ≠ Real.sign Q := by
  refine ⟨1, 1 / 2, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · intro z
    rw [softThresholdFormula_eq_softThreshold (by norm_num),
      Real.softThreshold_of_abs_le (by norm_num), coordProxObj_zero, coordProxObj_apply]
    simp only [div_one, one_mul]
    nlinarith [le_abs_self z, neg_le_abs z, sq_nonneg z]
  · rw [softThresholdFormula_eq_softThreshold (by norm_num),
      Real.softThreshold_of_abs_le (by norm_num), Real.sign_zero,
      Real.sign_of_pos (by norm_num)]
    norm_num

/-- Counterexample to the $+ 3 G^2$ negative-branch formula: at $\lambda = 1, \rho = 1, p_k = 1,
Q = -2$ (so $G = 1$ and $Q < -G$), the expression $-2 G Q + 3 G^2$ equals $7 > 4 = Q^2 =
F_{1,1}(0)$, whereas the actual objective value at the minimizer $z^* = Q + G = -1$ is $3 < 4$. -/
theorem exists_appendix_neg_branch_formula_gt_zero_val :
    ∃ lam rho pk Q : ℝ, 0 ≤ lam ∧ 0 < rho ∧ 0 ≤ pk ∧ Q < -(lam * pk / rho) ∧
      let G := lam * pk / rho
      coordProxObj lam rho pk Q 0 < -2 * G * Q + 3 * G ^ 2 ∧
      coordProxObj lam rho pk Q (softThresholdFormula G Q) < coordProxObj lam rho pk Q 0 := by
  refine ⟨1, 1, 1, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [coordProxObj_zero]; norm_num
  · rw [softThresholdFormula_eq_softThreshold (by norm_num),
      Real.softThreshold_of_le_neg (by norm_num) (by norm_num), coordProxObj_apply,
      coordProxObj_zero]
    norm_num

/-- Coordinatewise bridge: `zUpdate` equals `Optimization.vecSoftThreshold` applied to
`Optimization.admmAuxQ` when $0 \le \lambda$, $0 < \rho$, and $0 \le p_k$ for all $k$. -/
theorem zUpdate_eq_vecSoftThreshold {ι K : Type*} [Fintype ι]
    (D : Matrix K ι ℝ) {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (δσNext : ι → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (y : K → ℝ) :
    zUpdate D lam rho δσNext p y =
      Optimization.vecSoftThreshold (fun k ↦ lam * p k / rho)
        (Optimization.admmAuxQ D rho δσNext y) := by
  funext k
  rw [zUpdate_apply, Optimization.vecSoftThreshold_apply, Optimization.admmAuxQ_apply,
    softThresholdFormula_eq_softThreshold (div_nonneg (mul_nonneg hlam (hp k)) hrho.le),
    div_eq_inv_mul (y k) rho]

/-- Unique global optimality of the closed-form $\mathbf{z}$-update for the Augmented Lagrangian:
for $0 \le \lambda$, $0 < \rho$, and $0 \le p_k$ for all $k$, $\mathbf{z}^*$ globally minimizes
$\mathbf{z} \mapsto \mathcal{L}_\rho(\delta\sigma_{\mathrm{next}}, \mathbf{z}, \mathbf{p};
\mathbf{y})$ iff $\mathbf{z}^* = \mathrm{zUpdate}(\mathbf{D}, \lambda, \rho,
\delta\sigma_{\mathrm{next}}, \mathbf{p}, \mathbf{y})$. -/
theorem isMin_nwatvAugLag_z_iff_eq_zUpdate {m ι K : Type*} [Fintype m] [Fintype ι] [Fintype K]
    (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ) {lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho) (δσNext : ι → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (y zStar : K → ℝ) :
    (∀ z : K → ℝ,
        nwatvAugLag S D δV lam rho δσNext zStar p y ≤
          nwatvAugLag S D δV lam rho δσNext z p y) ↔
      zStar = zUpdate D lam rho δσNext p y := by
  let τ : K → ℝ := fun k ↦ lam * p k / rho
  let q : K → ℝ := Optimization.admmAuxQ D rho δσNext y
  have hτ : ∀ k, 0 ≤ τ k := fun k ↦ div_nonneg (mul_nonneg hlam (hp k)) hrho.le
  have hcoord : ∀ z : K → ℝ,
      (1 / 2 : ℝ) * ∑ k : K, coordProxObj lam rho (p k) ((D *ᵥ δσNext) k + y k / rho) (z k) =
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (q - z) + ∑ k : K, τ k * |z k| := fun z ↦ by
    rw [Matrix.vecL2NormSq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [coordProxObj_apply, Pi.sub_apply, q, τ, Optimization.admmAuxQ_apply,
      abs_mul, abs_of_nonneg (hp k), div_eq_inv_mul]
    ring
  have hiff :
      (∀ z : K → ℝ,
          nwatvAugLag S D δV lam rho δσNext zStar p y ≤
            nwatvAugLag S D δV lam rho δσNext z p y) ↔
        (∀ z : K → ℝ,
          (1 / 2 : ℝ) * Matrix.vecL2NormSq (q - zStar) + ∑ k : K, τ k * |zStar k| ≤
            (1 / 2 : ℝ) * Matrix.vecL2NormSq (q - z) + ∑ k : K, τ k * |z k|) := by
    refine forall_congr' fun z ↦ ?_
    have hmul2 : ∀ s : ℝ, (rho / 2) * s = rho * ((1 / 2 : ℝ) * s) := fun _ ↦ by ring
    rw [nwatvAugLag_eq_sum_coordProxObj S D δV lam hrho.ne',
      nwatvAugLag_eq_sum_coordProxObj S D δV lam hrho.ne',
      add_le_add_iff_right, hmul2, hmul2,
      mul_le_mul_iff_right₀ hrho, hcoord zStar, hcoord z]
  rw [hiff, Optimization.proximal_le_forall_iff_eq_vecSoftThreshold hτ q zStar,
    zUpdate_eq_vecSoftThreshold D hlam hrho δσNext hp y]

/-- Exact bridge between `zUpdate` and `Optimization.admmStepT` for the weighted $\ell_1$ penalty
$G(\mathbf{z}) = \lambda \|\mathbf{p} \cdot \mathbf{z}\|_{\ell_1}$. -/
theorem zUpdate_eq_admmStepT {ι K : Type*} [Fintype ι] [Fintype K]
    (D : Matrix K ι ℝ) {lam rho : ℝ} (hlam : 0 ≤ lam) (hrho : 0 < rho)
    (δσNext : ι → ℝ) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k) (y : K → ℝ) :
    zUpdate D lam rho δσNext p y =
      Optimization.admmStepT D
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) rho δσNext y := by
  let G : (K → ℝ) → EReal := fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)
  have hprop : TauCeti.IsProper G :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hconv : Convex ℝ {q : (K → ℝ) × ℝ | G q.1 ≤ q.2} := by
    intro a ha b hb c d hc hd hcd
    simp only [Set.mem_ofPred_eq, G, EReal.coe_le_coe_iff] at ha hb ⊢
    have hcv := (convexOn_mul_weightedL1Norm hlam p).2 (mem_univ a.1) (mem_univ b.1) hc hd hcd
    simp only [smul_eq_mul] at hcv
    change lam * weightedL1Norm p (c • a.1 + d • b.1) ≤ c * a.2 + d * b.2
    nlinarith
  have hlsc : LowerSemicontinuous G :=
    (continuous_coe_real_ereal.comp (continuous_mul_weightedL1Norm lam p)).lowerSemicontinuous
  refine (Optimization.isMin_augLagrangian_t_iff_eq_admmStepT (0 : Matrix (Fin 0) ι ℝ) D 0
    hprop hconv hlsc 1 hrho δσNext y (zUpdate D lam rho δσNext p y)).mp fun z ↦ ?_
  rw [← coe_nwatvAugLag_eq_augLagrangian, ← coe_nwatvAugLag_eq_augLagrangian,
    EReal.coe_le_coe_iff]
  exact ((isMin_nwatvAugLag_z_iff_eq_zUpdate (0 : Matrix (Fin 0) ι ℝ) D 0 hlam hrho δσNext hp y
    (zUpdate D lam rho δσNext p y)).mpr rfl) z

/-- Parameter-ratio scaling invariance: scaling $(\lambda, \rho, \mathbf{y})$ by any common factor
$c > 0$ leaves the soft-thresholding ratio $\lambda p_k / \rho$ and `zUpdate` invariant. -/
theorem zUpdate_scale_invariant {ι K : Type*} [Fintype ι] (D : Matrix K ι ℝ)
    (lam rho : ℝ) {c : ℝ} (hc : 0 < c) (δσNext : ι → ℝ) (p y : K → ℝ) :
    zUpdate D (c * lam) (c * rho) δσNext p (c • y) = zUpdate D lam rho δσNext p y := by
  funext k
  simp only [zUpdate_apply, Pi.smul_apply, smul_eq_mul]
  rw [show c * lam * p k / (c * rho) = lam * p k / rho by
      rw [mul_assoc, mul_div_mul_left _ _ hc.ne'],
    mul_div_mul_left _ _ hc.ne']

end SoftThresholdAndAppendixA

/-! ### 5. Dual Update, Fixed-Weight ADMM Convergence Bridge, and Adaptive NWATV Step -/

section DualUpdate

variable {ι K : Type*} [Fintype ι]

/-- Dual multiplier update
$\mathbf{y}_{n+1} = \mathbf{y}_n + \rho (\mathbf{D} \delta\sigma_{n+1} - \mathbf{z}_{n+1})$. -/
def yUpdate (D : Matrix K ι ℝ) (rho : ℝ) (δσNext : ι → ℝ) (zNext y : K → ℝ) : K → ℝ :=
  y + rho • (D *ᵥ δσNext - zNext)

/-- Definitional equality for `yUpdate`. -/
lemma yUpdate_def (D : Matrix K ι ℝ) (rho : ℝ) (δσNext : ι → ℝ) (zNext y : K → ℝ) :
    yUpdate D rho δσNext zNext y = y + rho • (D *ᵥ δσNext - zNext) := by rfl

@[simp, grind =]
lemma yUpdate_apply (D : Matrix K ι ℝ) (rho : ℝ) (δσNext : ι → ℝ) (zNext y : K → ℝ) (k : K) :
    yUpdate D rho δσNext zNext y k = y k + rho * ((D *ᵥ δσNext) k - zNext k) := by rfl

/-- Exact equality `yUpdate D rho δσNext zNext y = Optimization.admmStepLam D rho δσNext zNext y`.
-/
theorem yUpdate_eq_admmStepLam (D : Matrix K ι ℝ) (rho : ℝ) (δσNext : ι → ℝ)
    (zNext y : K → ℝ) :
    yUpdate D rho δσNext zNext y = Optimization.admmStepLam D rho δσNext zNext y := by
  funext k
  simp only [yUpdate_apply, Optimization.admmStepLam_apply]
  ring

end DualUpdate

section DualUpdateAndAdmmConvergence

variable {m ι K : Type*} [Fintype m] [Fintype ι] [Fintype K]

/-- Single fixed-weight ADMM iteration on primal–dual triples `(δσ, z, y)` with fixed weight
vector `p`, using the explicit updates `sigmaUpdate`, `zUpdate`, and `yUpdate`. -/
def fixedWeightAdmmStep (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (p : K → ℝ) (s : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    (ι → ℝ) × (K → ℝ) × (K → ℝ) :=
  let δσNext := sigmaUpdate S D δV rho s.2.1 s.2.2
  let zNext := zUpdate D lam rho δσNext p s.2.2
  (δσNext, zNext, yUpdate D rho δσNext zNext s.2.2)

/-- Definitional equality for `fixedWeightAdmmStep`. -/
lemma fixedWeightAdmmStep_def (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (p : K → ℝ) (s : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    fixedWeightAdmmStep S D δV lam rho p s =
      (sigmaUpdate S D δV rho s.2.1 s.2.2,
        zUpdate D lam rho (sigmaUpdate S D δV rho s.2.1 s.2.2) p s.2.2,
        yUpdate D rho (sigmaUpdate S D δV rho s.2.1 s.2.2)
          (zUpdate D lam rho (sigmaUpdate S D δV rho s.2.1 s.2.2) p s.2.2) s.2.2) := by rfl

@[simp, grind =]
lemma fixedWeightAdmmStep_fst (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (p : K → ℝ) (s : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    (fixedWeightAdmmStep S D δV lam rho p s).1 = sigmaUpdate S D δV rho s.2.1 s.2.2 := by rfl

@[simp, grind =]
lemma fixedWeightAdmmStep_snd (S : Matrix m ι ℝ) (D : Matrix K ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) (p : K → ℝ) (s : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    (fixedWeightAdmmStep S D δV lam rho p s).2 =
      (zUpdate D lam rho (sigmaUpdate S D δV rho s.2.1 s.2.2) p s.2.2,
        yUpdate D rho (sigmaUpdate S D δV rho s.2.1 s.2.2)
          (zUpdate D lam rho (sigmaUpdate S D δV rho s.2.1 s.2.2) p s.2.2) s.2.2) := by rfl

/-- Exact bridge: under `Matrix.HasJointTrivialKernel S D`, $0 \le \lambda$, $0 < \rho$, and
nonnegative weights $p \ge 0$, `fixedWeightAdmmStep` coincides with `Optimization.admmStep`. -/
theorem fixedWeightAdmmStep_eq_admmStep {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {lam rho : ℝ}
    (hlam : 0 ≤ lam) (hrho : 0 < rho) {p : K → ℝ} (hp : ∀ k, 0 ≤ p k)
    (s : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    fixedWeightAdmmStep S D δV lam rho p s =
      Optimization.admmStep S D δV
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho s := by
  rw [fixedWeightAdmmStep_def, Optimization.admmStep_def,
    sigmaUpdate_eq_admmStepX hker δV hrho s.2.1 s.2.2,
    zUpdate_eq_admmStepT D hlam hrho _ hp s.2.2,
    yUpdate_eq_admmStepLam]

private lemma fixedWeight_isProper (lam : ℝ) (p : K → ℝ) :
    TauCeti.IsProper (fun w : K → ℝ ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

private lemma fixedWeight_convex_epigraph {lam : ℝ} (hlam : 0 ≤ lam) (p : K → ℝ) :
    Convex ℝ {q : (K → ℝ) × ℝ | ((lam * weightedL1Norm p q.1 : ℝ) : EReal) ≤ q.2} := by
  intro a ha b hb c d hc hd hcd
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at ha hb ⊢
  have hcv := (convexOn_mul_weightedL1Norm hlam p).2 (mem_univ a.1) (mem_univ b.1) hc hd hcd
  simp only [smul_eq_mul] at hcv
  change lam * weightedL1Norm p (c • a.1 + d • b.1) ≤ c * a.2 + d * b.2
  nlinarith

private lemma fixedWeight_lsc (lam : ℝ) (p : K → ℝ) :
    LowerSemicontinuous (fun w : K → ℝ ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_mul_weightedL1Norm lam p)).lowerSemicontinuous

private lemma exists_fixedWeight_min {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {p : K → ℝ} (hp : ∀ k, 0 < p k) :
    ∃ δσStar : ι → ℝ, ∀ δσ : ι → ℝ,
      (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσStar - δV) +
          lam * weightedL1Norm p (D *ᵥ δσStar) ≤
        (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
          lam * weightedL1Norm p (D *ᵥ δσ) := by
  let obj : (ι → ℝ) → ℝ := fun δσ ↦
    (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) + lam * weightedL1Norm p (D *ᵥ δσ)
  have hcont_obj : Continuous obj := by
    have hS : Continuous (fun δσ : ι → ℝ ↦ Matrix.vecL2NormSq (S *ᵥ δσ - δV)) :=
      Matrix.continuous_vecL2NormSq.comp
        ((S.mulVecLin.continuous_of_finiteDimensional).sub continuous_const)
    have hD : Continuous (fun δσ : ι → ℝ ↦ lam * weightedL1Norm p (D *ᵥ δσ)) :=
      (continuous_mul_weightedL1Norm lam p).comp D.mulVecLin.continuous_of_finiteDimensional
    exact (continuous_const.mul hS).add hD
  by_cases hι : IsEmpty ι
  · exact ⟨0, fun δσ ↦ by rw [show δσ = 0 from funext fun i ↦ (hι.false i).elim]⟩
  · obtain ⟨c, hc_pos, hcoerc⟩ :=
      Matrix.exists_coercivity_const_of_hasJointTrivialKernel hker zero_lt_one
    let F0 : ℝ := obj 0
    have hF0_nn : 0 ≤ F0 := add_nonneg (mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _))
      (mul_nonneg hlam.le (weightedL1Norm_nonneg _ _))
    have hD_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ δσ : ι → ℝ, obj δσ < F0 →
        Matrix.vecL2NormSq (D *ᵥ δσ) ≤ B := by
      by_cases hK : IsEmpty K
      · exact ⟨0, le_rfl, fun δσ _ ↦ by
          rw [show D *ᵥ δσ = 0 from funext fun k ↦ (hK.false k).elim, Matrix.vecL2NormSq_zero]⟩
      · obtain ⟨k₀⟩ := not_isEmpty_iff.mp hK
        have hKne : (Finset.univ : Finset K).Nonempty := ⟨k₀, Finset.mem_univ k₀⟩
        let pMin : ℝ := Finset.univ.inf' hKne p
        have hpMin_pos : 0 < pMin := (Finset.lt_inf'_iff hKne).mpr fun k _ ↦ hp k
        refine ⟨(F0 / (lam * pMin)) ^ 2, sq_nonneg _, fun δσ hlt ↦ ?_⟩
        have hpen_le : lam * weightedL1Norm p (D *ᵥ δσ) ≤ F0 := by
          have h1 : 0 ≤ (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) :=
            mul_nonneg (by positivity) (Matrix.vecL2NormSq_nonneg _)
          change (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
            lam * weightedL1Norm p (D *ᵥ δσ) < F0 at hlt
          linarith
        have hpen : lam * pMin * Matrix.vecL1Norm (D *ᵥ δσ) ≤
            lam * weightedL1Norm p (D *ᵥ δσ) := by
          rw [weightedL1Norm_eq_sum_mul_abs (fun k ↦ (hp k).le), Matrix.vecL1Norm_def,
            mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Finset.inf'_le p (Finset.mem_univ k)) (abs_nonneg _))
            hlam.le
        have hD_l1 : Matrix.vecL1Norm (D *ᵥ δσ) ≤ F0 / (lam * pMin) :=
          (le_div_iff₀ (mul_pos hlam hpMin_pos)).mpr (by linarith)
        have hle_sq : Matrix.vecL2NormSq (D *ᵥ δσ) ≤ (Matrix.vecL1Norm (D *ᵥ δσ)) ^ 2 := by
          rw [Matrix.vecL2NormSq_def, Matrix.vecL1Norm_def,
            show ∑ k : K, ((D *ᵥ δσ) k) ^ 2 = ∑ k : K, |(D *ᵥ δσ) k| ^ 2 from
              Finset.sum_congr rfl fun k _ ↦ (sq_abs _).symm]
          exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ abs_nonneg _
        exact hle_sq.trans (pow_le_pow_left₀ (Matrix.vecL1Norm_nonneg _) hD_l1 2)
    obtain ⟨B, hB_nn, hB⟩ := hD_bound
    let M : ℝ := (4 * F0 + 2 * Matrix.vecL2NormSq δV + B) / c
    have hM_nn : 0 ≤ M := div_nonneg (by nlinarith [Matrix.vecL2NormSq_nonneg δV]) hc_pos.le
    let R : ℝ := Real.sqrt M + 1
    have hR_nn : 0 ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg M]
    have hR : ∀ δσ : ι → ℝ, R < ‖δσ‖ → obj 0 ≤ obj δσ := fun δσ hgt ↦ by
      by_contra hlt; push Not at hlt
      have hS_le : Matrix.vecL2NormSq (S *ᵥ δσ - δV) ≤ 2 * F0 := by
        have hpen := mul_nonneg hlam.le (weightedL1Norm_nonneg p (D *ᵥ δσ))
        change (1 / 2 : ℝ) * Matrix.vecL2NormSq (S *ᵥ δσ - δV) +
          lam * weightedL1Norm p (D *ᵥ δσ) < F0 at hlt
        linarith
      have hS_tri : Matrix.vecL2NormSq (S *ᵥ δσ) ≤ 4 * F0 + 2 * Matrix.vecL2NormSq δV := by
        have h2 := vecL2NormSq_add_le_two_mul (S *ᵥ δσ - δV) δV
        simp only [sub_add_cancel] at h2
        linarith
      have hco := hcoerc δσ
      rw [one_mul] at hco
      have hM_lt : M < ‖δσ‖ ^ 2 := by
        have := pow_lt_pow_left₀ (by dsimp only [R] at hgt; linarith : Real.sqrt M < ‖δσ‖)
          (Real.sqrt_nonneg M) two_ne_zero
        rwa [Real.sq_sqrt hM_nn] at this
      have hcM : c * M = 4 * F0 + 2 * Matrix.vecL2NormSq δV + B := mul_div_cancel₀ _ hc_pos.ne'
      nlinarith [norm_sq_le_vecL2NormSq δσ, hB δσ hlt]
    obtain ⟨δσStar, _, hmin⟩ :=
      (isCompact_closedBall (0 : ι → ℝ) R).exists_isMinOn (Metric.nonempty_closedBall.mpr hR_nn)
        hcont_obj.continuousOn
    refine ⟨δσStar, fun δσ ↦ ?_⟩
    by_cases hmem : δσ ∈ Metric.closedBall (0 : ι → ℝ) R
    · exact hmin hmem
    · exact (hmin (Metric.mem_closedBall_self hR_nn)).trans
        (hR δσ (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hmem))

/-- Existence of a global minimizer and Augmented Lagrangian saddle point for the fixed-weight
weighted anisotropic TV problem whenever `Matrix.HasJointTrivialKernel S D`, $0 < \lambda$,
$0 < \rho$, and $0 < p_k$ for all $k$. -/
theorem exists_fixedWeight_saddlePoint {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) {p : K → ℝ} (hp : ∀ k, 0 < p k) :
    ∃ (δσStar : ι → ℝ) (yStar : K → ℝ),
      Optimization.IsAugLagSaddlePoint S D δV
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho
        δσStar (D *ᵥ δσStar) yStar := by
  let G : (K → ℝ) → EReal := fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)
  obtain ⟨δσStar, hδσStar⟩ := exists_fixedWeight_min hker δV hlam hp
  have hcomp_min : ∀ δσ : ι → ℝ,
      Optimization.admmCompositeObj S D δV G 1 δσStar ≤
        Optimization.admmCompositeObj S D δV G 1 δσ := fun δσ ↦ by
    rw [Optimization.admmCompositeObj_def, Optimization.admmCompositeObj_def]
    dsimp only [G]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hδσStar δσ
  obtain ⟨yStar, hyStar⟩ := Optimization.exists_isAugLagSaddlePoint
    (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_top _)
    (fixedWeight_convex_epigraph hlam.le p) zero_le_one hrho.le hcomp_min
  exact ⟨δσStar, yStar, hyStar⟩

/-- Primal residual convergence for fixed-weight NWATV-ADMM:
$\|\mathbf{z}^{(k+1)} - \mathbf{D} \delta\sigma^{(k+1)}\|_2^2 \to 0$ as $k \to \infty$ whenever
`Matrix.HasJointTrivialKernel S D`, $0 < \lambda$, $0 < \rho$, and $0 < p_k$ for all $k$. -/
theorem tendsto_fixedWeightAdmmStep_primal_residual_zero {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) {p : K → ℝ} (hp : ∀ k, 0 < p k)
    (s₀ : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    Tendsto (fun k : ℕ ↦
        Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).2.1 -
          D *ᵥ ((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).1))
      atTop (𝓝 0) := by
  obtain ⟨δσStar, yStar, hsp⟩ := exists_fixedWeight_saddlePoint hker δV hlam hrho hp
  have hfeq : fixedWeightAdmmStep S D δV lam rho p =
      Optimization.admmStep S D δV
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho :=
    funext (fixedWeightAdmmStep_eq_admmStep hker δV hlam.le hrho (fun k ↦ (hp k).le))
  rw [hfeq]
  exact Optimization.tendsto_admmStep_primal_residual_zero
    (Matrix.hasJointTrivialKernel_iff.mp hker) (fixedWeight_isProper lam p)
    (fixedWeight_convex_epigraph hlam.le p) (fixedWeight_lsc lam p)
    zero_lt_one hrho hsp s₀

/-- Dual-step convergence for fixed-weight NWATV-ADMM:
$\|\mathbf{z}^{(k+1)} - \mathbf{z}^{(k)}\|_2^2 \to 0$ as $k \to \infty$ whenever
`Matrix.HasJointTrivialKernel S D`, $0 < \lambda$, $0 < \rho$, and $0 < p_k$ for all $k$. -/
theorem tendsto_fixedWeightAdmmStep_dual_step_zero {S : Matrix m ι ℝ} {D : Matrix K ι ℝ}
    (hker : Matrix.HasJointTrivialKernel S D) (δV : m → ℝ) {lam rho : ℝ}
    (hlam : 0 < lam) (hrho : 0 < rho) {p : K → ℝ} (hp : ∀ k, 0 < p k)
    (s₀ : (ι → ℝ) × (K → ℝ) × (K → ℝ)) :
    Tendsto (fun k : ℕ ↦
        Matrix.vecL2NormSq (((fixedWeightAdmmStep S D δV lam rho p)^[k + 1] s₀).2.1 -
          ((fixedWeightAdmmStep S D δV lam rho p)^[k] s₀).2.1))
      atTop (𝓝 0) := by
  obtain ⟨δσStar, yStar, hsp⟩ := exists_fixedWeight_saddlePoint hker δV hlam hrho hp
  have hfeq : fixedWeightAdmmStep S D δV lam rho p =
      Optimization.admmStep S D δV
        (fun w ↦ ((lam * weightedL1Norm p w : ℝ) : EReal)) 1 rho :=
    funext (fixedWeightAdmmStep_eq_admmStep hker δV hlam.le hrho (fun k ↦ (hp k).le))
  rw [hfeq]
  exact Optimization.tendsto_admmStep_dual_step_zero
    (Matrix.hasJointTrivialKernel_iff.mp hker) (fixedWeight_isProper lam p)
    (fixedWeight_convex_epigraph hlam.le p) (fixedWeight_lsc lam p)
    zero_lt_one hrho hsp s₀

/-- Full adaptive NWATV-ADMM iteration on 4-tuples $(\delta\sigma, \mathbf{z}, \mathbf{p},
\mathbf{y})$, updating $\delta\sigma_{n+1}$, $\mathbf{z}_{n+1}$, the $\delta$-regularized
stacked edge weight $\mathbf{p}_{n+1} = (\zeta_\delta(\delta\sigma_{n+1});
\zeta_\delta(\delta\sigma_{n+1}))$, and the multiplier $\mathbf{y}_{n+1}$. -/
def nwatvStep (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) :=
  let D := stackedDiff Dx Dy
  let δσNext := sigmaUpdate S D δV rho state.2.1 state.2.2.2
  let zNext := zUpdate D lam rho δσNext state.2.2.1 state.2.2.2
  let pNext := stackWeight (regEdgeIndicator Dx Dy delta δσNext)
  let yNext := yUpdate D rho δσNext zNext state.2.2.2
  (δσNext, zNext, pNext, yNext)

/-- Definitional equality for `nwatvStep`. -/
lemma nwatvStep_def (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    nwatvStep S Dx Dy δV lam rho delta state =
      let D := stackedDiff Dx Dy
      let δσNext := sigmaUpdate S D δV rho state.2.1 state.2.2.2
      let zNext := zUpdate D lam rho δσNext state.2.2.1 state.2.2.2
      (δσNext, zNext, stackWeight (regEdgeIndicator Dx Dy delta δσNext),
        yUpdate D rho δσNext zNext state.2.2.2) := by rfl

@[simp, grind =]
lemma nwatvStep_fst (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (nwatvStep S Dx Dy δV lam rho delta state).1 =
      sigmaUpdate S (stackedDiff Dx Dy) δV rho state.2.1 state.2.2.2 := by rfl

@[simp, grind =]
lemma nwatvStep_snd (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    (nwatvStep S Dx Dy δV lam rho delta state).2 =
      let D := stackedDiff Dx Dy
      let δσNext := sigmaUpdate S D δV rho state.2.1 state.2.2.2
      let zNext := zUpdate D lam rho δσNext state.2.2.1 state.2.2.2
      (zNext, stackWeight (regEdgeIndicator Dx Dy delta δσNext),
        yUpdate D rho δσNext zNext state.2.2.2) := by rfl

/-- The updated weights produced by `nwatvStep` are strictly positive whenever `0 < delta`. -/
theorem nwatvStep_weight_pos (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ) (δV : m → ℝ)
    (lam rho : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ))
    (k : Fin 2 × ι) :
    0 < (nwatvStep S Dx Dy δV lam rho delta state).2.2.1 k := by
  simp only [nwatvStep_snd, stackWeight_apply]
  exact regEdgeIndicator_pos Dx Dy hdelta _ k.2

/-- The primal-dual components `(δσNext, zNext, yNext)` of `nwatvStep` coincide with one
`fixedWeightAdmmStep` at the current weight `state.2.2.1`. -/
theorem nwatvStep_primal_dual_eq_fixedWeightAdmmStep (S : Matrix m ι ℝ) (Dx Dy : Matrix ι ι ℝ)
    (δV : m → ℝ) (lam rho delta : ℝ)
    (state : (ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ) × (Fin 2 × ι → ℝ)) :
    let next := nwatvStep S Dx Dy δV lam rho delta state
    (next.1, next.2.1, next.2.2.2) =
      fixedWeightAdmmStep S (stackedDiff Dx Dy) δV lam rho state.2.2.1
        (state.1, state.2.1, state.2.2.2) := by rfl

end DualUpdateAndAdmmConvergence

end Papers.arxiv_2203_00250
