module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, and Tao Zhang, "Alternating
   direction method of multipliers for convex programming: a lift-and-permute scheme",
   arXiv:2203.16271 (v1), https://arxiv.org/abs/2203.16271. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16271.Core

import Mathlib.Algebra.Order.Star.Real

/-!
# Statement Discrepancies and Concrete Counterexamples (`arXiv:2203.16271v1`)

Formalization of the verbatim printed subproblem / optimality specifications and explicit `Fin 1`
quadratic counterexamples documenting statement discrepancies in Sections 2.2, 3.1, and 4.2 of
Shiru Li, Yong Xia, and Tao Zhang, *Alternating direction method of multipliers for convex
programming: a lift-and-permute scheme* (`arXiv:2203.16271v1`).

## Main declarations

- Printed Section 2.2 projection formula (`+` sign typo) and counterexample:
  `Papers.arxiv_2203_16271.printedDrsProjAxEqSigmaY`,
  `Papers.arxiv_2203_16271.exists_drs_printed_proj_not_feasible_and_not_min`,
  `Papers.arxiv_2203_16271.not_forall_drs_printed_proj_isMinOn`.
- Printed lifted dual augmented Lagrangian and permutation subproblems (Section 3.1):
  `Papers.arxiv_2203_16271.printedDualLiftLag`,
  `Papers.arxiv_2203_16271.printedDualLiftProxLag`,
  `Papers.arxiv_2203_16271.IsPrintedAlgo1VarStep`,
  `Papers.arxiv_2203_16271.IsPrintedAlgo1FocStep`,
  `Papers.arxiv_2203_16271.IsPrintedAlgo2VarStep`,
  `Papers.arxiv_2203_16271.IsPrintedAlgo2FocStep`.
- Counterexamples at $k = 0$ when $\bar{y}^0 \neq b$ (Lemma 1, Theorem 3,
  Lemma 2):
  `Papers.arxiv_2203_16271.exists_algo1_step_zero_v_ne_lam`,
  `Papers.arxiv_2203_16271.not_forall_algo1_step_v_eq_lam`,
  `Papers.arxiv_2203_16271.exists_algo2_step_zero_v_ne_lam`,
  `Papers.arxiv_2203_16271.not_forall_algo2_step_v_eq_lam`.
- Printed accelerated dual-primal BALM (Algorithm 8, Section 4.2):
  `Papers.arxiv_2203_16271.printedAa2ExtrapLam`,
  `Papers.arxiv_2203_16271.printedAa2StepX`,
  `Papers.arxiv_2203_16271.printedAa2Iter`,
  `Papers.arxiv_2203_16271.IsPrintedAa2Step`,
  `Papers.arxiv_2203_16271.isPrintedAa2Step_of_step`.
- Counterexamples to the sign-flipped cross-term bounds in Section 4.2 (Lemma 4,
  unnumbered ergodic rate theorem for Eq. (4), and Theorem 10):
  `Papers.arxiv_2203_16271.exists_accel_dpBalm_one_step_gt_printed_bound`,
  `Papers.arxiv_2203_16271.not_forall_accel_dpBalm_one_step_le_printed_bound`,
  `Papers.arxiv_2203_16271.exists_dpBalm_ergodic_gt_printed_bound`,
  `Papers.arxiv_2203_16271.not_forall_dpBalm_ergodic_le_printed_bound`,
  `Papers.arxiv_2203_16271.exists_accel_dpBalm_weighted_gt_printed_bound`,
  `Papers.arxiv_2203_16271.not_forall_accel_dpBalm_weighted_le_printed_bound`.

## Source correspondence

Read against `main.tex` (`arXiv:2203.16271v1`):
- Section 2.2 display expression for $\mathrm{prox}_{\varphi_{Ax = \sigma y}}$ (lines 347–353):
  `printedDrsProjAxEqSigmaY`, `exists_drs_printed_proj_not_feasible_and_not_min`,
  `not_forall_drs_printed_proj_isMinOn`.
- Scheme 1, Algorithm 1, Algorithm 1 optimality system, Lemma 1, Theorem 3:
  `printedDualLiftLag`, `printedDualLiftProxLag`, `IsPrintedAlgo1VarStep`,
  `IsPrintedAlgo1FocStep`, `exists_algo1_step_zero_v_ne_lam`, `not_forall_algo1_step_v_eq_lam`.
- Algorithm 2, Algorithm 2 optimality system, Lemma 2:
  `IsPrintedAlgo2VarStep`, `IsPrintedAlgo2FocStep`, `exists_algo2_step_zero_v_ne_lam`,
  `not_forall_algo2_step_v_eq_lam`.
- Algorithm 8, Lemma 4, Eq. (74):
  `printedAa2ExtrapLam`, `printedAa2StepX`, `printedAa2Iter`, `IsPrintedAa2Step`,
  `exists_accel_dpBalm_one_step_gt_printed_bound`,
  `not_forall_accel_dpBalm_one_step_le_printed_bound`.
- Section 4.2 unnumbered theorem for Eq. (4) (lines 1175–1183):
  `exists_dpBalm_ergodic_gt_printed_bound`, `not_forall_dpBalm_ergodic_le_printed_bound`.
- Theorem 10 (lines 1205–1215):
  `exists_accel_dpBalm_weighted_gt_printed_bound`,
  `not_forall_accel_dpBalm_weighted_le_printed_bound`.

## Formalization notes

1. In Section 2.2 (`main.tex:347-353`), the display formula for
   $\mathrm{prox}_{\varphi_{Ax=\sigma y}}$ prints $+$ instead of $-$ before
   $\binom{A^\top}{-\sigma I}(AA^\top + \sigma^2 I)^{-1}(A\;\;-\sigma I)z$,
   whereas Eq. (13) and Eqs. (19)–(20) use the exact minus sign.
2. Lemma 1 and Lemma 2 assert $v^{k+1} = \lambda^{k+1}$ and $\bar{y}^{k+1} = b$
   for all $k \ge 0$ without restricting the initial multiplier $\bar{y}^0$. While
   $\bar{y}^{k+1} = b$ holds for all $k \ge 0$, substituting $\bar{y}^{k+1} = b$ into
   $0 = b - \bar{y}^k - \beta_2 (v^{k+1} - \lambda^{k+1})$ yields $v^{k+1} = \lambda^{k+1}$ only
   when $\bar{y}^k = b$ (hence for $k \ge 1$, or at $k = 0$ when initialized with $\bar{y}^0 = b$).
   When $\bar{y}^0 \neq b$, step $k = 0$ produces $v^1 \neq \lambda^1$ and diverges at $k = 0$
   from `balmStep`.
3. In Lemma 4 (Eq. (74)), combining Eq. (76) and Eq. (77) gives the
   cross term $+(\lambda^{k+1} - \widetilde{\lambda}^k)^\top A (x^{k+1} - x)$, whereas the printed
   bound writes $+(\widetilde{\lambda}^k - \lambda^{k+1})^\top A (x^{k+1} - x)$ with the opposite
   sign. This sign flip propagates into the unnumbered $O(1/K)$ theorem for Eq. (4) and into
   Theorem 10, flipping the boundary cross term sign in both rate bounds.
-/

public section

noncomputable section

open Matrix Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2203_16271

/-! ### Private quadratic and `Fin 1` evaluation helpers -/

section PrivateHelpers

private def e1 (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ c

private lemma fin1_ext {x y : EuclideanSpace ℝ (Fin 1)} : x = y ↔ x 0 = y 0 := by
  rw [PiLp.ext_iff, Fin.forall_fin_one]

private lemma e1_apply (c : ℝ) : e1 c 0 = c := by
  rfl

private lemma zero_apply_fin1 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := by
  rfl

private lemma e1_eq_iff (a b : ℝ) : e1 a = e1 b ↔ a = b := by
  rw [fin1_ext, e1_apply, e1_apply]

private lemma e1_zero : (0 : EuclideanSpace ℝ (Fin 1)) = e1 0 := by rw [fin1_ext]; rfl

private lemma e1_add (a b : ℝ) : e1 a + e1 b = e1 (a + b) := by rw [fin1_ext]; rfl

private lemma e1_sub (a b : ℝ) : e1 a - e1 b = e1 (a - b) := by rw [fin1_ext]; rfl

private lemma e1_smul (c a : ℝ) : c • e1 a = e1 (c * a) := by rw [fin1_ext]; rfl

private lemma vec_eq_e1 (c : ℝ) : (!₂[c] : EuclideanSpace ℝ (Fin 1)) = e1 c := by
  rw [fin1_ext]; rfl

private lemma fin1_inner (x y : EuclideanSpace ℝ (Fin 1)) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma fin1_norm_sq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = x 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, fin1_inner, sq]

private lemma e1_inner (a b : ℝ) : ⟪e1 a, e1 b⟫_ℝ = a * b := by
  rw [fin1_inner, e1_apply, e1_apply]

private lemma e1_norm_sq (a : ℝ) : ‖e1 a‖ ^ 2 = a ^ 2 := by
  rw [fin1_norm_sq, e1_apply]

private lemma fin1_one_toEuclideanLin (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin x = x := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma fin1_one_transpose_toEuclideanLin (x : EuclideanSpace ℝ (Fin 1)) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin x = x := by
  simp [Matrix.transpose_one, Matrix.toEuclideanLin, Matrix.toLpLin_one]

private lemma e1_weightedNorm_balmPrecond_sq {δ' : ℝ} (hδ' : 0 < δ') (a : ℝ) :
    Matrix.weightedNorm (balmPrecond (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 δ') (e1 a) ^ 2 =
      (1 + δ') * a ^ 2 := by
  have hpd := balmPrecond_posDef (1 : Matrix (Fin 1) (Fin 1) ℝ) zero_le_one hδ'
  rw [Matrix.weightedNorm_sq_of_posSemidef hpd.posSemidef, inner_balmPrecond_toEuclideanLin,
    fin1_one_transpose_toEuclideanLin, e1_norm_sq]
  ring

private lemma isStronglyConvexWith_one_half_norm_sq {n : ℕ} :
    VariationalAnalysis.IsStronglyConvexWith 1
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  have hset : {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((‖p.1‖ ^ 2 / 2 : ℝ) : EReal) - (((1 / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ici,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact convex_univ.prod (convex_Ici 0)

private lemma isClosedProperConvex_half_norm_sq {n : ℕ} :
    IsClosedProperConvex (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) := by
  rw [isClosedProperConvex_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    isStronglyConvexWith_one_half_norm_sq.convex_epigraph zero_le_one,
    Continuous.lowerSemicontinuous
      (EReal.continuous_coe_iff.mpr ((continuous_norm.pow 2).div_const 2))⟩

private lemma isStronglyConvexWith_two_norm_sq {n : ℕ} :
    VariationalAnalysis.IsStronglyConvexWith 2
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [VariationalAnalysis.isStronglyConvexWith_iff]
  have hset : {p : EuclideanSpace ℝ (Fin n) × ℝ |
      ((‖p.1‖ ^ 2 : ℝ) : EReal) - (((2 / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
      Set.univ ×ˢ Set.Ici (0 : ℝ) := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ici,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact convex_univ.prod (convex_Ici 0)

private lemma isClosedProperConvex_norm_sq {n : ℕ} :
    IsClosedProperConvex (fun x : EuclideanSpace ℝ (Fin n) ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := by
  rw [isClosedProperConvex_iff, VariationalAnalysis.isProperPotential_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    isStronglyConvexWith_two_norm_sq.convex_epigraph (by norm_num),
    Continuous.lowerSemicontinuous (EReal.continuous_coe_iff.mpr (continuous_norm.pow 2))⟩

private lemma self_mem_subdifferential_half_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  have hid : ‖x‖ ^ 2 / 2 + ⟪z - x, x⟫_ℝ + ‖z - x‖ ^ 2 / 2 = ‖z‖ ^ 2 / 2 := by
    rw [norm_sub_sq_real z x, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  linarith [show (0 : ℝ) ≤ ‖z - x‖ ^ 2 / 2 by positivity]

private lemma two_smul_mem_subdifferential_norm_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (2 : ℝ) • x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) x := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply]
  have hid : ‖x‖ ^ 2 + ⟪z - x, (2 : ℝ) • x⟫_ℝ + ‖z - x‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real z x, inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]; ring
  linarith [sq_nonneg ‖z - x‖]

private lemma fenchelConjugate_half_norm_sq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) u = ((‖u‖ ^ 2 / 2 : ℝ) : EReal) := by
  have heq := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq
    (innerₗ (EuclideanSpace ℝ (Fin n)))).mp (self_mem_subdifferential_half_norm_sq u)
  rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq] at heq
  induction hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ ((‖z‖ ^ 2 / 2 : ℝ) : EReal)) u with
  | bot => rw [hconj, EReal.add_bot] at heq; exact absurd heq.symm (EReal.coe_ne_bot _)
  | top => rw [hconj, EReal.coe_add_top] at heq; exact absurd heq (EReal.top_ne_coe _)
  | coe r =>
    rw [hconj, ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    exact congrArg ((↑) : ℝ → EReal) (by linarith)

private lemma isMinOn_univ_ereal_of_sub_nonneg {E : Type*} (g : E → ℝ) {x₀ : E}
    (h : ∀ x, 0 ≤ g x - g x₀) : IsMinOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ := by
  rw [isMinOn_univ_iff]; intro x; rw [EReal.coe_le_coe_iff]; linarith [h x]

private lemma isMaxOn_univ_ereal_of_sub_nonpos {E : Type*} (g : E → ℝ) {x₀ : E}
    (h : ∀ x, g x - g x₀ ≤ 0) : IsMaxOn (fun x ↦ ((g x : ℝ) : EReal)) Set.univ x₀ := by
  rw [isMaxOn_univ_iff]; intro x; rw [EReal.coe_le_coe_iff]; linarith [h x]

end PrivateHelpers

/-! ### Section 3.1: Printed Lift-and-Permute Subproblems and `k = 0` Counterexamples -/

section LiftPermuteErrata

variable {n m : ℕ}

/-- Augmented Lagrangian $\mathcal{L}_{\beta_1, \beta_2}(u, v, \lambda, \bar{x}, \bar{y})$ of the
lifted dual problem Eq. (26) as printed in Section 3 of `arXiv:2203.16271v1`:
$f^*(u) + \langle \lambda, b \rangle + \langle \bar{x}, u + A^\top v \rangle +
\langle \bar{y}, v - \lambda \rangle + \frac{\beta_1}{2}\|u + A^\top v\|^2 +
\frac{\beta_2}{2}\|v - \lambda\|^2$. -/
def printedDualLiftLag (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (u : EuclideanSpace ℝ (Fin n))
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
    ((⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v - lam⟫_ℝ +
      (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `printedDualLiftLag`. -/
theorem printedDualLiftLag_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    printedDualLiftLag f A b β₁ β₂ u v lam xBar yBar =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f u +
        ((⟪lam, b⟫_ℝ + ⟪xBar, u + Aᵀ.toEuclideanLin v⟫_ℝ + ⟪yBar, v - lam⟫_ℝ +
          (β₁ / 2) * ‖u + Aᵀ.toEuclideanLin v‖ ^ 2 + (β₂ / 2) * ‖v - lam‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Proximal-regularized lifted dual objective $\mathcal{L}_{\beta_1, \beta_2}^k$ in Scheme 1
of `arXiv:2203.16271v1`:
$\mathcal{L}_{\beta_1, \beta_2}(u, v, \lambda, \bar{x}, \bar{y}) -
\frac{1}{2\beta_1}\|\bar{x} - \bar{x}^k\|^2 - \frac{1}{2\beta_2}\|\bar{y} - \bar{y}^k\|^2$. -/
def printedDualLiftProxLag (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (xBarPrev : EuclideanSpace ℝ (Fin n))
    (yBarPrev : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n))
    (v lam : EuclideanSpace ℝ (Fin m)) (xBar : EuclideanSpace ℝ (Fin n))
    (yBar : EuclideanSpace ℝ (Fin m)) : EReal :=
  printedDualLiftLag f A b β₁ β₂ u v lam xBar yBar -
    (((1 / (2 * β₁)) * ‖xBar - xBarPrev‖ ^ 2 +
      (1 / (2 * β₂)) * ‖yBar - yBarPrev‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `printedDualLiftProxLag`. -/
theorem printedDualLiftProxLag_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (xBarPrev : EuclideanSpace ℝ (Fin n)) (yBarPrev : EuclideanSpace ℝ (Fin m))
    (u : EuclideanSpace ℝ (Fin n)) (v lam : EuclideanSpace ℝ (Fin m))
    (xBar : EuclideanSpace ℝ (Fin n)) (yBar : EuclideanSpace ℝ (Fin m)) :
    printedDualLiftProxLag f A b β₁ β₂ xBarPrev yBarPrev u v lam xBar yBar =
      printedDualLiftLag f A b β₁ β₂ u v lam xBar yBar -
        (((1 / (2 * β₁)) * ‖xBar - xBarPrev‖ ^ 2 +
          (1 / (2 * β₂)) * ‖yBar - yBarPrev‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Variational subproblem specification of one step of the $\{u-\bar{x}-v-\lambda-\bar{y}\}$
algorithm (Algorithm 1 and Scheme 1 in `arXiv:2203.16271v1`), asserting global
minimization in $(u, v, \lambda)$ and both explicit multiplier updates and global maximization of
$\mathcal{L}_{\beta_1, \beta_2}^k$ in $(\bar{x}, \bar{y})$. -/
def IsPrintedAlgo1VarStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
    (u₁ xBar₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
    xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
    IsMaxOn (fun xBar ↦
      printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₀ lam₀ xBar yBar₀) Set.univ xBar₁ ∧
    IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₁ yBar₀) Set.univ v₁ ∧
    IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₁ yBar₀) Set.univ lam₁ ∧
    yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
    IsMaxOn (fun yBar ↦
      printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar) Set.univ yBar₁

/-- Definitional unfolding of `IsPrintedAlgo1VarStep`. -/
theorem isPrintedAlgo1VarStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (v₀ lam₀ : EuclideanSpace ℝ (Fin m)) (xBar₀ : EuclideanSpace ℝ (Fin n))
    (yBar₀ : EuclideanSpace ℝ (Fin m)) (u₁ xBar₁ : EuclideanSpace ℝ (Fin n))
    (v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)) :
    IsPrintedAlgo1VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ =
      (IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
        IsMaxOn (fun xBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₀ lam₀ xBar yBar₀) Set.univ xBar₁ ∧
        IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₁ yBar₀) Set.univ v₁ ∧
        IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₁ yBar₀) Set.univ lam₁ ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
        IsMaxOn (fun yBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar)
          Set.univ yBar₁) := by
  rfl

theorem isPrintedAlgo1VarStep_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {v₀ lam₀ : EuclideanSpace ℝ (Fin m)} {xBar₀ : EuclideanSpace ℝ (Fin n)}
    {yBar₀ : EuclideanSpace ℝ (Fin m)} {u₁ xBar₁ : EuclideanSpace ℝ (Fin n)}
    {v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)} :
    IsPrintedAlgo1VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ ↔
      IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
        IsMaxOn (fun xBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₀ lam₀ xBar yBar₀) Set.univ xBar₁ ∧
        IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₁ yBar₀) Set.univ v₁ ∧
        IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₁ yBar₀) Set.univ lam₁ ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
        IsMaxOn (fun yBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar) Set.univ yBar₁ := by
  exact Iff.rfl

/-- First-order optimality system of Algorithm 1 for one step of the
$\{u-\bar{x}-v-\lambda-\bar{y}\}$ algorithm (Algorithm 1 in `arXiv:2203.16271v1`). -/
def IsPrintedAlgo1FocStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
    (u₁ xBar₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
    xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
    A.toEuclideanLin xBar₁ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
    b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
    yBar₁ = yBar₀ + β₂ • (v₁ - lam₁)

/-- Definitional unfolding of `IsPrintedAlgo1FocStep`. -/
theorem isPrintedAlgo1FocStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (v₀ lam₀ : EuclideanSpace ℝ (Fin m)) (xBar₀ : EuclideanSpace ℝ (Fin n))
    (yBar₀ : EuclideanSpace ℝ (Fin m)) (u₁ xBar₁ : EuclideanSpace ℝ (Fin n))
    (v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)) :
    IsPrintedAlgo1FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ =
      (-(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
        A.toEuclideanLin xBar₁ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
            β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
        b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁)) := by
  rfl

theorem isPrintedAlgo1FocStep_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {v₀ lam₀ : EuclideanSpace ℝ (Fin m)} {xBar₀ : EuclideanSpace ℝ (Fin n)}
    {yBar₀ : EuclideanSpace ℝ (Fin m)} {u₁ xBar₁ : EuclideanSpace ℝ (Fin n)}
    {v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)} :
    IsPrintedAlgo1FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ ↔
      -(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀) ∧
        A.toEuclideanLin xBar₁ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
            β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
        b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) := by
  exact Iff.rfl

/-- Variational subproblem specification of one step of the $\{u-v-\lambda-\bar{x}-\bar{y}\}$
algorithm (Algorithm 2 and Scheme 1 in `arXiv:2203.16271v1`). -/
def IsPrintedAlgo2VarStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
    (u₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (xBar₁ : EuclideanSpace ℝ (Fin n)) (yBar₁ : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
    IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₀ yBar₀) Set.univ v₁ ∧
    IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₀ yBar₀) Set.univ lam₁ ∧
    xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
    IsMaxOn (fun xBar ↦
      printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar yBar₀) Set.univ xBar₁ ∧
    yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
    IsMaxOn (fun yBar ↦
      printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar) Set.univ yBar₁

/-- Definitional unfolding of `IsPrintedAlgo2VarStep`. -/
theorem isPrintedAlgo2VarStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (v₀ lam₀ : EuclideanSpace ℝ (Fin m)) (xBar₀ : EuclideanSpace ℝ (Fin n))
    (yBar₀ : EuclideanSpace ℝ (Fin m)) (u₁ : EuclideanSpace ℝ (Fin n))
    (v₁ lam₁ : EuclideanSpace ℝ (Fin m)) (xBar₁ : EuclideanSpace ℝ (Fin n))
    (yBar₁ : EuclideanSpace ℝ (Fin m)) :
    IsPrintedAlgo2VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ =
      (IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
        IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₀ yBar₀) Set.univ v₁ ∧
        IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₀ yBar₀) Set.univ lam₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
        IsMaxOn (fun xBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar yBar₀) Set.univ xBar₁ ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
        IsMaxOn (fun yBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar)
          Set.univ yBar₁) := by
  rfl

theorem isPrintedAlgo2VarStep_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {v₀ lam₀ : EuclideanSpace ℝ (Fin m)} {xBar₀ : EuclideanSpace ℝ (Fin n)}
    {yBar₀ : EuclideanSpace ℝ (Fin m)} {u₁ : EuclideanSpace ℝ (Fin n)}
    {v₁ lam₁ : EuclideanSpace ℝ (Fin m)} {xBar₁ : EuclideanSpace ℝ (Fin n)}
    {yBar₁ : EuclideanSpace ℝ (Fin m)} :
    IsPrintedAlgo2VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ ↔
      IsMinOn (fun u ↦ printedDualLiftLag f A b β₁ β₂ u v₀ lam₀ xBar₀ yBar₀) Set.univ u₁ ∧
        IsMinOn (fun v ↦ printedDualLiftLag f A b β₁ β₂ u₁ v lam₀ xBar₀ yBar₀) Set.univ v₁ ∧
        IsMinOn (fun lam ↦ printedDualLiftLag f A b β₁ β₂ u₁ v₁ lam xBar₀ yBar₀) Set.univ lam₁ ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
        IsMaxOn (fun xBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar yBar₀) Set.univ xBar₁ ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) ∧
        IsMaxOn (fun yBar ↦
          printedDualLiftProxLag f A b β₁ β₂ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar) Set.univ yBar₁ := by
  exact Iff.rfl

/-- First-order optimality system of Algorithm 2 for one step of the
$\{u-v-\lambda-\bar{x}-\bar{y}\}$ algorithm (Algorithm 2 in `arXiv:2203.16271v1`). -/
def IsPrintedAlgo2FocStep (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
    (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
    (u₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ : EuclideanSpace ℝ (Fin m))
    (xBar₁ : EuclideanSpace ℝ (Fin n)) (yBar₁ : EuclideanSpace ℝ (Fin m)) : Prop :=
  -(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
    A.toEuclideanLin xBar₀ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
        β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
    b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
    xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
    yBar₁ = yBar₀ + β₂ • (v₁ - lam₁)

/-- Definitional unfolding of `IsPrintedAlgo2FocStep`. -/
theorem isPrintedAlgo2FocStep_def (f : EuclideanSpace ℝ (Fin n) → EReal)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ)
    (v₀ lam₀ : EuclideanSpace ℝ (Fin m)) (xBar₀ : EuclideanSpace ℝ (Fin n))
    (yBar₀ : EuclideanSpace ℝ (Fin m)) (u₁ : EuclideanSpace ℝ (Fin n))
    (v₁ lam₁ : EuclideanSpace ℝ (Fin m)) (xBar₁ : EuclideanSpace ℝ (Fin n))
    (yBar₁ : EuclideanSpace ℝ (Fin m)) :
    IsPrintedAlgo2FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ =
      (-(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
        A.toEuclideanLin xBar₀ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
            β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
        b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁)) := by
  rfl

theorem isPrintedAlgo2FocStep_iff {f : EuclideanSpace ℝ (Fin n) → EReal}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin m)} {β₁ β₂ : ℝ}
    {v₀ lam₀ : EuclideanSpace ℝ (Fin m)} {xBar₀ : EuclideanSpace ℝ (Fin n)}
    {yBar₀ : EuclideanSpace ℝ (Fin m)} {u₁ : EuclideanSpace ℝ (Fin n)}
    {v₁ lam₁ : EuclideanSpace ℝ (Fin m)} {xBar₁ : EuclideanSpace ℝ (Fin n)}
    {yBar₁ : EuclideanSpace ℝ (Fin m)} :
    IsPrintedAlgo2FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ ↔
      -(xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₀)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
            (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) f) u₁ ∧
        A.toEuclideanLin xBar₀ + yBar₀ + β₁ • A.toEuclideanLin u₁ +
            β₁ • A.toEuclideanLin (Aᵀ.toEuclideanLin v₁) + β₂ • (v₁ - lam₀) = 0 ∧
        b - yBar₀ - β₂ • (v₁ - lam₁) = 0 ∧
        xBar₁ = xBar₀ + β₁ • (u₁ + Aᵀ.toEuclideanLin v₁) ∧
        yBar₁ = yBar₀ + β₂ • (v₁ - lam₁) := by
  exact Iff.rfl

private lemma printedDualLiftLag_half_norm_sq_fin1
    (u v lam xBar yBar : EuclideanSpace ℝ (Fin 1)) :
    printedDualLiftLag (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 u v lam xBar yBar =
      ((u 0 ^ 2 / 2 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
        (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2 : ℝ) : EReal) := by
  rw [printedDualLiftLag_def, fenchelConjugate_half_norm_sq]
  simp_rw [fin1_one_transpose_toEuclideanLin, fin1_norm_sq, fin1_inner]
  rw [← EReal.coe_add]
  refine congrArg ((↑) : ℝ → EReal) ?_
  change u 0 ^ 2 / 2 + (lam 0 * 0 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
      (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2) =
    u 0 ^ 2 / 2 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
      (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2
  ring

private lemma printedDualLiftProxLag_half_norm_sq_fin1
    (xBarPrev yBarPrev u v lam xBar yBar : EuclideanSpace ℝ (Fin 1)) :
    printedDualLiftProxLag (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal))
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1 1 xBarPrev yBarPrev u v lam xBar yBar =
      ((u 0 ^ 2 / 2 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
        (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2 -
        ((1 / 2) * (xBar 0 - xBarPrev 0) ^ 2 + (1 / 2) * (yBar 0 - yBarPrev 0) ^ 2) : ℝ) :
        EReal) := by
  rw [printedDualLiftProxLag_def, printedDualLiftLag_half_norm_sq_fin1]
  simp_rw [fin1_norm_sq]
  rw [← EReal.coe_sub]
  refine congrArg ((↑) : ℝ → EReal) ?_
  change u 0 ^ 2 / 2 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
      (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2 -
      ((1 / (2 * 1)) * (xBar 0 - xBarPrev 0) ^ 2 + (1 / (2 * 1)) * (yBar 0 - yBarPrev 0) ^ 2) =
    u 0 ^ 2 / 2 + xBar 0 * (u 0 + v 0) + yBar 0 * (v 0 - lam 0) +
      (1 / 2) * (u 0 + v 0) ^ 2 + (1 / 2) * (v 0 - lam 0) ^ 2 -
      ((1 / 2) * (xBar 0 - xBarPrev 0) ^ 2 + (1 / 2) * (yBar 0 - yBarPrev 0) ^ 2)
  ring

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` with $f(x) = \|x\|^2 / 2$, $A = I_1$,
$b = 0$, $\beta_1 = \beta_2 = 1$, and initial state
$(v^0, \lambda^0, \bar{x}^0, \bar{y}^0) = (0, 0, 0, !₂[1])$: at step $k = 0$ of the
$\{u-\bar{x}-v-\lambda-\bar{y}\}$ algorithm, the unique next iterate
$(u^1, \bar{x}^1, v^1, \lambda^1, \bar{y}^1) = (0, 0, !₂[-1/2], !₂[1/2], 0)$ satisfies every
variational subproblem and first-order optimality equation, yet $v^1 \neq \lambda^1$ and neither
$(-\bar{x}^1, \lambda^1)$ nor $(-\bar{x}^1, v^1)$ agrees with `balmStep`. -/
theorem exists_algo1_step_zero_v_ne_lam :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (β₁ β₂ : ℝ)
      (v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin 1)),
      IsClosedProperConvex f ∧
        VariationalAnalysis.IsStronglyConvexWith 1 f ∧
        A.PosDef ∧
        0 < β₁ ∧ 0 < β₂ ∧
        IsPrintedAlgo1VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ ∧
        IsPrintedAlgo1FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ ∧
        yBar₁ = b ∧
        v₁ ≠ lam₁ ∧
        (-xBar₁, lam₁) ≠ balmStep f A b β₁⁻¹ β₂ (-xBar₀, lam₀) ∧
        (-xBar₁, v₁) ≠ balmStep f A b β₁⁻¹ β₂ (-xBar₀, v₀) := by
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  have hbalm0 : ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) =
      balmStep f 1 0 (1 : ℝ)⁻¹ 1 (0, 0) := by
    rw [inv_one, balmStep_eq_iff isClosedProperConvex_half_norm_sq 1 0 one_pos one_pos,
      isBalmStep_def]
    exact ⟨by simpa using self_mem_subdifferential_half_norm_sq (0 : EuclideanSpace ℝ (Fin 1)),
      by simp⟩
  refine ⟨f, 1, 0, 1, 1, 0, 0, 0, e1 1, 0, 0, e1 (-1 / 2), e1 (1 / 2), 0,
    isClosedProperConvex_half_norm_sq, isStronglyConvexWith_one_half_norm_sq, Matrix.PosDef.one,
    one_pos, one_pos, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp only [f]
    rw [isPrintedAlgo1VarStep_iff]
    refine ⟨?_, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun u ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (u 0)]
    · simp_rw [printedDualLiftProxLag_half_norm_sq_fin1]
      exact isMaxOn_univ_ereal_of_sub_nonpos _ fun xBar ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (xBar 0)]
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun v ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (v 0 + 1 / 2)]
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun lam ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (lam 0 - 1 / 2)]
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
    · simp_rw [printedDualLiftProxLag_half_norm_sq_fin1]
      exact isMaxOn_univ_ereal_of_sub_nonpos _ fun yBar ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (yBar 0)]
  · dsimp only [f]
    rw [isPrintedAlgo1FocStep_iff]
    refine ⟨?_, by simp, ?_, ?_, ?_⟩
    · have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) = fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) :=
        funext fenchelConjugate_half_norm_sq
      rw [hconj, show -((0 : EuclideanSpace ℝ (Fin 1)) +
        (1 : ℝ) • (0 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin 0)) = 0 by simp]
      exact self_mem_subdifferential_half_norm_sq 0
    · repeat' first
        | rw [fin1_one_toEuclideanLin] | rw [fin1_one_transpose_toEuclideanLin]
        | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul]
      rw [e1_eq_iff]; norm_num
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
  · rw [ne_eq, e1_eq_iff]; norm_num
  · intro heq
    rw [neg_zero, ← hbalm0, Prod.mk.injEq] at heq
    have h0 : e1 (1 / 2) = e1 0 := heq.2.trans e1_zero
    rw [e1_eq_iff] at h0; norm_num at h0
  · intro heq
    rw [neg_zero, ← hbalm0, Prod.mk.injEq] at heq
    have h0 : e1 (-1 / 2) = e1 0 := heq.2.trans e1_zero
    rw [e1_eq_iff] at h0; norm_num at h0

/-- Universal-negation form refuting the uninitialized $k = 0$ claim $v^1 = \lambda^1$ for the
$\{u-\bar{x}-v-\lambda-\bar{y}\}$ algorithm over arbitrary initial multiplier $\bar{y}^0$. -/
theorem not_forall_algo1_step_v_eq_lam :
    ¬ ∀ (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
      (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
      (u₁ xBar₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ yBar₁ : EuclideanSpace ℝ (Fin m)),
      IsClosedProperConvex f → 0 < β₁ → 0 < β₂ →
        IsPrintedAlgo1VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ →
        IsPrintedAlgo1FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁ →
        v₁ = lam₁ := by
  intro hall
  obtain ⟨f, A, b, β₁, β₂, v₀, lam₀, xBar₀, yBar₀, u₁, xBar₁, v₁, lam₁, yBar₁,
    hf, -, -, hβ₁, hβ₂, hvar, hfoc, -, hne, -, -⟩ := exists_algo1_step_zero_v_ne_lam
  exact hne (hall 1 1 f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ xBar₁ v₁ lam₁ yBar₁
    hf hβ₁ hβ₂ hvar hfoc)

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin 1)` with $f(x) = \|x\|^2 / 2$, $A = I_1$,
$b = 0$, $\beta_1 = \beta_2 = 1$, and initial state
$(v^0, \lambda^0, \bar{x}^0, \bar{y}^0) = (0, 0, 0, !₂[1])$: at step $k = 0$ of the
$\{u-v-\lambda-\bar{x}-\bar{y}\}$ algorithm, the unique next iterate
$(u^1, v^1, \lambda^1, \bar{x}^1, \bar{y}^1) = (0, !₂[-1/2], !₂[1/2], !₂[-1/2], 0)$ satisfies every
variational subproblem and first-order optimality equation, yet $v^1 \neq \lambda^1$. -/
theorem exists_algo2_step_zero_v_ne_lam :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EReal) (A : Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (β₁ β₂ : ℝ)
      (v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ : EuclideanSpace ℝ (Fin 1)),
      IsClosedProperConvex f ∧
        VariationalAnalysis.IsStronglyConvexWith 1 f ∧
        A.PosDef ∧
        0 < β₁ ∧ 0 < β₂ ∧
        IsPrintedAlgo2VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ ∧
        IsPrintedAlgo2FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ ∧
        yBar₁ = b ∧
        v₁ ≠ lam₁ := by
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  refine ⟨f, 1, 0, 1, 1, 0, 0, 0, e1 1, 0, e1 (-1 / 2), e1 (1 / 2), e1 (-1 / 2), 0,
    isClosedProperConvex_half_norm_sq, isStronglyConvexWith_one_half_norm_sq, Matrix.PosDef.one,
    one_pos, one_pos, ?_, ?_, rfl, ?_⟩
  · dsimp only [f]
    rw [isPrintedAlgo2VarStep_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun u ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (u 0)]
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun v ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (v 0 + 1 / 2)]
    · simp_rw [printedDualLiftLag_half_norm_sq_fin1]
      exact isMinOn_univ_ereal_of_sub_nonneg _ fun lam ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (lam 0 - 1 / 2)]
    · repeat' first
        | rw [fin1_one_transpose_toEuclideanLin] | rw [e1_zero] | rw [e1_add] | rw [e1_smul]
      rw [e1_eq_iff]; norm_num
    · simp_rw [printedDualLiftProxLag_half_norm_sq_fin1]
      exact isMaxOn_univ_ereal_of_sub_nonpos _ fun xBar ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (xBar 0 + 1 / 2)]
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
    · simp_rw [printedDualLiftProxLag_half_norm_sq_fin1]
      exact isMaxOn_univ_ereal_of_sub_nonpos _ fun yBar ↦ by
        repeat' first | rw [zero_apply_fin1] | rw [e1_apply]
        nlinarith [sq_nonneg (yBar 0)]
  · dsimp only [f]
    rw [isPrintedAlgo2FocStep_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hconj : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
          (fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) = fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal) :=
        funext fenchelConjugate_half_norm_sq
      rw [hconj, show -((0 : EuclideanSpace ℝ (Fin 1)) +
        (1 : ℝ) • (0 + (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin 0)) = 0 by simp]
      exact self_mem_subdifferential_half_norm_sq 0
    · repeat' first
        | rw [fin1_one_toEuclideanLin] | rw [fin1_one_transpose_toEuclideanLin]
        | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul]
      rw [e1_eq_iff]; norm_num
    · repeat' first
        | rw [fin1_one_transpose_toEuclideanLin] | rw [e1_zero] | rw [e1_add] | rw [e1_smul]
      rw [e1_eq_iff]; norm_num
    · repeat' first | rw [e1_zero] | rw [e1_sub] | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
  · rw [ne_eq, e1_eq_iff]; norm_num

/-- Universal-negation form refuting the uninitialized $k = 0$ claim $v^1 = \lambda^1$ for the
$\{u-v-\lambda-\bar{x}-\bar{y}\}$ algorithm over arbitrary initial multiplier $\bar{y}^0$. -/
theorem not_forall_algo2_step_v_eq_lam :
    ¬ ∀ (n m : ℕ) (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (β₁ β₂ : ℝ) (v₀ lam₀ : EuclideanSpace ℝ (Fin m))
      (xBar₀ : EuclideanSpace ℝ (Fin n)) (yBar₀ : EuclideanSpace ℝ (Fin m))
      (u₁ : EuclideanSpace ℝ (Fin n)) (v₁ lam₁ : EuclideanSpace ℝ (Fin m))
      (xBar₁ : EuclideanSpace ℝ (Fin n)) (yBar₁ : EuclideanSpace ℝ (Fin m)),
      IsClosedProperConvex f → 0 < β₁ → 0 < β₂ →
        IsPrintedAlgo2VarStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ →
        IsPrintedAlgo2FocStep f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁ →
        v₁ = lam₁ := by
  intro hall
  obtain ⟨f, A, b, β₁, β₂, v₀, lam₀, xBar₀, yBar₀, u₁, v₁, lam₁, xBar₁, yBar₁,
    hf, -, -, hβ₁, hβ₂, hvar, hfoc, -, hne⟩ := exists_algo2_step_zero_v_ne_lam
  exact hne (hall 1 1 f A b β₁ β₂ v₀ lam₀ xBar₀ yBar₀ u₁ v₁ lam₁ xBar₁ yBar₁
    hf hβ₁ hβ₂ hvar hfoc)

end LiftPermuteErrata

/-! ### Section 4.2: Printed Accelerated Dual-Primal BALM and Cross-Term Sign Counterexamples -/

section AccelDpBalmErrata

variable {n m : ℕ}

/-- Extrapolated multiplier $\widetilde{\lambda}^k = \lambda^k + \theta^{k-1}(\lambda^k -
\lambda^{k-1})$ in the accelerated dual-primal balanced ALM (Algorithm 8 in
`arXiv:2203.16271v1`). -/
def printedAa2ExtrapLam (θPrev : ℝ) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  lamCurr + θPrev • (lamCurr - lamPrev)

/-- Definitional unfolding of `printedAa2ExtrapLam`. -/
theorem printedAa2ExtrapLam_def (θPrev : ℝ) (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    printedAa2ExtrapLam θPrev lamPrev lamCurr = lamCurr + θPrev • (lamCurr - lamPrev) := by
  rfl

@[simp, grind =]
theorem printedAa2ExtrapLam_self (θPrev : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    printedAa2ExtrapLam θPrev lam lam = lam := by
  rw [printedAa2ExtrapLam_def, sub_self, smul_zero, add_zero]

/-- Primal $x$-update of the accelerated dual-primal balanced ALM (Algorithm 8):
$\mathrm{prox}_{(1/r^k) f}(x^k - \frac{1}{r^k} A^\top \widetilde{\lambda}^k)$. -/
def printedAa2StepX (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ θPrev : ℝ) (xₖ : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
    (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (printedAa2ExtrapLam θPrev lamPrev lamCurr))

/-- Definitional unfolding of `printedAa2StepX`. -/
theorem printedAa2StepX_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (rₖ θPrev : ℝ) (xₖ : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr =
      VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹)
        (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin (printedAa2ExtrapLam θPrev lamPrev lamCurr)) := by
  rfl

/-- Iteration sequence $\{(x^k, \lambda^{k-1}, \lambda^k)\}_{k \ge 0}$ generated by the accelerated
dual-primal balanced ALM (Algorithm 8) with step sizes $r^k$, $\delta^k = \delta' / r^k$, and
extrapolation weights $\theta^{k-1}$ from initial $(x^0, \lambda^{-1}, \lambda^0)$. -/
def printedAa2Iter (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)
  | 0 => (x₀, lamNeg1, lam₀)
  | k + 1 =>
    let prev := printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k
    let rₖ := r (k : ℤ)
    let xNext := printedAa2StepX f A rₖ (θ ((k : ℤ) - 1)) prev.1 prev.2.1 prev.2.2
    (xNext, prev.2.2, dpBalmStepLam A b rₖ (δ' / rₖ) xNext prev.2.2)

/-- Definitional base case of `printedAa2Iter` at $k = 0$. -/
@[simp, grind =]
theorem printedAa2Iter_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ 0 = (x₀, lamNeg1, lam₀) := by
  rfl

/-- One-step recursion equation of `printedAa2Iter`. -/
@[simp, grind =]
theorem printedAa2Iter_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1) =
      let prev := printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k
      let rₖ := r (k : ℤ)
      let xNext := printedAa2StepX f A rₖ (θ ((k : ℤ) - 1)) prev.1 prev.2.1 prev.2.2
      (xNext, prev.2.2, dpBalmStepLam A b rₖ (δ' / rₖ) xNext prev.2.2) := by
  rfl

/-- Base case unfolding of `printedAa2Iter`. -/
theorem printedAa2Iter_eq_zero (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) :
    printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ 0 = (x₀, lamNeg1, lam₀) :=
  printedAa2Iter_zero f A b r δ' θ x₀ lamNeg1 lam₀

/-- Recursive step unfolding of `printedAa2Iter`. -/
theorem printedAa2Iter_eq_succ (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (r : ℤ → ℝ) (δ' : ℝ) (θ : ℤ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1) =
      let prev := printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k
      let rₖ := r (k : ℤ)
      let xNext := printedAa2StepX f A rₖ (θ ((k : ℤ) - 1)) prev.1 prev.2.1 prev.2.2
      (xNext, prev.2.2, dpBalmStepLam A b rₖ (δ' / rₖ) xNext prev.2.2) :=
  printedAa2Iter_succ f A b r δ' θ x₀ lamNeg1 lam₀ k

/-- Combined proximal, variational (`IsMinOn`), subdifferential (Eq. (75)), and linear-solve
characterization of one step of the accelerated dual-primal balanced ALM (Algorithm 8). -/
def IsPrintedAa2Step (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ θPrev : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) : Prop :=
  xNext = printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr ∧
    lamNext = dpBalmStepLam A b rₖ δₖ xNext lamCurr ∧
    IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      f z + (((rₖ / 2) * ‖z - (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin
        (printedAa2ExtrapLam θPrev lamPrev lamCurr))‖ ^ 2 : ℝ) : EReal)) Set.univ xNext ∧
    -(Aᵀ.toEuclideanLin (printedAa2ExtrapLam θPrev lamPrev lamCurr) + rₖ • (xNext - xₖ)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
    (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) = A.toEuclideanLin xNext - b

/-- Definitional unfolding of `IsPrintedAa2Step`. -/
theorem isPrintedAa2Step_def (f : EuclideanSpace ℝ (Fin n) → EReal) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (rₖ δₖ θPrev : ℝ) (xₖ xNext : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)) :
    IsPrintedAa2Step f A b rₖ δₖ θPrev xₖ xNext lamPrev lamCurr lamNext =
      (xNext = printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr ∧
        lamNext = dpBalmStepLam A b rₖ δₖ xNext lamCurr ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
          f z + (((rₖ / 2) * ‖z - (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin
            (printedAa2ExtrapLam θPrev lamPrev lamCurr))‖ ^ 2 : ℝ) : EReal)) Set.univ xNext ∧
        -(Aᵀ.toEuclideanLin (printedAa2ExtrapLam θPrev lamPrev lamCurr) + rₖ • (xNext - xₖ)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) =
          A.toEuclideanLin xNext - b) := by
  rfl

theorem isPrintedAa2Step_iff {f : EuclideanSpace ℝ (Fin n) → EReal} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {rₖ δₖ θPrev : ℝ} {xₖ xNext : EuclideanSpace ℝ (Fin n)}
    {lamPrev lamCurr lamNext : EuclideanSpace ℝ (Fin m)} :
    IsPrintedAa2Step f A b rₖ δₖ θPrev xₖ xNext lamPrev lamCurr lamNext ↔
      xNext = printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr ∧
        lamNext = dpBalmStepLam A b rₖ δₖ xNext lamCurr ∧
        IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
          f z + (((rₖ / 2) * ‖z - (xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin
            (printedAa2ExtrapLam θPrev lamPrev lamCurr))‖ ^ 2 : ℝ) : EReal)) Set.univ xNext ∧
        -(Aᵀ.toEuclideanLin (printedAa2ExtrapLam θPrev lamPrev lamCurr) + rₖ • (xNext - xₖ)) ∈
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext ∧
        (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) =
          A.toEuclideanLin xNext - b := by
  exact Iff.rfl

/-- Every explicit proximal / preconditioner step `(printedAa2StepX, dpBalmStepLam)` for a closed
proper convex objective `f` with `0 < rₖ` and `0 < δₖ` satisfies all variational (`IsMinOn`),
subdifferential (Eq. (75)), and linear-equation conditions of `IsPrintedAa2Step`. -/
theorem isPrintedAa2Step_of_step {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hf : IsClosedProperConvex f) (A : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {rₖ δₖ : ℝ} (hrₖ : 0 < rₖ) (hδₖ : 0 < δₖ) (θPrev : ℝ) (xₖ : EuclideanSpace ℝ (Fin n))
    (lamPrev lamCurr : EuclideanSpace ℝ (Fin m)) :
    let xNext := printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr
    IsPrintedAa2Step f A b rₖ δₖ θPrev xₖ xNext lamPrev lamCurr
      (dpBalmStepLam A b rₖ δₖ xNext lamCurr) := by
  dsimp only
  set lamTilde := printedAa2ExtrapLam θPrev lamPrev lamCurr
  set c := xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin lamTilde
  set xNext := printedAa2StepX f A rₖ θPrev xₖ lamPrev lamCurr
  set lamNext := dpBalmStepLam A b rₖ δₖ xNext lamCurr
  have hr_inv : 0 < rₖ⁻¹ := inv_pos.mpr hrₖ
  have hτ : (0 : ℝ≥0) < Real.toNNReal rₖ⁻¹ := by simpa [Real.toNNReal_pos] using hr_inv
  have hτ_coe : ((Real.toNNReal rₖ⁻¹ : ℝ≥0) : ℝ) = rₖ⁻¹ := Real.coe_toNNReal rₖ⁻¹ hr_inv.le
  have hx_eq : xNext = VariationalAnalysis.proximalOp f (Real.toNNReal rₖ⁻¹) c :=
    printedAa2StepX_def f A rₖ θPrev xₖ lamPrev lamCurr
  have hres : xNext ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal rₖ⁻¹) c :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_moreauYosidaResolvent
      hf.1 hf.2.1 hf.2.2 hτ).mp hx_eq
  have hsub_raw : ((Real.toNNReal rₖ⁻¹ : ℝ≥0) : ℝ)⁻¹ • (c - xNext) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f xNext :=
    (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      hf.1 hf.2.1 hf.2.2 hτ).mp hx_eq
  have hlin : rₖ • ((xₖ - rₖ⁻¹ • Aᵀ.toEuclideanLin lamTilde) - xNext) =
      -(Aᵀ.toEuclideanLin lamTilde + rₖ • (xNext - xₖ)) := by
    rw [smul_sub, smul_sub, smul_smul, mul_inv_cancel₀ hrₖ.ne', one_smul]; module
  rw [hτ_coe, inv_inv, hlin] at hsub_raw
  have hmin : IsMinOn (fun z : EuclideanSpace ℝ (Fin n) ↦
      f z + (((rₖ / 2) * ‖z - c‖ ^ 2 : ℝ) : EReal)) Set.univ xNext := by
    have hmin0 := (TauCeti.mem_moreauYosidaResolvent_iff_isMinOn).mp hres
    rw [isMinOn_univ_iff] at hmin0 ⊢
    intro z
    have hz := hmin0 z
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ c xNext,
      TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ c z, hτ_coe,
      dist_comm c xNext, dist_comm c z, dist_eq_norm, dist_eq_norm] at hz
    have hdiv : ∀ t : ℝ, t / (2 * rₖ⁻¹) = (rₖ / 2) * t := fun t ↦ by field_simp [hrₖ.ne']
    simp_rw [hdiv] at hz
    exact hz
  have hlam_eq : (balmPrecond A rₖ⁻¹ δₖ).toEuclideanLin (lamNext - lamCurr) =
      A.toEuclideanLin xNext - b := by
    refine (balmPrecond_toEuclideanLin_eq_iff A hr_inv.le hδₖ (lamNext - lamCurr)
      (A.toEuclideanLin xNext - b)).mpr ?_
    dsimp only [lamNext]; rw [dpBalmStepLam_def]; module
  rw [isPrintedAa2Step_iff]
  exact ⟨rfl, rfl, hmin, hsub_raw, hlam_eq⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the printed one-step inequality Eq. (74)
(Lemma 4): with $1$-strongly convex $f(x) = \|x\|^2 / 2$, $A = I_1$, $b = 0$, $r^0 = 1$,
$\delta' = 1$ ($\delta^0 = 1$, $H = 2 I_1$), $\theta^{-1} = 1$, $x^0 = 0$,
$\lambda^{-1} = \lambda^0 = !₂[1]$ ($\widetilde{\lambda}^0 = !₂[1]$), the exact `Aa:2` step gives
$(x^1, \lambda^1) = (!₂[-1/2], !₂[3/4])$, and at $(x, \lambda) = (!₂[1], 0)$ the printed RHS
equals $-15/8$ whereas the LHS equals $-9/8 > -15/8$. -/
theorem exists_accel_dpBalm_one_step_gt_printed_bound :
    ∃ (fReal : EuclideanSpace ℝ (Fin 1) → ℝ) (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (μ r₀ δ' δ₀ θPrev : ℝ)
      (x₀ x₁ x lamNeg1 lam₀ lam₁ lam : EuclideanSpace ℝ (Fin 1)),
      (∀ z, f z = ((fReal z : ℝ) : EReal)) ∧
        0 < μ ∧ 0 < r₀ ∧ 0 < δ' ∧ δ₀ = δ' / r₀ ∧
        IsClosedProperConvex f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        StrongConvexOn Set.univ μ fReal ∧
        A.PosDef ∧
        IsPrintedAa2Step f A b r₀ δ₀ θPrev x₀ x₁ lamNeg1 lam₀ lam₁ ∧
        (r₀ / 2) * ‖x₀ - x‖ ^ 2 - ((r₀ + μ) / 2) * ‖x₁ - x‖ ^ 2 - (r₀ / 2) * ‖x₀ - x₁‖ ^ 2 +
          (1 / (2 * r₀)) *
            (Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 -
              Matrix.weightedNorm (balmPrecond A 1 δ') (lam₁ - lam) ^ 2 -
              Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam₁) ^ 2) +
          ⟪printedAa2ExtrapLam θPrev lamNeg1 lam₀ - lam₁, A.toEuclideanLin (x₁ - x)⟫_ℝ <
          fReal x₁ + ⟪lam, A.toEuclideanLin x₁ - b⟫_ℝ - fReal x -
            ⟪lam₁, A.toEuclideanLin x - b⟫_ℝ := by
  let fReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₁ := printedAa2StepX f A 1 1 0 (e1 1) (e1 1)
  let lam₁ := dpBalmStepLam A 0 1 1 x₁ (e1 1)
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 f := isStronglyConvexWith_one_half_norm_sq
  have hstep : IsPrintedAa2Step f A 0 1 1 1 0 x₁ (e1 1) (e1 1) lam₁ :=
    isPrintedAa2Step_of_step isClosedProperConvex_half_norm_sq A 0 one_pos one_pos 1 0 (e1 1) (e1 1)
  have hx₁ : x₁ = e1 (-1 / 2) := by
    dsimp only [x₁, f, fReal, A]
    rw [printedAa2StepX_def, printedAa2ExtrapLam_self, fin1_one_transpose_toEuclideanLin,
      VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
        (TauCeti.moreauYosidaResolvent_half_norm_sq _ _),
      Real.coe_toNNReal _ (by norm_num)]
    repeat' first | rw [e1_zero] | rw [e1_smul] | rw [e1_sub]
    rw [e1_eq_iff]; norm_num
  have hlam₁ : lam₁ = e1 (3 / 4) := by
    have hpre := (isPrintedAa2Step_iff.mp hstep).2.2.2.2
    have hlam_eq : lam₁ = e1 (lam₁ 0) := by rw [fin1_ext, e1_apply]
    dsimp only [A] at hpre
    rw [balmPrecond_toEuclideanLin_apply, hx₁, hlam_eq] at hpre
    repeat' first
      | rw [fin1_one_toEuclideanLin] at hpre | rw [fin1_one_transpose_toEuclideanLin] at hpre
      | rw [e1_zero] at hpre | rw [e1_sub] at hpre | rw [e1_smul] at hpre | rw [e1_add] at hpre
    rw [e1_eq_iff] at hpre
    rw [fin1_ext, e1_apply]; linarith
  refine ⟨fReal, f, A, 0, 1, 1, 1, 1, 1, 0, x₁, e1 1, e1 1, e1 1, lam₁, 0,
    fun _ ↦ rfl, one_pos, one_pos, one_pos, by norm_num,
    isClosedProperConvex_half_norm_sq, hsc,
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mp hsc,
    Matrix.PosDef.one, hstep, ?_⟩
  dsimp only [A, fReal]
  rw [printedAa2ExtrapLam_self, hx₁, hlam₁]
  simp_rw [e1_zero, fin1_one_toEuclideanLin, e1_sub, e1_weightedNorm_balmPrecond_sq one_pos,
    e1_norm_sq, e1_inner]
  norm_num

/-- Universal-negation form refuting the printed one-step inequality Eq. (74) (Lemma 4)
over $1$-strongly convex quadratic objectives. -/
theorem not_forall_accel_dpBalm_one_step_le_printed_bound :
    ¬ ∀ (n m : ℕ) (fReal : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (μ r₀ δ' θPrev : ℝ) (x₀ x₁ x : EuclideanSpace ℝ (Fin n))
      (lamNeg1 lam₀ lam₁ lam : EuclideanSpace ℝ (Fin m)),
      0 < μ → 0 < r₀ → 0 < δ' →
        IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)) →
        VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)) →
        IsPrintedAa2Step (fun z ↦ ((fReal z : ℝ) : EReal)) A b r₀ (δ' / r₀) θPrev
          x₀ x₁ lamNeg1 lam₀ lam₁ →
        fReal x₁ + ⟪lam, A.toEuclideanLin x₁ - b⟫_ℝ - fReal x -
            ⟪lam₁, A.toEuclideanLin x - b⟫_ℝ ≤
          (r₀ / 2) * ‖x₀ - x‖ ^ 2 - ((r₀ + μ) / 2) * ‖x₁ - x‖ ^ 2 -
            (r₀ / 2) * ‖x₀ - x₁‖ ^ 2 +
            (1 / (2 * r₀)) *
              (Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 -
                Matrix.weightedNorm (balmPrecond A 1 δ') (lam₁ - lam) ^ 2 -
                Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam₁) ^ 2) +
            ⟪printedAa2ExtrapLam θPrev lamNeg1 lam₀ - lam₁, A.toEuclideanLin (x₁ - x)⟫_ℝ := by
  intro hall
  obtain ⟨fReal, f, A, b, μ, r₀, δ', δ₀, θPrev, x₀, x₁, x, lamNeg1, lam₀, lam₁, lam,
    hf_eq, hμ, hr₀, hδ', hδ₀, hf_closed, hf_sc, -, -, hstep, hlt⟩ :=
    exists_accel_dpBalm_one_step_gt_printed_bound
  have hf_fun : f = fun z ↦ ((fReal z : ℝ) : EReal) := funext hf_eq
  rw [hf_fun] at hf_closed hf_sc hstep
  rw [hδ₀] at hstep
  exact not_le_of_gt hlt
    (hall 1 1 fReal A b μ r₀ δ' θPrev x₀ x₁ x lamNeg1 lam₀ lam₁ lam
      hμ hr₀ hδ' hf_closed hf_sc hstep)

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the printed $O(1/K)$ ergodic inequality for
dual-primal balanced ALM Eq. (4) in Section 4.2: with strictly convex $f(x) = \|x\|^2 / 2$,
$A = I_1$, $b = 0$, $r = 100$, $\delta' = 1/10$, $\delta = \delta' / r = 1/1000$, $K = 0$,
$x^0 = 0$, $\lambda^{-1} = !₂[10]$, $\lambda^0 = 0$, and comparator $(x, \lambda) = (!₂[-1/5], 0)$,
the exact `dpBalmIter` step gives $(x^1, \lambda^1) = (!₂[10/101], !₂[10000/1111])$ and the printed
RHS ($11/20$) is strictly less than the LHS ($10015289 / 5610550$). -/
theorem exists_dpBalm_ergodic_gt_printed_bound :
    ∃ (fReal : EuclideanSpace ℝ (Fin 1) → ℝ) (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (r δ' δ : ℝ) (K : ℕ)
      (x₀ x₁ x lamNeg1 lam₀ lam₁ lam : EuclideanSpace ℝ (Fin 1)),
      (∀ z, f z = ((fReal z : ℝ) : EReal)) ∧
        0 < r ∧ 0 < δ' ∧ δ = δ' / r ∧ 0 < δ ∧
        IsClosedProperConvex f ∧
        VariationalAnalysis.IsStronglyConvexWith 1 f ∧
        ConvexOn ℝ Set.univ fReal ∧
        A.PosDef ∧
        (x₁, lam₁) = (dpBalmStepX f A r x₀ lamNeg1 lam₀, dpBalmStepLam A b r δ x₁ lam₀) ∧
        IsDpBalmStep f A b r δ x₀ x₁ lamNeg1 lam₀ lam₁ ∧
        ((K : ℝ) + 1)⁻¹ *
          ((r / 2) * ‖x₀ - x‖ ^ 2 +
            (1 / (2 * r)) *
              (Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 +
                Matrix.weightedNorm (balmPrecond A 1 δ') (lamNeg1 - lam₀) ^ 2) -
            ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - x)⟫_ℝ) <
          fReal (((K : ℝ) + 1)⁻¹ •
              ∑ k ∈ Finset.range (K + 1), (dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (k + 1)).1) +
            ⟪lam,
              A.toEuclideanLin (((K : ℝ) + 1)⁻¹ •
                ∑ k ∈ Finset.range (K + 1),
                  (dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (k + 1)).1) - b⟫_ℝ -
            fReal x -
            ⟪((K : ℝ) + 1)⁻¹ •
                ∑ k ∈ Finset.range (K + 1), (dpBalmIter f A b r δ x₀ lamNeg1 lam₀ (k + 1)).2.2,
              A.toEuclideanLin x - b⟫_ℝ := by
  let fReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x₁ := dpBalmStepX f A 100 0 (e1 10) 0
  let lam₁ := dpBalmStepLam A 0 100 (1 / 1000) x₁ 0
  have hr : (0 : ℝ) < 100 := by norm_num
  have hδ' : (0 : ℝ) < 1 / 10 := by norm_num
  have hδ : (0 : ℝ) < 1 / 1000 := by norm_num
  have hsc : VariationalAnalysis.IsStronglyConvexWith 1 f := isStronglyConvexWith_one_half_norm_sq
  have hdp : IsDpBalmStep f A 0 100 (1 / 1000) 0 x₁ (e1 10) 0 lam₁ :=
    (dpBalmStep_eq_iff isClosedProperConvex_half_norm_sq A 0 hr hδ 0 x₁ (e1 10) 0 lam₁).mp rfl
  have hx₁ : x₁ = e1 (10 / 101) := by
    dsimp only [x₁, f, fReal, A]
    rw [dpBalmStepX_def, fin1_one_transpose_toEuclideanLin,
      VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton
        (TauCeti.moreauYosidaResolvent_half_norm_sq _ _),
      Real.coe_toNNReal _ (by norm_num)]
    repeat' first | rw [e1_zero] | rw [e1_smul] | rw [e1_sub]
    rw [e1_eq_iff]; norm_num
  have hlam₁ : lam₁ = e1 (10000 / 1111) := by
    have hpre := (isDpBalmStep_def f A 0 100 (1 / 1000) 0 x₁ (e1 10) 0 lam₁).mp hdp |>.2
    have hlam_eq : lam₁ = e1 (lam₁ 0) := by rw [fin1_ext, e1_apply]
    dsimp only [A] at hpre
    rw [balmPrecond_toEuclideanLin_apply, hx₁, hlam_eq] at hpre
    repeat' first
      | rw [fin1_one_toEuclideanLin] at hpre | rw [fin1_one_transpose_toEuclideanLin] at hpre
      | rw [e1_zero] at hpre | rw [e1_sub] at hpre | rw [e1_smul] at hpre | rw [e1_add] at hpre
    rw [e1_eq_iff] at hpre
    rw [fin1_ext, e1_apply]; linarith
  have hiter1 : dpBalmIter f A 0 100 (1 / 1000) 0 (e1 10) 0 (0 + 1) = (x₁, 0, lam₁) := by
    rw [dpBalmIter_succ, dpBalmIter_zero, dpBalmStep_def]
  refine ⟨fReal, f, A, 0, 100, 1 / 10, 1 / 1000, 0, 0, x₁, e1 (-1 / 5), e1 10, 0, lam₁, 0,
    fun _ ↦ rfl, hr, hδ', by norm_num, hδ,
    isClosedProperConvex_half_norm_sq, hsc,
    (VariationalAnalysis.isStronglyConvexWith_coe_iff.mp hsc).convexOn (fun r ↦ by positivity),
    Matrix.PosDef.one, rfl, hdp, ?_⟩
  rw [Nat.cast_zero, show (0 : ℝ) + 1 = 1 by norm_num,
    show Finset.range (0 + 1) = {0} from rfl, Finset.sum_singleton, Finset.sum_singleton,
    hiter1, hx₁, hlam₁]
  dsimp only [A, fReal]
  repeat' first
    | rw [fin1_one_toEuclideanLin] | rw [e1_zero] | rw [e1_smul] | rw [e1_sub]
    | rw [e1_weightedNorm_balmPrecond_sq hδ'] | rw [e1_norm_sq] | rw [e1_inner]
  norm_num

/-- Universal-negation form refuting the printed $O(1/K)$ ergodic inequality for dual-primal
balanced ALM Eq. (4) in Section 4.2. -/
theorem not_forall_dpBalm_ergodic_le_printed_bound :
    ¬ ∀ (n m : ℕ) (fReal : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (r δ' : ℝ) (K : ℕ) (x₀ x : EuclideanSpace ℝ (Fin n))
      (lamNeg1 lam₀ lam : EuclideanSpace ℝ (Fin m)),
      0 < r → 0 < δ' →
        IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)) →
        ConvexOn ℝ Set.univ fReal →
        fReal (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
              (dpBalmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lamNeg1 lam₀
                (k + 1)).1) +
            ⟪lam,
              A.toEuclideanLin (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
                (dpBalmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lamNeg1 lam₀
                  (k + 1)).1) - b⟫_ℝ -
            fReal x -
            ⟪((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1),
                (dpBalmIter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r (δ' / r) x₀ lamNeg1 lam₀
                  (k + 1)).2.2,
              A.toEuclideanLin x - b⟫_ℝ ≤
          ((K : ℝ) + 1)⁻¹ *
            ((r / 2) * ‖x₀ - x‖ ^ 2 +
              (1 / (2 * r)) *
                (Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 +
                  Matrix.weightedNorm (balmPrecond A 1 δ') (lamNeg1 - lam₀) ^ 2) -
              ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - x)⟫_ℝ) := by
  intro hall
  obtain ⟨fReal, f, A, b, r, δ', δ, K, x₀, -, x, lamNeg1, lam₀, -, lam,
    hf_eq, hr, hδ', hδ_eq, -, hf_closed, -, hf_conv, -, -, -, hlt⟩ :=
    exists_dpBalm_ergodic_gt_printed_bound
  have hf_fun : f = fun z ↦ ((fReal z : ℝ) : EReal) := funext hf_eq
  rw [hf_fun] at hf_closed hlt
  rw [hδ_eq] at hlt
  exact not_le_of_gt hlt (hall 1 1 fReal A b r δ' K x₀ x lamNeg1 lam₀ lam hr hδ' hf_closed hf_conv)

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` to the printed $O(1/K^2)$ weighted ergodic bound
Theorem 10: with $2$-strongly convex $f(x) = \|x\|^2$ ($\mu = 2$), $A = I_1$, $b = 0$,
$r^k = 2(k + 100) / 3$ ($r^{-1} = 66 > 0$), $\delta' = 1/10$, $\theta^k = r^k / r^{k+1}$, $K = 0$,
$x^0 = 0$, $\lambda^{-1} = !₂[10]$, $\lambda^0 = 0$, and comparator $(x, \lambda) = (!₂[-1/5], 0)$,
all step-size conditions $0 < r^k \le r^{k+1}$ and $(r^k + \mu) r^k \ge (r^{k+1})^2$ hold for every
integer $k \ge -1$, the entire infinite `Aa:2` sequence satisfies `IsPrintedAa2Step`, step $1$
gives $(x^1, \lambda^1) = (!₂[297/2060], !₂[900/103])$, yet at $K = 0$ the printed RHS ($107/9$)
is strictly less than the LHS ($7334465 / 63654$). -/
theorem exists_accel_dpBalm_weighted_gt_printed_bound :
    ∃ (fReal : EuclideanSpace ℝ (Fin 1) → ℝ) (f : EuclideanSpace ℝ (Fin 1) → EReal)
      (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (μ δ' : ℝ) (r θ : ℤ → ℝ)
      (K : ℕ) (x₀ x lamNeg1 lam₀ lam : EuclideanSpace ℝ (Fin 1)),
      (∀ z, f z = ((fReal z : ℝ) : EReal)) ∧
        0 < μ ∧ 0 < δ' ∧
        IsClosedProperConvex f ∧
        VariationalAnalysis.IsStronglyConvexWith μ f ∧
        StrongConvexOn Set.univ μ fReal ∧
        A.PosDef ∧
        (∀ k : ℤ, -1 ≤ k →
          0 < r k ∧ r k ≤ r (k + 1) ∧ (r (k + 1)) ^ 2 ≤ (r k + μ) * r k ∧
            θ k = r k / r (k + 1)) ∧
        (∀ k : ℕ,
          IsPrintedAa2Step f A b (r (k : ℤ)) (δ' / r (k : ℤ)) (θ ((k : ℤ) - 1))
            (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k).1
            (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1)).1
            (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k).2.1
            (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ k).2.2
            (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1)).2.2) ∧
        (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ 1).1 = !₂[297 / 2060] ∧
        (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ 1).2.2 = !₂[900 / 103] ∧
        (r 0 ^ 2 / 2) * ‖x₀ - x‖ ^ 2 +
          (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 +
          (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lamNeg1 - lam₀) ^ 2 -
          r (-1) * ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - x)⟫_ℝ <
          (∑ k ∈ Finset.range (K + 1), r (k : ℤ)) *
            (fReal ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                ∑ k ∈ Finset.range (K + 1),
                  r (k : ℤ) • (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1)).1) +
              ⟪lam,
                A.toEuclideanLin ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                  ∑ k ∈ Finset.range (K + 1),
                    r (k : ℤ) • (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1)).1) - b⟫_ℝ -
              fReal x -
              ⟪(∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                  ∑ k ∈ Finset.range (K + 1),
                    r (k : ℤ) • (printedAa2Iter f A b r δ' θ x₀ lamNeg1 lam₀ (k + 1)).2.2,
                A.toEuclideanLin x - b⟫_ℝ) := by
  let fReal : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2
  let f : EuclideanSpace ℝ (Fin 1) → EReal := fun z ↦ ((fReal z : ℝ) : EReal)
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let r : ℤ → ℝ := fun k ↦ 2 * ((k : ℝ) + 100) / 3
  let θ : ℤ → ℝ := fun k ↦ r k / r (k + 1)
  have hδ' : (0 : ℝ) < 1 / 10 := by norm_num
  have hsc : VariationalAnalysis.IsStronglyConvexWith 2 f := isStronglyConvexWith_two_norm_sq
  have hr_sched : ∀ k : ℤ, -1 ≤ k →
      0 < r k ∧ r k ≤ r (k + 1) ∧ (r (k + 1)) ^ 2 ≤ (r k + 2) * r k ∧
        θ k = r k / r (k + 1) := by
    intro k hk
    have hk_real : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [r, θ]; push_cast
    exact ⟨by linarith, by linarith, by nlinarith, rfl⟩
  have hsteps : ∀ k : ℕ,
      let cur := printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 k
      let nxt := printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 (k + 1)
      IsPrintedAa2Step f A 0 (r (k : ℤ)) ((1 / 10) / r (k : ℤ)) (θ ((k : ℤ) - 1))
        cur.1 nxt.1 cur.2.1 cur.2.2 nxt.2.2 := by
    intro k
    have hk_ge : (-1 : ℤ) ≤ (k : ℤ) := by omega
    have hrk : 0 < r (k : ℤ) := (hr_sched (k : ℤ) hk_ge).1
    simpa only [printedAa2Iter_succ] using
      isPrintedAa2Step_of_step isClosedProperConvex_norm_sq A 0 hrk (div_pos hδ' hrk)
        (θ ((k : ℤ) - 1)) (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 k).1
        (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 k).2.1
        (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 k).2.2
  have hx₁ : (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 1).1 = e1 (297 / 2060) := by
    rw [printedAa2Iter_succ, printedAa2Iter_zero]
    dsimp only [f, fReal, A]
    rw [Nat.cast_zero, zero_sub, printedAa2StepX_def]
    set c := (0 : EuclideanSpace ℝ (Fin 1)) -
      (r 0)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ.toEuclideanLin
        (printedAa2ExtrapLam (θ (-1)) (e1 10) 0)
    have hr0_inv : 0 < (r 0)⁻¹ := inv_pos.mpr (by dsimp only [r]; norm_num)
    have hτ : (0 : ℝ≥0) < Real.toNNReal (r 0)⁻¹ := by simpa [Real.toNNReal_pos] using hr0_inv
    have hτ_coe : ((Real.toNNReal (r 0)⁻¹ : ℝ≥0) : ℝ) = (r 0)⁻¹ :=
      Real.coe_toNNReal (r 0)⁻¹ hr0_inv.le
    symm
    rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
      isClosedProperConvex_norm_sq.1 isClosedProperConvex_norm_sq.2.1
      isClosedProperConvex_norm_sq.2.2 hτ, hτ_coe, inv_inv]
    have hsub_eq : r 0 • (c - e1 (297 / 2060)) = (2 : ℝ) • e1 (297 / 2060) := by
      dsimp only [c, r, θ]
      rw [printedAa2ExtrapLam_def]
      repeat' first
        | rw [fin1_one_transpose_toEuclideanLin] | rw [e1_zero] | rw [e1_sub]
        | rw [e1_smul] | rw [e1_add]
      rw [e1_eq_iff]; norm_num
    rw [hsub_eq]
    exact two_smul_mem_subdifferential_norm_sq (e1 (297 / 2060))
  have hlam₁ : (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 1).2.2 = e1 (900 / 103) := by
    set lam₁ := (printedAa2Iter f A 0 r (1 / 10) θ 0 (e1 10) 0 1).2.2
    have hpre := (isPrintedAa2Step_iff.mp (hsteps 0)).2.2.2.2
    have hlam_eq : lam₁ = e1 (lam₁ 0) := by rw [fin1_ext, e1_apply]
    rw [printedAa2Iter_zero, Nat.cast_zero, hx₁] at hpre
    change (balmPrecond A (r 0)⁻¹ ((1 / 10) / r 0)).toEuclideanLin (lam₁ - 0) =
      A.toEuclideanLin (e1 (297 / 2060)) - 0 at hpre
    dsimp only [A, r] at hpre
    rw [balmPrecond_toEuclideanLin_apply, hlam_eq] at hpre
    repeat' first
      | rw [fin1_one_toEuclideanLin] at hpre | rw [fin1_one_transpose_toEuclideanLin] at hpre
      | rw [e1_zero] at hpre | rw [e1_sub] at hpre | rw [e1_smul] at hpre | rw [e1_add] at hpre
    rw [e1_eq_iff] at hpre
    rw [fin1_ext, e1_apply]; linarith
  refine ⟨fReal, f, A, 0, 2, 1 / 10, r, θ, 0, 0, e1 (-1 / 5), e1 10, 0, 0,
    fun _ ↦ rfl, by norm_num, hδ', isClosedProperConvex_norm_sq, hsc,
    VariationalAnalysis.isStronglyConvexWith_coe_iff.mp hsc, Matrix.PosDef.one,
    hr_sched, hsteps, hx₁.trans (vec_eq_e1 _).symm, hlam₁.trans (vec_eq_e1 _).symm, ?_⟩
  dsimp only [A, fReal]
  rw [zero_add, Finset.range_one, Finset.sum_singleton, Finset.sum_singleton,
    Finset.sum_singleton, Nat.cast_zero, hx₁, hlam₁]
  dsimp only [r]
  simp_rw [e1_zero, fin1_one_toEuclideanLin, e1_smul, e1_sub,
    e1_weightedNorm_balmPrecond_sq hδ', e1_norm_sq, e1_inner]
  norm_num

/-- Universal-negation form refuting the printed $O(1/K^2)$ weighted ergodic bound Theorem 10
under all step-size and strong-convexity hypotheses. -/
theorem not_forall_accel_dpBalm_weighted_le_printed_bound :
    ¬ ∀ (n m : ℕ) (fReal : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)) (μ δ' : ℝ) (r θ : ℤ → ℝ) (K : ℕ)
      (x₀ x : EuclideanSpace ℝ (Fin n)) (lamNeg1 lam₀ lam : EuclideanSpace ℝ (Fin m)),
      0 < μ → 0 < δ' →
        IsClosedProperConvex (fun z ↦ ((fReal z : ℝ) : EReal)) →
        VariationalAnalysis.IsStronglyConvexWith μ (fun z ↦ ((fReal z : ℝ) : EReal)) →
        StrongConvexOn Set.univ μ fReal →
        (∀ k : ℤ, -1 ≤ k →
          0 < r k ∧ r k ≤ r (k + 1) ∧ (r (k + 1)) ^ 2 ≤ (r k + μ) * r k ∧
            θ k = r k / r (k + 1)) →
        (∑ k ∈ Finset.range (K + 1), r (k : ℤ)) *
            (fReal ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                ∑ k ∈ Finset.range (K + 1),
                  r (k : ℤ) •
                    (printedAa2Iter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x₀ lamNeg1 lam₀
                      (k + 1)).1) +
              ⟪lam,
                A.toEuclideanLin ((∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                  ∑ k ∈ Finset.range (K + 1),
                    r (k : ℤ) •
                      (printedAa2Iter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x₀ lamNeg1 lam₀
                        (k + 1)).1) - b⟫_ℝ -
              fReal x -
              ⟪(∑ k ∈ Finset.range (K + 1), r (k : ℤ))⁻¹ •
                  ∑ k ∈ Finset.range (K + 1),
                    r (k : ℤ) •
                      (printedAa2Iter (fun z ↦ ((fReal z : ℝ) : EReal)) A b r δ' θ x₀ lamNeg1 lam₀
                        (k + 1)).2.2,
                A.toEuclideanLin x - b⟫_ℝ) ≤
          (r 0 ^ 2 / 2) * ‖x₀ - x‖ ^ 2 +
            (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lam₀ - lam) ^ 2 +
            (1 / 2) * Matrix.weightedNorm (balmPrecond A 1 δ') (lamNeg1 - lam₀) ^ 2 -
            r (-1) * ⟪lamNeg1 - lam₀, A.toEuclideanLin (x₀ - x)⟫_ℝ := by
  intro hall
  obtain ⟨fReal, f, A, b, μ, δ', r, θ, K, x₀, x, lamNeg1, lam₀, lam,
    hf_eq, hμ, hδ', hf_closed, hf_sc, hf_scon, -, hr_sched, -, -, -, hlt⟩ :=
    exists_accel_dpBalm_weighted_gt_printed_bound
  have hf_fun : f = fun z ↦ ((fReal z : ℝ) : EReal) := funext hf_eq
  rw [hf_fun] at hf_closed hf_sc hlt
  exact not_le_of_gt hlt
    (hall 1 1 fReal A b μ δ' r θ K x₀ x lamNeg1 lam₀ lam
      hμ hδ' hf_closed hf_sc hf_scon hr_sched)

end AccelDpBalmErrata

/-! ### Section 2.2: Printed Projection Display Sign Typo and Counterexample -/

section DrsProjErrata

variable {n m : ℕ}

/-- Verbatim printed Section 2.2 (`main.tex:347-353`) display expression with `+` instead of `-`
before $\binom{A^\top}{-\sigma I}(AA^\top + \sigma^2 I)^{-1}(A \;\; -\sigma I) z$. -/
def printedDrsProjAxEqSigmaY (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) :=
  let w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
  (z.1 + Aᵀ.toEuclideanLin w, z.2 - σ • w)

/-- Definitional unfolding of `printedDrsProjAxEqSigmaY`. -/
theorem printedDrsProjAxEqSigmaY_def (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    printedDrsProjAxEqSigmaY A σ z =
      let w := (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2)
      (z.1 + Aᵀ.toEuclideanLin w, z.2 - σ • w) := by
  rfl

/-- Counterexample on `EuclideanSpace ℝ (Fin 1)` with $A = I_1$, $\sigma = 1$, and $z = (e_1, 0)$
refuting the printed `+` sign in Section 2.2 (`main.tex:347-353`): the printed point
$z' = (3/2, -1/2)$ violates $A x' = \sigma y'$ and fails to minimize
$\varphi_{Ax = \sigma y}(u) + \frac{1}{2}\|u - z\|^2$. -/
theorem exists_drs_printed_proj_not_feasible_and_not_min :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (σ : ℝ)
      (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      0 < σ ∧ A.PosDef ∧
        A.toEuclideanLin (printedDrsProjAxEqSigmaY A σ z).1 ≠
          σ • (printedDrsProjAxEqSigmaY A σ z).2 ∧
          ¬ IsMinOn (fun u ↦
              VariationalAnalysis.charIndicator
                {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
                  A.toEuclideanLin w.1 = σ • w.2} u +
                (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / 2 : ℝ) : EReal))
            Set.univ (printedDrsProjAxEqSigmaY A σ z) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let σ : ℝ := 1
  let z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := (e1 1, 0)
  let z' := printedDrsProjAxEqSigmaY A σ z
  have hw : (balmPrecondInv A 1 (σ ^ 2)).toEuclideanLin (A.toEuclideanLin z.1 - σ • z.2) =
      e1 (1 / 2) := by
    refine ((balmPrecond_toEuclideanLin_eq_iff A zero_le_one (by positivity : 0 < σ ^ 2)
      (e1 (1 / 2)) _).mp ?_).symm
    dsimp only [A, σ, z]
    rw [balmPrecond_toEuclideanLin_apply, fin1_one_toEuclideanLin,
      fin1_one_transpose_toEuclideanLin, fin1_one_toEuclideanLin, smul_zero, sub_zero,
      e1_smul, e1_smul, e1_add]
    congr 1; norm_num
  have hz' : z' = (e1 (3 / 2), e1 (-1 / 2)) := by
    dsimp only [z', printedDrsProjAxEqSigmaY]
    rw [hw]
    refine Prod.ext ?_ ?_
    · rw [fin1_ext]; dsimp only [z, A]
      rw [fin1_one_transpose_toEuclideanLin, e1_add, e1_apply, e1_apply]; norm_num
    · rw [fin1_ext]; dsimp only [z, σ]
      rw [e1_zero, e1_smul, e1_sub, e1_apply, e1_apply]; norm_num
  have hne : A.toEuclideanLin z'.1 ≠ σ • z'.2 := by
    rw [hz']; dsimp only [A, σ]
    rw [fin1_one_toEuclideanLin, one_smul]
    exact mt (e1_eq_iff _ _).mp (by norm_num)
  have hnotmin : ¬ IsMinOn (fun u ↦
      VariationalAnalysis.charIndicator
        {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          A.toEuclideanLin w.1 = σ • w.2} u +
        (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / 2 : ℝ) : EReal)) Set.univ z' := by
    intro hmin
    have h0 := (isMinOn_univ_iff.mp hmin) (0, 0)
    have hmem0 : (0, 0) ∈ {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        A.toEuclideanLin w.1 = σ • w.2} := by
      simp
    have hnotmem : z' ∉ {w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
        A.toEuclideanLin w.1 = σ • w.2} := hne
    rw [VariationalAnalysis.charIndicator_of_notMem hnotmem, EReal.top_add_coe,
      VariationalAnalysis.charIndicator_of_mem hmem0, zero_add] at h0
    simp at h0
  exact ⟨A, σ, z, one_pos, Matrix.PosDef.one, hne, hnotmin⟩

/-- Universal-negation form refuting the printed `+` sign formula in Section 2.2
(`main.tex:347-353`). -/
theorem not_forall_drs_printed_proj_isMinOn :
    ¬ ∀ (n m : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
      (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      0 < σ →
        IsMinOn (fun u ↦
          VariationalAnalysis.charIndicator
            {w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
              A.toEuclideanLin w.1 = σ • w.2} u +
          (((‖u.1 - z.1‖ ^ 2 + ‖u.2 - z.2‖ ^ 2) / 2 : ℝ) : EReal))
          Set.univ (printedDrsProjAxEqSigmaY A σ z) := by
  intro hall
  obtain ⟨A, σ, z, hσ, -, -, hnotmin⟩ := exists_drs_printed_proj_not_feasible_and_not_min
  exact hnotmin (hall 1 1 A σ z hσ)

end DrsProjErrata

end Papers.arxiv_2203_16271
