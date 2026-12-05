module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.CubicSubproblem
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Cubic-Regularized Newton Method: Global and Local Quadratic Convergence

This module formalizes under standard Lean axioms the cubic-regularized Newton method on real
matrix subspaces, including trajectory existence, per-step objective decrease, a $2 \times 2$
symmetric-matrix counterexample when the adaptive lower bound $L_0$ lies below $\frac{2}{3}L$ under
merely monotone step acceptance, global $\mathcal{O}(\epsilon^{-3/2})$ convergence to second-order
$\epsilon$-stationary points (both under conservative regularization $M_k \geq L$ and under
Nesterov–Polyak cubic-model decrease for all $L_0 \in (0, L]$), and unconditional local quadratic
convergence near non-degenerate critical points for all $L_0 \in (0, L]$.

## Main declarations

- `Papers.arxiv_2209_01229.IsCRNTrajectory`,
  `Papers.arxiv_2209_01229.crnModel_min_le_neg_cube`,
  `Papers.arxiv_2209_01229.crn_step_decrease`,
  `Papers.arxiv_2209_01229.crn_step_le_of_two_mul_div_three_le`,
  `Papers.arxiv_2209_01229.crn_step_decrease_of_le`,
  `Papers.arxiv_2209_01229.exists_crnTrajectory`: cubic-regularized Newton trajectory predicate,
  cubic subproblem decrease bounds, and global trajectory existence.
- `Papers.arxiv_2209_01229.alg_crn_monotone_step_counterexample`: non-stationary cycling
  trajectory on $\mathcal{S}^{2 \times 2}$ for $L = 1$ and $L_0 = 2 / \pi^2 \in (0, 1]$ under
  merely monotone objective acceptance $F(X_{k+1}) \leq F(X_k)$.
- `Papers.arxiv_2209_01229.crn_sum_step_cube_le`,
  `Papers.arxiv_2209_01229.crn_summable_step_cube`,
  `Papers.arxiv_2209_01229.crn_tsum_step_cube_le`,
  `Papers.arxiv_2209_01229.crnPotential_step_chain`,
  `Papers.arxiv_2209_01229.subspacePotential_step_chain`,
  `Papers.arxiv_2209_01229.tendsto_crnPotential_zero`,
  `Papers.arxiv_2209_01229.tendsto_subspacePotential_zero`,
  `Papers.arxiv_2209_01229.exists_min_crnPotential_le`,
  `Papers.arxiv_2209_01229.exists_min_subspacePotential_le`,
  `Papers.arxiv_2209_01229.global_convergence_CRN`,
  `Papers.arxiv_2209_01229.global_convergence_CRN_cubicModel`: telescoping step-cube bounds,
  potential monotonicity and asymptotic vanishing, explicit $K^{-1/3}$ potential rate, and global
  $\mathcal{O}(\epsilon^{-3/2})$ second-order stationarity.
- `Papers.arxiv_2209_01229.IsNonDegenerateCritPt`,
  `Papers.arxiv_2209_01229.IsNonDegenerateCritPt.isLocalMin`,
  `Papers.arxiv_2209_01229.crnLocalDelta`,
  `Papers.arxiv_2209_01229.crnLocalDelta_step_quad`,
  `Papers.arxiv_2209_01229.superlinear_CRN`,
  `Papers.arxiv_2209_01229.symm2_crn_convergence_sanity_check`: non-degenerate local minima,
  vectorized local $\delta_k$ quadratic contraction, subspace-intrinsic local quadratic convergence,
  and non-degenerate intended-domain verification on $\mathcal{S}^{2 \times 2}$.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Section 4 (`\label{sec:CRN_for_matrix_opt}`, Algorithm 1 `\label{alg:CRN}`, Theorem 5
  `\label{thm:global_convergence_CRN}`, Theorem 6 `\label{thm:superlinear_CRN}`, lines 350–398):
  `IsCRNTrajectory`, `exists_crnTrajectory`, `global_convergence_CRN`,
  `global_convergence_CRN_cubicModel`, `IsNonDegenerateCritPt`, `superlinear_CRN`.
- Appendix C Part 2 (lines 1293–1355, proof of `\ref{thm:global_convergence_CRN}` and Theorem 18
  `\label{thm:superlinear_CRN_a}`): `crn_step_decrease`, `crn_sum_step_cube_le`,
  `crn_tsum_step_cube_le`, `crnPotential_step_chain`, `exists_min_crnPotential_le`,
  `crnLocalDelta`, `crnLocalDelta_step_quad`.

## Formalization Notes

- In Algorithm 1 (`\label{alg:CRN}`, lines 380–393 of `arxiv_main.tex` in `arXiv:2209.01229v1`),
  Step (1) allows any input $L_0 \in (0, L]$ and accepts $M_k \in [L_0, 2L]$ under the monotone
  condition $F(T_{M_k}(X_k)) \leq F(X_k)$, whereas the proof of Theorem 5 in Appendix C (line 1306)
  imposes $M_k \geq L$. When $L_0 < \frac{2}{3} L$, `alg_crn_monotone_step_counterexample` exhibits
  a valid Algorithm 1 trajectory on $\mathcal{S}^{2 \times 2}$ with $L = 1$ and
  $L_0 = 2 / \pi^2 \in (0, 1]$ for which $\|\nabla F(X_k)\|_F = 1$ for every $k \in \mathbb{N}$.
  Theorem `global_convergence_CRN` establishes the $\mathcal{O}(\epsilon^{-3/2})$ rate under
  $M_k \geq L$ (matching Appendix C line 1306), and `global_convergence_CRN_cubicModel` establishes
  the same rate for all $L_0 \in (0, L]$ under cubic-model decrease
  $F(X_{k+1}) \leq F(X_k) + m_{M_k}(X_k; X_{k+1})$. Theorem 6 (`superlinear_CRN`) holds
  unconditionally for all $L_0 \in (0, L]$ as stated in the paper.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Cubic-Regularized Newton Trajectories, Step Decrease, and Trajectory Existence -/

/-- Predicate asserting that $(X_k)_{k \in \mathbb{N}}$ and $(M_k)_{k \in \mathbb{N}}$ form a
trajectory of the cubic-regularized Newton method on $V$ with parameters $L_0 \in (0, L]$:
for every $k \in \mathbb{N}$, $M_k \in [L_0, 2L]$, $X_{k+1}$ globally minimizes the cubic model
`crnModel F (M k) (X k)` over $V$, and $F(X_{k+1}) \leq F(X_k)$. -/
def IsCRNTrajectory {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L L₀ : ℝ) (X : ℕ → V) (M : ℕ → ℝ) : Prop :=
  0 < L₀ ∧ L₀ ≤ L ∧ ∀ k : ℕ,
    M k ∈ Set.Icc L₀ (2 * L) ∧
      IsMinOn (crnModel F (M k) (X k)) Set.univ (X (k + 1)) ∧
      F (X (k + 1)) ≤ F (X k)

/-- Unfolding identity for `IsCRNTrajectory`. -/
theorem isCRNTrajectory_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L L₀ : ℝ) (X : ℕ → V) (M : ℕ → ℝ) :
    IsCRNTrajectory F L L₀ X M =
      (0 < L₀ ∧ L₀ ≤ L ∧ ∀ k : ℕ,
        M k ∈ Set.Icc L₀ (2 * L) ∧
          IsMinOn (crnModel F (M k) (X k)) Set.univ (X (k + 1)) ∧
          F (X (k + 1)) ≤ F (X k)) := rfl

/-- Logical characterization of `IsCRNTrajectory`. -/
@[simp, grind =]
theorem isCRNTrajectory_iff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L L₀ : ℝ) (X : ℕ → V) (M : ℕ → ℝ) :
    IsCRNTrajectory F L L₀ X M ↔
      0 < L₀ ∧ L₀ ≤ L ∧ ∀ k : ℕ,
        M k ∈ Set.Icc L₀ (2 * L) ∧
          IsMinOn (crnModel F (M k) (X k)) Set.univ (X (k + 1)) ∧
          F (X (k + 1)) ≤ F (X k) := Iff.rfl

private lemma crnModel_quad_le_neg_quarter_cube {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (M : ℝ) (X : V) {T : V} (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    ⟪matGrad F X, T - X⟫_ℝ + (1 / 2) * ⟪matHessian F X (T - X), T - X⟫_ℝ ≤
      -(M / 4) * ‖T - X‖ ^ 3 := by
  let B := subspaceVecBasis V
  have hB := subspaceVecBasis_spec V
  obtain ⟨z, hz, -⟩ := hB.existsUnique_coord (T - X)
  let zL : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := WithLp.toLp 2 z
  have hzL : B *ᵥ zL.ofLp = Matrix.vec ((T - X : V) : Matrix (Fin n) (Fin n) ℝ) := hz
  have hmin_z : IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M)
      Set.univ zL := (isMinOn_crnModel_iff_vec hB hF M X T hzL).mp hmin
  have hnorm : ‖T - X‖ = ‖zL‖ := hB.norm_sub_eq_norm_of_mulVec hzL
  have hmod : crnModel F M X T =
      vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M zL := by
    simpa only [add_sub_cancel X T] using crnModel_eq_vecCubicSubproblemObj hB hF M X hzL
  rw [crnModel_def, vecCubicSubproblemObj_def, hnorm] at hmod
  have hquad_eq : ⟪matGrad F X, T - X⟫_ℝ + (1 / 2) * ⟪matHessian F X (T - X), T - X⟫_ℝ =
      (crnVecGrad B F X).ofLp ⬝ᵥ zL.ofLp +
        (1 / 2) * (zL.ofLp ⬝ᵥ (crnVecHess B F X *ᵥ zL.ofLp)) := by linarith
  have h1 := vecCubicSubproblemObj_firstOrder_opt
    (crnVecGrad B F X) (crnVecHess B F X) (crnVecHess_isSymm B hF X) M hmin_z
  have h2 := vecCubicSubproblemObj_secondOrder_opt
    (crnVecGrad B F X) (crnVecHess B F X) (crnVecHess_isSymm B hF X) M hmin_z
  have hzz : zL.ofLp ⬝ᵥ zL.ofLp = ‖zL‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have h1_dot : ((crnVecGrad B F X).ofLp + crnVecHess B F X *ᵥ zL.ofLp +
      ((M / 2) * ‖zL‖) • zL.ofLp) ⬝ᵥ zL.ofLp = 0 := by rw [h1, zero_dotProduct]
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, hzz,
    dotProduct_comm (crnVecHess B F X *ᵥ zL.ofLp) zL.ofLp] at h1_dot
  have h2_dot := h2.dotProduct_mulVec_nonneg zL.ofLp
  rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, hzz] at h2_dot
  have hcube : ‖zL‖ * ‖zL‖ ^ 2 = ‖zL‖ ^ 3 := by ring
  rw [hquad_eq, hnorm]
  linarith

/-- At any global minimizer $T \in V$ of `crnModel F M X` ($F \in C^2(V)$), the cubic model value
satisfies $m_M(X; T) \leq -\frac{M}{12}\|T - X\|_F^3$. -/
theorem crnModel_min_le_neg_cube {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (M : ℝ) (X : V) {T : V}
    (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    crnModel F M X T ≤ -(M / 12) * ‖T - X‖ ^ 3 := by
  have hq := crnModel_quad_le_neg_quarter_cube hF M X hmin
  rw [crnModel_def]; linarith

/-- Per-step objective bound for the cubic-regularized subproblem: if $F \in C^2(V)$ has
$L$-Lipschitz Hessian and $T$ globally minimizes `crnModel F M X` over $V$, then
$F(T) \leq F(X) - \left(\frac{M}{4} - \frac{L}{6}\right)\|T - X\|_F^3$. -/
theorem crn_step_decrease {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (M : ℝ) (X : V) {T : V} (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    F T ≤ F X - (M / 4 - L / 6) * ‖T - X‖ ^ 3 := by
  have htaylor := (abs_le.mp (abs_sub_taylor_quad_le hF hLip X T)).2
  rw [norm_sub_rev X T] at htaylor
  linarith [crnModel_quad_le_neg_quarter_cube hF M X hmin]

/-- Whenever $M \geq \frac{2}{3} L$, any global minimizer $T$ of `crnModel F M X` satisfies
$F(T) \leq F(X)$. -/
theorem crn_step_le_of_two_mul_div_three_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L M : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hM : 2 * L / 3 ≤ M) (X : V) {T : V} (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    F T ≤ F X := by
  have hdec := crn_step_decrease hF hLip M X hmin
  have hnn : 0 ≤ (M / 4 - L / 6) * ‖T - X‖ ^ 3 :=
    mul_nonneg (by linarith) (pow_nonneg (norm_nonneg _) 3)
  linarith

/-- Whenever $M \geq L$, any global minimizer $T$ of `crnModel F M X` satisfies both the
cubic-model upper bound $F(T) \leq F(X) + m_M(X; T)$ and the explicit cubic decrease
$F(T) - F(X) \leq -\frac{L}{12}\|T - X\|_F^3$. -/
theorem crn_step_decrease_of_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L M : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hLM : L ≤ M) (X : V) {T : V} (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    F T ≤ F X + crnModel F M X T ∧ F T - F X ≤ -(L / 12) * ‖T - X‖ ^ 3 := by
  have htaylor := (abs_le.mp (abs_sub_taylor_quad_le hF hLip X T)).2
  rw [norm_sub_rev X T] at htaylor
  have hcube_nn : 0 ≤ ‖T - X‖ ^ 3 := pow_nonneg (norm_nonneg _) 3
  have hLM_cube : (L / 6) * ‖T - X‖ ^ 3 ≤ (M / 6) * ‖T - X‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hcube_nn
  have hLM_dec : (L / 12) * ‖T - X‖ ^ 3 ≤ (M / 4 - L / 6) * ‖T - X‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (by linarith) hcube_nn
  refine ⟨by rw [crnModel_def]; linarith, ?_⟩
  linarith [crn_step_decrease hF hLip M X hmin]

/-- Global existence of a cubic-regularized Newton trajectory from any initial matrix $X_0 \in V$
for any $F \in C^2(V)$ with $L$-Lipschitz Hessian and any $L_0 \in (0, L]$, with conservative
regularization parameters $M_k \in [L, 2L]$. -/
theorem exists_crnTrajectory {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hL₀_pos : 0 < L₀) (hL₀_le : L₀ ≤ L) (X₀ : V) :
    ∃ (X : ℕ → V) (M : ℕ → ℝ),
      X 0 = X₀ ∧ (∀ k : ℕ, M k ∈ Set.Icc L (2 * L)) ∧ IsCRNTrajectory F L L₀ X M := by
  classical
  have hL_pos : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  let nextStep (Y : V) : V := Classical.choose (exists_crnNextSubproblem_min hF hL_pos Y)
  have hnext_min (Y : V) : IsMinOn (crnModel F L Y) Set.univ (nextStep Y) :=
    Classical.choose_spec (exists_crnNextSubproblem_min hF hL_pos Y)
  let X : ℕ → V := fun k ↦ Nat.rec X₀ (fun _ Y ↦ nextStep Y) k
  refine ⟨X, fun _ ↦ L, rfl, fun _ ↦ ⟨le_rfl, by linarith⟩, ?_⟩
  rw [isCRNTrajectory_iff]
  refine ⟨hL₀_pos, hL₀_le, fun k ↦ ⟨⟨hL₀_le, by linarith⟩, hnext_min (X k), ?_⟩⟩
  exact crn_step_le_of_two_mul_div_three_le hF hLip (by linarith) (X k) (hnext_min (X k))

/-! ### $2 \times 2$ Symmetric Calculus Helpers and Monotone-Step Counterexample -/

private def symm2E00 : symmSubmodule 2 :=
  ⟨Matrix.single 0 0 1, mem_symmSubmodule_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private lemma inner_symm2E00 (X : symmSubmodule 2) :
    ⟪symm2E00, X⟫_ℝ = (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
  rw [submodule_inner_eq_trace, Matrix.trace_fin_two]
  simp [symm2E00, Matrix.mul_apply, Fin.sum_univ_two]

private lemma norm_symm2E00 : ‖symm2E00‖ = 1 := by
  have hsq : ‖symm2E00‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_symm2E00]; simp [symm2E00]
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg symm2E00])

private lemma norm_sq_symm2 (X : symmSubmodule 2) :
    ‖X‖ ^ 2 = (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
      (X : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2 +
      (X : Matrix (Fin 2) (Fin 2) ℝ) 1 0 ^ 2 +
      (X : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, submodule_inner_eq_trace, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]; ring

private lemma abs_entry00_le_norm_symm2 (X : symmSubmodule 2) :
    |(X : Matrix (Fin 2) (Fin 2) ℝ) 0 0| ≤ ‖X‖ := by
  have hsq : (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 ≤ ‖X‖ ^ 2 := by
    rw [norm_sq_symm2]
    nlinarith [sq_nonneg ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 1),
      sq_nonneg ((X : Matrix (Fin 2) (Fin 2) ℝ) 1 0),
      sq_nonneg ((X : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg X))

private lemma abs_cos_sub_cos_le (s t : ℝ) : |Real.cos s - Real.cos t| ≤ |s - t| := by
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.cos) (C := 1) (x := t) (y := s)
    (fun x _ ↦ (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs, abs_neg] using Real.abs_sin_le_one x)
    trivial trivial
  simpa only [Real.norm_eq_abs, one_mul] using h

private lemma symm2_perturbed_quad_calculus {f f' f'' : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hf' : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hf'' : ∀ t : ℝ, HasDerivAt f' (f'' t) t)
    (hlip : ∀ s t : ℝ, |f'' s - f'' t| ≤ |s - t|) :
    let Φ : symmSubmodule 2 → ℝ := fun X ↦
      f ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) + (1 / 2) * ‖X‖ ^ 2
    ContDiff ℝ 2 Φ ∧
      (∀ X : symmSubmodule 2,
        matGrad Φ X = f' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + X) ∧
      (∀ X H : symmSubmodule 2,
        matHessian Φ X H =
          (f'' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
            (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + H) ∧
      HasLipschitzHessian Φ 1 := by
  intro Φ
  have hΦ_eq : Φ = fun X : symmSubmodule 2 ↦ f ⟪symm2E00, X⟫_ℝ + (1 / 2) * ‖X‖ ^ 2 := by
    ext X; simp only [Φ, inner_symm2E00]
  have hcont : ContDiff ℝ 2 Φ := by
    rw [hΦ_eq]
    exact (hf.comp (innerSL ℝ symm2E00).contDiff).add
      (contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (E := symmSubmodule 2)).norm_sq ℝ))
  have hgrad : ∀ X : symmSubmodule 2,
      matGrad Φ X = f' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + X := by
    intro X; rw [matGrad_def, hΦ_eq]
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd1 : HasFDerivAt (fun Z : symmSubmodule 2 ↦ f ⟪symm2E00, Z⟫_ℝ)
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' ⟪symm2E00, X⟫_ℝ)).comp
          (innerSL ℝ symm2E00)) X :=
      (hf' ⟪symm2E00, X⟫_ℝ).hasFDerivAt.comp X (innerSL ℝ symm2E00).hasFDerivAt
    have hd2 : HasFDerivAt (fun Z : symmSubmodule 2 ↦ (1 / 2 : ℝ) * ‖Z‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ X).comp
          (ContinuousLinearMap.id ℝ (symmSubmodule 2)))) X :=
      (hasFDerivAt_id X).norm_sq.const_mul (1 / 2 : ℝ)
    refine (hd1.add hd2).congr_fderiv ?_
    ext U
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self, smul_apply, ContinuousLinearMap.id_apply, two_smul, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
      real_inner_smul_left, inner_symm2E00]
    ring
  have hhess : ∀ X H : symmSubmodule 2,
      matHessian Φ X H = (f'' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
        (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + H := by
    intro X H; rw [matHessian_def]
    have hfun : (fun t : ℝ ↦ matGrad Φ (X + t • H)) =
        (((fun s : ℝ ↦ f' s • symm2E00) ∘ fun t : ℝ ↦
          (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + t * (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) +
          fun t : ℝ ↦ X + t • H) := by
      ext t; rw [hgrad (X + t • H)]; rfl
    rw [hfun]
    have hlin : HasDerivAt (fun t : ℝ ↦ (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        t * (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ((H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) 0 := by
      simpa only [zero_add, one_mul] using
        ((hasDerivAt_id' (0 : ℝ)).mul_const ((H : Matrix (Fin 2) (Fin 2) ℝ) 0 0)).const_add
          ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    have hdf_vec : HasDerivAt ((fun s : ℝ ↦ f' s • symm2E00) ∘ fun t : ℝ ↦
        (X : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + t * (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
        ((f'' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
          (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00) 0 :=
      (((hf'' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0)).smul_const symm2E00).scomp_of_eq
        (0 : ℝ) hlin (by ring)).congr_deriv (by rw [smul_smul, mul_comm])
    have hdX : HasDerivAt (fun t : ℝ ↦ X + t • H) H 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add X
    exact (hdf_vec.add hdX).deriv
  have hLip : HasLipschitzHessian Φ 1 := by
    rw [hasLipschitzHessian_iff]
    refine ⟨one_pos, fun X Y ↦ ?_⟩
    let c : ℝ := f'' ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) -
      f'' ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0)
    let L_op : symmSubmodule 2 →L[ℝ] symmSubmodule 2 :=
      c • (innerSL ℝ symm2E00).smulRight symm2E00
    have hbilin : (fun H₁ H₂ : symmSubmodule 2 ↦
        matDirDeriv2 Φ X H₁ H₂ - matDirDeriv2 Φ Y H₁ H₂) = fun H₁ H₂ ↦ ⟪L_op H₁, H₂⟫_ℝ := by
      ext H₁ H₂
      rw [matDirDeriv2_def, matDirDeriv2_def, hhess X H₁, hhess Y H₁,
        inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [L_op, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, real_inner_smul_left, inner_symm2E00, c]
      ring
    rw [hbilin, bilinSphereNorm_inner_clm, one_mul]
    refine L_op.opNorm_le_bound (norm_nonneg _) fun H ↦ ?_
    simp only [L_op, smul_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_symm2E00]
    rw [norm_smul, norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    have hc_le : |c| ≤ ‖X - Y‖ :=
      (hlip _ _).trans (abs_entry00_le_norm_symm2 (X - Y))
    exact mul_le_mul hc_le (abs_entry00_le_norm_symm2 H) (abs_nonneg _) (norm_nonneg _)
  exact ⟨hcont, hgrad, hhess, hLip⟩

/-- Counterexample on $\mathcal{S}^{2 \times 2}$ (`symmSubmodule 2`): for
$F(X) = \cos(X_{00}) + \frac{1}{2}(X_{01}^2 + X_{10}^2 + X_{11}^2)$, $F$ is $C^2$, has
$1$-Lipschitz Hessian, and is bounded below by $-1$, while with $L_0 = 2 / \pi^2 \in (0, 1]$,
$M_k = L_0$, and $X_k$ alternating between $\mathrm{Diag}(\pi / 2, 0)$ and
$\mathrm{Diag}(3\pi / 2, 0)$, $(X_k, M_k)$ satisfies `IsCRNTrajectory F 1 L₀ X M` yet
$\|\nabla F(X_k)\|_F = 1$ for all $k \in \mathbb{N}$ (so no iterate is second-order
$\epsilon$-stationary for any $\epsilon < 1$). -/
theorem alg_crn_monotone_step_counterexample :
    let F : symmSubmodule 2 → ℝ := fun X ↦
      Real.cos ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0) +
        (1 / 2) * (((X : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 +
          ((X : Matrix (Fin 2) (Fin 2) ℝ) 1 0) ^ 2 +
          ((X : Matrix (Fin 2) (Fin 2) ℝ) 1 1) ^ 2)
    let e₀₀ : symmSubmodule 2 := ⟨Matrix.single 0 0 1, mem_symmSubmodule_iff.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    let L₀ : ℝ := 2 / Real.pi ^ 2
    let X : ℕ → symmSubmodule 2 := fun k ↦
      if k % 2 = 0 then (Real.pi / 2) • e₀₀ else (3 * Real.pi / 2) • e₀₀
    let M : ℕ → ℝ := fun _ ↦ L₀
    ContDiff ℝ 2 F ∧
      HasLipschitzHessian F 1 ∧
      (∀ Y : symmSubmodule 2, -1 ≤ F Y) ∧
      IsCRNTrajectory F 1 L₀ X M ∧
      (∀ k : ℕ, ‖matGrad F (X k)‖ = 1) ∧
      (∀ ε : ℝ, ε < 1 → ∀ k : ℕ, ¬ IsSecondOrderStationary F ε (X k)) := by
  intro F e₀₀ L₀ X M
  have he₀₀ : e₀₀ = symm2E00 := rfl
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 / 2) * t ^ 2
  let f' : ℝ → ℝ := fun t ↦ -Real.sin t - t
  let f'' : ℝ → ℝ := fun t ↦ -Real.cos t - 1
  have hf_cont : ContDiff ℝ 2 f :=
    Real.contDiff_cos.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hf' : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) t t := by
      convert (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ) using 1; ring
    exact (Real.hasDerivAt_cos t).fun_sub hd2
  have hf'' : ∀ t : ℝ, HasDerivAt f' (f'' t) t := fun t ↦
    (Real.hasDerivAt_sin t).neg.fun_sub (hasDerivAt_id' t)
  have hlip_f'' : ∀ s t : ℝ, |f'' s - f'' t| ≤ |s - t| := fun s t ↦ by
    have heq : f'' s - f'' t = Real.cos t - Real.cos s := by dsimp [f'']; ring
    rw [heq, abs_sub_comm]; exact abs_cos_sub_cos_le s t
  let Φ : symmSubmodule 2 → ℝ := fun Y ↦
    f ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0) + (1 / 2) * ‖Y‖ ^ 2
  have hcalc : ContDiff ℝ 2 Φ ∧
      (∀ Y, matGrad Φ Y = f' ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + Y) ∧
      (∀ Y H, matHessian Φ Y H = (f'' ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0) *
        (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + H) ∧
      HasLipschitzHessian Φ 1 :=
    symm2_perturbed_quad_calculus hf_cont hf' hf'' hlip_f''
  have hF_eq : F = Φ := by
    ext Y; dsimp only [F, Φ, f]; rw [norm_sq_symm2 Y]; ring
  rw [hF_eq]
  rcases hcalc with ⟨hF_cont, hF_grad, hF_hess, hF_lip⟩
  have hF_bdd : ∀ Y : symmSubmodule 2, -1 ≤ Φ Y := fun Y ↦ by
    dsimp only [Φ, f]; rw [norm_sq_symm2 Y]
    nlinarith [Real.neg_one_le_cos ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
      sq_nonneg ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 1),
      sq_nonneg ((Y : Matrix (Fin 2) (Fin 2) ℝ) 1 0),
      sq_nonneg ((Y : Matrix (Fin 2) (Fin 2) ℝ) 1 1)]
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  have hL₀_pos : 0 < L₀ := div_pos two_pos hpi_sq_pos
  have hL₀_le : L₀ ≤ 1 := by dsimp only [L₀]; rw [div_le_one hpi_sq_pos]; nlinarith
  let X₀ : symmSubmodule 2 := (Real.pi / 2) • symm2E00
  let X₁ : symmSubmodule 2 := (3 * Real.pi / 2) • symm2E00
  have hX₀_00 : (X₀ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.pi / 2 := by simp [X₀, symm2E00]
  have hX₁_00 : (X₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 3 * Real.pi / 2 := by simp [X₁, symm2E00]
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hcos_3pi2 : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hgrad_X₀ : matGrad Φ X₀ = -symm2E00 := by
    rw [hF_grad X₀, hX₀_00]; dsimp only [f', X₀]; rw [Real.sin_pi_div_two]; module
  have hgrad_X₁ : matGrad Φ X₁ = symm2E00 := by
    rw [hF_grad X₁, hX₁_00]; dsimp only [f', X₁]; rw [hsin_3pi2]; module
  have hhess_X₀ : ∀ H : symmSubmodule 2,
      ⟪matHessian Φ X₀ H, H⟫_ℝ = ‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 := fun H ↦ by
    rw [hF_hess X₀ H, hX₀_00]; dsimp only [f'']
    rw [Real.cos_pi_div_two, inner_add_left, real_inner_smul_left, inner_symm2E00,
      real_inner_self_eq_norm_sq]; ring
  have hhess_X₁ : ∀ H : symmSubmodule 2,
      ⟪matHessian Φ X₁ H, H⟫_ℝ = ‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 := fun H ↦ by
    rw [hF_hess X₁ H, hX₁_00]; dsimp only [f'']
    rw [hcos_3pi2, inner_add_left, real_inner_smul_left, inner_symm2E00,
      real_inner_self_eq_norm_sq]; ring
  have hval_X₀ : Φ X₀ = 0 := by
    dsimp only [Φ, f]
    rw [hX₀_00, norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, sq_abs, Real.cos_pi_div_two]
    ring
  have hval_X₁ : Φ X₁ = 0 := by
    dsimp only [Φ, f]
    rw [hX₁_00, norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, sq_abs, hcos_3pi2]; ring
  have hcubic_id : ∀ r : ℝ,
      -r + (L₀ / 6) * r ^ 3 - (-(2 * Real.pi / 3)) =
        (1 / (3 * Real.pi ^ 2)) * (r - Real.pi) ^ 2 * (r + 2 * Real.pi) := fun r ↦ by
    dsimp only [L₀]; field_simp [hpi_pos.ne']; ring
  have hmin_01 : IsMinOn (crnModel Φ L₀ X₀) Set.univ X₁ := by
    rw [isMinOn_univ_iff]; intro Y
    let H : symmSubmodule 2 := Y - X₀
    have hsub10 : X₁ - X₀ = Real.pi • symm2E00 := by
      dsimp only [X₀, X₁]; rw [← sub_smul]; congr 1; ring
    have hnorm10 : ‖X₁ - X₀‖ = Real.pi := by
      rw [hsub10, norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, abs_of_pos hpi_pos]
    have h10_00 : ((X₁ - X₀ : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = Real.pi := by
      rw [hsub10]; simp [symm2E00]
    have hmod_X₁ : crnModel Φ L₀ X₀ X₁ = -(2 * Real.pi / 3) := by
      rw [crnModel_def, hgrad_X₀, hhess_X₀ (X₁ - X₀), inner_neg_left, inner_symm2E00,
        h10_00, hnorm10]
      linarith [hcubic_id Real.pi]
    have hmod_Y : crnModel Φ L₀ X₀ Y - (-(2 * Real.pi / 3)) =
        (‖H‖ - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) +
          (1 / 2) * (‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2) +
          (1 / (3 * Real.pi ^ 2)) * (‖H‖ - Real.pi) ^ 2 * (‖H‖ + 2 * Real.pi) := by
      rw [crnModel_def, hgrad_X₀, hhess_X₀ H, inner_neg_left, inner_symm2E00]
      change -(H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (1 / 2) * (‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2) +
        (L₀ / 6) * ‖H‖ ^ 3 - (-(2 * Real.pi / 3)) = _
      linarith [hcubic_id ‖H‖]
    have hH_le : (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≤ ‖H‖ :=
      (le_abs_self _).trans (abs_entry00_le_norm_symm2 H)
    have hH_sq : 0 ≤ ‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 := by
      linarith [sq_le_sq.mpr ((abs_entry00_le_norm_symm2 H).trans_eq (abs_norm H).symm)]
    have hcub_nn : 0 ≤ (1 / (3 * Real.pi ^ 2)) * (‖H‖ - Real.pi) ^ 2 * (‖H‖ + 2 * Real.pi) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith [norm_nonneg H])
    rw [hmod_X₁]; linarith
  have hmin_10 : IsMinOn (crnModel Φ L₀ X₁) Set.univ X₀ := by
    rw [isMinOn_univ_iff]; intro Y
    let H : symmSubmodule 2 := Y - X₁
    have hsub01 : X₀ - X₁ = (-Real.pi) • symm2E00 := by
      dsimp only [X₀, X₁]; rw [← sub_smul]; congr 1; ring
    have hnorm01 : ‖X₀ - X₁‖ = Real.pi := by
      rw [hsub01, norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos hpi_pos]
    have h01_00 : ((X₀ - X₁ : symmSubmodule 2) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -Real.pi := by
      rw [hsub01]; simp [symm2E00]
    have hmod_X₀ : crnModel Φ L₀ X₁ X₀ = -(2 * Real.pi / 3) := by
      rw [crnModel_def, hgrad_X₁, hhess_X₁ (X₀ - X₁), inner_symm2E00, h01_00, hnorm01]
      linarith [hcubic_id Real.pi]
    have hmod_Y : crnModel Φ L₀ X₁ Y - (-(2 * Real.pi / 3)) =
        (‖H‖ + (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) +
          (1 / 2) * (‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2) +
          (1 / (3 * Real.pi ^ 2)) * (‖H‖ - Real.pi) ^ 2 * (‖H‖ + 2 * Real.pi) := by
      rw [crnModel_def, hgrad_X₁, hhess_X₁ H, inner_symm2E00]
      change (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 +
        (1 / 2) * (‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2) +
        (L₀ / 6) * ‖H‖ ^ 3 - (-(2 * Real.pi / 3)) = _
      linarith [hcubic_id ‖H‖]
    have hH_ge : -(‖H‖) ≤ (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 :=
      neg_le_of_abs_le (abs_entry00_le_norm_symm2 H)
    have hH_sq : 0 ≤ ‖H‖ ^ 2 - (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 := by
      linarith [sq_le_sq.mpr ((abs_entry00_le_norm_symm2 H).trans_eq (abs_norm H).symm)]
    have hcub_nn : 0 ≤ (1 / (3 * Real.pi ^ 2)) * (‖H‖ - Real.pi) ^ 2 * (‖H‖ + 2 * Real.pi) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by linarith [norm_nonneg H])
    rw [hmod_X₀]; linarith
  have hX_alt : ∀ k : ℕ, X k = if k % 2 = 0 then X₀ else X₁ := fun _ ↦ rfl
  have hTraj : IsCRNTrajectory Φ 1 L₀ X M := by
    rw [isCRNTrajectory_iff]
    refine ⟨hL₀_pos, hL₀_le, fun k ↦ ⟨⟨le_rfl, by linarith⟩, ?_, ?_⟩⟩
    · rw [hX_alt k, hX_alt (k + 1)]
      by_cases hk : k % 2 = 0
      · have hk1 : (k + 1) % 2 ≠ 0 := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hk1]
        exact hmin_01
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
          ite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
        exact hmin_10
    · rw [hX_alt k, hX_alt (k + 1)]
      split_ifs <;> linarith [hval_X₀, hval_X₁]
  have hgrad_norm : ∀ k : ℕ, ‖matGrad Φ (X k)‖ = 1 := fun k ↦ by
    rw [hX_alt k]
    split_ifs
    · rw [hgrad_X₀, norm_neg, norm_symm2E00]
    · rw [hgrad_X₁, norm_symm2E00]
  refine ⟨hF_cont, hF_lip, hF_bdd, hTraj, hgrad_norm, fun ε hε k hstat ↦ ?_⟩
  rw [isSecondOrderStationary_iff, hgrad_norm k] at hstat
  linarith [hstat.2.1]

/-! ### Global $\mathcal{O}(\epsilon^{-3/2})$ Convergence to Second-Order Stationary Points -/

private lemma sum_step_cube_le_of_step_bound {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {F_star c : ℝ} (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V}
    (hstep : ∀ k : ℕ, (c / 12) * ‖X (k + 1) - X k‖ ^ 3 ≤ F (X k) - F (X (k + 1))) (K : ℕ) :
    (c / 12) * ∑ k ∈ Finset.range K, ‖X (k + 1) - X k‖ ^ 3 ≤ F (X 0) - F_star := by
  have htel : ∑ k ∈ Finset.range K, (F (X k) - F (X (k + 1))) = F (X 0) - F (X K) := by
    induction K with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : (c / 12) * ∑ k ∈ Finset.range K, ‖X (k + 1) - X k‖ ^ 3 ≤
      ∑ k ∈ Finset.range K, (F (X k) - F (X (k + 1))) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hstep k
  linarith [hBdd (X K)]

/-- Finite-horizon telescoping bound under conservative regularization $M_k \geq L$:
$\frac{L}{12} \sum_{k=0}^{K-1} \|X_{k+1} - X_k\|_F^3 \leq F(X_0) - F^*$. -/
theorem crn_sum_step_cube_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) (K : ℕ) :
    (L / 12) * ∑ k ∈ Finset.range K, ‖X (k + 1) - X k‖ ^ 3 ≤ F (X 0) - F_star := by
  refine sum_step_cube_le_of_step_bound hBdd (fun k ↦ ?_) K
  have hmin := ((isCRNTrajectory_iff F L L₀ X M).mp hTraj).2.2 k |>.2.1
  linarith [(crn_step_decrease_of_le hF hLip (hM k) (X k) hmin).2]

/-- Summability of $(\|X_{k+1} - X_k\|_F^3)_{k \in \mathbb{N}}$ under $M_k \geq L$. -/
theorem crn_summable_step_cube {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) :
    Summable (fun k : ℕ ↦ ‖X (k + 1) - X k‖ ^ 3) := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  refine summable_of_sum_range_le (c := 12 * (F (X 0) - F_star) / L)
    (fun k ↦ pow_nonneg (norm_nonneg _) 3) fun K ↦ ?_
  rw [le_div_iff₀ hL]
  linarith [crn_sum_step_cube_le hF hLip hBdd hTraj hM K]

/-- Infinite-series step-cube bound
$\sum_{k=0}^\infty \|X_{k+1} - X_k\|_F^3 \leq \frac{12 (F(X_0) - F^*)}{L}$ under $M_k \geq L$. -/
theorem crn_tsum_step_cube_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) :
    (∑' k : ℕ, ‖X (k + 1) - X k‖ ^ 3) ≤ 12 * (F (X 0) - F_star) / L := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  refine (crn_summable_step_cube hF hLip hBdd hTraj hM).tsum_le_of_sum_range_le fun K ↦ ?_
  rw [le_div_iff₀ hL]
  linarith [crn_sum_step_cube_le hF hLip hBdd hTraj hM K]

private lemma subspacePotential_nonneg {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L M : ℝ) (Y : V) : 0 ≤ subspacePotential F L M Y := by
  rw [subspacePotential_def]; exact (Real.sqrt_nonneg _).trans (le_max_left _ _)

private lemma three_quarters_mul_subspacePotential_le {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) {L : ℝ} (hL : 0 < L) (Y : V) :
    (3 / 4) * subspacePotential F L L Y ≤ subspacePotential F L (2 * L) Y := by
  rw [subspacePotential_def, subspacePotential_def, mul_max_of_nonneg _ _ (by norm_num)]
  have hc1 : (3 / 4 : ℝ) ^ 2 * (2 / (L + L)) = (9 / 16) / L := by field_simp [hL.ne']; ring
  have hc2 : (2 / (L + 2 * L)) = (2 / 3) / L := by field_simp [hL.ne']; ring
  have hc3 : (3 / 4 : ℝ) * (2 / (2 * L + L)) = 2 / (2 * L + 2 * L) := by
    field_simp [hL.ne']; ring
  refine max_le ?_ ?_
  · refine le_trans ?_ (le_max_left _ _)
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [← mul_assoc, hc1, hc2]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by norm_num) hL.le) (norm_nonneg _)
  · refine le_trans ?_ (le_max_right _ _)
    rw [← mul_assoc, hc3]

private lemma subspacePotential_two_mul_le_of_le {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (F : V → ℝ) {L M : ℝ}
    (hL : 0 < L) (hM_pos : 0 < M) (hM_le : M ≤ 2 * L) (Y : V) :
    subspacePotential F L (2 * L) Y ≤ subspacePotential F L M Y := by
  have hpot_nn := subspacePotential_nonneg F L M Y
  rw [subspacePotential_def]
  refine max_le ?_ ?_
  · rw [subspacePotential_def]
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_max_left _ _)
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left two_pos.le (by linarith) (by linarith)) (norm_nonneg _)
  · let s : ℝ := sSup {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F Y H, H⟫_ℝ}
    by_cases hs : 0 ≤ s
    · rw [subspacePotential_def]
      refine le_trans ?_ (le_max_right _ _)
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left two_pos.le (by linarith) (by linarith)) hs
    · push Not at hs
      have hneg : (2 / (2 * L + 2 * L)) * s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg two_pos.le (by linarith)) hs.le
      exact hneg.trans hpot_nn

/-- Vectorized potential-function step chain along any CRN trajectory (`[NeZero d]`):
$\frac{3}{4}\mu_L(X_{k+1}) \leq \mu_{2L}(X_{k+1}) \leq \mu_{M_k}(X_{k+1})
\leq \|X_{k+1} - X_k\|_F$. -/
theorem crnPotential_step_chain {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} {L L₀ : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    {X : ℕ → V} {M : ℕ → ℝ} (hTraj : IsCRNTrajectory F L L₀ X M) (k : ℕ) :
    (3 / 4) * crnPotential B hF L L (X (k + 1)) ≤ crnPotential B hF L (2 * L) (X (k + 1)) ∧
      crnPotential B hF L (2 * L) (X (k + 1)) ≤ crnPotential B hF L (M k) (X (k + 1)) ∧
      crnPotential B hF L (M k) (X (k + 1)) ≤ ‖X (k + 1) - X k‖ := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  rcases (isCRNTrajectory_iff F L L₀ X M).mp hTraj with ⟨hL₀_pos, _, hk⟩
  rcases hk k with ⟨hMk_mem, hmin_k, _⟩
  have hMk_pos : 0 < M k := hL₀_pos.trans_le hMk_mem.1
  simp_rw [← subspacePotential_eq_crnPotential hB hF]
  exact ⟨three_quarters_mul_subspacePotential_le F hL (X (k + 1)),
    subspacePotential_two_mul_le_of_le F hL hMk_pos hMk_mem.2 (X (k + 1)),
    subspacePotential_le_norm_of_crnModel_min hF hLip hMk_pos (X k) hmin_k⟩

/-- Subspace-intrinsic potential-function step chain along any CRN trajectory (valid on all $V$,
including zero-dimensional subspaces):
$\frac{3}{4}\mu_L^{\mathrm{int}}(X_{k+1}) \leq \mu_{2L}^{\mathrm{int}}(X_{k+1}) \leq
\mu_{M_k}^{\mathrm{int}}(X_{k+1}) \leq \|X_{k+1} - X_k\|_F$. -/
theorem subspacePotential_step_chain {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    {X : ℕ → V} {M : ℕ → ℝ} (hTraj : IsCRNTrajectory F L L₀ X M) (k : ℕ) :
    (3 / 4) * subspacePotential F L L (X (k + 1)) ≤ subspacePotential F L (2 * L) (X (k + 1)) ∧
      subspacePotential F L (2 * L) (X (k + 1)) ≤ subspacePotential F L (M k) (X (k + 1)) ∧
      subspacePotential F L (M k) (X (k + 1)) ≤ ‖X (k + 1) - X k‖ := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  rcases (isCRNTrajectory_iff F L L₀ X M).mp hTraj with ⟨hL₀_pos, _, hk⟩
  rcases hk k with ⟨hMk_mem, hmin_k, _⟩
  have hMk_pos : 0 < M k := hL₀_pos.trans_le hMk_mem.1
  exact ⟨three_quarters_mul_subspacePotential_le F hL (X (k + 1)),
    subspacePotential_two_mul_le_of_le F hL hMk_pos hMk_mem.2 (X (k + 1)),
    subspacePotential_le_norm_of_crnModel_min hF hLip hMk_pos (X k) hmin_k⟩

private lemma tendsto_zero_of_summable_cube {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hsum : Summable (fun k : ℕ ↦ u k ^ 3)) : Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (ε ^ 3) (pow_pos hε 3)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk3 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (hu k) 3)] at hk3
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu k)]
  exact lt_of_pow_lt_pow_left₀ 3 hε.le hk3

/-- Asymptotic vanishing $\lim_{k \to \infty} \mu_L^{\mathrm{int}}(X_{k+1}) = 0$ under
conservative regularization $M_k \geq L$. -/
theorem tendsto_subspacePotential_zero {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) :
    Tendsto (fun k : ℕ ↦ subspacePotential F L L (X (k + 1))) atTop (𝓝 0) := by
  have hstep0 := tendsto_zero_of_summable_cube (fun k ↦ norm_nonneg (X (k + 1) - X k))
    (crn_summable_step_cube hF hLip hBdd hTraj hM)
  have hmul0 : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) * ‖X (k + 1) - X k‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using hstep0.const_mul (4 / 3 : ℝ)
  refine squeeze_zero (fun k ↦ subspacePotential_nonneg F L L (X (k + 1))) (fun k ↦ ?_) hmul0
  have hch := subspacePotential_step_chain hF hLip hTraj k
  linarith [hch.1, hch.2.1, hch.2.2]

/-- Asymptotic vanishing $\lim_{k \to \infty} \mu_L(X_{k+1}) = 0$ under conservative
regularization $M_k \geq L$ (`[NeZero d]`). -/
theorem tendsto_crnPotential_zero {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} {L L₀ F_star : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) :
    Tendsto (fun k : ℕ ↦ crnPotential B hF L L (X (k + 1))) atTop (𝓝 0) := by
  simp_rw [← subspacePotential_eq_crnPotential hB hF]
  exact tendsto_subspacePotential_zero hF hLip hBdd hTraj hM

private lemma exists_min_subspacePotential_cube_le_of_step_bound {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} {L L₀ F_star c : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) (hc : 0 < c) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M)
    (hstep : ∀ k : ℕ, (c / 12) * ‖X (k + 1) - X k‖ ^ 3 ≤ F (X k) - F (X (k + 1)))
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      subspacePotential F L L (X k) ^ 3 ≤ (256 / 9) * (F (X 0) - F_star) / ((K : ℝ) * c) := by
  have hne : (Finset.Icc 1 K).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩⟩
  obtain ⟨k_min, hk_mem, hk_le⟩ :=
    Finset.exists_min_image (Finset.Icc 1 K) (fun j ↦ subspacePotential F L L (X j)) hne
  refine ⟨k_min, hk_mem, ?_⟩
  have hmu_nn := subspacePotential_nonneg F L L (X k_min)
  have hterm_le : ∀ j ∈ Finset.range K,
      ((3 / 4 : ℝ) * subspacePotential F L L (X k_min)) ^ 3 ≤ ‖X (j + 1) - X j‖ ^ 3 := by
    intro j hj
    have hj_mem : j + 1 ∈ Finset.Icc 1 K := by
      rw [Finset.mem_Icc]; rw [Finset.mem_range] at hj; omega
    have hch := subspacePotential_step_chain hF hLip hTraj j
    have hle_step : (3 / 4 : ℝ) * subspacePotential F L L (X k_min) ≤ ‖X (j + 1) - X j‖ := by
      linarith [hk_le (j + 1) hj_mem, hch.1, hch.2.1, hch.2.2]
    exact pow_le_pow_left₀ (mul_nonneg (by norm_num) hmu_nn) hle_step 3
  have hsum_low : (K : ℝ) * ((3 / 4 : ℝ) * subspacePotential F L L (X k_min)) ^ 3 ≤
      ∑ j ∈ Finset.range K, ‖X (j + 1) - X j‖ ^ 3 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum hterm_le
  have hsum_up := sum_step_cube_le_of_step_bound hBdd hstep K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (mul_pos hK_pos hc)]
  have hmul : (c / 12) * ((K : ℝ) * ((3 / 4 : ℝ) * subspacePotential F L L (X k_min)) ^ 3) ≤
      F (X 0) - F_star :=
    (mul_le_mul_of_nonneg_left hsum_low (by positivity)).trans hsum_up
  linarith

private lemma le_eight_thirds_rpow_of_cube_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcube : a ^ 3 ≤ (256 / 9) * b) :
    a ≤ (8 / 3) * ((3 / 2) * b) ^ ((1 : ℝ) / 3) := by
  have h32b : 0 ≤ (3 / 2) * b := mul_nonneg (by norm_num) hb
  let r : ℝ := (8 / 3) * ((3 / 2) * b) ^ ((1 : ℝ) / 3)
  have hr_nn : 0 ≤ r := mul_nonneg (by norm_num) (Real.rpow_nonneg h32b _)
  have hr_cube : r ^ 3 = (256 / 9) * b := by
    dsimp only [r]
    rw [mul_pow, ← Real.rpow_natCast (((3 / 2) * b) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul h32b]
    have h1 : ((1 : ℝ) / 3) * (3 : ℕ) = 1 := by norm_num
    rw [h1, Real.rpow_one]; ring
  exact (pow_le_pow_iff_left₀ ha hr_nn (by norm_num : 3 ≠ 0)).mp (hcube.trans_eq hr_cube.symm)

/-- Finite-horizon rate bound for `subspacePotential` under conservative regularization
$M_k \geq L$: for every $K \geq 1$,
$\min_{1 \leq k \leq K} \mu_L^{\mathrm{int}}(X_k) \leq
\frac{8}{3}\left(\frac{3}{2} \cdot \frac{F(X_0) - F^*}{K L}\right)^{1/3}$. -/
theorem exists_min_subspacePotential_le {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      subspacePotential F L L (X k) ≤
        (8 / 3) * ((3 / 2) * (F (X 0) - F_star) / ((K : ℝ) * L)) ^ ((1 : ℝ) / 3) := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  obtain ⟨k, hk_mem, hcube⟩ := exists_min_subspacePotential_cube_le_of_step_bound
    hF hLip hBdd hL hTraj (fun j ↦ by
      have hmin := ((isCRNTrajectory_iff F L L₀ X M).mp hTraj).2.2 j |>.2.1
      linarith [(crn_step_decrease_of_le hF hLip (hM j) (X j) hmin).2]) hK
  refine ⟨k, hk_mem, ?_⟩
  have hb_nn : 0 ≤ (F (X 0) - F_star) / ((K : ℝ) * L) :=
    div_nonneg (sub_nonneg.mpr (hBdd (X 0))) (mul_nonneg (Nat.cast_nonneg K) hL.le)
  have hcube' : subspacePotential F L L (X k) ^ 3 ≤
      (256 / 9) * ((F (X 0) - F_star) / ((K : ℝ) * L)) := by
    simpa only [mul_div_assoc] using hcube
  simpa only [mul_div_assoc] using
    le_eight_thirds_rpow_of_cube_le (subspacePotential_nonneg F L L (X k)) hb_nn hcube'

/-- Finite-horizon rate bound for `crnPotential` under conservative regularization $M_k \geq L$
(`[NeZero d]`): for every $K \geq 1$,
$\min_{1 \leq k \leq K} \mu_L(X_k) \leq
\frac{8}{3}\left(\frac{3}{2} \cdot \frac{F(X_0) - F^*}{K L}\right)^{1/3}$. -/
theorem exists_min_crnPotential_le {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} {L L₀ F_star : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc 1 K,
      crnPotential B hF L L (X k) ≤
        (8 / 3) * ((3 / 2) * (F (X 0) - F_star) / ((K : ℝ) * L)) ^ ((1 : ℝ) / 3) := by
  simp_rw [← subspacePotential_eq_crnPotential hB hF]
  exact exists_min_subspacePotential_le hF hLip hBdd hTraj hM hK

private lemma rpow_neg_three_halves_mul_sqrt_cube {ε : ℝ} (hε : 0 < ε) :
    ε ^ (-(3 : ℝ) / 2) * Real.sqrt ε ^ 3 = 1 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (ε ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hε.le,
    ← Real.rpow_add hε]
  have hexp : -(3 : ℝ) / 2 + 1 / 2 * (3 : ℕ) = 0 := by norm_num
  rw [hexp, Real.rpow_zero]

private lemma secondOrderStationary_of_potential_cube_le {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} {L F_star c ε : ℝ}
    (hF : ContDiff ℝ 2 F) (hL : 0 < L) (hc : 0 < c) (hε : 0 < ε) {X₀ Y : V}
    (hBdd0 : F_star ≤ F X₀) {K : ℕ} (hK : 1 ≤ K)
    (hK_thresh : ((L / c) * (F X₀ - F_star) *
      max ((256 / 9) * Real.sqrt L) (96 * L ^ 2)) * ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ))
    (hcube : subspacePotential F L L Y ^ 3 ≤ (256 / 9) * (F X₀ - F_star) / ((K : ℝ) * c)) :
    IsSecondOrderStationary F ε Y := by
  refine isSecondOrderStationary_of_subspacePotential_le hF hL hL hε Y ?_
  have hmu_nn := subspacePotential_nonneg F L L Y
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKc_pos : 0 < (K : ℝ) * c := mul_pos hK_pos hc
  let Δ : ℝ := F X₀ - F_star
  have hΔ_nn : 0 ≤ Δ := sub_nonneg.mpr hBdd0
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hsqrtε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  refine le_min ?_ ?_
  · have ht_nn : 0 ≤ Real.sqrt (2 * ε / (L + L)) := Real.sqrt_nonneg _
    refine (pow_le_pow_iff_left₀ hmu_nn ht_nn (by norm_num : 3 ≠ 0)).mp (hcube.trans ?_)
    rw [div_le_iff₀ hKc_pos]
    have ht_cube : Real.sqrt (2 * ε / (L + L)) ^ 3 = Real.sqrt ε ^ 3 / (L * Real.sqrt L) := by
      have hdiv : 2 * ε / (L + L) = ε / L := by field_simp [hL.ne']; ring
      have hL3 : Real.sqrt L ^ 3 = L * Real.sqrt L := by
        calc Real.sqrt L ^ 3 = Real.sqrt L ^ 2 * Real.sqrt L := by ring
          _ = L * Real.sqrt L := by rw [Real.sq_sqrt hL.le]
      rw [hdiv, Real.sqrt_div hε.le, div_pow, hL3]
    have hK1 : ((L / c) * Δ * ((256 / 9) * Real.sqrt L)) * ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ) := by
      refine le_trans ?_ hK_thresh
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg (div_pos hL hc).le hΔ_nn))
        (Real.rpow_nonneg hε.le _)
    have hmul := mul_le_mul_of_nonneg_right hK1
      (div_nonneg (pow_nonneg hsqrtε_pos.le 3) (mul_pos hL hsqrtL_pos).le)
    have hlhs : ((L / c) * Δ * ((256 / 9) * Real.sqrt L)) *
        ε ^ (-(3 : ℝ) / 2) * (Real.sqrt ε ^ 3 / (L * Real.sqrt L)) =
        ((256 / 9) * Δ / c) * (ε ^ (-(3 : ℝ) / 2) * Real.sqrt ε ^ 3) := by
      field_simp [hL.ne', hc.ne', hsqrtL_pos.ne']
    rw [hlhs, rpow_neg_three_halves_mul_sqrt_cube hε, mul_one] at hmul
    have hmul_c := mul_le_mul_of_nonneg_right hmul hc.le
    rw [div_mul_cancel₀ _ hc.ne'] at hmul_c
    rw [ht_cube]
    change (256 / 9) * Δ ≤ Real.sqrt ε ^ 3 / (L * Real.sqrt L) * ((K : ℝ) * c)
    linarith
  · have ht_nn : 0 ≤ 2 * Real.sqrt ε / (2 * L + L) :=
      div_nonneg (mul_nonneg two_pos.le hsqrtε_pos.le) (by linarith)
    refine (pow_le_pow_iff_left₀ hmu_nn ht_nn (by norm_num : 3 ≠ 0)).mp (hcube.trans ?_)
    rw [div_le_iff₀ hKc_pos]
    have ht_cube : (2 * Real.sqrt ε / (2 * L + L)) ^ 3 =
        (8 / (27 * L ^ 3)) * Real.sqrt ε ^ 3 := by field_simp [hL.ne']; ring
    have hK2 : ((L / c) * Δ * (96 * L ^ 2)) * ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ) := by
      refine le_trans ?_ hK_thresh
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (mul_nonneg (div_pos hL hc).le hΔ_nn))
        (Real.rpow_nonneg hε.le _)
    have hfac_nn : 0 ≤ (8 / (27 * L ^ 3)) * Real.sqrt ε ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hK2 hfac_nn
    have hlhs : ((L / c) * Δ * (96 * L ^ 2)) * ε ^ (-(3 : ℝ) / 2) *
        ((8 / (27 * L ^ 3)) * Real.sqrt ε ^ 3) =
        ((256 / 9) * Δ / c) * (ε ^ (-(3 : ℝ) / 2) * Real.sqrt ε ^ 3) := by
      field_simp [hL.ne', hc.ne']; ring
    rw [hlhs, rpow_neg_three_halves_mul_sqrt_cube hε, mul_one] at hmul
    have hmul_c := mul_le_mul_of_nonneg_right hmul hc.le
    rw [div_mul_cancel₀ _ hc.ne'] at hmul_c
    rw [ht_cube]
    change (256 / 9) * Δ ≤ (8 / (27 * L ^ 3)) * Real.sqrt ε ^ 3 * ((K : ℝ) * c)
    linarith

/-- Global $\mathcal{O}(\epsilon^{-3/2})$ convergence of the cubic-regularized Newton method under
conservative regularization $M_k \geq L$: if $F \in C^2(V)$ has $L$-Lipschitz Hessian and is
bounded below by $F^*$ on $V$, then for every $\epsilon > 0$ and every horizon $K \geq 1$ with
$K \geq (F(X_0) - F^*) \max\left(\frac{256}{9}\sqrt{L}, 96 L^2\right) \epsilon^{-3/2}$, some
iterate $X_k$ ($1 \leq k \leq K$) is a second-order $\epsilon$-stationary point. -/
theorem global_convergence_CRN {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star ε : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M) (hM : ∀ k : ℕ, L ≤ M k) (hε : 0 < ε)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_eps : (F (X 0) - F_star) * max ((256 / 9) * Real.sqrt L) (96 * L ^ 2) *
      ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ)) :
    ∃ k ∈ Finset.Icc 1 K, IsSecondOrderStationary F ε (X k) := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  obtain ⟨k, hk_mem, hcube⟩ := exists_min_subspacePotential_cube_le_of_step_bound
    hF hLip hBdd hL hTraj (fun j ↦ by
      have hmin := ((isCRNTrajectory_iff F L L₀ X M).mp hTraj).2.2 j |>.2.1
      linarith [(crn_step_decrease_of_le hF hLip (hM j) (X j) hmin).2]) hK
  refine ⟨k, hk_mem,
    secondOrderStationary_of_potential_cube_le hF hL hL hε (hBdd (X 0)) hK ?_ hcube⟩
  simpa only [div_self hL.ne', one_mul] using hK_eps

/-- Global $\mathcal{O}(\epsilon^{-3/2})$ convergence of the cubic-regularized Newton method for
arbitrary $L_0 \in (0, L]$ under Nesterov–Polyak cubic-model step acceptance
$F(X_{k+1}) \leq F(X_k) + m_{M_k}(X_k; X_{k+1})$. -/
theorem global_convergence_CRN_cubicModel {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L L₀ F_star ε : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hBdd : ∀ Y : V, F_star ≤ F Y) {X : ℕ → V} {M : ℕ → ℝ}
    (hTraj : IsCRNTrajectory F L L₀ X M)
    (hModel : ∀ k : ℕ, F (X (k + 1)) ≤ F (X k) + crnModel F (M k) (X k) (X (k + 1)))
    (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K)
    (hK_eps : ((L / L₀) * (F (X 0) - F_star) * max ((256 / 9) * Real.sqrt L) (96 * L ^ 2)) *
      ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ)) :
    ∃ k ∈ Finset.Icc 1 K, IsSecondOrderStationary F ε (X k) := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  rcases (isCRNTrajectory_iff F L L₀ X M).mp hTraj with ⟨hL₀_pos, _, hk_all⟩
  have hstep : ∀ j : ℕ, (L₀ / 12) * ‖X (j + 1) - X j‖ ^ 3 ≤ F (X j) - F (X (j + 1)) := by
    intro j
    rcases hk_all j with ⟨hMj_mem, hmin_j, _⟩
    have hmod := crnModel_min_le_neg_cube hF (M j) (X j) hmin_j
    have hL₀_le_Mj : (L₀ / 12) * ‖X (j + 1) - X j‖ ^ 3 ≤ (M j / 12) * ‖X (j + 1) - X j‖ ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith [hMj_mem.1]) (pow_nonneg (norm_nonneg _) 3)
    linarith [hModel j]
  obtain ⟨k, hk_mem, hcube⟩ := exists_min_subspacePotential_cube_le_of_step_bound
    hF hLip hBdd hL₀_pos hTraj hstep hK
  exact ⟨k, hk_mem,
    secondOrderStationary_of_potential_cube_le hF hL hL₀_pos hε (hBdd (X 0)) hK hK_eps hcube⟩

/-! ### Non-Degenerate Critical Points and Unconditional Local Quadratic Convergence -/

/-- Non-degenerate second-order critical point (strict local minimizer condition) $X^* \in V$:
$\nabla F(X^*) = 0$ and there exists $\delta > 0$ such that
$\langle \nabla^2 F(X^*)[H], H \rangle \geq \delta \|H\|_F^2$ for all $H \in V$. -/
def IsNonDegenerateCritPt {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X_star : V) : Prop :=
  matGrad F X_star = 0 ∧ ∃ δ > 0, ∀ H : V, δ * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ

/-- Unfolding identity for `IsNonDegenerateCritPt`. -/
theorem isNonDegenerateCritPt_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X_star : V) :
    IsNonDegenerateCritPt F X_star =
      (matGrad F X_star = 0 ∧ ∃ δ > 0, ∀ H : V, δ * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ) := rfl

/-- Logical characterization of `IsNonDegenerateCritPt`. -/
@[simp, grind =]
theorem isNonDegenerateCritPt_iff {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (X_star : V) :
    IsNonDegenerateCritPt F X_star ↔
      matGrad F X_star = 0 ∧ ∃ δ > 0, ∀ H : V, δ * ‖H‖ ^ 2 ≤ ⟪matHessian F X_star H, H⟫_ℝ :=
  Iff.rfl

/-- Every non-degenerate critical point $X^* \in V$ of a $C^2$ objective $F : V \to \mathbb{R}$ is
a local minimizer (`IsLocalMin F X_star`). -/
theorem IsNonDegenerateCritPt.isLocalMin {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {X_star : V} (hF : ContDiff ℝ 2 F) (hND : IsNonDegenerateCritPt F X_star) :
    IsLocalMin F X_star := by
  rcases (isNonDegenerateCritPt_iff F X_star).mp hND with ⟨hG0, δ, hδ_pos, hδ_hess⟩
  have hcont_H : Continuous (fderiv ℝ (matGrad F)) :=
    (contDiff_one_matGrad hF).continuous_fderiv one_ne_zero
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hcont_H.continuousAt
    (δ / 2) (half_pos hδ_pos)
  filter_upwards [Metric.ball_mem_nhds X_star hr_pos] with Y hY
  rw [Metric.mem_ball, dist_eq_norm] at hY
  let H : V := Y - X_star
  let g : ℝ → ℝ := fun t ↦ ⟪matGrad F (X_star + t • H), H⟫_ℝ
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪matHessian F (X_star + t • H) H, H⟫_ℝ t := by
    intro t
    have hd_line : HasDerivAt (fun s : ℝ ↦ X_star + s • H) H t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const H).const_add X_star
    have hd_grad : HasDerivAt (fun s : ℝ ↦ matGrad F (X_star + s • H))
        (matHessian F (X_star + t • H) H) t := by
      rw [matHessian_eq_fderiv_of_contDiff hF]
      exact (differentiableAt_matGrad_of_contDiff hF _).hasFDerivAt.comp_hasDerivAt t hd_line
    have hd_in := (innerSL ℝ H).hasFDerivAt.comp_hasDerivAt t hd_grad
    exact (hd_in.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      real_inner_comm H (matGrad F (X_star + s • H)))).congr_deriv
      (real_inner_comm (matHessian F (X_star + t • H) H) H)
  have hg_mono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Differentiable.continuous fun t ↦ (hg_deriv t).differentiableAt).continuousOn
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    have ht_dist : dist (X_star + t • H) X_star < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg H) ht.2.le).trans_lt hY
    have hop : ‖fderiv ℝ (matGrad F) (X_star + t • H) - fderiv ℝ (matGrad F) X_star‖ < δ / 2 := by
      simpa only [dist_eq_norm] using hr_ball ht_dist
    have hdiff_hess : |⟪matHessian F (X_star + t • H) H - matHessian F X_star H, H⟫_ℝ| ≤
        (δ / 2) * ‖H‖ ^ 2 := by
      calc |⟪matHessian F (X_star + t • H) H - matHessian F X_star H, H⟫_ℝ|
          ≤ ‖matHessian F (X_star + t • H) H - matHessian F X_star H‖ * ‖H‖ :=
            abs_real_inner_le_norm _ _
        _ = ‖(fderiv ℝ (matGrad F) (X_star + t • H) - fderiv ℝ (matGrad F) X_star) H‖ * ‖H‖ := by
            rw [matHessian_eq_fderiv_of_contDiff hF, matHessian_eq_fderiv_of_contDiff hF]; rfl
        _ ≤ ((δ / 2) * ‖H‖) * ‖H‖ :=
            mul_le_mul_of_nonneg_right
              (((fderiv ℝ (matGrad F) (X_star + t • H) -
                fderiv ℝ (matGrad F) X_star).le_opNorm H).trans
                (mul_le_mul_of_nonneg_right hop.le (norm_nonneg H))) (norm_nonneg H)
        _ = (δ / 2) * ‖H‖ ^ 2 := by ring
    have hsplit : ⟪matHessian F (X_star + t • H) H, H⟫_ℝ =
        ⟪matHessian F X_star H, H⟫_ℝ +
          ⟪matHessian F (X_star + t • H) H - matHessian F X_star H, H⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hsq_nn : 0 ≤ (δ / 2) * ‖H‖ ^ 2 := by positivity
    linarith [hδ_hess H, (abs_le.mp hdiff_hess).1]
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := fun t ht ↦ by
    have hg0 : g 0 = 0 := by simp [g, hG0]
    exact hg0 ▸ hg_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
  let φ : ℝ → ℝ := fun t ↦ F (X_star + t • H)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (g t) t := fun t ↦ by
    have hd_line : HasDerivAt (fun s : ℝ ↦ X_star + s • H) H t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const H).const_add X_star
    have hdiff : DifferentiableAt ℝ F (X_star + t • H) :=
      (hF.differentiable (by decide)) (X_star + t • H)
    rw [show g t = ⟪matGrad F (X_star + t • H), H⟫_ℝ from rfl, matGrad_def, inner_gradient_left]
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hd_line
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (Differentiable.continuous fun t ↦ (hφ_deriv t).differentiableAt).continuousOn
      (fun t _ ↦ (hφ_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hφ_deriv t).deriv]
    exact hg_nonneg t ⟨ht.1.le, ht.2.le⟩
  simpa only [φ, H, zero_smul, add_zero, one_smul, add_sub_cancel] using
    hφ_mono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- Vectorized Nesterov–Polyak local convergence measure (`[NeZero d]`):
$\delta(X) := \frac{L \|b_X\|_2}{\lambda_{\min}(A_X)^2}$. -/
def crnLocalDelta {n d : ℕ} [NeZero d] {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L : ℝ) (X : V) : ℝ :=
  L * ‖crnVecGrad B F X‖ /
    minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) ^ 2

/-- Unfolding identity for `crnLocalDelta`. -/
theorem crnLocalDelta_def {n d : ℕ} [NeZero d] {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L : ℝ) (X : V) :
    crnLocalDelta B hF L X =
      L * ‖crnVecGrad B F X‖ /
        minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) ^ 2 := rfl

/-- Vectorized local quadratic contraction of `crnLocalDelta`: if $\lambda_{\min}(A_X) > 0$,
$\delta_X = \mathrm{crnLocalDelta}\; B\; hF\; L\; X \leq \frac{1}{4}$, $M \in [L_0, 2L]$ with
$L_0 > 0$, and $T$ globally minimizes `crnModel F M X`, then
$\lambda_{\min}(A_T) \geq (1 - \delta_X)\lambda_{\min}(A_X) > 0$,
$\delta_T \leq \frac{8}{3}\delta_X^2$, and $\delta_T \leq \frac{1}{4}$. -/
theorem crnLocalDelta_step_quad {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} {L L₀ M : ℝ}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hL₀ : 0 < L₀) (hM : M ∈ Set.Icc L₀ (2 * L)) (X : V) {T : V}
    (hmin : IsMinOn (crnModel F M X) Set.univ T)
    (hpos : 0 < minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X))
    (hdelta : crnLocalDelta B hF L X ≤ 1 / 4) :
    (1 - crnLocalDelta B hF L X) *
        minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) ≤
        minSymmEigenvalue (crnVecHess B F T) (crnVecHess_isSymm B hF T) ∧
      0 < minSymmEigenvalue (crnVecHess B F T) (crnVecHess_isSymm B hF T) ∧
      crnLocalDelta B hF L T ≤ (8 / 3) * crnLocalDelta B hF L X ^ 2 ∧
      crnLocalDelta B hF L T ≤ 1 / 4 := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  have hM_pos : 0 < M := hL₀.trans_le hM.1
  let lamX := minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X)
  let lamT := minSymmEigenvalue (crnVecHess B F T) (crnVecHess_isSymm B hF T)
  let delX := crnLocalDelta B hF L X
  let bX_norm : ℝ := ‖crnVecGrad B F X‖
  have hdel_eq : delX = L * bX_norm / lamX ^ 2 := crnLocalDelta_def B hF L X
  have hdel_nn : 0 ≤ delX := by rw [hdel_eq]; positivity
  obtain ⟨z, hz, -⟩ := hB.existsUnique_coord (T - X)
  let zL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
  have hzL : B *ᵥ zL.ofLp = Matrix.vec ((T - X : V) : Matrix (Fin n) (Fin n) ℝ) := hz
  have hmin_z : IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M)
      Set.univ zL := (isMinOn_crnModel_iff_vec hB hF M X T hzL).mp hmin
  have hstep_le : ‖T - X‖ ≤ bX_norm / lamX := by
    rw [hB.norm_sub_eq_norm_of_mulVec hzL]
    exact norm_le_div_minSymmEigenvalue_of_vecCubicSubproblem_min
      (crnVecGrad B F X) (crnVecHess B F X) (crnVecHess_isSymm B hF X) hM_pos.le hmin_z hpos
  have hlip_op :
      ‖(crnVecHess B F X - crnVecHess B F T).toEuclideanLin.toContinuousLinearMap‖ ≤
        L * ‖T - X‖ := by
    have hl := ((hasLipschitzHessian_iff_crnVecHess_lip hB hF L).mp hLip).2 X T
    rwa [norm_sub_rev X T] at hl
  have hweyl := minSymmEigenvalue_sub_le_of_norm_sub_le
    (crnVecHess B F T) (crnVecHess B F X)
    (crnVecHess_isSymm B hF T) (crnVecHess_isSymm B hF X) hlip_op
  change lamX - L * ‖T - X‖ ≤ lamT at hweyl
  have hL_step : L * ‖T - X‖ ≤ delX * lamX := by
    calc L * ‖T - X‖ ≤ L * (bX_norm / lamX) := mul_le_mul_of_nonneg_left hstep_le hL.le
      _ = delX * lamX := by rw [hdel_eq]; field_simp [hpos.ne']
  have hlam_low : (1 - delX) * lamX ≤ lamT := by linarith
  have h1_sub_pos : 0 < 1 - delX := by linarith
  have hlamT_pos : 0 < lamT := (mul_pos h1_sub_pos hpos).trans_le hlam_low
  have hgrad_T : ‖crnVecGrad B F T‖ ≤ (3 / 2) * L * (bX_norm / lamX) ^ 2 := by
    rw [norm_crnVecGrad hB]
    have hg := grad_bdd_of_crnModel_min hF hLip hM_pos X hmin
    have hML : (1 / 2) * (M + L) ≤ (3 / 2) * L := by linarith [hM.2]
    have hsq_step : ‖T - X‖ ^ 2 ≤ (bX_norm / lamX) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hstep_le 2
    calc ‖matGrad F T‖ ≤ (1 / 2) * (M + L) * ‖T - X‖ ^ 2 := hg
      _ ≤ (3 / 2) * L * ‖T - X‖ ^ 2 := mul_le_mul_of_nonneg_right hML (sq_nonneg _)
      _ ≤ (3 / 2) * L * (bX_norm / lamX) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_step (by positivity)
  have hlamT_sq : ((1 - delX) * lamX) ^ 2 ≤ lamT ^ 2 :=
    pow_le_pow_left₀ (mul_pos h1_sub_pos hpos).le hlam_low 2
  have hdelT_mid : crnLocalDelta B hF L T ≤ (3 / 2) * (delX / (1 - delX)) ^ 2 := by
    rw [crnLocalDelta_def]
    change L * ‖crnVecGrad B F T‖ / lamT ^ 2 ≤ _
    calc L * ‖crnVecGrad B F T‖ / lamT ^ 2
        ≤ L * ((3 / 2) * L * (bX_norm / lamX) ^ 2) / lamT ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_T hL.le) (sq_nonneg _)
      _ ≤ L * ((3 / 2) * L * (bX_norm / lamX) ^ 2) / ((1 - delX) * lamX) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (mul_pos h1_sub_pos hpos))
            hlamT_sq
      _ = (3 / 2) * (delX / (1 - delX)) ^ 2 := by
          rw [hdel_eq]; field_simp [hpos.ne', h1_sub_pos.ne']
  have hdelT_quad : crnLocalDelta B hF L T ≤ (8 / 3) * delX ^ 2 := by
    refine hdelT_mid.trans ?_
    have hdenom : (3 / 4 : ℝ) ^ 2 ≤ (1 - delX) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rw [div_pow]
    calc (3 / 2 : ℝ) * (delX ^ 2 / (1 - delX) ^ 2)
        ≤ (3 / 2) * (delX ^ 2 / (3 / 4) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hdenom) (by norm_num)
      _ = (8 / 3) * delX ^ 2 := by ring
  have hdelT_quarter : crnLocalDelta B hF L T ≤ 1 / 4 := by
    linarith [pow_le_pow_left₀ hdel_nn hdelta 2]
  exact ⟨hlam_low, hlamT_pos, hdelT_quad, hdelT_quarter⟩

/-- Unconditional local quadratic convergence of the cubic-regularized Newton method on any real
matrix subspace $V \subseteq \mathbb{R}^{n \times n}$ and for any $L_0 \in (0, L]$: near any
non-degenerate critical point $X^* \in V$, there exist a radius $r > 0$ and a constant $C > 0$
such that every CRN trajectory initialized with $\|X_0 - X^*\|_F < r$ converges to $X^*$ and
satisfies $\|X_{k+1} - X^*\|_F \leq C \|X_k - X^*\|_F^2$ for all $k \in \mathbb{N}$. -/
theorem superlinear_CRN {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (L₀ : ℝ) {X_star : V}
    (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    (hND : IsNonDegenerateCritPt F X_star) :
    ∃ r > 0, ∃ C > 0, ∀ (X : ℕ → V) (M : ℕ → ℝ),
      IsCRNTrajectory F L L₀ X M → ‖X 0 - X_star‖ < r →
        Tendsto X atTop (𝓝 X_star) ∧ ∀ k : ℕ, ‖X (k + 1) - X_star‖ ≤ C * ‖X k - X_star‖ ^ 2 := by
  have hL : 0 < L := ((hasLipschitzHessian_iff F L).mp hLip).1
  rcases (isNonDegenerateCritPt_iff F X_star).mp hND with ⟨hG0, δ, hδ_pos, hδ_hess⟩
  let K₁ : ℝ := ‖fderiv ℝ (matGrad F) X_star‖ + δ / 4
  have hK₁_pos : 0 < K₁ := by positivity
  let C : ℝ := (2 / δ) * (L / 2 + 4 * L * K₁ ^ 2 / δ ^ 2)
  have hC_pos : 0 < C := by positivity
  let r : ℝ := min (δ / (2 * L)) (1 / (2 * C))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hc_δL : L * (δ / (2 * L)) = δ / 2 := by field_simp [hL.ne']
  have hc_δL4 : (L / 2) * (δ / (2 * L)) = δ / 4 := by field_simp [hL.ne']; ring
  have hc_2δ : (2 / δ) * (δ / 2) = 1 := by field_simp [hδ_pos.ne']
  have hc_2C : C * (1 / (2 * C)) = 1 / 2 := by field_simp [hC_pos.ne']
  have hquad_step : ∀ {Y T : V} {μ : ℝ}, 0 ≤ μ → μ ≤ 2 * L →
      IsMinOn (crnModel F μ Y) Set.univ T → ‖Y - X_star‖ ≤ δ / (2 * L) →
      ‖T - X_star‖ ≤ C * ‖Y - X_star‖ ^ 2 := by
    intro Y T μ hμ_nn hμ_le hmin hY_rad
    have hLr : L * ‖Y - X_star‖ ≤ δ / 2 :=
      (mul_le_mul_of_nonneg_left hY_rad hL.le).trans_eq hc_δL
    have hmon_inner : ∀ U : V, (δ / 2) * ‖U‖ ^ 2 ≤ ⟪matHessian F Y U, U⟫_ℝ := fun U ↦ by
      have hsub_le := hLip.norm_matHessian_sub_le hF Y X_star U
      have hdiff_in : |⟪matHessian F Y U - matHessian F X_star U, U⟫_ℝ| ≤ (δ / 2) * ‖U‖ ^ 2 := by
        calc |⟪matHessian F Y U - matHessian F X_star U, U⟫_ℝ|
            ≤ ‖matHessian F Y U - matHessian F X_star U‖ * ‖U‖ := abs_real_inner_le_norm _ _
          _ ≤ ((δ / 2) * ‖U‖) * ‖U‖ :=
              mul_le_mul_of_nonneg_right
                (hsub_le.trans (mul_le_mul_of_nonneg_right hLr (norm_nonneg U))) (norm_nonneg U)
          _ = (δ / 2) * ‖U‖ ^ 2 := by ring
      have hsplit : ⟪matHessian F Y U, U⟫_ℝ =
          ⟪matHessian F X_star U, U⟫_ℝ + ⟪matHessian F Y U - matHessian F X_star U, U⟫_ℝ := by
        rw [inner_sub_left]; ring
      linarith [hδ_hess U, (abs_le.mp hdiff_in).1]
    have hmon : ∀ U : V, (δ / 2) * ‖U‖ ≤ ‖matHessian F Y U‖ := fun U ↦ by
      by_cases hU0 : U = 0
      · rw [hU0, norm_zero, mul_zero, matHessian_zero_right, norm_zero]
      · have hmul : ((δ / 2) * ‖U‖) * ‖U‖ ≤ ‖matHessian F Y U‖ * ‖U‖ := by
          linarith [hmon_inner U, real_inner_le_norm (matHessian F Y U) U]
        exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hU0)
    have hgrad_Y : ‖matGrad F Y‖ ≤ K₁ * ‖Y - X_star‖ := by
      have hlip_g := norm_matGrad_sub_matHessian_le hF hLip X_star Y
      rw [hG0, sub_zero, norm_sub_rev X_star Y] at hlip_g
      have hhess_st : ‖matHessian F X_star (Y - X_star)‖ ≤
          ‖fderiv ℝ (matGrad F) X_star‖ * ‖Y - X_star‖ := by
        rw [matHessian_eq_fderiv_of_contDiff hF]
        exact (fderiv ℝ (matGrad F) X_star).le_opNorm _
      have htri : ‖matGrad F Y‖ ≤
          ‖matGrad F Y - matHessian F X_star (Y - X_star)‖ +
            ‖matHessian F X_star (Y - X_star)‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (matGrad F Y - matHessian F X_star (Y - X_star))
            (matHessian F X_star (Y - X_star))
      have h1 : (L / 2) * ‖Y - X_star‖ ≤ δ / 4 :=
        (mul_le_mul_of_nonneg_left hY_rad (div_nonneg hL.le two_pos.le)).trans_eq hc_δL4
      have hquad_lin : (L / 2) * ‖Y - X_star‖ ^ 2 ≤ (δ / 4) * ‖Y - X_star‖ := by
        linarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (Y - X_star))]
      dsimp only [K₁]; linarith
    have hopt := crnModel_firstOrder_opt hF μ Y hmin
    have hstep_norm : ‖T - Y‖ ≤ (2 * K₁ / δ) * ‖Y - X_star‖ := by
      by_cases hTY : T - Y = 0
      · rw [hTY, norm_zero]; positivity
      · have hin0 : ⟪matGrad F Y + matHessian F Y (T - Y) +
            ((μ / 2) * ‖T - Y‖) • (T - Y), T - Y⟫_ℝ = 0 := by rw [hopt, inner_zero_left]
        rw [inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq] at hin0
        have hcub_nn : 0 ≤ (μ / 2) * ‖T - Y‖ * ‖T - Y‖ ^ 2 := by positivity
        have hin_gy : -⟪matGrad F Y, T - Y⟫_ℝ ≤ ‖matGrad F Y‖ * ‖T - Y‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
        have hmul_le : ((δ / 2) * ‖T - Y‖) * ‖T - Y‖ ≤ ‖matGrad F Y‖ * ‖T - Y‖ := by
          linarith [hmon_inner (T - Y)]
        have hdiv_le : (δ / 2) * ‖T - Y‖ ≤ K₁ * ‖Y - X_star‖ :=
          (le_of_mul_le_mul_right hmul_le (norm_pos_iff.mpr hTY)).trans hgrad_Y
        have hmul2 := mul_le_mul_of_nonneg_left hdiv_le (div_pos two_pos hδ_pos).le
        rw [← mul_assoc, hc_2δ, one_mul] at hmul2
        exact hmul2.trans_eq (by ring)
    have hhess_split : matHessian F Y (T - Y) =
        matHessian F Y (T - X_star) + matHessian F Y (X_star - Y) := by
      rw [show T - Y = (T - X_star) + (X_star - Y) by abel,
        matHessian_add (differentiableAt_matGrad_of_contDiff hF Y)]
    have heq_hess : matHessian F Y (T - X_star) =
        (matGrad F X_star - matGrad F Y - matHessian F Y (X_star - Y)) -
          ((μ / 2) * ‖T - Y‖) • (T - Y) := by
      rw [hG0]
      have hopt' := hopt; rw [hhess_split] at hopt'
      exact eq_of_sub_eq_zero (by
        calc matHessian F Y (T - X_star) -
              ((0 - matGrad F Y - matHessian F Y (X_star - Y)) -
                ((μ / 2) * ‖T - Y‖) • (T - Y))
            = matGrad F Y + (matHessian F Y (T - X_star) + matHessian F Y (X_star - Y)) +
                ((μ / 2) * ‖T - Y‖) • (T - Y) := by abel
          _ = 0 := hopt')
    have hrem1 := norm_matGrad_sub_matHessian_le hF hLip Y X_star
    have hrem2 : ‖((μ / 2) * ‖T - Y‖) • (T - Y)‖ ≤
        (4 * L * K₁ ^ 2 / δ ^ 2) * ‖Y - X_star‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hsq_TY : ‖T - Y‖ ^ 2 ≤ ((2 * K₁ / δ) * ‖Y - X_star‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2
      calc (μ / 2) * ‖T - Y‖ * ‖T - Y‖ = (μ / 2) * ‖T - Y‖ ^ 2 := by ring
        _ ≤ L * ‖T - Y‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ L * ((2 * K₁ / δ) * ‖Y - X_star‖) ^ 2 := mul_le_mul_of_nonneg_left hsq_TY hL.le
        _ = (4 * L * K₁ ^ 2 / δ ^ 2) * ‖Y - X_star‖ ^ 2 := by ring
    have hhess_up : ‖matHessian F Y (T - X_star)‖ ≤
        (L / 2 + 4 * L * K₁ ^ 2 / δ ^ 2) * ‖Y - X_star‖ ^ 2 := by
      rw [heq_hess]
      exact (norm_sub_le _ _).trans ((add_le_add hrem1 hrem2).trans_eq (by ring))
    have hmul2 := mul_le_mul_of_nonneg_left ((hmon (T - X_star)).trans hhess_up)
      (div_pos two_pos hδ_pos).le
    rw [← mul_assoc, hc_2δ, one_mul] at hmul2
    exact hmul2.trans_eq (by dsimp only [C]; ring)
  refine ⟨r, hr_pos, C, hC_pos, fun X M hTraj hX0 ↦ ?_⟩
  rcases (isCRNTrajectory_iff F L L₀ X M).mp hTraj with ⟨hL₀_pos, _, hk_all⟩
  have hpow_decay : ∀ k : ℕ, ‖X k - X_star‖ ≤ (1 / 2 : ℝ) ^ k * ‖X 0 - X_star‖ := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]
    | succ k ih =>
      rcases hk_all k with ⟨hMk_mem, hmin_k, _⟩
      have hXk_lt_r : ‖X k - X_star‖ < r :=
        (ih.trans (mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (by norm_num) (by norm_num)))).trans_lt hX0
      have hXk_rad : ‖X k - X_star‖ ≤ δ / (2 * L) := hXk_lt_r.le.trans (min_le_left _ _)
      have hXk_C : C * ‖X k - X_star‖ ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left (hXk_lt_r.le.trans (min_le_right _ _)) hC_pos.le).trans_eq hc_2C
      have hq := hquad_step (hL₀_pos.trans_le hMk_mem.1).le hMk_mem.2 hmin_k hXk_rad
      calc ‖X (k + 1) - X_star‖ ≤ C * ‖X k - X_star‖ ^ 2 := hq
        _ = (C * ‖X k - X_star‖) * ‖X k - X_star‖ := by ring
        _ ≤ (1 / 2) * ‖X k - X_star‖ := mul_le_mul_of_nonneg_right hXk_C (norm_nonneg _)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ k * ‖X 0 - X_star‖) :=
            mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) * ‖X 0 - X_star‖ := by ring
  have hquad_all : ∀ k : ℕ, ‖X (k + 1) - X_star‖ ≤ C * ‖X k - X_star‖ ^ 2 := fun k ↦ by
    rcases hk_all k with ⟨hMk_mem, hmin_k, _⟩
    have hXk_rad : ‖X k - X_star‖ ≤ δ / (2 * L) :=
      ((hpow_decay k).trans (mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by norm_num) (by norm_num)))).trans (hX0.le.trans (min_le_left _ _))
    exact hquad_step (hL₀_pos.trans_le hMk_mem.1).le hMk_mem.2 hmin_k hXk_rad
  have htend : Tendsto X atTop (𝓝 X_star) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * ‖X 0 - X_star‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
          ‖X 0 - X_star‖
    exact squeeze_zero (fun k ↦ norm_nonneg _) hpow_decay hgeom
  exact ⟨htend, hquad_all⟩

/-! ### Non-Degenerate Intended-Domain Verification on $\mathcal{S}^{2 \times 2}$ -/

private def symm2BasisMat (k : Fin 3) : symmSubmodule 2 :=
  let s : ℝ := Real.sqrt 2 / 2
  match k with
  | 0 => ⟨Matrix.of ![![1, 0], ![0, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 1 => ⟨Matrix.of ![![0, s], ![s, 0]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩
  | 2 => ⟨Matrix.of ![![0, 0], ![0, 1]], by
      rw [mem_symmSubmodule_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl⟩

private lemma finrank_symmSubmodule_two : Module.finrank ℝ (symmSubmodule 2) = 3 := by
  have hs : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) + (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 := by
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have horth : Orthonormal ℝ symm2BasisMat := by
    rw [orthonormal_iff_ite]; intro i j
    rw [submodule_inner_eq_trace, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [symm2BasisMat, hs]
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range symm2BasisMat) := by
    intro H _
    have h10 : (H : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = (H : Matrix (Fin 2) (Fin 2) ℝ) 0 1 := by
      simpa only [Matrix.transpose_apply] using
        congrFun (congrFun (mem_symmSubmodule_iff.mp H.2) 0) 1
    have hsum : H = (H.1 0 0) • symm2BasisMat 0 + (Real.sqrt 2 * H.1 0 1) • symm2BasisMat 1 +
        (H.1 1 1) • symm2BasisMat 2 := by
      apply Subtype.ext; ext i j
      have hmul : ∀ a : ℝ, Real.sqrt 2 * a * (Real.sqrt 2 / 2) = a := fun a ↦ by
        calc Real.sqrt 2 * a * (Real.sqrt 2 / 2)
            = a * (Real.sqrt 2 * Real.sqrt 2) / 2 := by ring
          _ = a := by rw [Real.mul_self_sqrt (by norm_num)]; ring
      fin_cases i <;> fin_cases j <;> simp [symm2BasisMat, h10, hmul]
    rw [hsum]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let E : OrthonormalBasis (Fin 3) ℝ (symmSubmodule 2) := OrthonormalBasis.mk horth hspan
  rw [Module.finrank_eq_card_basis E.toBasis, Fintype.card_fin]

/-- Concrete intended-domain verification on the $3$-dimensional symmetric matrix space
$\mathcal{S}^{2 \times 2}$ (`symmSubmodule 2`): for the non-quadratic trigonometric-Frobenius
objective $G(X) = (1 - \cos X_{00}) + \frac{1}{2}\|X\|_F^2$, all hypotheses of both global
convergence and local quadratic convergence are jointly satisfied from a nonzero initial matrix
$X_0 \neq 0$, yielding simultaneous $\mathcal{O}(\epsilon^{-3/2})$ second-order stationarity and
local quadratic convergence $X_k \to 0$. -/
theorem symm2_crn_convergence_sanity_check :
    let G : symmSubmodule 2 → ℝ := fun X ↦
      (1 - Real.cos ((X : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) + (1 / 2) * ‖X‖ ^ 2
    Module.finrank ℝ (symmSubmodule 2) = 3 ∧
      ContDiff ℝ 2 G ∧
      HasLipschitzHessian G 1 ∧
      (∀ Y : symmSubmodule 2, 0 ≤ G Y) ∧
      IsNonDegenerateCritPt G 0 ∧
      ∃ (X : ℕ → symmSubmodule 2) (M : ℕ → ℝ) (C : ℝ),
        X 0 ≠ 0 ∧
        0 < C ∧
        (∀ k : ℕ, M k ∈ Set.Icc 1 2) ∧
        IsCRNTrajectory G 1 1 X M ∧
        Tendsto X atTop (𝓝 0) ∧
        (∀ k : ℕ, ‖X (k + 1)‖ ≤ C * ‖X k‖ ^ 2) ∧
        (∀ (ε : ℝ) (K : ℕ), 0 < ε → 1 ≤ K →
          G (X 0) * max ((256 / 9) * Real.sqrt 1) (96 * (1 : ℝ) ^ 2) *
            ε ^ (-(3 : ℝ) / 2) ≤ (K : ℝ) →
          ∃ k ∈ Finset.Icc 1 K, IsSecondOrderStationary G ε (X k)) := by
  intro G
  let f : ℝ → ℝ := fun t ↦ 1 - Real.cos t
  have hf_cont : ContDiff ℝ 2 f := contDiff_const.sub Real.contDiff_cos
  have hf' : ∀ t : ℝ, HasDerivAt f (Real.sin t) t := fun t ↦
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
  have hcalc := symm2_perturbed_quad_calculus hf_cont hf' Real.hasDerivAt_sin abs_cos_sub_cos_le
  rcases hcalc with ⟨hG_cont, hG_grad, hG_hess, hG_lip⟩
  have hG_bdd : ∀ Y : symmSubmodule 2, 0 ≤ G Y := fun Y ↦ by
    dsimp only [G]
    linarith [Real.cos_le_one ((Y : Matrix (Fin 2) (Fin 2) ℝ) 0 0), sq_nonneg ‖Y‖]
  have hND : IsNonDegenerateCritPt G 0 := by
    rw [isNonDegenerateCritPt_iff]
    refine ⟨?_, 1, one_pos, fun H ↦ ?_⟩
    · rw [hG_grad 0]
      change Real.sin 0 • symm2E00 + 0 = 0
      rw [Real.sin_zero, zero_smul, zero_add]
    · rw [hG_hess 0 H]
      change 1 * ‖H‖ ^ 2 ≤ ⟪(Real.cos 0 * (H : Matrix (Fin 2) (Fin 2) ℝ) 0 0) • symm2E00 + H, H⟫_ℝ
      rw [Real.cos_zero, one_mul, inner_add_left, real_inner_smul_left, inner_symm2E00,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ((H : Matrix (Fin 2) (Fin 2) ℝ) 0 0)]
  obtain ⟨r, hr_pos, C, hC_pos, hquad⟩ := superlinear_CRN 1 hG_cont hG_lip hND
  let X₀ : symmSubmodule 2 := (r / 2) • symm2E00
  have hX₀_norm : ‖X₀‖ = r / 2 := by
    rw [norm_smul, norm_symm2E00, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr_pos)]
  have hX₀_ne : X₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hX₀_norm; linarith
  have hX₀_lt : ‖X₀ - 0‖ < r := by rw [sub_zero, hX₀_norm]; linarith
  obtain ⟨X, M, hX0_eq, hM_icc, hTraj⟩ :=
    exists_crnTrajectory hG_cont hG_lip one_pos le_rfl X₀
  obtain ⟨htend, hq_all⟩ := hquad X M hTraj (hX0_eq ▸ hX₀_lt)
  refine ⟨finrank_symmSubmodule_two, hG_cont, hG_lip, hG_bdd, hND,
    X, M, C, hX0_eq ▸ hX₀_ne, hC_pos, ?_, hTraj, htend, ?_, ?_⟩
  · intro k; simpa only [mul_one] using hM_icc k
  · intro k; simpa only [sub_zero] using hq_all k
  · intro ε K hε hK hK_eps
    refine global_convergence_CRN hG_cont hG_lip hG_bdd hTraj (fun j ↦ (hM_icc j).1) hε hK ?_
    simpa only [sub_zero] using hK_eps

end Papers.arxiv_2209_01229
