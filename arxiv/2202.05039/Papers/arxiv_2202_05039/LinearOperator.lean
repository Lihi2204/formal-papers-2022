module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence and uniqueness of
solutions to Bogomol'nyi equations on graphs", arXiv:2202.05039v2,
https://arxiv.org/abs/2202.05039v2.
Original paper copyright (c) 2022 Yuanyang Hu (with template notice Korean Mathematical Society),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2202_05039.Defs

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Linearized Bogomol'nyi Operator, Lax–Milgram Bijectivity, and Fredholm Solvability

This module develops the linear elliptic operator theory for Yuanyang Hu, *Existence and uniqueness
of solutions to Bogomol'nyi equations on graphs* (`arXiv:2202.05039`). Given a finite simple graph
$G = (V, E)$ with compatible edge weight $w : V \to V \to \mathbb{R}$, strictly positive vertex
measure $\mu : V \to \mathbb{R}$, and background potential $u_0 : V \to \mathbb{R}$, we construct:

1. The symmetric continuous bilinear form
   $B(u, v) = \int_V (\Gamma(u, v) + (e^{u_0} + 1) u v) \, d\mu$ on $W^{1,2}(V)$ and prove its
   boundedness and $W^{1,2}$-coercivity.
2. The linearized operator $P = \Delta - e^{u_0} - 1 : W^{1,2}(V) \to L^2(V)$, its weak-strong
   duality identity $B(u, v) = -\langle P u, v \rangle_{L^2}$, and its bijectivity via the
   Lax–Milgram theorem, bundled as a continuous linear equivalence
   $W^{1,2}(V) \simeq_L L^2(V)$.
3. The continuous inverse $P^{-1} : L^2(V) \to W^{1,2}(V)$, its $L^2 \to W^{1,2}$ energy estimates,
   and its compactness via Heine–Borel precompactness of bounded sets in $W^{1,2}(V)$.
4. The compact Fredholm operator $P^{-1} \circ \iota : W^{1,2}(V) \to W^{1,2}(V)$ and the
   solvability of $(\Delta - e^{u_0}) U = g$ via the discrete maximum principle and the Fredholm
   alternative for compact operators.

## Main declarations

- **Coercive bilinear form**: `Papers.arxiv_2202_05039.bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.bogomolnyiBilin_symm`,
  `Papers.arxiv_2202_05039.exists_pos_bound_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.norm_sq_le_bogomolnyiBilin_self`,
  `Papers.arxiv_2202_05039.bogomolnyiBilin_self_ge_min`,
  `Papers.arxiv_2202_05039.exists_pos_coercive_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.isCoercive_bogomolnyiBilin`.
- **Linearized operator and Lax–Milgram bijectivity**: `Papers.arxiv_2202_05039.bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiLinOp_eq_iff_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.existsUnique_bogomolnyiBilin_eq_neg`,
  `Papers.arxiv_2202_05039.bijective_bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiLinEquiv`.
- **Inverse operator and compactness**: `Papers.arxiv_2202_05039.bogomolnyiLinInv`,
  `Papers.arxiv_2202_05039.bogomolnyiLinInv_young_bound`,
  `Papers.arxiv_2202_05039.norm_bogomolnyiLinInv_le`,
  `Papers.arxiv_2202_05039.norm_sq_bogomolnyiLinInv_le_measureIntegral`,
  `Papers.arxiv_2202_05039.exists_pos_norm_sq_bogomolnyiLinInv_le`,
  `Papers.arxiv_2202_05039.isCompactOperator_bogomolnyiLinInv`.
- **Fredholm alternative solvability**: `Papers.arxiv_2202_05039.bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.isCompactOperator_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.isCompactOperator_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.one_add_bogomolnyiFredholmOp_eq_zero_iff`,
  `Papers.arxiv_2202_05039.eq_zero_of_one_add_bogomolnyiFredholmOp_eq_zero`,
  `Papers.arxiv_2202_05039.not_hasEigenvalue_one_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.mem_resolventSet_one_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.isUnit_one_add_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.exists_one_add_bogomolnyiFredholmOp_eq`,
  `Papers.arxiv_2202_05039.one_add_bogomolnyiFredholmOp_eq_bogomolnyiLinInv_iff`,
  `Papers.arxiv_2202_05039.exists_measureLaplacian_sub_exp_mul_eq`,
  `Papers.arxiv_2202_05039.bogomolnyiLinOp_completeGraph_fin3_indicator`,
  `Papers.arxiv_2202_05039.exists_measureLaplacian_sub_exp_mul_eq_completeGraph_fin3`.

## Source correspondence

Corresponds to Section 3 of `BKMStouairxiv.tex`:
- `\label{6}`: `Papers.arxiv_2202_05039.bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.exists_pos_bound_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.norm_sq_le_bogomolnyiBilin_self`,
  `Papers.arxiv_2202_05039.bogomolnyiBilin_self_ge_min`,
  `Papers.arxiv_2202_05039.exists_pos_coercive_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.isCoercive_bogomolnyiBilin`.
- `\label{5}`, `\label{p1}`: `Papers.arxiv_2202_05039.bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiLinOp_eq_iff_bogomolnyiBilin`,
  `Papers.arxiv_2202_05039.existsUnique_bogomolnyiBilin_eq_neg`,
  `Papers.arxiv_2202_05039.bijective_bogomolnyiLinOp`,
  `Papers.arxiv_2202_05039.bogomolnyiLinEquiv`.
- `\label{7}`, `\label{p2}`: `Papers.arxiv_2202_05039.bogomolnyiLinInv`,
  `Papers.arxiv_2202_05039.bogomolnyiLinInv_young_bound`,
  `Papers.arxiv_2202_05039.norm_bogomolnyiLinInv_le`,
  `Papers.arxiv_2202_05039.norm_sq_bogomolnyiLinInv_le_measureIntegral`,
  `Papers.arxiv_2202_05039.exists_pos_norm_sq_bogomolnyiLinInv_le`,
  `Papers.arxiv_2202_05039.isCompactOperator_bogomolnyiLinInv`.
- Fredholm operator step of `\label{33}`: `Papers.arxiv_2202_05039.bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.isCompactOperator_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.one_add_bogomolnyiFredholmOp_eq_zero_iff`,
  `Papers.arxiv_2202_05039.eq_zero_of_one_add_bogomolnyiFredholmOp_eq_zero`,
  `Papers.arxiv_2202_05039.not_hasEigenvalue_one_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.mem_resolventSet_one_neg_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.isUnit_one_add_bogomolnyiFredholmOp`,
  `Papers.arxiv_2202_05039.exists_one_add_bogomolnyiFredholmOp_eq`,
  `Papers.arxiv_2202_05039.exists_measureLaplacian_sub_exp_mul_eq`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2202_05039
open SimpleGraph

/-! ### Coercive Bilinear Form $B(u, v)$ on $W^{1,2}(V)$ -/

section BilinearForm

variable {V : Type*} [Fintype V]

noncomputable def bogomolnyiBilinLinear (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    SobolevW12 G w μ hw hμ →ₗ[ℝ] SobolevW12 G w μ hw hμ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦
      measureIntegral μ (fun x ↦ gradForm G w μ u v x + (Real.exp (u₀ x) + 1) * u x * v x))
    (fun u₁ u₂ v ↦ by
      rw [← measureIntegral_add]
      refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
      have hcoe : ((u₁ + u₂ : SobolevW12 G w μ hw hμ) : V → ℝ) = (u₁ : V → ℝ) + (u₂ : V → ℝ) :=
        funext fun y ↦ sobolevW12_add_apply u₁ u₂ y
      rw [hcoe, congrFun (gradForm_add_left G w μ u₁ u₂ v) x]
      simp only [Pi.add_apply]
      ring)
    (fun c u v ↦ by
      rw [smul_eq_mul, ← measureIntegral_const_mul]
      refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
      have hcoe : ((c • u : SobolevW12 G w μ hw hμ) : V → ℝ) = c • (u : V → ℝ) :=
        funext fun y ↦ sobolevW12_smul_apply c u y
      rw [hcoe, congrFun (gradForm_smul_left G w μ c u v) x]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)
    (fun u v₁ v₂ ↦ by
      rw [← measureIntegral_add]
      refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
      have hcoe : ((v₁ + v₂ : SobolevW12 G w μ hw hμ) : V → ℝ) = (v₁ : V → ℝ) + (v₂ : V → ℝ) :=
        funext fun y ↦ sobolevW12_add_apply v₁ v₂ y
      rw [hcoe, congrFun (gradForm_add_right G w μ u v₁ v₂) x]
      simp only [Pi.add_apply]
      ring)
    (fun c u v ↦ by
      rw [smul_eq_mul, ← measureIntegral_const_mul]
      refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
      have hcoe : ((c • v : SobolevW12 G w μ hw hμ) : V → ℝ) = c • (v : V → ℝ) :=
        funext fun y ↦ sobolevW12_smul_apply c v y
      rw [hcoe, congrFun (gradForm_smul_right G w μ c u v) x]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring)

/-- The continuous bilinear form
$B(u, v) = \int_V (\Gamma(u, v) + (e^{u_0} + 1) u v) \, d\mu$ associated with the linearized
Bogomol'nyi operator on $W^{1,2}(V)$. -/
noncomputable def bogomolnyiBilin (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    SobolevW12 G w μ hw hμ →L[ℝ] SobolevW12 G w μ hw hμ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun u := LinearMap.toContinuousLinearMap (bogomolnyiBilinLinear G hw hμ u₀ u)
      map_add' u₁ u₂ := by
        ext v
        exact LinearMap.congr_fun (map_add (bogomolnyiBilinLinear G hw hμ u₀) u₁ u₂) v
      map_smul' c u := by
        ext v
        exact LinearMap.congr_fun (map_smul (bogomolnyiBilinLinear G hw hμ u₀) c u) v }

lemma bogomolnyiBilin_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u v : SobolevW12 G w μ hw hμ) :
    bogomolnyiBilin G hw hμ u₀ u v =
      measureIntegral μ (fun x ↦ gradForm G w μ u v x + (Real.exp (u₀ x) + 1) * u x * v x) := by
  rfl

@[simp, grind =]
lemma bogomolnyiBilin_apply (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u v : SobolevW12 G w μ hw hμ) :
    bogomolnyiBilin G hw hμ u₀ u v =
      measureIntegral μ (fun x ↦ gradForm G w μ u v x + (Real.exp (u₀ x) + 1) * u x * v x) := by
  rfl

/-- Symmetry $B(u, v) = B(v, u)$ of `Papers.arxiv_2202_05039.bogomolnyiBilin`. -/
theorem bogomolnyiBilin_symm {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u v : SobolevW12 G w μ hw hμ) :
    bogomolnyiBilin G hw hμ u₀ u v = bogomolnyiBilin G hw hμ u₀ v u := by
  rw [bogomolnyiBilin_apply, bogomolnyiBilin_apply]
  refine congrArg (measureIntegral μ) (funext fun x ↦ ?_)
  rw [congrFun (gradForm_comm G w μ u v) x]
  ring

/-- Explicit Cauchy–Schwarz continuity bound $|B(u, v)| \le C_1 \|u\|_{W^{1,2}} \|v\|_{W^{1,2}}$
with a strictly positive constant $C_1 > 0$. -/
theorem exists_pos_bound_bogomolnyiBilin {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    ∃ C₁ > 0, ∀ u v : SobolevW12 G w μ hw hμ,
      |bogomolnyiBilin G hw hμ u₀ u v| ≤ C₁ * ‖u‖ * ‖v‖ := by
  let M : ℝ := 1 + ∑ y : V, Real.exp (u₀ y)
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ y : V, Real.exp (u₀ y) :=
      Finset.sum_nonneg fun y _ ↦ (Real.exp_pos (u₀ y)).le
    linarith
  refine ⟨1 + M, by linarith, fun u v ↦ ?_⟩
  have hμ0 : ∀ x, 0 ≤ μ x := fun x ↦ (hμ x).le
  have hgrad_le :
      |measureIntegral μ (gradForm G w μ u v)| ≤ ‖u‖ * ‖v‖ := by
    have h1 := abs_measureIntegral_gradForm_le hw hμ u v
    have hu_grad :
        Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2)) ≤ ‖u‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt (measureIntegral_gradLength_sq_le_norm_sq_sobolevW12 u)
    have hv_grad :
        Real.sqrt (measureIntegral μ (fun x ↦ (gradLength G w μ v x) ^ 2)) ≤ ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt (measureIntegral_gradLength_sq_le_norm_sq_sobolevW12 v)
    exact h1.trans (mul_le_mul hu_grad hv_grad (Real.sqrt_nonneg _) (norm_nonneg u))
  have hpot_le :
      |measureIntegral μ (fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x)| ≤ M * ‖u‖ * ‖v‖ := by
    have hpt : ∀ x : V,
        |(Real.exp (u₀ x) + 1) * u x * v x| ≤ M * (|u x| * |v x|) := fun x ↦ by
      have hexp_le : Real.exp (u₀ x) ≤ ∑ y : V, Real.exp (u₀ y) :=
        Finset.single_le_sum (fun y _ ↦ (Real.exp_pos (u₀ y)).le) (Finset.mem_univ x)
      have hxM : Real.exp (u₀ x) + 1 ≤ M := by dsimp [M]; linarith
      have hx_pos : 0 ≤ Real.exp (u₀ x) + 1 := by linarith [Real.exp_pos (u₀ x)]
      rw [mul_assoc, abs_mul, abs_mul, abs_of_nonneg hx_pos]
      exact mul_le_mul_of_nonneg_right hxM (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hcs := measureIntegral_mul_le_sqrt_mul_sqrt hμ0 (fun x ↦ |u x|) (fun x ↦ |v x|)
    simp only [sq_abs] at hcs
    have hu_l2 : Real.sqrt (measureIntegral μ (fun x ↦ (u x) ^ 2)) ≤ ‖u‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u)]
      exact Real.sqrt_le_sqrt (measureIntegral_sq_le_norm_sq_sobolevW12 u)
    have hv_l2 : Real.sqrt (measureIntegral μ (fun x ↦ (v x) ^ 2)) ≤ ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt (measureIntegral_sq_le_norm_sq_sobolevW12 v)
    calc |measureIntegral μ (fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x)|
        ≤ measureIntegral μ (fun x ↦ |(Real.exp (u₀ x) + 1) * u x * v x|) :=
          abs_measureIntegral_le hμ0 _
      _ ≤ measureIntegral μ (fun x ↦ M * (|u x| * |v x|)) :=
          measureIntegral_mono hμ0 hpt
      _ = M * measureIntegral μ (fun x ↦ |u x| * |v x|) :=
          measureIntegral_const_mul μ M _
      _ ≤ M * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul hu_l2 hv_l2 (Real.sqrt_nonneg _) (norm_nonneg u))) hM_pos.le
      _ = M * ‖u‖ * ‖v‖ := by ring
  have hsplit :
      bogomolnyiBilin G hw hμ u₀ u v =
        measureIntegral μ (gradForm G w μ u v) +
          measureIntegral μ (fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x) := by
    rw [bogomolnyiBilin_apply, ← measureIntegral_add]
    rfl
  calc |bogomolnyiBilin G hw hμ u₀ u v|
      ≤ |measureIntegral μ (gradForm G w μ u v)| +
          |measureIntegral μ (fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x)| := by
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + M * ‖u‖ * ‖v‖ := add_le_add hgrad_le hpot_le
    _ = (1 + M) * ‖u‖ * ‖v‖ := by ring

/-- Unit-constant coercivity bound $\|u\|_{W^{1,2}}^2 \le B(u, u)$, using $e^{u_0(x)} + 1 \ge 1$. -/
theorem norm_sq_le_bogomolnyiBilin_self {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) :
    ‖u‖ ^ 2 ≤ bogomolnyiBilin G hw hμ u₀ u u := by
  rw [sobolevW12_norm_sq_eq, bogomolnyiBilin_apply]
  refine measureIntegral_mono (fun x ↦ (hμ x).le) fun x ↦ ?_
  rw [sq_gradLength hw hμ u x]
  have hexp : 0 ≤ Real.exp (u₀ x) * (u x) ^ 2 :=
    mul_nonneg (Real.exp_pos (u₀ x)).le (sq_nonneg (u x))
  nlinarith

/-- Lower bound $B(u, u) \ge \int_V (|\nabla u|^2 + (\min_V (e^{u_0} + 1)) u^2) \, d\mu$ on a
nonempty finite graph. -/
theorem bogomolnyiBilin_self_ge_min {G : SimpleGraph V} [Nonempty V] {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) :
    measureIntegral μ (fun x ↦
      (gradLength G w μ u x) ^ 2 +
        Finset.univ.inf' Finset.univ_nonempty (fun y ↦ Real.exp (u₀ y) + 1) * (u x) ^ 2) ≤
      bogomolnyiBilin G hw hμ u₀ u u := by
  rw [bogomolnyiBilin_apply]
  refine measureIntegral_mono (fun x ↦ (hμ x).le) fun x ↦ ?_
  rw [sq_gradLength hw hμ u x]
  have hmin :
      Finset.univ.inf' Finset.univ_nonempty (fun y ↦ Real.exp (u₀ y) + 1) ≤
        Real.exp (u₀ x) + 1 :=
    Finset.inf'_le (fun y ↦ Real.exp (u₀ y) + 1) (Finset.mem_univ x)
  have hmul :
      Finset.univ.inf' Finset.univ_nonempty (fun y ↦ Real.exp (u₀ y) + 1) * (u x) ^ 2 ≤
        (Real.exp (u₀ x) + 1) * (u x) ^ 2 :=
    mul_le_mul_of_nonneg_right hmin (sq_nonneg (u x))
  linarith

/-- Coercivity estimate $\exists C_2 > 0, \forall u, C_2 \|u\|_{W^{1,2}}^2 \le B(u, u)$. -/
theorem exists_pos_coercive_bogomolnyiBilin {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    ∃ C₂ > 0, ∀ u : SobolevW12 G w μ hw hμ,
      C₂ * ‖u‖ ^ 2 ≤ bogomolnyiBilin G hw hμ u₀ u u :=
  ⟨1, zero_lt_one, fun u ↦ by
    rw [one_mul]
    exact norm_sq_le_bogomolnyiBilin_self hw hμ u₀ u⟩

/-- The bilinear form `bogomolnyiBilin` satisfies `IsCoercive` on $W^{1,2}(V)$. -/
theorem isCoercive_bogomolnyiBilin {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    IsCoercive (bogomolnyiBilin G hw hμ u₀) :=
  ⟨1, zero_lt_one, fun u ↦ by
    simpa only [one_mul, sq] using norm_sq_le_bogomolnyiBilin_self hw hμ u₀ u⟩

end BilinearForm

/-! ### Linearized Operator $P = \Delta - e^{u_0} - 1$ and Lax–Milgram Bijectivity -/

section LinearizedOperator

variable {V : Type*} [Fintype V]

/-- The linearized Bogomol'nyi operator $P = \Delta - e^{u_0} - 1 : W^{1,2}(V) \to L^2(V)$ as a
continuous linear map. -/
noncomputable def bogomolnyiLinOp (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    SobolevW12 G w μ hw hμ →L[ℝ] MeasureL2 μ hμ :=
  LinearMap.toContinuousLinearMap
    { toFun u := ⟨fun x ↦ measureLaplacian G w μ u x - Real.exp (u₀ x) * u x - u x⟩
      map_add' u v := by
        ext x
        have hcoe : ((u + v : SobolevW12 G w μ hw hμ) : V → ℝ) = (u : V → ℝ) + (v : V → ℝ) :=
          funext fun y ↦ sobolevW12_add_apply u v y
        simp only [measureL2_mk_apply, measureL2_add_apply]
        rw [hcoe, congrFun (measureLaplacian_add G w μ u v) x]
        simp only [Pi.add_apply]
        ring
      map_smul' c u := by
        ext x
        have hcoe : ((c • u : SobolevW12 G w μ hw hμ) : V → ℝ) = c • (u : V → ℝ) :=
          funext fun y ↦ sobolevW12_smul_apply c u y
        simp only [measureL2_mk_apply, RingHom.id_apply, measureL2_smul_apply]
        rw [hcoe, congrFun (measureLaplacian_smul G w μ c u) x]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }

lemma bogomolnyiLinOp_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) :
    bogomolnyiLinOp G hw hμ u₀ u =
      ⟨fun x ↦ measureLaplacian G w μ u x - Real.exp (u₀ x) * u x - u x⟩ := by
  rfl

@[simp, grind =]
lemma bogomolnyiLinOp_apply (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) (x : V) :
    bogomolnyiLinOp G hw hμ u₀ u x =
      measureLaplacian G w μ u x - Real.exp (u₀ x) * u x - u x := by
  rfl

lemma bogomolnyiLinOp_apply_eq_sub_add_one (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) (x : V) :
    bogomolnyiLinOp G hw hμ u₀ u x =
      measureLaplacian G w μ u x - (Real.exp (u₀ x) + 1) * u x := by
  rw [bogomolnyiLinOp_apply]
  ring

/-- Weak-strong Green identity $B(u, v) = -\langle P u, v \rangle_{L^2}$ relating
`Papers.arxiv_2202_05039.bogomolnyiBilin` and `Papers.arxiv_2202_05039.bogomolnyiLinOp`. -/
theorem bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u v : SobolevW12 G w μ hw hμ) :
    bogomolnyiBilin G hw hμ u₀ u v =
      -⟪bogomolnyiLinOp G hw hμ u₀ u, sobolevToL2 v⟫_ℝ := by
  rw [measureL2_inner_eq]
  have hfun :
      (fun x ↦ bogomolnyiLinOp G hw hμ u₀ u x * sobolevToL2 v x) =
        (fun x ↦ measureLaplacian G w μ u x * v x) -
          fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x := by
    ext x
    rw [bogomolnyiLinOp_apply_eq_sub_add_one, sobolevToL2_apply]
    simp only [Pi.sub_apply]
    ring
  rw [hfun, measureIntegral_sub, measureIntegral_measureLaplacian_mul_eq_neg_gradForm hw hμ u v]
  have hsplit :
      bogomolnyiBilin G hw hμ u₀ u v =
        measureIntegral μ (gradForm G w μ u v) +
          measureIntegral μ (fun x ↦ (Real.exp (u₀ x) + 1) * u x * v x) := by
    rw [bogomolnyiBilin_apply, ← measureIntegral_add]
    rfl
  rw [hsplit]
  ring

/-- Equivalence between the strong operator equation $P u = g$ in $L^2(V)$ and the weak
variational formulation $\forall v \in W^{1,2}(V), B(u, v) = -\int_V g v \, d\mu$. -/
theorem bogomolnyiLinOp_eq_iff_bogomolnyiBilin {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) (g : MeasureL2 μ hμ) :
    bogomolnyiLinOp G hw hμ u₀ u = g ↔
      ∀ v : SobolevW12 G w μ hw hμ,
        bogomolnyiBilin G hw hμ u₀ u v = -measureIntegral μ (fun x ↦ g x * v x) := by
  constructor
  · rintro rfl v
    rw [bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp hw hμ u₀ u v, measureL2_inner_eq]
    rfl
  · intro hweak
    refine ext_inner_right ℝ fun wL2 ↦ ?_
    let v : SobolevW12 G w μ hw hμ := ⟨wL2⟩
    have hv : sobolevToL2 v = wL2 := by
      ext x
      simp [v]
    have h1 := bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp hw hμ u₀ u v
    rw [hv, hweak v] at h1
    have h2 : ⟪g, wL2⟫_ℝ = measureIntegral μ (fun x ↦ g x * v x) := by
      rw [measureL2_inner_eq]
      rfl
    linarith

/-- Unique variational solvability via the Lax–Milgram theorem: for every $g : V \to \mathbb{R}$,
there exists a unique $u \in W^{1,2}(V)$ satisfying $B(u, v) = -\int_V g v \, d\mu$ for all
$v \in W^{1,2}(V)$. -/
theorem existsUnique_bogomolnyiBilin_eq_neg {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ g : V → ℝ) :
    ∃! u : SobolevW12 G w μ hw hμ,
      ∀ v : SobolevW12 G w μ hw hμ,
        bogomolnyiBilin G hw hμ u₀ u v = -measureIntegral μ (fun x ↦ g x * v x) := by
  let e : SobolevW12 G w μ hw hμ ≃L[ℝ] SobolevW12 G w μ hw hμ :=
    (isCoercive_bogomolnyiBilin hw hμ u₀).continuousLinearEquivOfBilin
  let ℓ : StrongDual ℝ (SobolevW12 G w μ hw hμ) :=
    -((InnerProductSpace.toDual ℝ (MeasureL2 μ hμ) (⟨g⟩ : MeasureL2 μ hμ)).comp sobolevToL2)
  let f : SobolevW12 G w μ hw hμ := (InnerProductSpace.toDual ℝ (SobolevW12 G w μ hw hμ)).symm ℓ
  have hf : ∀ v : SobolevW12 G w μ hw hμ, ⟪f, v⟫_ℝ = -measureIntegral μ (fun x ↦ g x * v x) := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply]
    simp only [ℓ, neg_apply, ContinuousLinearMap.comp_apply,
      InnerProductSpace.toDual_apply_apply, measureL2_inner_eq, measureL2_mk_apply,
      sobolevToL2_apply]
  refine ⟨e.symm f, fun v ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← (isCoercive_bogomolnyiBilin hw hμ u₀).continuousLinearEquivOfBilin_apply]
    change ⟪e (e.symm f), v⟫_ℝ = -measureIntegral μ (fun x ↦ g x * v x)
    rw [e.apply_symm_apply, hf v]
  · refine e.injective ?_
    rw [e.apply_symm_apply]
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [(isCoercive_bogomolnyiBilin hw hμ u₀).continuousLinearEquivOfBilin_apply, hu v, hf v]

/-- The linearized Bogomol'nyi operator $P = \Delta - e^{u_0} - 1 : W^{1,2}(V) \to L^2(V)$ is
bijective. -/
theorem bijective_bogomolnyiLinOp {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    Function.Bijective (bogomolnyiLinOp G hw hμ u₀) := by
  rw [Function.bijective_iff_existsUnique]
  intro g
  simpa only [bogomolnyiLinOp_eq_iff_bogomolnyiBilin hw hμ u₀ _ g] using
    existsUnique_bogomolnyiBilin_eq_neg hw hμ u₀ g

/-- The continuous linear equivalence $W^{1,2}(V) \simeq_L L^2(V)$ induced by the bijective
operator $P = \Delta - e^{u_0} - 1$. -/
noncomputable def bogomolnyiLinEquiv (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    SobolevW12 G w μ hw hμ ≃L[ℝ] MeasureL2 μ hμ :=
  ContinuousLinearEquiv.ofBijective (bogomolnyiLinOp G hw hμ u₀)
    (LinearMap.ker_eq_bot.mpr (bijective_bogomolnyiLinOp hw hμ u₀).1)
    (LinearMap.range_eq_top.mpr (bijective_bogomolnyiLinOp hw hμ u₀).2)

lemma bogomolnyiLinEquiv_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    (bogomolnyiLinEquiv G hw hμ u₀).toContinuousLinearMap = bogomolnyiLinOp G hw hμ u₀ := by
  ext u x
  rfl

@[simp, grind =]
lemma bogomolnyiLinEquiv_apply (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) :
    bogomolnyiLinEquiv G hw hμ u₀ u = bogomolnyiLinOp G hw hμ u₀ u := by
  rfl

end LinearizedOperator

/-! ### Inverse Operator $P^{-1} : L^2(V) \to W^{1,2}(V)$, Energy Bounds, and Compactness -/

section InverseOperator

variable {V : Type*} [Fintype V]

/-- The continuous inverse operator $P^{-1} : L^2(V) \to W^{1,2}(V)$ of
$P = \Delta - e^{u_0} - 1$. -/
noncomputable def bogomolnyiLinInv (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    MeasureL2 μ hμ →L[ℝ] SobolevW12 G w μ hw hμ :=
  (bogomolnyiLinEquiv G hw hμ u₀).symm.toContinuousLinearMap

lemma bogomolnyiLinInv_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    bogomolnyiLinInv G hw hμ u₀ = (bogomolnyiLinEquiv G hw hμ u₀).symm.toContinuousLinearMap := by
  rfl

@[simp, grind =]
lemma bogomolnyiLinOp_bogomolnyiLinInv (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) (g : MeasureL2 μ hμ) :
    bogomolnyiLinOp G hw hμ u₀ (bogomolnyiLinInv G hw hμ u₀ g) = g :=
  (bogomolnyiLinEquiv G hw hμ u₀).apply_symm_apply g

@[simp, grind =]
lemma bogomolnyiLinInv_bogomolnyiLinOp (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (u : SobolevW12 G w μ hw hμ) :
    bogomolnyiLinInv G hw hμ u₀ (bogomolnyiLinOp G hw hμ u₀ u) = u :=
  (bogomolnyiLinEquiv G hw hμ u₀).symm_apply_apply u

/-- Weighted Young inequality estimate for $u = P^{-1} g$: for every $\varepsilon > 0$,
$\int_V (|\nabla u|^2 + u^2) \, d\mu \le \frac{1}{4 \varepsilon} \int_V g^2 \, d\mu +
\varepsilon \int_V u^2 \, d\mu$. -/
theorem bogomolnyiLinInv_young_bound {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) (g : MeasureL2 μ hμ)
    {ε : ℝ} (hε : 0 < ε) :
    measureIntegral μ (fun x ↦
      (gradLength G w μ (bogomolnyiLinInv G hw hμ u₀ g) x) ^ 2 +
        (bogomolnyiLinInv G hw hμ u₀ g x) ^ 2) ≤
      1 / (4 * ε) * measureIntegral μ (fun x ↦ (g x) ^ 2) +
        ε * measureIntegral μ (fun x ↦ (bogomolnyiLinInv G hw hμ u₀ g x) ^ 2) := by
  let u := bogomolnyiLinInv G hw hμ u₀ g
  have h1 :
      measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2 + (u x) ^ 2) ≤
        bogomolnyiBilin G hw hμ u₀ u u := by
    rw [← sobolevW12_norm_sq_eq u]
    exact norm_sq_le_bogomolnyiBilin_self hw hμ u₀ u
  have h2 : bogomolnyiBilin G hw hμ u₀ u u = -measureIntegral μ (fun x ↦ g x * u x) := by
    rw [bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp hw hμ u₀ u u,
      bogomolnyiLinOp_bogomolnyiLinInv, measureL2_inner_eq]
    rfl
  have hpt : ∀ x : V, -(g x * u x) ≤ 1 / (4 * ε) * (g x) ^ 2 + ε * (u x) ^ 2 := fun x ↦ by
    have hsq : 0 ≤ (g x + 2 * ε * u x) ^ 2 := sq_nonneg _
    have hpos : 0 < 4 * ε := by positivity
    rw [show 1 / (4 * ε) * (g x) ^ 2 + ε * (u x) ^ 2 =
      ((g x) ^ 2 + 4 * ε ^ 2 * (u x) ^ 2) / (4 * ε) by field_simp [hpos.ne']]
    rw [le_div_iff₀ hpos]
    nlinarith
  calc measureIntegral μ (fun x ↦ (gradLength G w μ u x) ^ 2 + (u x) ^ 2)
      ≤ -measureIntegral μ (fun x ↦ g x * u x) := h2 ▸ h1
    _ = measureIntegral μ (fun x ↦ -(g x * u x)) := (measureIntegral_neg μ _).symm
    _ ≤ measureIntegral μ (fun x ↦ 1 / (4 * ε) * (g x) ^ 2 + ε * (u x) ^ 2) :=
        measureIntegral_mono (fun x ↦ (hμ x).le) hpt
    _ = 1 / (4 * ε) * measureIntegral μ (fun x ↦ (g x) ^ 2) +
          ε * measureIntegral μ (fun x ↦ (u x) ^ 2) := by
        change measureIntegral μ
            ((fun x ↦ 1 / (4 * ε) * (g x) ^ 2) + fun x ↦ ε * (u x) ^ 2) = _
        rw [measureIntegral_add, measureIntegral_const_mul, measureIntegral_const_mul]

/-- Contractivity bound $\|P^{-1} g\|_{W^{1,2}} \le \|g\|_{L^2}$ for
`Papers.arxiv_2202_05039.bogomolnyiLinInv`. -/
theorem norm_bogomolnyiLinInv_le {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) (g : MeasureL2 μ hμ) :
    ‖bogomolnyiLinInv G hw hμ u₀ g‖ ≤ ‖g‖ := by
  let u := bogomolnyiLinInv G hw hμ u₀ g
  by_cases hu : ‖u‖ = 0
  · rw [hu]
    exact norm_nonneg g
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    refine (mul_le_mul_iff_left₀ hu_pos).mp ?_
    calc ‖u‖ * ‖u‖
        = ‖u‖ ^ 2 := (sq ‖u‖).symm
      _ ≤ bogomolnyiBilin G hw hμ u₀ u u := norm_sq_le_bogomolnyiBilin_self hw hμ u₀ u
      _ = -⟪g, sobolevToL2 u⟫_ℝ := by
          rw [bogomolnyiBilin_eq_neg_inner_bogomolnyiLinOp hw hμ u₀ u u,
            bogomolnyiLinOp_bogomolnyiLinInv]
      _ ≤ |⟪g, sobolevToL2 u⟫_ℝ| := neg_le_abs _
      _ ≤ ‖g‖ * ‖sobolevToL2 u‖ := abs_real_inner_le_norm g (sobolevToL2 u)
      _ ≤ ‖g‖ * ‖u‖ := mul_le_mul_of_nonneg_left (norm_sobolevToL2_le u) (norm_nonneg g)

/-- Squared energy bound $\|P^{-1} g\|_{W^{1,2}}^2 \le \int_V g^2 \, d\mu$. -/
theorem norm_sq_bogomolnyiLinInv_le_measureIntegral {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (g : MeasureL2 μ hμ) :
    ‖bogomolnyiLinInv G hw hμ u₀ g‖ ^ 2 ≤ measureIntegral μ (fun x ↦ (g x) ^ 2) := by
  rw [← measureL2_norm_sq_eq g]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_bogomolnyiLinInv_le hw hμ u₀ g) 2

/-- Existence of a positive constant $C_3 > 0$ such that
$\|P^{-1} g\|_{W^{1,2}}^2 \le C_3 \int_V g^2 \, d\mu$ for all $g \in L^2(V)$. -/
theorem exists_pos_norm_sq_bogomolnyiLinInv_le {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    ∃ C₃ > 0, ∀ g : MeasureL2 μ hμ,
      ‖bogomolnyiLinInv G hw hμ u₀ g‖ ^ 2 ≤ C₃ * measureIntegral μ (fun x ↦ (g x) ^ 2) :=
  ⟨1, zero_lt_one, fun g ↦ by
    rw [one_mul]
    exact norm_sq_bogomolnyiLinInv_le_measureIntegral hw hμ u₀ g⟩

/-- The inverse operator $P^{-1} : L^2(V) \to W^{1,2}(V)$ is a compact operator. -/
theorem isCompactOperator_bogomolnyiLinInv {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    IsCompactOperator (bogomolnyiLinInv G hw hμ u₀) := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (bogomolnyiLinInv G hw hμ u₀).toLinearMap zero_lt_one).mpr ?_
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine Bornology.IsBounded.closure ?_
  refine (Metric.isBounded_closedBall (x := (0 : SobolevW12 G w μ hw hμ)) (r := 1)).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hg ⊢
  exact (norm_bogomolnyiLinInv_le hw hμ u₀ g).trans hg

end InverseOperator

/-! ### Fredholm Alternative Solvability of $(\Delta - e^{u_0}) U = g$ -/

section FredholmSolvability

variable {V : Type*} [Fintype V]

/-- The compact endomorphism $P^{-1} \circ \iota : W^{1,2}(V) \to W^{1,2}(V)$ used in the Fredholm
alternative decomposition $(1 + P^{-1}) U = P^{-1} g$ for $(\Delta - e^{u_0}) U = g$. -/
noncomputable def bogomolnyiFredholmOp (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    SobolevW12 G w μ hw hμ →L[ℝ] SobolevW12 G w μ hw hμ :=
  (bogomolnyiLinInv G hw hμ u₀).comp sobolevToL2

lemma bogomolnyiFredholmOp_def (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    bogomolnyiFredholmOp G hw hμ u₀ = (bogomolnyiLinInv G hw hμ u₀).comp sobolevToL2 := by
  rfl

@[simp, grind =]
lemma bogomolnyiFredholmOp_apply (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (U : SobolevW12 G w μ hw hμ) :
    bogomolnyiFredholmOp G hw hμ u₀ U = bogomolnyiLinInv G hw hμ u₀ (sobolevToL2 U) := by
  rfl

@[grind =]
lemma bogomolnyiLinOp_bogomolnyiFredholmOp (G : SimpleGraph V) {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (U : SobolevW12 G w μ hw hμ) :
    bogomolnyiLinOp G hw hμ u₀ (bogomolnyiFredholmOp G hw hμ u₀ U) = sobolevToL2 U := by
  rw [bogomolnyiFredholmOp_apply, bogomolnyiLinOp_bogomolnyiLinInv]

/-- The endomorphism `Papers.arxiv_2202_05039.bogomolnyiFredholmOp` is a compact operator on
$W^{1,2}(V)$. -/
theorem isCompactOperator_bogomolnyiFredholmOp {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    IsCompactOperator (bogomolnyiFredholmOp G hw hμ u₀) :=
  (isCompactOperator_bogomolnyiLinInv hw hμ u₀).comp_clm sobolevToL2

/-- The negated endomorphism `-Papers.arxiv_2202_05039.bogomolnyiFredholmOp` is a compact operator
on $W^{1,2}(V)$. -/
theorem isCompactOperator_neg_bogomolnyiFredholmOp {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    IsCompactOperator (-bogomolnyiFredholmOp G hw hμ u₀) :=
  (isCompactOperator_bogomolnyiFredholmOp hw hμ u₀).neg

/-- Applying $P = \Delta - e^{u_0} - 1$ to $(1 + P^{-1}) U$ recovers $(\Delta - e^{u_0}) U$
pointwise. -/
theorem bogomolnyiLinOp_one_add_bogomolnyiFredholmOp_apply {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (U : SobolevW12 G w μ hw hμ) (x : V) :
    bogomolnyiLinOp G hw hμ u₀ ((1 + bogomolnyiFredholmOp G hw hμ u₀) U) x =
      measureLaplacian G w μ U x - Real.exp (u₀ x) * U x := by
  rw [add_apply, one_apply_eq_self, map_add,
    bogomolnyiLinOp_bogomolnyiFredholmOp, measureL2_add_apply, bogomolnyiLinOp_apply,
    sobolevToL2_apply]
  ring

/-- Equivalence between the homogeneous operator equation $(1 + P^{-1}) U = 0$ in $W^{1,2}(V)$ and
the pointwise PDE $(\Delta - e^{u_0}) U = 0$ on $V$. -/
theorem one_add_bogomolnyiFredholmOp_eq_zero_iff {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (U : SobolevW12 G w μ hw hμ) :
    (1 + bogomolnyiFredholmOp G hw hμ u₀) U = 0 ↔
      ∀ x : V, measureLaplacian G w μ U x - Real.exp (u₀ x) * U x = 0 := by
  have hinj := (bijective_bogomolnyiLinOp hw hμ u₀).1
  rw [← hinj.eq_iff, map_zero, DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [bogomolnyiLinOp_one_add_bogomolnyiFredholmOp_apply hw hμ u₀ U x, measureL2_zero_apply]

private lemma nonpos_of_forall_measureLaplacian_sub_exp_mul_nonneg {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x)
    (u₀ v : V → ℝ) (hv : ∀ x : V, 0 ≤ measureLaplacian G w μ v x - Real.exp (u₀ x) * v x)
    (x : V) : v x ≤ 0 := by
  obtain ⟨x₀, _, hmax⟩ := Finset.exists_max_image Finset.univ v ⟨x, Finset.mem_univ x⟩
  have hx_le : v x ≤ v x₀ := hmax x (Finset.mem_univ x)
  have hx₀_nonpos : v x₀ ≤ 0 := by
    by_contra hx₀_pos
    push Not at hx₀_pos
    have hlap_le : measureLaplacian G w μ v x₀ ≤ 0 :=
      measureLaplacian_nonpos_of_forall_le G (fun a b ↦ hw.nonneg b a) (hμ x₀)
        (fun y ↦ hmax y (Finset.mem_univ y))
    have hexp_pos : 0 < Real.exp (u₀ x₀) * v x₀ := mul_pos (Real.exp_pos (u₀ x₀)) hx₀_pos
    linarith [hv x₀]
  exact hx_le.trans hx₀_nonpos

/-- Discrete maximum principle uniqueness for $\Delta - e^{u_0}$: if $(1 + P^{-1}) U = 0$ in
$W^{1,2}(V)$, then $U = 0$. -/
theorem eq_zero_of_one_add_bogomolnyiFredholmOp_eq_zero {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} {hw : IsEdgeWeight G w} {hμ : ∀ x, 0 < μ x} {u₀ : V → ℝ}
    {U : SobolevW12 G w μ hw hμ}
    (hU : (1 + bogomolnyiFredholmOp G hw hμ u₀) U = 0) : U = 0 := by
  have hpde := (one_add_bogomolnyiFredholmOp_eq_zero_iff hw hμ u₀ U).mp hU
  ext x
  rw [sobolevW12_zero_apply]
  have hle : U x ≤ 0 :=
    nonpos_of_forall_measureLaplacian_sub_exp_mul_nonneg hw hμ u₀ U
      (fun y ↦ (hpde y).symm.le) x
  have hneg_pde : ∀ y : V,
      0 ≤ measureLaplacian G w μ (fun z ↦ -U z) y - Real.exp (u₀ y) * -U y := by
    intro y
    change 0 ≤ measureLaplacian G w μ (-(U : V → ℝ)) y - Real.exp (u₀ y) * -U y
    rw [congrFun (measureLaplacian_neg G w μ U) y, Pi.neg_apply]
    linarith [hpde y]
  have hge : -U x ≤ 0 :=
    nonpos_of_forall_measureLaplacian_sub_exp_mul_nonneg hw hμ u₀ (fun z ↦ -U z) hneg_pde x
  linarith

/-- The scalar $1$ is not an eigenvalue of the compact endomorphism $-P^{-1}$ on $W^{1,2}(V)$. -/
theorem not_hasEigenvalue_one_neg_bogomolnyiFredholmOp {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    ¬ Module.End.HasEigenvalue
      ((-bogomolnyiFredholmOp G hw hμ u₀) : Module.End ℝ (SobolevW12 G w μ hw hμ)) 1 := by
  intro heig
  obtain ⟨U, hU⟩ := heig.exists_hasEigenvector
  have h1 := hU.apply_eq_smul
  rw [LinearMap.neg_apply, ContinuousLinearMap.coe_coe, one_smul, neg_eq_iff_add_eq_zero,
    add_comm] at h1
  have hker : (1 + bogomolnyiFredholmOp G hw hμ u₀) U = 0 := by
    rwa [add_apply, one_apply_eq_self]
  exact hU.2 (eq_zero_of_one_add_bogomolnyiFredholmOp_eq_zero hker)

/-- By the Fredholm alternative for compact operators, $1$ belongs to the resolvent set of
`-Papers.arxiv_2202_05039.bogomolnyiFredholmOp`. -/
theorem mem_resolventSet_one_neg_bogomolnyiFredholmOp {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    (1 : ℝ) ∈ resolventSet ℝ (-bogomolnyiFredholmOp G hw hμ u₀) :=
  ((isCompactOperator_neg_bogomolnyiFredholmOp hw hμ u₀).hasEigenvalue_or_mem_resolventSet
    one_ne_zero).resolve_left (not_hasEigenvalue_one_neg_bogomolnyiFredholmOp hw hμ u₀)

/-- The Fredholm operator $1 + P^{-1}$ is an invertible unit in the algebra of continuous linear
endomorphisms of $W^{1,2}(V)$. -/
theorem isUnit_one_add_bogomolnyiFredholmOp {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) :
    IsUnit (1 + bogomolnyiFredholmOp G hw hμ u₀) := by
  have hres := mem_resolventSet_one_neg_bogomolnyiFredholmOp hw hμ u₀
  rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one, one_smul, sub_neg_eq_add]
    at hres
  exact hres

/-- Fredholm alternative solvability in $W^{1,2}(V)$: for every $g \in L^2(V)$, there exists
$U \in W^{1,2}(V)$ satisfying $(1 + P^{-1}) U = P^{-1} g$. -/
theorem exists_one_add_bogomolnyiFredholmOp_eq {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ) (g : MeasureL2 μ hμ) :
    ∃ U : SobolevW12 G w μ hw hμ,
      (1 + bogomolnyiFredholmOp G hw hμ u₀) U = bogomolnyiLinInv G hw hμ u₀ g := by
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp
    (isUnit_one_add_bogomolnyiFredholmOp hw hμ u₀)
  exact hbij.2 (bogomolnyiLinInv G hw hμ u₀ g)

/-- Equivalence between $(1 + P^{-1}) U = P^{-1} g$ in $W^{1,2}(V)$ and the pointwise Schrödinger
equation $(\Delta - e^{u_0}) U = g$ on $V$. -/
theorem one_add_bogomolnyiFredholmOp_eq_bogomolnyiLinInv_iff {G : SimpleGraph V} {w : V → V → ℝ}
    {μ : V → ℝ} (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ : V → ℝ)
    (U : SobolevW12 G w μ hw hμ) (g : MeasureL2 μ hμ) :
    (1 + bogomolnyiFredholmOp G hw hμ u₀) U = bogomolnyiLinInv G hw hμ u₀ g ↔
      ∀ x : V, measureLaplacian G w μ U x - Real.exp (u₀ x) * U x = g x := by
  have hinj := (bijective_bogomolnyiLinOp hw hμ u₀).1
  rw [← hinj.eq_iff, bogomolnyiLinOp_bogomolnyiLinInv, DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [bogomolnyiLinOp_one_add_bogomolnyiFredholmOp_apply hw hμ u₀ U x]

/-- Pointwise solvability of the linear equation $(\Delta - e^{u_0}) U = g$ on a finite weighted
graph: for every $g : V \to \mathbb{R}$, there exists $U : V \to \mathbb{R}$ such that
$(\Delta U)(x) - e^{u_0(x)} U(x) = g(x)$ for all $x \in V$. -/
theorem exists_measureLaplacian_sub_exp_mul_eq {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}
    (hw : IsEdgeWeight G w) (hμ : ∀ x, 0 < μ x) (u₀ g : V → ℝ) :
    ∃ U : V → ℝ, ∀ x : V, measureLaplacian G w μ U x - Real.exp (u₀ x) * U x = g x := by
  obtain ⟨U, hU⟩ := exists_one_add_bogomolnyiFredholmOp_eq hw hμ u₀ ⟨g⟩
  refine ⟨U, fun x ↦ ?_⟩
  exact (one_add_bogomolnyiFredholmOp_eq_bogomolnyiLinInv_iff hw hμ u₀ U ⟨g⟩).mp hU x

end FredholmSolvability

/-! ### Concrete Benchmarks on $K_3$ -/

section CompleteGraphFin3Benchmarks

/-- Explicit evaluation of `Papers.arxiv_2202_05039.bogomolnyiLinOp` on $K_3$ with unit edge
weights, unit vertex measure, $u_0 = 0$, and the indicator $u = \mathbf{1}_{\{0\}}$, yielding
$(P u)(0) = -4$. -/
theorem bogomolnyiLinOp_completeGraph_fin3_indicator :
    bogomolnyiLinOp (completeGraph (Fin 3)) isEdgeWeight_completeGraph_fin3
      (fun _ ↦ zero_lt_one) 0 ⟨fun i ↦ if i = 0 then 1 else 0⟩ 0 = -4 := by
  rw [bogomolnyiLinOp_apply]
  have hcoe :
      ((⟨fun i ↦ if i = 0 then 1 else 0⟩ :
        SobolevW12 (completeGraph (Fin 3)) _ _ isEdgeWeight_completeGraph_fin3
          (fun _ ↦ zero_lt_one)) : Fin 3 → ℝ) = fun i ↦ if i = 0 then 1 else 0 :=
    rfl
  rw [hcoe, measureLaplacian_completeGraph_fin3_indicator]
  norm_num

/-- Non-vacuous instantiation of `Papers.arxiv_2202_05039.exists_measureLaplacian_sub_exp_mul_eq`
on $K_3$ with unit edge weights and unit vertex measure. -/
theorem exists_measureLaplacian_sub_exp_mul_eq_completeGraph_fin3 (u₀ g : Fin 3 → ℝ) :
    ∃ U : Fin 3 → ℝ, ∀ x : Fin 3,
      measureLaplacian (completeGraph (Fin 3))
        (WeightedGraph.simpleGraphWeight (completeGraph (Fin 3))) (fun _ ↦ 1) U x -
          Real.exp (u₀ x) * U x = g x :=
  exists_measureLaplacian_sub_exp_mul_eq isEdgeWeight_completeGraph_fin3
    (fun _ ↦ zero_lt_one) u₀ g

end CompleteGraphFin3Benchmarks

end Papers.arxiv_2202_05039
