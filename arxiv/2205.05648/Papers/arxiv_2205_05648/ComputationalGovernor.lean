module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Leung, Frank Permenter, Ilya
   Kolmanovsky, "A Computationally Governed Log-domain Interior-point Method for Model
   Predictive Control", arXiv:2205.05648, https://arxiv.org/abs/2205.05648. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05648.SuboptimalWarmStart
public import PaperLib.Optimization.InteriorPoint.LogDomainConvergence

/-!
# Computational Governor for Log-Domain Interior-Point MPC (`arXiv:2205.05648`, Section V)

This module formalizes Section V, Section VI, and the Appendix of Jordan Leung, Frank Permenter,
and Ilya V. Kolmanovsky, *A Computationally Governed Log-domain Interior-point Method for Model
Predictive Control* (`arXiv:2205.05648`):

- **Reference parameterization**:
  $v_k = v_{k-1} + \kappa_k (r - v_{k-1})$ with $\kappa_k \in [0, 1]$, preserving admissibility
  $v_k \in \mathcal{V}$ by convexity of $\mathcal{V}$.
- **Proposition 1**: Bilinear affine parameterization of the LDIPM Newton
  direction
  $$d(\gamma, \eta, \kappa) = d_0(\gamma) + \frac{1}{\sqrt{\eta}} d_1(\gamma) +
    \frac{\kappa}{\sqrt{\eta}} d_2(\gamma)$$
  derived explicitly from `\label{eq:dSpecified}` and `\label{eq:xSpecified}`.
- **Computational governor optimization problem & 2D LP
  equivalence**: Equivalence of $\lVert d(\bar{\gamma}_k, \eta, \kappa) \rVert_\infty \le 1$ on
  $[\eta_{\min}, \eta_{\max}] \times [0, 1]$ to $2m$ linear
  inequalities in $(\sqrt{\eta}, \kappa)$, existence of an optimal maximizer of
  $\kappa - c\sqrt{\eta}$, and primal-dual feasibility of the resulting warm-start.
- **Three-step computationally governed MPC procedure**: Warm-start initialization, computational
  governor $(\eta_k, \kappa_k)$ maximization with fallback $(\bar{\eta}, 0)$, and LDIPM execution.
- **Appendix (`\label{eq:bigNewtonEq_1}`–`\label{eq:d4}`)**: Four-point interpolation of
  $d(\gamma, \eta, \kappa)$ from $(\eta_i, \kappa_j)$ ($i, j \in \{1, 2\}$) and exact elimination
  of $\hat{d}_4 = b_0 (1 - b_0)^{-1} (\hat{d}_1 - \hat{d}_2) + \hat{d}_3$ so $(d_0, d_1, d_2)$
  are computed from only three Newton evaluations $(\hat{d}_1, \hat{d}_2, \hat{d}_3)$.
- **Linear bicycle model (Section VI) and non-degenerate intended-domain witness**: Continuous-time
  lateral vehicle state-space matrices $(A_c, B_c)$ and box constraint polyhedron, plus an
  explicit open-loop unstable tracking MPC instance ($A = 1$, $B = 1$, $Q = 1$, $R = 2$, $P = 2$,
  $K = \frac{1}{2}$) satisfying all assumptions jointly.

## Main declarations

- `Papers.arxiv_2205_05648.governedRef`,
  `Papers.arxiv_2205_05648.governedRef_mem_admissibleRefSet`.
- `Papers.arxiv_2205_05648.condensedCrossStateMatrix`,
  `Papers.arxiv_2205_05648.condensedCrossRefMatrix`,
  `Papers.arxiv_2205_05648.condensedCrossMatrix_mulVec_elim`,
  `Papers.arxiv_2205_05648.condensedNewtonDir`,
  `Papers.arxiv_2205_05648.prop_dParam`.
- `Papers.arxiv_2205_05648.IsCGFeasible`,
  `Papers.arxiv_2205_05648.cgObjective`,
  `Papers.arxiv_2205_05648.IsCGSolution`,
  `Papers.arxiv_2205_05648.exists_isCGSolution_of_feasible`,
  `Papers.arxiv_2205_05648.isCGFeasible_iff_twoDimLP`,
  `Papers.arxiv_2205_05648.cg_primalDualFeasible_of_isCGFeasible`,
  `Papers.arxiv_2205_05648.cg_strictSlater_of_norm_lt_one`.
- `Papers.arxiv_2205_05648.cgGovernedParams`,
  `Papers.arxiv_2205_05648.cgGovernedParams_isCGSolution`,
  `Papers.arxiv_2205_05648.cgMPCStep`,
  `Papers.arxiv_2205_05648.cgMPCStep_feasible_and_suboptimal`.
- `Papers.arxiv_2205_05648.fourPoint_bilinear_primal_and_dir`,
  `Papers.arxiv_2205_05648.fourPoint_unscaled_primal_counterexample`,
  `Papers.arxiv_2205_05648.fourPointParams`,
  `Papers.arxiv_2205_05648.fourPointParams_affine_match`,
  `Papers.arxiv_2205_05648.fourPoint_newton_interpolation`.
- `Papers.arxiv_2205_05648.bicycleContinuousA`,
  `Papers.arxiv_2205_05648.bicycleContinuousB`,
  `Papers.arxiv_2205_05648.bicycleWeightQ`,
  `Papers.arxiv_2205_05648.bicycleWeightR`,
  `Papers.arxiv_2205_05648.bicycleWeightQ_posDef`,
  `Papers.arxiv_2205_05648.bicycleWeightR_posDef`,
  `Papers.arxiv_2205_05648.bicycleWeight_isAssumption3`,
  `Papers.arxiv_2205_05648.bicycleConstraintY`,
  `Papers.arxiv_2205_05648.bicycleConstraintH`,
  `Papers.arxiv_2205_05648.bicycleConstraintSet_compact_and_zero_interior`,
  `Papers.arxiv_2205_05648.intendedDomainTrackingMPCWitness`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2205.05648`):
- `\label{eq:referenceParameterization}` (lines 452–454).
- `\label{prp:dParam}`,
  `\label{eq:xSpecified}` (lines 459–475).
- `\label{eq:algorithmSearchOpt}`, 2D LP equivalence, and 3-step
  procedure (lines 481–527).
- Section VI linear bicycle model and constraints (lines 532–549).
- Appendix `\label{eq:bigNewtonEq_1}`, `\label{eq:d4}` (lines 575–618).

## Formalization Notes

1. In Section V (line 496), the 2D LP inequality display writes $\sqrt{\mu}$ instead of
   $\sqrt{\eta}$; `isCGFeasible_iff_twoDimLP` uses $\sigma = \sqrt{\eta}$.
2. In the Appendix (`\label{eq:collectionOfEqs}`, lines 591–595), $\mu = q\bar{\mu}_1 +
   (1 - q)\bar{\mu}_2$ omits the $\sqrt{\eta}$ rescaling required because
   $\eta^{-1/2} \mu$ (rather than $\mu$) is affine in $\eta^{-1/2}$;
   `fourPoint_unscaled_primal_counterexample` refutes the unscaled formula while
   `fourPoint_bilinear_primal_and_dir` proves the exact $\sqrt{\eta}$-rescaled identity
   $\eta^{-1/2} \mu = q \eta_1^{-1/2} \bar{\mu}_1 + (1 - q)\eta_2^{-1/2} \bar{\mu}_2$.
3. In the Appendix (`\label{eq:computingTheDs}`, line 611), the fourth coefficient is printed as a
   duplicate $c_2 = a_1(\hat{d}_3 - \hat{d}_4)$ instead of $c_4 = a_1(\hat{d}_3 - \hat{d}_4)$;
   `fourPoint_newton_interpolation` uses $c_4 = a_1(\hat{d}_3 - \hat{d}_4)$.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2205_05648

/-! ### 1. Reference Parameterization and Proposition 1 -/

section BilinearNewtonDirection

variable {ιx ιu ιy ιv ιc ιm ιp : Type*}

/-- **Computational governor reference parameterization**:
$$v(\kappa) = v_{k-1} + \kappa (r - v_{k-1}).$$ -/
def governedRef (vPrev r : ιv → ℝ) (κ : ℝ) : ιv → ℝ :=
  vPrev + κ • (r - vPrev)

/-- At $\kappa = 0$, `governedRef` equals $v_{k-1}$. -/
@[simp, grind =]
lemma governedRef_zero (vPrev r : ιv → ℝ) : governedRef vPrev r 0 = vPrev := by
  simp [governedRef]

/-- At $\kappa = 1$, `governedRef` equals $r$. -/
@[simp, grind =]
lemma governedRef_one (vPrev r : ιv → ℝ) : governedRef vPrev r 1 = r := by
  ext i
  simp [governedRef]

/-- Convexity preservation of reference admissibility: if $v_{k-1} \in \mathcal{V}$,
$r \in \mathcal{V}$, and $\kappa \in [0, 1]$, then $v_k = v_{k-1} + \kappa (r - v_{k-1}) \in
\mathcal{V}$. -/
theorem governedRef_mem_admissibleRefSet [Fintype ιx] [Fintype ιu] [Fintype ιy] [Fintype ιv]
    {C : Matrix ιy ιx ℝ} {D : Matrix ιy ιu ℝ}
    {Gx : Matrix ιx ιv ℝ} {Gu : Matrix ιu ιv ℝ}
    {Y : Matrix ιc ιy ℝ} {h : ιc → ℝ}
    {vPrev r : ιv → ℝ} (hv : vPrev ∈ admissibleRefSet C D Gx Gu Y h)
    (hr : r ∈ admissibleRefSet C D Gx Gu Y h) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    governedRef vPrev r κ ∈ admissibleRefSet C D Gx Gu Y h := by
  have hComb : governedRef vPrev r κ = (1 - κ) • vPrev + κ • r := by
    ext i
    simp only [governedRef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [hComb]
  exact convex_admissibleRefSet C D Gx Gu Y h hv hr (sub_nonneg.mpr hκ1) hκ0 (sub_add_cancel 1 κ)

/-- Initial-state block $W_x = S^\top \bar{Q} S_x \in
M_{(\mathrm{Fin}\,N \times \iota_u), \iota_x}(\mathbb{R})$ of the condensed QP cross-term
matrix $W = [W_x \ W_v]$. -/
def condensedCrossStateMatrix [Fintype ιx] [DecidableEq ιx]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (P : Matrix ιx ιx ℝ) (N : ℕ) :
    Matrix (Fin N × ιu) ιx ℝ :=
  (predictionMatrix A B N)ᵀ * blockStateWeight Q P N * initStateMatrix A N

/-- Reference-command block $W_v = -\bar{R} E_u - S^\top \bar{Q} E_x \in
M_{(\mathrm{Fin}\,N \times \iota_u), \iota_v}(\mathbb{R})$ of the condensed QP cross-term
matrix $W = [W_x \ W_v]$. -/
def condensedCrossRefMatrix [Fintype ιx] [DecidableEq ιx] [Fintype ιu]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ) :
    Matrix (Fin N × ιu) ιv ℝ :=
  -(blockControlWeight R N * refControlMatrix Gu N) -
    (predictionMatrix A B N)ᵀ * blockStateWeight Q P N * refStateMatrix Gx N

/-- **Condensed cross-matrix block split**:
$W \theta = W_x x + W_v v$ for $\theta = (x, v)$. -/
theorem condensedCrossMatrix_mulVec_elim [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [Fintype ιv]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (x : ιx → ℝ) (v : ιv → ℝ) :
    condensedCrossMatrix A B Q R P Gx Gu N *ᵥ Sum.elim x v =
      condensedCrossStateMatrix A B Q P N *ᵥ x +
        condensedCrossRefMatrix A B Q R P Gx Gu N *ᵥ v := by
  ext p
  change (∑ q : ιx ⊕ ιv, condensedCrossMatrix A B Q R P Gx Gu N p q * Sum.elim x v q) =
    (condensedCrossStateMatrix A B Q P N *ᵥ x) p +
      (condensedCrossRefMatrix A B Q R P Gx Gu N *ᵥ v) p
  rw [Fintype.sum_sum_type]
  rfl

/-- LDIPM Newton direction $d(\gamma, \eta, \kappa)$ for the condensed tracking MPC QP with
inequality constraints $M \mu + L_x x + L_v v(\kappa) + b
\ge 0$ and linear cost term $W_x x + W_v v(\kappa)$, where $v(\kappa) = v_0 + \kappa (r - v_0)$
(`\label{eq:dSpecified}` and `\label{eq:xSpecified}`). -/
noncomputable def condensedNewtonDir [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ) (η κ : ℝ) : ιm → ℝ :=
  Optimization.InteriorPoint.logDomainNewtonDir H
    (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ) M
    (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b) η γ

/-- Linearity of `Optimization.InteriorPoint.logDomainNewtonDirSlope` in `(c, b)`. -/
private lemma logDomainNewtonDirSlope_add_smul [Fintype ιm] [DecidableEq ιm]
    [Fintype ιp] [DecidableEq ιp]
    (H : Matrix ιp ιp ℝ) (M : Matrix ιm ιp ℝ) (γ : ιm → ℝ)
    (c₁ c₂ : ιp → ℝ) (b₁ b₂ : ιm → ℝ) (κ : ℝ) :
    Optimization.InteriorPoint.logDomainNewtonDirSlope H (c₁ + κ • c₂) M (b₁ + κ • b₂) γ =
      Optimization.InteriorPoint.logDomainNewtonDirSlope H c₁ M b₁ γ +
        κ • Optimization.InteriorPoint.logDomainNewtonDirSlope H c₂ M b₂ γ := by
  ext i
  rw [Optimization.InteriorPoint.logDomainNewtonDirSlope_def,
    Optimization.InteriorPoint.logDomainNewtonDirSlope_def,
    Optimization.InteriorPoint.logDomainNewtonDirSlope_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Matrix.mulVec_add, Matrix.mulVec_smul]
  ring

/-- **Proposition 1**: For fixed $x, v_0, r, \gamma$, there exist vectors
$d_0(\gamma), d_1(\gamma), d_2(\gamma) \in \mathbb{R}^{\iota_m}$ such that for every $\eta > 0$
and $\kappa \in \mathbb{R}$,
$$d(\gamma, \eta, \kappa) = d_0(\gamma) + \frac{1}{\sqrt{\eta}} d_1(\gamma) +
  \frac{\kappa}{\sqrt{\eta}} d_2(\gamma).$$ -/
theorem prop_dParam [Fintype ιm] [DecidableEq ιm] [Fintype ιp] [DecidableEq ιp]
    [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ) :
    ∃ d₀ d₁ d₂ : ιm → ℝ, ∀ η κ : ℝ, 0 < η →
      condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η κ =
        d₀ + (1 / Real.sqrt η) • d₁ + (κ / Real.sqrt η) • d₂ := by
  refine ⟨Optimization.InteriorPoint.logDomainNewtonDirConst H M γ,
    Optimization.InteriorPoint.logDomainNewtonDirSlope H
      (Wx *ᵥ x + Wv *ᵥ v₀) M (Lx *ᵥ x + Lv *ᵥ v₀ + b) γ,
    Optimization.InteriorPoint.logDomainNewtonDirSlope H
      (Wv *ᵥ (r - v₀)) M (Lv *ᵥ (r - v₀)) γ,
    fun η κ hη ↦ ?_⟩
  have hbSplit : Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b =
      (Lx *ᵥ x + Lv *ᵥ v₀ + b) + κ • (Lv *ᵥ (r - v₀)) := by
    ext i
    simp only [governedRef, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hcSplit : Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ =
      (Wx *ᵥ x + Wv *ᵥ v₀) + κ • (Wv *ᵥ (r - v₀)) := by
    ext i
    simp only [governedRef, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [condensedNewtonDir, hbSplit, hcSplit,
    Optimization.InteriorPoint.logDomainNewtonDir_eq_const_add_invSqrt _ _ _ _ hη,
    logDomainNewtonDirSlope_add_smul]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end BilinearNewtonDirection

/-! ### 2. Computational Governor 2D LP Equivalence and Three-Step MPC Procedure -/

section ComputationalGovernorLP

variable {ιx ιu ιy ιz ιv ιc ιm ιp : Type*}

/-- Feasibility predicate for the **computational governor optimization problem**:
$\eta \in [\eta_{\min}, \eta_{\max}]$, $\kappa \in [0, 1]$, and
$\lVert d_0 + \eta^{-1/2} d_1 + (\kappa / \sqrt{\eta}) d_2 \rVert_\infty \le 1$. -/
def IsCGFeasible [Fintype ιm] (d₀ d₁ d₂ : ιm → ℝ) (ηMin ηMax η κ : ℝ) : Prop :=
  ηMin ≤ η ∧ η ≤ ηMax ∧ 0 ≤ κ ∧ κ ≤ 1 ∧
    ‖d₀ + (1 / Real.sqrt η) • d₁ + (κ / Real.sqrt η) • d₂‖ ≤ 1

/-- Computational governor objective $\kappa - c \sqrt{\eta}$. -/
noncomputable def cgObjective (c η κ : ℝ) : ℝ :=
  κ - c * Real.sqrt η

/-- Optimal solution predicate for the computational governor optimization problem: $(\eta,
\kappa)$ is feasible and maximizes
$\kappa - c \sqrt{\eta}$ over all feasible pairs. -/
def IsCGSolution [Fintype ιm] (c : ℝ) (d₀ d₁ d₂ : ιm → ℝ) (ηMin ηMax η κ : ℝ) : Prop :=
  IsCGFeasible d₀ d₁ d₂ ηMin ηMax η κ ∧
    ∀ η' κ' : ℝ, IsCGFeasible d₀ d₁ d₂ ηMin ηMax η' κ' →
      cgObjective c η' κ' ≤ cgObjective c η κ

/-- **Exact equivalence of `\label{eq:algorithmSearchOpt}` to a two-dimensional linear program**
in $(\sigma, \kappa) = (\sqrt{\eta}, \kappa)$ when $0 < \eta_{\min}$:
$$\lVert d(\bar{\gamma}_k, \eta, \kappa) \rVert_\infty \le 1 \iff
  \forall i,\ (d_{0,i} - 1)\sigma + d_{2,i}\kappa \le -d_{1,i} \ \wedge\
  -(d_{0,i} + 1)\sigma - d_{2,i}\kappa \le d_{1,i}.$$ -/
theorem isCGFeasible_iff_twoDimLP [Fintype ιm] (d₀ d₁ d₂ : ιm → ℝ)
    {ηMin ηMax η κ : ℝ} (hηMin : 0 < ηMin) :
    IsCGFeasible d₀ d₁ d₂ ηMin ηMax η κ ↔
      Real.sqrt ηMin ≤ Real.sqrt η ∧ Real.sqrt η ≤ Real.sqrt ηMax ∧
        0 ≤ κ ∧ κ ≤ 1 ∧
        ∀ i : ιm,
          (d₀ i - 1) * Real.sqrt η + d₂ i * κ ≤ -d₁ i ∧
          -(d₀ i + 1) * Real.sqrt η - d₂ i * κ ≤ d₁ i := by
  constructor
  · rintro ⟨hMin, hMax, hκ0, hκ1, hNorm⟩
    have hηPos : 0 < η := lt_of_lt_of_le hηMin hMin
    have hSqrtPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηPos
    refine ⟨Real.sqrt_le_sqrt hMin, Real.sqrt_le_sqrt hMax, hκ0, hκ1, fun i ↦ ?_⟩
    have hComp : |d₀ i + (1 / Real.sqrt η) * d₁ i + (κ / Real.sqrt η) * d₂ i| ≤ 1 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] using
        (pi_norm_le_iff_of_nonneg zero_le_one).mp hNorm i
    rw [abs_le] at hComp
    have hMulHi := mul_le_mul_of_nonneg_right hComp.2 (le_of_lt hSqrtPos)
    have hMulLo := mul_le_mul_of_nonneg_right hComp.1 (le_of_lt hSqrtPos)
    have hCancel : (d₀ i + (1 / Real.sqrt η) * d₁ i + (κ / Real.sqrt η) * d₂ i) * Real.sqrt η =
        d₀ i * Real.sqrt η + d₁ i + d₂ i * κ := by field_simp [ne_of_gt hSqrtPos]
    rw [hCancel] at hMulHi hMulLo
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hMinS, hMaxS, hκ0, hκ1, hLin⟩
    have hSqrtMinPos : 0 < Real.sqrt ηMin := Real.sqrt_pos.mpr hηMin
    have hSqrtPos : 0 < Real.sqrt η := lt_of_lt_of_le hSqrtMinPos hMinS
    have hηMinLe : ηMin ≤ η := by
      have hSq := mul_self_le_mul_self (le_of_lt hSqrtMinPos) hMinS
      rwa [Real.mul_self_sqrt (le_of_lt hηMin), Real.mul_self_sqrt (by
        by_contra hNeg; push Not at hNeg
        rw [Real.sqrt_eq_zero_of_nonpos (le_of_lt hNeg)] at hSqrtPos
        exact lt_irrefl 0 hSqrtPos)] at hSq
    have hηPos : 0 < η := lt_of_lt_of_le hηMin hηMinLe
    have hηMaxNonneg : 0 ≤ ηMax := by
      by_contra hNeg; push Not at hNeg
      rw [Real.sqrt_eq_zero_of_nonpos hNeg.le] at hMaxS; linarith
    have hηMaxLe : η ≤ ηMax := by
      have hSq := mul_self_le_mul_self hSqrtPos.le hMaxS
      rwa [Real.mul_self_sqrt hηPos.le, Real.mul_self_sqrt hηMaxNonneg] at hSq
    refine ⟨hηMinLe, hηMaxLe, hκ0, hκ1, ?_⟩
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
    obtain ⟨hHi, hLo⟩ := hLin i
    have hCancel : (d₀ i + (1 / Real.sqrt η) * d₁ i + (κ / Real.sqrt η) * d₂ i) * Real.sqrt η =
        d₀ i * Real.sqrt η + d₁ i + d₂ i * κ := by field_simp [ne_of_gt hSqrtPos]
    constructor
    · refine le_of_mul_le_mul_right ?_ hSqrtPos; rw [hCancel]; linarith
    · refine le_of_mul_le_mul_right ?_ hSqrtPos; rw [hCancel]; linarith

private lemma cg_newtonDir_eq [Fintype ιm] [DecidableEq ιm]
    [Fintype ιp] [DecidableEq ιp] [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ) {η : ℝ} (hη : 0 < η) (κ : ℝ) :
    Optimization.InteriorPoint.logDomainNewtonDir H
        (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ) M
        (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b) η γ =
      Optimization.InteriorPoint.logDomainNewtonDirConst H M γ +
        (1 / Real.sqrt η) • Optimization.InteriorPoint.logDomainNewtonDirSlope H
          (Wx *ᵥ x + Wv *ᵥ v₀) M (Lx *ᵥ x + Lv *ᵥ v₀ + b) γ +
        (κ / Real.sqrt η) • Optimization.InteriorPoint.logDomainNewtonDirSlope H
          (Wv *ᵥ (r - v₀)) M (Lv *ᵥ (r - v₀)) γ := by
  have hbSplit : Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b =
      (Lx *ᵥ x + Lv *ᵥ v₀ + b) + κ • (Lv *ᵥ (r - v₀)) := by
    ext i
    simp only [governedRef, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hcSplit : Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ =
      (Wx *ᵥ x + Wv *ᵥ v₀) + κ • (Wv *ᵥ (r - v₀)) := by
    ext i
    simp only [governedRef, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  rw [hbSplit, hcSplit,
    Optimization.InteriorPoint.logDomainNewtonDir_eq_const_add_invSqrt _ _ _ _ hη,
    logDomainNewtonDirSlope_add_smul]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **Primal-dual feasibility of any computational governor solution**: whenever $(\eta, \kappa)$
is feasible for `\label{eq:algorithmSearchOpt}` with $0 < \eta_{\min}$, the LDIPM Newton iterate
at $(\gamma, \eta)$ for the governed reference $v(\kappa) = v_0 + \kappa (r - v_0)$ is primal-dual
feasible with duality gap $\le m \eta$ (Lemma 1). -/
theorem cg_primalDualFeasible_of_isCGFeasible [Fintype ιm] [DecidableEq ιm]
    [Fintype ιp] [DecidableEq ιp] [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    {H : Matrix ιp ιp ℝ} (hH : H.PosSemidef) (hHM : (Mᵀ * M + H).PosDef)
    (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ)
    {ηMin ηMax η κ : ℝ} (hηMin : 0 < ηMin)
    (hCG : IsCGFeasible
      (Optimization.InteriorPoint.logDomainNewtonDirConst H M γ)
      (Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wx *ᵥ x + Wv *ᵥ v₀) M (Lx *ᵥ x + Lv *ᵥ v₀ + b) γ)
      (Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wv *ᵥ (r - v₀)) M (Lv *ᵥ (r - v₀)) γ)
      ηMin ηMax η κ) :
    let b' := Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b
    let c' := Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ
    let z := Optimization.InteriorPoint.logDomainNewtonPrimal H c' M b' η γ
    let d := Optimization.InteriorPoint.logDomainNewtonDir H c' M b' η γ
    let lam := Optimization.InteriorPoint.logDomainDualVar η γ d
    let s := Optimization.InteriorPoint.logDomainPrimalSlack η γ d
    M *ᵥ z + b' = s ∧ Mᵀ *ᵥ lam = H *ᵥ z + c' ∧
      (∀ i : ιm, 0 ≤ lam i) ∧ (∀ i : ιm, 0 ≤ s i) ∧
      s ⬝ᵥ lam ≤ (Fintype.card ιm : ℝ) * η := by
  intro b' c' z d lam s
  have hηPos : 0 < η := lt_of_lt_of_le hηMin hCG.1
  have hNormLe : ‖Optimization.InteriorPoint.logDomainNewtonDir H c' M b' η γ‖ ≤ 1 := by
    rw [cg_newtonDir_eq M Lx Lv b H Wx Wv x v₀ r γ hηPos κ]
    exact hCG.2.2.2.2
  obtain ⟨hPrimal, hDual, hLam, hS, hComp⟩ :=
    Optimization.InteriorPoint.logDomain_primalDualFeasible_of_norm_le_one
      hH hHM c' b' hηPos γ hNormLe
  refine ⟨hPrimal, hDual, hLam, hS, ?_⟩
  have hDotEq : s ⬝ᵥ lam = ∑ i : ιm, |s i * lam i| := by
    simp only [dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (mul_nonneg (hS i) (hLam i))).symm
  rw [hDotEq, hComp]
  have hSumSqNonneg : 0 ≤ ∑ i : ιm, d i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

/-- **Strict primal feasibility (Slater's condition) from strict Newton-direction bound**:
whenever $(\eta, \kappa)$ is feasible for `\label{eq:algorithmSearchOpt}` with $0 < \eta_{\min}$
and $\lVert d(\gamma, \eta, \kappa) \rVert_\infty < 1$, the LDIPM Newton primal iterate
$z_0 = z(\gamma, \eta)$ strictly satisfies every inequality constraint $M z_0 + b' > 0$. -/
theorem cg_strictSlater_of_norm_lt_one [Fintype ιm] [DecidableEq ιm]
    [Fintype ιp] [DecidableEq ιp] [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ)
    {ηMin ηMax η κ : ℝ} (hηMin : 0 < ηMin)
    (hCG : IsCGFeasible
      (Optimization.InteriorPoint.logDomainNewtonDirConst H M γ)
      (Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wx *ᵥ x + Wv *ᵥ v₀) M (Lx *ᵥ x + Lv *ᵥ v₀ + b) γ)
      (Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wv *ᵥ (r - v₀)) M (Lv *ᵥ (r - v₀)) γ)
      ηMin ηMax η κ)
    (hNormLt : ‖Optimization.InteriorPoint.logDomainNewtonDirConst H M γ +
      (1 / Real.sqrt η) • Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wx *ᵥ x + Wv *ᵥ v₀) M (Lx *ᵥ x + Lv *ᵥ v₀ + b) γ +
      (κ / Real.sqrt η) • Optimization.InteriorPoint.logDomainNewtonDirSlope H
        (Wv *ᵥ (r - v₀)) M (Lv *ᵥ (r - v₀)) γ‖ < 1) :
    let b' := Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b
    let c' := Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ
    let z₀ := Optimization.InteriorPoint.logDomainNewtonPrimal H c' M b' η γ
    ∀ i : ιm, 0 < (M *ᵥ z₀ + b') i := by
  intro b' c' z₀ i
  have hηPos : 0 < η := lt_of_lt_of_le hηMin hCG.1
  have hSqrtPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hηPos
  set d := Optimization.InteriorPoint.logDomainNewtonDir H c' M b' η γ
  have hdLt : ‖d‖ < 1 := by
    dsimp only [d]
    rw [cg_newtonDir_eq M Lx Lv b H Wx Wv x v₀ r γ hηPos κ]
    exact hNormLt
  have hdiLt : d i < 1 := by
    have hAbs : |d i| ≤ ‖d‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm d i
    exact (le_abs_self (d i)).trans_lt (hAbs.trans_lt hdLt)
  have hdApply := Optimization.InteriorPoint.logDomainNewtonDir_apply H c' M b' η γ i
  change d i = 1 - (1 / Real.sqrt η) * (Real.exp (γ i) * (M *ᵥ z₀ + b') i) at hdApply
  have hSlackEq : (M *ᵥ z₀ + b') i = Real.sqrt η * Real.exp (-γ i) * (1 - d i) := by
    have hExp : Real.exp (-γ i) * Real.exp (γ i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : 1 - d i = (1 / Real.sqrt η) * (Real.exp (γ i) * (M *ᵥ z₀ + b') i) := by linarith
    calc
      (M *ᵥ z₀ + b') i
          = (Real.sqrt η * (1 / Real.sqrt η)) * ((Real.exp (-γ i) * Real.exp (γ i)) *
              (M *ᵥ z₀ + b') i) := by
            rw [mul_one_div_cancel hSqrtPos.ne', hExp, one_mul, one_mul]
      _ = Real.sqrt η * Real.exp (-γ i) *
            ((1 / Real.sqrt η) * (Real.exp (γ i) * (M *ᵥ z₀ + b') i)) := by ring
      _ = Real.sqrt η * Real.exp (-γ i) * (1 - d i) := by rw [← h1]
  rw [hSlackEq]
  exact mul_pos (mul_pos hSqrtPos (Real.exp_pos (-γ i))) (sub_pos.mpr hdiLt)

/-- Existence of an optimal solution to `\label{eq:algorithmSearchOpt}` whenever
$0 < \eta_{\min}$ and the feasible set is nonempty (by compactness of
$[\eta_{\min}, \eta_{\max}] \times [0, 1]$ and continuity of the objective and 2D LP
constraints). -/
theorem exists_isCGSolution_of_feasible [Fintype ιm] (c : ℝ) (d₀ d₁ d₂ : ιm → ℝ)
    {ηMin ηMax : ℝ} (hηMin : 0 < ηMin)
    (hEx : ∃ p : ℝ × ℝ, IsCGFeasible d₀ d₁ d₂ ηMin ηMax p.1 p.2) :
    ∃ p : ℝ × ℝ, IsCGSolution c d₀ d₁ d₂ ηMin ηMax p.1 p.2 := by
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | IsCGFeasible d₀ d₁ d₂ ηMin ηMax p.1 p.2 }
  have hSNonempty : S.Nonempty := hEx
  have hSSub : S ⊆ Set.Icc ηMin ηMax ×ˢ Set.Icc (0 : ℝ) 1 :=
    fun p hp ↦ ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2.1⟩⟩
  have hSEq : S =
      { p : ℝ × ℝ | Real.sqrt ηMin ≤ Real.sqrt p.1 } ∩
      ({ p : ℝ × ℝ | Real.sqrt p.1 ≤ Real.sqrt ηMax } ∩
       ({ p : ℝ × ℝ | 0 ≤ p.2 } ∩
        ({ p : ℝ × ℝ | p.2 ≤ 1 } ∩
         (⋂ i : ιm,
           { p : ℝ × ℝ | (d₀ i - 1) * Real.sqrt p.1 + d₂ i * p.2 ≤ -d₁ i } ∩
           { p : ℝ × ℝ | -(d₀ i + 1) * Real.sqrt p.1 - d₂ i * p.2 ≤ d₁ i })))) := by
    ext p
    simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isCGFeasible_iff_twoDimLP d₀ d₁ d₂ hηMin]
  have hSClosed : IsClosed S := by
    rw [hSEq]
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    refine IsClosed.inter (isClosed_le continuous_const (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const) ?_
    exact isClosed_iInter fun i ↦ IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le (by fun_prop) continuous_const)
  have hSCompact : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSClosed hSSub
  have hContObj : Continuous (fun p : ℝ × ℝ ↦ cgObjective c p.1 p.2) := by
    unfold cgObjective; fun_prop
  obtain ⟨pOpt, hpOptMem, hpOptMax⟩ := hSCompact.exists_isMaxOn hSNonempty hContObj.continuousOn
  refine ⟨pOpt, hpOptMem, fun η' κ' h' ↦ ?_⟩
  have hMem : (η', κ') ∈ S := h'
  simpa only [Set.mem_ofPred_eq] using hpOptMax hMem

/-- **Step 2 of the computationally governed MPC procedure** (Section V): selects an optimal
solution $(\eta_k, \kappa_k)$ maximizing $\kappa - c \sqrt{\eta}$ in
`\label{eq:algorithmSearchOpt}` when feasible, and otherwise falls back to $(\bar{\eta}, 0)$
(keeping $v_k = v_{k-1}$). -/
noncomputable def cgGovernedParams [Fintype ιm] (c : ℝ) (d₀ d₁ d₂ : ιm → ℝ)
    (ηMin ηMax ηBar : ℝ) : ℝ × ℝ := by
  classical
  exact if hSol : ∃ p : ℝ × ℝ, IsCGSolution c d₀ d₁ d₂ ηMin ηMax p.1 p.2 then
    Classical.choose hSol
  else
    (ηBar, 0)

/-- Optimality of `cgGovernedParams` for `\label{eq:algorithmSearchOpt}` whenever
$0 < \eta_{\min}$ and the feasible set is nonempty. -/
theorem cgGovernedParams_isCGSolution [Fintype ιm] (c : ℝ) (d₀ d₁ d₂ : ιm → ℝ)
    {ηMin ηMax ηBar : ℝ} (hηMin : 0 < ηMin)
    (hEx : ∃ p : ℝ × ℝ, IsCGFeasible d₀ d₁ d₂ ηMin ηMax p.1 p.2) :
    IsCGSolution c d₀ d₁ d₂ ηMin ηMax
      (cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar).1
      (cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar).2 := by
  have hSol : ∃ p : ℝ × ℝ, IsCGSolution c d₀ d₁ d₂ ηMin ηMax p.1 p.2 :=
    exists_isCGSolution_of_feasible c d₀ d₁ d₂ hηMin hEx
  unfold cgGovernedParams; rw [dite_eq_left hSol]; exact Classical.choose_spec hSol

/-- Positivity of $\eta_k$ and $[0, 1]$-membership of $\kappa_k$ returned by `cgGovernedParams`. -/
theorem cgGovernedParams_bounds [Fintype ιm] (c : ℝ) (d₀ d₁ d₂ : ιm → ℝ)
    {ηMin ηMax ηBar : ℝ} (hηMin : 0 < ηMin) (hηBar : 0 < ηBar) :
    0 < (cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar).1 ∧
      0 ≤ (cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar).2 ∧
      (cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar).2 ≤ 1 := by
  unfold cgGovernedParams
  split_ifs with hSol
  · obtain ⟨⟨hMin, _, hκ0, hκ1, _⟩, _⟩ := Classical.choose_spec hSol
    exact ⟨lt_of_lt_of_le hηMin hMin, hκ0, hκ1⟩
  · exact ⟨hηBar, le_rfl, zero_le_one⟩

/-- **Three-step computationally governed MPC step** (Section V, steps 1–3):
1. Compute the log-domain warm-start $\bar{\gamma}_k$ from the shifted primal slack $\bar{s}_k$;
2. Choose $(\eta_k, \kappa_k)$ via `cgGovernedParams` maximizing $\kappa - c\sqrt{\eta}$ and set
   $v_k = v_{k-1} + \kappa_k(r - v_{k-1})$;
3. Solve $\mathcal{P}_N(x_k, v_k)$ using the guarded longstep LDIPM
   (`Optimization.InteriorPoint.longstepGuardedIter`) starting from $(\bar{\gamma}_k, \eta_k)$
   until the stopping time `Optimization.InteriorPoint.longstepGuardedStopIter` at tolerance
   floor $\eta_f$. -/
noncomputable def cgMPCStep [Fintype ιx] [DecidableEq ιx] [Fintype ιu] [DecidableEq ιu]
    [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    (Q : Matrix ιx ιx ℝ) (R : Matrix ιu ιu ℝ) (P : Matrix ιx ιx ℝ)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (x : ιx → ℝ) (vPrev r : ιv → ℝ)
    (sBar : ιm → ℝ) (c ηPrev εs ηMin ηMax ηBar ηf : ℝ) :
    (Fin N → (ιu → ℝ)) × (ιv → ℝ) × (ιm → ℝ) × ℝ :=
  let H := condensedHessian A B Q R P N
  let W := condensedCrossMatrix A B Q R P Gx Gu N
  let γBar := logDomainWarmStart sBar ηPrev εs
  let d₀ := Optimization.InteriorPoint.logDomainNewtonDirConst H M γBar
  let d₁ := Optimization.InteriorPoint.logDomainNewtonDirSlope H
    (W *ᵥ Sum.elim x vPrev) M (Lx *ᵥ x + Lv *ᵥ vPrev + b) γBar
  let d₂ := Optimization.InteriorPoint.logDomainNewtonDirSlope H
    (W *ᵥ Sum.elim 0 (r - vPrev)) M (Lv *ᵥ (r - vPrev)) γBar
  let params := cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar
  let vNext := governedRef vPrev r params.2
  let cNext := W *ᵥ Sum.elim x vNext
  let bNext := Lx *ᵥ x + Lv *ᵥ vNext + b
  let K := Optimization.InteriorPoint.longstepGuardedStopIter H cNext M bNext ηf γBar params.1
  let state := Optimization.InteriorPoint.longstepGuardedIter H cNext M bNext ηf γBar params.1 K
  let z := Optimization.InteriorPoint.logDomainNewtonPrimal H cNext M bNext state.2 state.1
  (fun i a ↦ z (i, a), vNext, state.1, state.2)

/-- **Finite termination, feasibility, and suboptimality of `cgMPCStep`**: under $Q \succeq 0$,
$R \succ 0$, $P \succeq 0$, positive parameters $\eta_{\min}, \bar{\eta}, \eta_f > 0$, and strict
primal feasibility (Slater's condition) for the governed QP at $(x_k, v_k)$, the guarded longstep
LDIPM terminates in finite time at $(\gamma_{\mathrm{out}}, \eta_{\mathrm{out}})$ with
$0 < \eta_{\mathrm{out}} \le \eta_f$, returning a primal-feasible control sequence $\mu_k$ that
achieves cost within $m \eta_f$ of any feasible control sequence $\mu^*$. -/
theorem cgMPCStep_feasible_and_suboptimal [Fintype ιx] [DecidableEq ιx]
    [Fintype ιu] [DecidableEq ιu] [Fintype ιv] [Fintype ιm] [DecidableEq ιm]
    (A : Matrix ιx ιx ℝ) (B : Matrix ιx ιu ℝ)
    {Q : Matrix ιx ιx ℝ} {R : Matrix ιu ιu ℝ} {P : Matrix ιx ιx ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (Gx : Matrix ιx ιv ℝ) (Gu : Matrix ιu ιv ℝ) (N : ℕ)
    (M : Matrix ιm (Fin N × ιu) ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (x : ιx → ℝ) (vPrev r : ιv → ℝ)
    (sBar : ιm → ℝ) {c ηPrev εs ηMin ηMax ηBar ηf : ℝ}
    (hηMin : 0 < ηMin) (hηBar : 0 < ηBar) (hηf : 0 < ηf)
    (hSlater : ∃ μ₀ : Fin N → (ιu → ℝ), ∀ i : ιm,
      0 < (M *ᵥ (fun p : Fin N × ιu ↦ μ₀ p.1 p.2) +
        (Lx *ᵥ x + Lv *ᵥ (cgMPCStep A B Q R P Gx Gu N M Lx Lv b x vPrev r
          sBar c ηPrev εs ηMin ηMax ηBar ηf).2.1 + b)) i)
    {μStar : Fin N → (ιu → ℝ)}
    (hStarFeas : ∀ i : ιm,
      (M *ᵥ (fun p : Fin N × ιu ↦ μStar p.1 p.2) +
        (Lx *ᵥ x + Lv *ᵥ (cgMPCStep A B Q R P Gx Gu N M Lx Lv b x vPrev r
          sBar c ηPrev εs ηMin ηMax ηBar ηf).2.1 + b)) i ≥ 0) :
    let out := cgMPCStep A B Q R P Gx Gu N M Lx Lv b x vPrev r
      sBar c ηPrev εs ηMin ηMax ηBar ηf
    let b' := Lx *ᵥ x + Lv *ᵥ out.2.1 + b
    0 < out.2.2.2 ∧
    out.2.2.2 ≤ ηf ∧
    (∀ i : ιm, 0 ≤ (M *ᵥ (fun p : Fin N × ιu ↦ out.1 p.1 p.2) + b') i) ∧
    mpcCost A B Q R P Gx Gu x out.2.1 out.1 ≤
      mpcCost A B Q R P Gx Gu x out.2.1 μStar + (Fintype.card ιm : ℝ) * ηf := by
  intro out b'
  have hHPos := posDef_condensedHessian A B hQ hR hP N
  have hNormalPos : (Mᵀ * M + condensedHessian A B Q R P N).PosDef := by
    rw [add_comm]
    refine hHPos.add_posSemidef ?_
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self M
  set H := condensedHessian A B Q R P N
  set W := condensedCrossMatrix A B Q R P Gx Gu N
  set γBar := logDomainWarmStart sBar ηPrev εs
  set d₀ := Optimization.InteriorPoint.logDomainNewtonDirConst H M γBar
  set d₁ := Optimization.InteriorPoint.logDomainNewtonDirSlope H
    (W *ᵥ Sum.elim x vPrev) M (Lx *ᵥ x + Lv *ᵥ vPrev + b) γBar
  set d₂ := Optimization.InteriorPoint.logDomainNewtonDirSlope H
    (W *ᵥ Sum.elim 0 (r - vPrev)) M (Lv *ᵥ (r - vPrev)) γBar
  set params := cgGovernedParams c d₀ d₁ d₂ ηMin ηMax ηBar
  set cNext := W *ᵥ Sum.elim x out.2.1
  have hEta0Pos : 0 < params.1 := (cgGovernedParams_bounds c d₀ d₁ d₂ hηMin hηBar).1
  obtain ⟨μ₀, hμ₀⟩ := hSlater
  have hStrict : ∃ z₀ : (Fin N × ιu) → ℝ, ∀ i : ιm, 0 < (M *ᵥ z₀ + b') i :=
    ⟨fun p ↦ μ₀ p.1 p.2, hμ₀⟩
  obtain ⟨cH, hcHPos, hHlb⟩ := exists_pos_lower_bound_of_posDef hHPos
  have hSub : ∀ β : ℝ, Bornology.IsBounded
      { z : (Fin N × ιu) → ℝ | (1 / 2 : ℝ) * (z ⬝ᵥ (H *ᵥ z)) + cNext ⬝ᵥ z ≤ β ∧
        ∀ i : ιm, 0 ≤ (M *ᵥ z + b') i } := by
    intro β
    set C : ℝ := ∑ p : Fin N × ιu, |cNext p|
    set R_bnd : ℝ := Real.sqrt (max (4 * cH * β + 4 * C ^ 2) 0) / cH + 1
    refine (Metric.isBounded_ball (x := (0 : (Fin N × ιu) → ℝ)) (r := R_bnd)).subset
      fun z hz ↦ ?_
    have hAbsDot : |cNext ⬝ᵥ z| ≤ C * ‖z‖ := by
      simp only [dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hTerm : ∑ p : Fin N × ιu, |cNext p * z p| ≤
          ∑ p : Fin N × ιu, |cNext p| * ‖z‖ :=
        Finset.sum_le_sum fun p _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z p) (abs_nonneg _)
      exact hTerm.trans_eq (Finset.sum_mul _ _ _).symm
    have hLin : -(C * ‖z‖) ≤ cNext ⬝ᵥ z := by linarith [neg_abs_le (cNext ⬝ᵥ z)]
    have hQuad : cH * ‖z‖ ^ 2 ≤ z ⬝ᵥ (H *ᵥ z) := hHlb z
    have hLeBeta : (1 / 2 : ℝ) * (cH * ‖z‖ ^ 2) - C * ‖z‖ ≤ β := by linarith [hz.1]
    have hSqLe : (cH * ‖z‖) ^ 2 ≤ max (4 * cH * β + 4 * C ^ 2) 0 := by
      have hMul : 2 * cH ^ 2 * ‖z‖ ^ 2 - 4 * cH * C * ‖z‖ ≤ 4 * cH * β := by
        nlinarith
      have hCompSq : 0 ≤ (cH * ‖z‖ - 2 * C) ^ 2 := sq_nonneg _
      have hBound : (cH * ‖z‖) ^ 2 ≤ 4 * cH * β + 4 * C ^ 2 := by linarith
      exact hBound.trans (le_max_left _ _)
    have hNormLe : ‖z‖ ≤ Real.sqrt (max (4 * cH * β + 4 * C ^ 2) 0) / cH :=
      (le_div_iff₀ hcHPos).mpr (by
        rw [mul_comm]
        exact Real.le_sqrt_of_sq_le hSqLe)
    have hLt : ‖z‖ < R_bnd := by dsimp only [R_bnd]; linarith
    simpa [Metric.mem_ball, dist_zero_right] using hLt
  obtain ⟨hEtaPos, hEtaLeF, _, hFeasM, hSubAll⟩ :=
    Optimization.InteriorPoint.longstepGuardedStopIter_spec
      hHPos.posSemidef hStrict hSub hNormalPos hEta0Pos hηf γBar
  have hSubQP :
      (1 / 2 : ℝ) *
          (Optimization.InteriorPoint.logDomainNewtonPrimal (condensedHessian A B Q R P N)
              (W *ᵥ Sum.elim x out.2.1) M b' out.2.2.2 out.2.2.1 ⬝ᵥ
            (condensedHessian A B Q R P N *ᵥ
              Optimization.InteriorPoint.logDomainNewtonPrimal (condensedHessian A B Q R P N)
                (W *ᵥ Sum.elim x out.2.1) M b' out.2.2.2 out.2.2.1)) +
          (W *ᵥ Sum.elim x out.2.1) ⬝ᵥ
            Optimization.InteriorPoint.logDomainNewtonPrimal (condensedHessian A B Q R P N)
              (W *ᵥ Sum.elim x out.2.1) M b' out.2.2.2 out.2.2.1 ≤
        (1 / 2 : ℝ) *
            ((fun p : Fin N × ιu ↦ μStar p.1 p.2) ⬝ᵥ
              (condensedHessian A B Q R P N *ᵥ (fun p : Fin N × ιu ↦ μStar p.1 p.2))) +
          (W *ᵥ Sum.elim x out.2.1) ⬝ᵥ (fun p : Fin N × ιu ↦ μStar p.1 p.2) +
          (Fintype.card ιm : ℝ) * out.2.2.2 :=
    hSubAll (fun p ↦ μStar p.1 p.2) hStarFeas
  refine ⟨hEtaPos, hEtaLeF, hFeasM, ?_⟩
  have hQuadOut := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x out.2.1 out.1
  have hQuadStar := mpcCost_eq_condensed_quad A B hQ hR hP Gx Gu N x out.2.1 μStar
  dsimp only at hQuadOut hQuadStar
  have hEtaLe : (Fintype.card ιm : ℝ) * out.2.2.2 ≤ (Fintype.card ιm : ℝ) * ηf :=
    mul_le_mul_of_nonneg_left hEtaLeF (Nat.cast_nonneg _)
  have hUOutEq : (fun p : Fin N × ιu ↦ out.1 p.1 p.2) =
      Optimization.InteriorPoint.logDomainNewtonPrimal (condensedHessian A B Q R P N)
        (W *ᵥ Sum.elim x out.2.1) M b' out.2.2.2 out.2.2.1 := by
    ext ⟨i, a⟩; rfl
  rw [hUOutEq, dotProduct_comm _ (W *ᵥ Sum.elim x out.2.1)] at hQuadOut
  rw [dotProduct_comm (fun p : Fin N × ιu ↦ μStar p.1 p.2) (W *ᵥ Sum.elim x out.2.1)] at hQuadStar
  linarith

end ComputationalGovernorLP

/-! ### 3. Appendix: Four-Point Interpolation and Elimination of $\hat{d}_4$ -/

section AppendixFourPoint

variable {ιm ιp ιx ιv : Type*}

private lemma bilinear_invSqrt_combine {ι : Type*}
    {q s₁ s₂ s : ℝ} (hs : s = q * s₁ + (1 - q) * s₂) (hsNe : s ≠ 0)
    (lhs₁ lhs₂ u₁ u₂ c : ι → ℝ)
    (h1 : lhs₁ = s₁ • (u₁ + c)) (h2 : lhs₂ = s₂ • (u₂ + c)) :
    q • lhs₁ + (1 - q) • lhs₂ = s • (s⁻¹ • ((q * s₁) • u₁ + ((1 - q) * s₂) • u₂) + c) := by
  rw [h1, h2]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hCancel : s * s⁻¹ = 1 := mul_inv_cancel₀ hsNe
  calc
    q * (s₁ * (u₁ i + c i)) + (1 - q) * (s₂ * (u₂ i + c i))
        = (q * s₁ * u₁ i + (1 - q) * s₂ * u₂ i) + (q * s₁ + (1 - q) * s₂) * c i := by ring
    _ = (s * s⁻¹) * (q * s₁ * u₁ i + (1 - q) * s₂ * u₂ i) + s * c i := by
          rw [hCancel, one_mul, hs]
    _ = s * (s⁻¹ * (q * s₁ * u₁ i + (1 - q) * s₂ * u₂ i) + c i) := by ring

/-- **Appendix bilinear primal and Newton direction combination**:
Given four solutions $(\mu_1, \hat{d}_1)$, $(\mu_2, \hat{d}_2)$, $(\mu_3, \hat{d}_3)$,
$(\mu_4, \hat{d}_4)$ of `Optimization.InteriorPoint.IsLogDomainNewtonStep` at
$(\eta_1, \kappa_1)$, $(\eta_1, \kappa_2)$, $(\eta_2, \kappa_1)$, $(\eta_2, \kappa_2)$
with $\eta_1, \eta_2, \eta > 0$, and scalars $p, q \in \mathbb{R}$ satisfying
$\kappa = p \kappa_1 + (1 - p)\kappa_2$ and
$\eta^{-1/2} = q \eta_1^{-1/2} + (1 - q)\eta_2^{-1/2}$, let
$\bar{\mu}_1 = p \mu_1 + (1 - p)\mu_2$, $\bar{\mu}_2 = p \mu_3 + (1 - p)\mu_4$,
$\bar{d}_1 = p \hat{d}_1 + (1 - p)\hat{d}_2$, and
$\bar{d}_2 = p \hat{d}_3 + (1 - p)\hat{d}_4$.
Then $d = q \bar{d}_1 + (1 - q) \bar{d}_2$ and the $\sqrt{\eta}$-rescaled primal combination
$\mu = \sqrt{\eta}\,(q \eta_1^{-1/2} \bar{\mu}_1 + (1 - q)\eta_2^{-1/2} \bar{\mu}_2)$
(which satisfies $\sqrt{\eta} = \tilde{q}\sqrt{\eta_1} + (1 - \tilde{q})\sqrt{\eta_2}$ with
$\tilde{q} = q \sqrt{\eta / \eta_1}$) solve `Optimization.InteriorPoint.IsLogDomainNewtonStep`
at $(\eta, \kappa)$. -/
theorem fourPoint_bilinear_primal_and_dir [Fintype ιm] [Fintype ιp] [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ)
    {η₁ η₂ η κ₁ κ₂ κ p q : ℝ} (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : 0 < η)
    (hκEq : κ = p * κ₁ + (1 - p) * κ₂)
    (hSqrtEq : (Real.sqrt η)⁻¹ = q * (Real.sqrt η₁)⁻¹ + (1 - q) * (Real.sqrt η₂)⁻¹)
    {μ₁ μ₂ μ₃ μ₄ : ιp → ℝ} {dHat₁ dHat₂ dHat₃ dHat₄ : ιm → ℝ}
    (h1 : Optimization.InteriorPoint.IsLogDomainNewtonStep H
      (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) M
      (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) η₁ γ dHat₁ μ₁)
    (h2 : Optimization.InteriorPoint.IsLogDomainNewtonStep H
      (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) M
      (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) η₁ γ dHat₂ μ₂)
    (h3 : Optimization.InteriorPoint.IsLogDomainNewtonStep H
      (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) M
      (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) η₂ γ dHat₃ μ₃)
    (h4 : Optimization.InteriorPoint.IsLogDomainNewtonStep H
      (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) M
      (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) η₂ γ dHat₄ μ₄) :
    let μBar₁ := p • μ₁ + (1 - p) • μ₂
    let μBar₂ := p • μ₃ + (1 - p) • μ₄
    let dBar₁ := p • dHat₁ + (1 - p) • dHat₂
    let dBar₂ := p • dHat₃ + (1 - p) • dHat₄
    let μ := Real.sqrt η • ((q * (Real.sqrt η₁)⁻¹) • μBar₁ +
      ((1 - q) * (Real.sqrt η₂)⁻¹) • μBar₂)
    let d := q • dBar₁ + (1 - q) • dBar₂
    Optimization.InteriorPoint.IsLogDomainNewtonStep H
      (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ) M
      (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b) η γ d μ := by
  intro μBar₁ μBar₂ dBar₁ dBar₂ μ d
  rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff] at h1 h2 h3 h4 ⊢
  have hS1Pos : 0 < Real.sqrt η₁ := Real.sqrt_pos.mpr hη₁
  have hS2Pos : 0 < Real.sqrt η₂ := Real.sqrt_pos.mpr hη₂
  have hSPos : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hRefEq : governedRef v₀ r κ = p • governedRef v₀ r κ₁ + (1 - p) • governedRef v₀ r κ₂ := by
    ext j; simp only [governedRef, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hκEq]
    ring
  have hCEq : Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ =
      p • (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) +
        (1 - p) • (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) := by
    rw [hRefEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hBEq : Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b =
      p • (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) +
        (1 - p) • (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) := by
    rw [hRefEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hRow1 : ∀ (η₀ : ℝ), 0 < Real.sqrt η₀ → ∀ (u₁ u₂ : ιp → ℝ) (e₁ e₂ : ιm → ℝ),
      (Real.sqrt η₀ • Mᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₁ i) =
        H *ᵥ u₁ + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) →
      (Real.sqrt η₀ • Mᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₂ i) =
        H *ᵥ u₂ + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) →
      Mᵀ *ᵥ (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * (p • e₁ + (1 - p) • e₂) i) =
        (Real.sqrt η₀)⁻¹ •
          (H *ᵥ (p • u₁ + (1 - p) • u₂) + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ)) := by
    intro η₀ hη₀ u₁ u₂ e₁ e₂ hA hB
    have hA' : Mᵀ *ᵥ (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₁ i) =
        (Real.sqrt η₀)⁻¹ • (H *ᵥ u₁ + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁)) := by
      rw [← hA, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul]
    have hB' : Mᵀ *ᵥ (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₂ i) =
        (Real.sqrt η₀)⁻¹ • (H *ᵥ u₂ + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂)) := by
      rw [← hB, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul]
    have hVec : (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * (p • e₁ + (1 - p) • e₂) i) =
        p • (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₁ i) +
          (1 - p) • (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * e₂ i) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hA', hB', hCEq,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hRow2 : ∀ (η₀ : ℝ), 0 < Real.sqrt η₀ → ∀ (u₁ u₂ : ιp → ℝ) (e₁ e₂ : ιm → ℝ),
      (Real.sqrt η₀ • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₁ i) =
        M *ᵥ u₁ + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) →
      (Real.sqrt η₀ • fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₂ i) =
        M *ᵥ u₂ + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) →
      (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * (p • e₁ + (1 - p) • e₂) i) =
        (Real.sqrt η₀)⁻¹ •
          (M *ᵥ (p • u₁ + (1 - p) • u₂) + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b)) := by
    intro η₀ hη₀ u₁ u₂ e₁ e₂ hA hB
    have hA' : (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₁ i) =
        (Real.sqrt η₀)⁻¹ • (M *ᵥ u₁ + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b)) := by
      rw [← hA, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul]
    have hB' : (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₂ i) =
        (Real.sqrt η₀)⁻¹ • (M *ᵥ u₂ + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b)) := by
      rw [← hB, smul_smul, inv_mul_cancel₀ hη₀.ne', one_smul]
    have hVec : (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * (p • e₁ + (1 - p) • e₂) i) =
        p • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₁ i) +
          (1 - p) • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * e₂ i) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hVec, hA', hB', hBEq, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  constructor
  · have hDVec : (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) =
        q • (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * dBar₁ i) +
          (1 - q) • (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * dBar₂ i) := by
      ext i; simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hDualInv : Mᵀ *ᵥ (fun i ↦ Real.exp (γ i) + Real.exp (γ i) * d i) =
        (Real.sqrt η)⁻¹ • (H *ᵥ μ + (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ)) := by
      rw [hDVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hComb := bilinear_invSqrt_combine hSqrtEq (inv_ne_zero hSPos.ne')
        (Mᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * dBar₁ i)
        (Mᵀ *ᵥ fun i ↦ Real.exp (γ i) + Real.exp (γ i) * dBar₂ i)
        (H *ᵥ μBar₁) (H *ᵥ μBar₂) (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ)
        (hRow1 η₁ hS1Pos μ₁ μ₂ dHat₁ dHat₂ h1.1 h2.1)
        (hRow1 η₂ hS2Pos μ₃ μ₄ dHat₃ dHat₄ h3.1 h4.1)
      have hHμ : H *ᵥ μ = (Real.sqrt η)⁻¹⁻¹ •
          ((q * (Real.sqrt η₁)⁻¹) • (H *ᵥ μBar₁) +
            ((1 - q) * (Real.sqrt η₂)⁻¹) • (H *ᵥ μBar₂)) := by
        simp only [μ, inv_inv, Matrix.mulVec_add, Matrix.mulVec_smul]
      rwa [← hHμ] at hComb
    rw [hDualInv, smul_smul, mul_inv_cancel₀ hSPos.ne', one_smul]
  · have hDVec : (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) =
        q • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * dBar₁ i) +
          (1 - q) • (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * dBar₂ i) := by
      ext i; simp only [d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hPrimInv : (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * d i) =
        (Real.sqrt η)⁻¹ • (M *ᵥ μ + (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b)) := by
      rw [hDVec]
      have hComb := bilinear_invSqrt_combine hSqrtEq (inv_ne_zero hSPos.ne')
        (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * dBar₁ i)
        (fun i ↦ Real.exp (-γ i) - Real.exp (-γ i) * dBar₂ i)
        (M *ᵥ μBar₁) (M *ᵥ μBar₂) (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b)
        (hRow2 η₁ hS1Pos μ₁ μ₂ dHat₁ dHat₂ h1.2 h2.2)
        (hRow2 η₂ hS2Pos μ₃ μ₄ dHat₃ dHat₄ h3.2 h4.2)
      have hMμ : M *ᵥ μ = (Real.sqrt η)⁻¹⁻¹ •
          ((q * (Real.sqrt η₁)⁻¹) • (M *ᵥ μBar₁) +
            ((1 - q) * (Real.sqrt η₂)⁻¹) • (M *ᵥ μBar₂)) := by
        simp only [μ, inv_inv, Matrix.mulVec_add, Matrix.mulVec_smul]
      rwa [← hMμ] at hComb
    rw [hPrimInv, smul_smul, mul_inv_cancel₀ hSPos.ne', one_smul]

/-- **Counterexample to unscaled bilinear primal combination in `\label{eq:collectionOfEqs}`**:
When $\eta_1 = 1$, $\eta_2 = 4$, $q = \frac{1}{2}$ (so $\eta = \frac{16}{9}$), $H = M = 1$,
$b = 0$, $x = v_0 = r = 0$, and $\gamma = 0$, the exact Newton primal solutions are $\mu_1 = 1$
and $\mu_3 = 2$, so the unscaled combination $\mu_{\mathrm{unscaled}} = \frac{1}{2}(1) +
\frac{1}{2}(2) = \frac{3}{2}$ violates `IsLogDomainNewtonStep` at $(\eta, \kappa)$, whereas the
$\sqrt{\eta}$-rescaled combination $\mu = \frac{4}{3}$ from `fourPoint_bilinear_primal_and_dir`
satisfies it. -/
theorem fourPoint_unscaled_primal_counterexample :
    ∃ (M H : Matrix (Fin 1) (Fin 1) ℝ) (Lx : Matrix (Fin 1) (Fin 1) ℝ)
      (Lv : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (Wx : Matrix (Fin 1) (Fin 1) ℝ) (Wv : Matrix (Fin 1) (Fin 1) ℝ)
      (x : Fin 1 → ℝ) (v₀ r : Fin 1 → ℝ) (γ : Fin 1 → ℝ)
      (η₁ η₂ η κ₁ κ₂ κ p q : ℝ)
      (μ₁ μ₂ μ₃ μ₄ : Fin 1 → ℝ) (dHat₁ dHat₂ dHat₃ dHat₄ : Fin 1 → ℝ),
      0 < η₁ ∧ 0 < η₂ ∧ 0 < η ∧
      κ = p * κ₁ + (1 - p) * κ₂ ∧
      (Real.sqrt η)⁻¹ = q * (Real.sqrt η₁)⁻¹ + (1 - q) * (Real.sqrt η₂)⁻¹ ∧
      Optimization.InteriorPoint.IsLogDomainNewtonStep H
        (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) M
        (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) η₁ γ dHat₁ μ₁ ∧
      Optimization.InteriorPoint.IsLogDomainNewtonStep H
        (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) M
        (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) η₁ γ dHat₂ μ₂ ∧
      Optimization.InteriorPoint.IsLogDomainNewtonStep H
        (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₁) M
        (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₁ + b) η₂ γ dHat₃ μ₃ ∧
      Optimization.InteriorPoint.IsLogDomainNewtonStep H
        (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ₂) M
        (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ₂ + b) η₂ γ dHat₄ μ₄ ∧
      ¬ Optimization.InteriorPoint.IsLogDomainNewtonStep H
          (Wx *ᵥ x + Wv *ᵥ governedRef v₀ r κ) M
          (Lx *ᵥ x + Lv *ᵥ governedRef v₀ r κ + b) η γ
          (q • (p • dHat₁ + (1 - p) • dHat₂) + (1 - q) • (p • dHat₃ + (1 - p) • dHat₄))
          (q • (p • μ₁ + (1 - p) • μ₂) + (1 - q) • (p • μ₃ + (1 - p) • μ₄)) := by
  refine ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 16 / 9, 0, 1, 0, 1, 1 / 2,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ 2,
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, ?_⟩
  have hS1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hS4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hS16 : Real.sqrt (16 / 9) = 4 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS1, hS4, hS16]; norm_num
  · rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff]; constructor <;> ext i <;> simp [hS1]
  · rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff]; constructor <;> ext i <;> simp [hS1]
  · rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff]
    constructor <;> ext i <;> simp [hS4]
  · rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff]
    constructor <;> ext i <;> simp [hS4]
  · rw [Optimization.InteriorPoint.isLogDomainNewtonStep_iff]
    rintro ⟨hDual, _⟩; have h0 := congrFun hDual 0; simp [hS16] at h0; norm_num at h0

/-- Affine interpolation parameters $(p, q)$ defined in the Appendix (`\label{eq:collectionOfEqs}`
and `\label{eq:computingTheDs}`):
$p = a_0 + a_1 \kappa$ and $q = b_0 + b_1 \eta^{-1/2}$, where
$a_0 = -\kappa_2(\kappa_1 - \kappa_2)^{-1}$, $a_1 = (\kappa_1 - \kappa_2)^{-1}$,
$b_0 = -\eta_2^{-1/2}(\eta_1^{-1/2} - \eta_2^{-1/2})^{-1}$,
$b_1 = (\eta_1^{-1/2} - \eta_2^{-1/2})^{-1}$. -/
noncomputable def fourPointParams (η₁ η₂ κ₁ κ₂ η κ : ℝ) : ℝ × ℝ :=
  let a₀ := -κ₂ * (κ₁ - κ₂)⁻¹
  let a₁ := (κ₁ - κ₂)⁻¹
  let s₁ := (Real.sqrt η₁)⁻¹
  let s₂ := (Real.sqrt η₂)⁻¹
  let b₀ := -s₂ * (s₁ - s₂)⁻¹
  let b₁ := (s₁ - s₂)⁻¹
  (a₀ + a₁ * κ, b₀ + b₁ * (Real.sqrt η)⁻¹)

/-- Exact affine interpolation identities:
$p \kappa_1 + (1 - p) \kappa_2 = \kappa$ and
$q \eta_1^{-1/2} + (1 - q) \eta_2^{-1/2} = \eta^{-1/2}$ whenever $\kappa_1 \ne \kappa_2$,
$\eta_1, \eta_2 > 0$, and $\eta_1 \ne \eta_2$. -/
theorem fourPointParams_affine_match {η₁ η₂ κ₁ κ₂ : ℝ}
    (hκ : κ₁ ≠ κ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ ≠ η₂) (η κ : ℝ) :
    let pq := fourPointParams η₁ η₂ κ₁ κ₂ η κ
    pq.1 * κ₁ + (1 - pq.1) * κ₂ = κ ∧
      pq.2 * (Real.sqrt η₁)⁻¹ + (1 - pq.2) * (Real.sqrt η₂)⁻¹ = (Real.sqrt η)⁻¹ := by
  intro pq
  have hκSub : κ₁ - κ₂ ≠ 0 := sub_ne_zero.mpr hκ
  have hSqrtNe : Real.sqrt η₁ ≠ Real.sqrt η₂ := fun hEq ↦ hη ((Real.sqrt_inj
    (le_of_lt hη₁) (le_of_lt hη₂)).mp hEq)
  have hS1Pos : 0 < Real.sqrt η₁ := Real.sqrt_pos.mpr hη₁
  have hS2Pos : 0 < Real.sqrt η₂ := Real.sqrt_pos.mpr hη₂
  have hInvSub : (Real.sqrt η₁)⁻¹ - (Real.sqrt η₂)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun hEq ↦ hSqrtNe (inv_inj.mp hEq))
  dsimp only [pq, fourPointParams]
  constructor
  · field_simp [hκSub]; ring
  · field_simp [hInvSub]; ring

/-- **Appendix four-point interpolation & $\hat{d}_4$ elimination**
(`\label{eq:bigNewtonEq_1}`–`\label{eq:d4}`):
Given the four sampled Newton directions
$\hat{d}_1 = d(\gamma, \eta_1, \kappa_1)$, $\hat{d}_2 = d(\gamma, \eta_1, \kappa_2)$,
$\hat{d}_3 = d(\gamma, \eta_2, \kappa_1)$, $\hat{d}_4 = d(\gamma, \eta_2, \kappa_2)$:
1. Their bilinear combination $q(p \hat{d}_1 + (1 - p)\hat{d}_2) +
   (1 - q)(p \hat{d}_3 + (1 - p)\hat{d}_4)$ equals $d(\gamma, \eta, \kappa)$ for all $\eta > 0$;
2. Expanding $p = a_0 + a_1 \kappa$ and $q = b_0 + b_1 \eta^{-1/2}$ yields
   $d_0 + \eta^{-1/2} d_1 + (\kappa / \sqrt{\eta}) d_2 + \kappa d_3$
   with $c_1, c_2, c_3, c_4$;
3. Since $d_3 = 0$, $\hat{d}_4 = b_0 (1 - b_0)^{-1} (\hat{d}_1 - \hat{d}_2) + \hat{d}_3$,
allowing $(d_0, d_1, d_2)$ to be computed from only three Newton
   directions $(\hat{d}_1, \hat{d}_2, \hat{d}_3)$. -/
theorem fourPoint_newton_interpolation [Fintype ιm] [DecidableEq ιm]
    [Fintype ιp] [DecidableEq ιp] [Fintype ιx] [Fintype ιv]
    (M : Matrix ιm ιp ℝ) (Lx : Matrix ιm ιx ℝ) (Lv : Matrix ιm ιv ℝ) (b : ιm → ℝ)
    (H : Matrix ιp ιp ℝ) (Wx : Matrix ιp ιx ℝ) (Wv : Matrix ιp ιv ℝ)
    (x : ιx → ℝ) (v₀ r : ιv → ℝ) (γ : ιm → ℝ)
    {η₁ η₂ κ₁ κ₂ : ℝ} (hκ : κ₁ ≠ κ₂) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) (hη : η₁ ≠ η₂) :
    let dHat₁ := condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η₁ κ₁
    let dHat₂ := condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η₁ κ₂
    let dHat₃ := condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η₂ κ₁
    let dHat₄ := condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η₂ κ₂
    let a₀ := -κ₂ * (κ₁ - κ₂)⁻¹
    let a₁ := (κ₁ - κ₂)⁻¹
    let s₁ := (Real.sqrt η₁)⁻¹
    let s₂ := (Real.sqrt η₂)⁻¹
    let b₀ := -s₂ * (s₁ - s₂)⁻¹
    let b₁ := (s₁ - s₂)⁻¹
    let c₁ := a₀ • dHat₁ + (1 - a₀) • dHat₂
    let c₂ := a₁ • (dHat₁ - dHat₂)
    let c₃ := a₀ • dHat₃ + (1 - a₀) • dHat₄
    let c₄ := a₁ • (dHat₃ - dHat₄)
    let d₀ := b₀ • c₁ + (1 - b₀) • c₃
    let d₁ := b₁ • (c₁ - c₃)
    let d₂ := b₁ • (c₂ - c₄)
    let d₃ := b₀ • c₂ + (1 - b₀) • c₄
    (∀ η κ : ℝ, 0 < η →
      condensedNewtonDir M Lx Lv b H Wx Wv x v₀ r γ η κ =
        d₀ + (1 / Real.sqrt η) • d₁ + (κ / Real.sqrt η) • d₂ + κ • d₃) ∧
    d₃ = 0 ∧
    dHat₄ = (b₀ * (1 - b₀)⁻¹) • (dHat₁ - dHat₂) + dHat₃ := by
  intro dHat₁ dHat₂ dHat₃ dHat₄ a₀ a₁ s₁ s₂ b₀ b₁ c₁ c₂ c₃ c₄ d₀ d₁ d₂ d₃
  obtain ⟨B₀, B₁, B₂, hBilin⟩ := prop_dParam M Lx Lv b H Wx Wv x v₀ r γ
  have h1 := hBilin η₁ κ₁ hη₁; have h2 := hBilin η₁ κ₂ hη₁
  have h3 := hBilin η₂ κ₁ hη₂; have h4 := hBilin η₂ κ₂ hη₂
  have hκSub : κ₁ - κ₂ ≠ 0 := sub_ne_zero.mpr hκ
  have hSqrtNe : Real.sqrt η₁ ≠ Real.sqrt η₂ := fun hEq ↦ hη ((Real.sqrt_inj
    (le_of_lt hη₁) (le_of_lt hη₂)).mp hEq)
  have hS1Pos : 0 < Real.sqrt η₁ := Real.sqrt_pos.mpr hη₁
  have hS2Pos : 0 < Real.sqrt η₂ := Real.sqrt_pos.mpr hη₂
  have hInvSub : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr (fun hEq ↦ hSqrtNe (inv_inj.mp hEq))
  have hOneSubB0 : 1 - b₀ ≠ 0 := by
    dsimp only [b₀]
    have hEq : 1 - -s₂ * (s₁ - s₂)⁻¹ = s₁ * (s₁ - s₂)⁻¹ := by field_simp [hInvSub]; ring
    rw [hEq]
    exact mul_ne_zero (inv_ne_zero (ne_of_gt hS1Pos)) (inv_ne_zero hInvSub)
  have hd3Zero : d₃ = 0 := by
    ext i
    have h1i := congrFun h1 i; have h2i := congrFun h2 i
    have h3i := congrFun h3 i; have h4i := congrFun h4 i
    simp only [d₃, c₂, c₄, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul, dHat₁, dHat₂, dHat₃, dHat₄, h1i, h2i, h3i, h4i]
    dsimp only [a₁, b₀, s₁, s₂]; field_simp [hκSub, hInvSub]; ring
  have hd4Eq : dHat₄ = (b₀ * (1 - b₀)⁻¹) • (dHat₁ - dHat₂) + dHat₃ := by
    ext i
    have hd3i := congrFun hd3Zero i
    simp only [d₃, c₂, c₄, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul] at hd3i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have ha1Ne : a₁ ≠ 0 := inv_ne_zero hκSub
    have hMul : a₁ * (b₀ * (dHat₁ i - dHat₂ i) + (1 - b₀) * (dHat₃ i - dHat₄ i)) = 0 := by
      linear_combination hd3i
    have hInner : b₀ * (dHat₁ i - dHat₂ i) + (1 - b₀) * (dHat₃ i - dHat₄ i) = 0 :=
      (mul_eq_zero.mp hMul).resolve_left ha1Ne
    field_simp [hOneSubB0]; linarith
  refine ⟨fun η κ hηPos ↦ ?_, hd3Zero, hd4Eq⟩
  have hTarget := hBilin η κ hηPos
  obtain ⟨hpMatch, hqMatch⟩ := fourPointParams_affine_match hκ hη₁ hη₂ hη η κ
  dsimp only [fourPointParams] at hpMatch hqMatch
  ext i
  have hti := congrFun hTarget i
  have h1i := congrFun h1 i; have h2i := congrFun h2 i
  have h3i := congrFun h3 i; have h4i := congrFun h4 i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    d₀, d₁, d₂, d₃, c₁, c₂, c₃, c₄, dHat₁, dHat₂, dHat₃, dHat₄, hti, h1i, h2i, h3i, h4i]
  dsimp only [a₀, a₁, b₀, b₁, s₁, s₂]; field_simp [hκSub, hInvSub]; ring

end AppendixFourPoint

/-! ### 4. Linear Bicycle Model and Box Constraints (Section VI) -/

section LinearBicycleModel

/-- Continuous-time state matrix $A_c \in M_3(\mathbb{R})$ of the linear lateral bicycle model
with state $x = (\beta, r, y)$, longitudinal velocity $U_x$, vehicle
mass $m$, yaw moment of inertia $I_{zz}$, front/rear cornering stiffnesses $C_{\alpha f},
C_{\alpha r}$, and axle-to-CG distances $a, b$. -/
noncomputable def bicycleContinuousA (Ux m Izz Caf Car a b : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-(Caf + Car) / (m * Ux), -(a * Caf - b * Car) / (m * Ux ^ 2) - 1, 0;
     -(a * Caf - b * Car) / Izz, -(a ^ 2 * Caf + b ^ 2 * Car) / (Izz * Ux), 0;
     Ux, 0, 0]

/-- Continuous-time input matrix $B_c \in M_{3, 1}(\mathbb{R})$ of the linear lateral bicycle
model for steering input $u = \delta$. -/
noncomputable def bicycleContinuousB (Ux m Izz Caf a : ℝ) : Matrix (Fin 3) (Fin 1) ℝ :=
  !![Caf / (m * Ux); a * Caf / Izz; 0]

/-- State weighting matrix $Q = \mathrm{diag}(1, 1, 10) \in M_3(\mathbb{R})$ of the Section VI
bicycle MPC controller. -/
def bicycleWeightQ : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 10]

/-- Control weighting matrix $R = 1 \in M_1(\mathbb{R})$ of the Section VI bicycle MPC
controller. -/
def bicycleWeightR : Matrix (Fin 1) (Fin 1) ℝ := !![1]

/-- Positive definiteness $Q \succ 0$ of `bicycleWeightQ`. -/
theorem bicycleWeightQ_posDef : bicycleWeightQ.PosDef := by
  have hEq : bicycleWeightQ = Matrix.diagonal ![1, 1, (10 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bicycleWeightQ]
  rw [hEq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- Positive definiteness $R \succ 0$ of `bicycleWeightR`. -/
theorem bicycleWeightR_posDef : bicycleWeightR.PosDef := by
  have hEq : bicycleWeightR = Matrix.diagonal ![(1 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j; simp [bicycleWeightR]
  rw [hEq, Matrix.posDef_diagonal_iff]; intro i; fin_cases i; norm_num

/-- Assumption 3 satisfaction $Q \succ 0, R \succ 0$ for `(bicycleWeightQ, bicycleWeightR)`. -/
theorem bicycleWeight_isAssumption3 : IsAssumption3 bicycleWeightQ bicycleWeightR :=
  ⟨bicycleWeightQ_posDef, bicycleWeightR_posDef⟩

/-- Polyhedral constraint matrix $Y \in M_{8, 4}(\mathbb{R})$ enforcing the Section VI box
constraints $(\beta, r, y, \delta) \in [-0.2, 0.2] \times [-4, 4] \times [-4, 4] \times [-1, 1]$. -/
def bicycleConstraintY : Matrix (Fin 8) (Fin 4) ℝ :=
  !![ 1,  0,  0,  0; -1,  0,  0,  0; 0,  1,  0,  0; 0, -1,  0,  0;
      0,  0,  1,  0;  0,  0, -1,  0; 0,  0,  0,  1; 0,  0,  0, -1]

/-- Right-hand side bound vector $h \in \mathbb{R}^8$ for the Section VI box constraints
$\beta \in [-0.2, 0.2]$, $r \in [-4, 4]$, $y \in [-4, 4]$, $\delta \in [-1, 1]$. -/
noncomputable def bicycleConstraintH : Fin 8 → ℝ := ![1 / 5, 1 / 5, 4, 4, 4, 4, 1, 1]

/-- The Section VI bicycle constraint polyhedron
$\mathcal{Y}_{\mathrm{bic}} = \{ y \mid Y y \le h \}$ equals the compact box
$[-0.2, 0.2] \times [-4, 4] \times [-4, 4] \times [-1, 1]$ and contains the origin in its
interior. -/
theorem bicycleConstraintSet_compact_and_zero_interior :
    let lo : Fin 4 → ℝ := ![-(1 / 5), -4, -4, -1]
    let hi : Fin 4 → ℝ := ![1 / 5, 4, 4, 1]
    constraintSet bicycleConstraintY bicycleConstraintH = Set.Icc lo hi ∧
      IsCompact (constraintSet bicycleConstraintY bicycleConstraintH) ∧
      (0 : Fin 4 → ℝ) ∈ interior (constraintSet bicycleConstraintY bicycleConstraintH) := by
  intro lo hi
  have hEq : constraintSet bicycleConstraintY bicycleConstraintH = Set.Icc lo hi := by
    ext y; rw [mem_constraintSet_iff]
    simp only [Set.mem_Icc, Pi.le_def, bicycleConstraintY, bicycleConstraintH, lo, hi]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i
        · have h1 := hy 1; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h1 ⊢; linarith
        · have h3 := hy 3; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h3 ⊢; linarith
        · have h5 := hy 5; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h5 ⊢; linarith
        · have h7 := hy 7; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h7 ⊢; linarith
      · fin_cases i
        · have h0 := hy 0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h0 ⊢; linarith
        · have h2 := hy 2; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h2 ⊢; linarith
        · have h4 := hy 4; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h4 ⊢; linarith
        · have h6 := hy 6; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at h6 ⊢; linarith
    · rintro ⟨hLo, hHi⟩ i
      have hLo0 := hLo 0; have hLo1 := hLo 1; have hLo2 := hLo 2; have hLo3 := hLo 3
      have hHi0 := hHi 0; have hHi1 := hHi 1; have hHi2 := hHi 2; have hHi3 := hHi 3
      simp at hLo0 hLo1 hLo2 hLo3 hHi0 hHi1 hHi2 hHi3
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith
  have hCompact : IsCompact (constraintSet bicycleConstraintY bicycleConstraintH) := by
    rw [hEq]; exact isCompact_Icc
  have hZeroInt :
      (0 : Fin 4 → ℝ) ∈ interior (constraintSet bicycleConstraintY bicycleConstraintH) := by
    have hPi : constraintSet bicycleConstraintY bicycleConstraintH =
        Set.pi Set.univ fun i : Fin 4 ↦ Set.Icc (lo i) (hi i) := by
      rw [hEq]; ext y; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i <;> simp [lo, hi]
  exact ⟨hEq, hCompact, hZeroInt⟩

end LinearBicycleModel

/-! ### 5. Non-Degenerate Intended-Domain Tracking MPC Witness -/

section IntendedDomainWitness

private lemma posDef_singleton_of_pos {c : ℝ} (hc : 0 < c) : (!![c]).PosDef := by
  have hEq : (!![c] : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal ![c] := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [hEq, Matrix.posDef_diagonal_iff]
  intro i; fin_cases i; exact hc

/-- **Non-degenerate intended-domain witness**: an open-loop unstable scalar tracking system
($A = 1$, $B = 1$, $C = [1, -1]^\top$, $D = 0$, $E = 1$, $F = 0$, $G_x = 1$, $G_u = 0$,
$G_z = 1$, polyhedron $\mathcal{Y} = [-1, 1]$, weights $Q = 1, R = 2$, exact DARE solution
$P = 2 \succ 0$ with stabilizing gain $K = \frac{1}{2}$, horizon $N = 1$, target reference
$r = \frac{1}{2} \in \mathrm{Int}\,\mathcal{V}$, and nonzero initial condition $x_0 = \frac{1}{4}$
with $(x_0, 0) \in \Gamma_1$) satisfying Assumptions 1–4 and `Matrix.IsStabilizingDARE`
simultaneously. -/
theorem intendedDomainTrackingMPCWitness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let C : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let D : Matrix (Fin 2) (Fin 1) ℝ := 0
    let E : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let F : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gx : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Gu : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Gz : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let Y : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; -1, 0; 0, -1]
    let h : Fin 4 → ℝ := fun _ ↦ 1
    let Q : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let R : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let P : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let r : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1 / 4
    let v₀ : Fin 1 → ℝ := 0
    ¬ A.IsSchurStable ∧
    IsAssumption1 A B Y h ∧
    IsEquilibriumBasis A B E F Gx Gu Gz ∧
    IsAssumption2 Gz ∧
    IsAssumption3 Q R ∧
    P.PosDef ∧
    Matrix.IsStabilizingDARE A B Q R P ∧
    IsAssumption4 C D Gx Gu Y h r ∧
    (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h 1 := by
  intro A B C D E F Gx Gu Gz Y h Q R P r x₀ v₀
  have hNotSchur : ¬ A.IsSchurStable := by
    intro hS
    have hComp : Filter.Tendsto (fun k : ℕ ↦ (A ^ k) 0 0) Filter.atTop (nhds 0) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp (Matrix.isSchurStable_iff.mp hS)) 0)) 0
    have hOne : (fun k : ℕ ↦ (A ^ k) 0 0) = fun _ ↦ (1 : ℝ) := by
      ext k
      induction k with
      | zero => simp [A]
      | succ k ih => rw [pow_succ, Matrix.mul_apply]; simp [A, ih]
    rw [hOne] at hComp
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hComp)
  have hClosedSchur : (A - B * !![(1 / 2 : ℝ)]).IsSchurStable := by
    have hMat : A - B * !![(1 / 2 : ℝ)] = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [A, B]; norm_num
    rw [hMat, Matrix.isSchurStable_iff]
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    fin_cases i; fin_cases j
    simp only [Fin.zero_eta, Matrix.zero_apply]
    have hPow : (fun k : ℕ ↦ (((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ^ k) 0 0) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ k := by
      ext k; rw [smul_pow, one_pow, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [hPow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hStab : Matrix.IsStabilizable A B := ⟨!![(1 / 2 : ℝ)], hClosedSchur⟩
  have hYEq : constraintSet Y h = Set.Icc (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ 1) := by
    ext y; rw [mem_constraintSet_iff]; simp only [Set.mem_Icc, Pi.le_def, Y, h]
    constructor
    · intro hy
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · have h2 := hy 2; simp [Matrix.mulVec, dotProduct] at h2; linarith
        · have h3 := hy 3; simp [Matrix.mulVec, dotProduct] at h3; linarith
      · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
        · have h0 := hy 0; simp [Matrix.mulVec, dotProduct] at h0; linarith
        · have h1 := hy 1; simp [Matrix.mulVec, dotProduct] at h1; linarith
    · rintro ⟨hLo, hHi⟩ i
      have hyLo0 := hLo 0; have hyLo1 := hLo 1; have hyHi0 := hHi 0; have hyHi1 := hHi 1
      fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> linarith
  have hCompact : IsCompact (constraintSet Y h) := by rw [hYEq]; exact isCompact_Icc
  have hZeroInt : (0 : Fin 2 → ℝ) ∈ interior (constraintSet Y h) := by
    have hPi : constraintSet Y h = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 := by
      rw [hYEq]; ext y; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i <;> norm_num
  have hEqBasis : IsEquilibriumBasis A B E F Gx Gu Gz := by
    constructor
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.sub_apply, A, B, Gx, Gu]
    · ext i j; fin_cases i; fin_cases j; simp [E, F, Gx, Gu, Gz]
  have hGzUnit : IsUnit Gz := by
    have hGzOne : Gz = 1 := by ext i j; fin_cases i; fin_cases j; simp [Gz]
    rw [hGzOne]; exact isUnit_one
  have hQPos : Q.PosDef := posDef_singleton_of_pos (by norm_num)
  have hRPos : R.PosDef := posDef_singleton_of_pos (by norm_num)
  have hPPos : P.PosDef := posDef_singleton_of_pos (by norm_num)
  have hHess : Matrix.lqrControlHessian B R P = !![(4 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.lqrControlHessian_def]; simp [Matrix.mul_apply, B, R, P]; norm_num
  have hInv : (!![(4 : ℝ)])⁻¹ = !![(1 / 4 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hGain : Matrix.lqrGain A B R P = !![(1 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.lqrGain_def, hHess, hInv]; simp [Matrix.mul_apply, A, B, P]; norm_num
  have hRiccati : Matrix.riccatiStep A B Q R P = P := by
    ext i j; fin_cases i; fin_cases j
    rw [Matrix.riccatiStep_def, hHess, hInv]; simp [Matrix.mul_apply, A, B, Q, P]; norm_num
  have hDARE : Matrix.IsStabilizingDARE A B Q R P := by
    rw [Matrix.isStabilizingDARE_iff, hGain]; exact ⟨hPPos.posSemidef, hRiccati, hClosedSchur⟩
  have hVSet : admissibleRefSet C D Gx Gu Y h =
      Set.Icc (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ 1) := by
    ext v; rw [mem_admissibleRefSet_iff, mem_constraintSet_iff, eqOutput_def]
    simp only [Set.mem_Icc, Pi.le_def, Y, h]
    constructor
    · intro hv
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i; have h1 := hv 1; simp [Matrix.mulVec, dotProduct, C, D, Gx, Gu] at h1
        simp only [Fin.zero_eta]; linarith
      · fin_cases i; have h0 := hv 0; simp [Matrix.mulVec, dotProduct, C, D, Gx, Gu] at h0
        simp only [Fin.zero_eta]; linarith
    · rintro ⟨hLo, hHi⟩ i
      have hvLo := hLo 0; have hvHi := hHi 0
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, C, D, Gx, Gu] <;> linarith
  have hAss4 : IsAssumption4 C D Gx Gu Y h r := by
    rw [isAssumption4_def]
    have hPi : admissibleRefSet C D Gx Gu Y h =
        Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1 := by
      rw [hVSet]; ext v; simp [Set.mem_Icc, Pi.le_def]
    rw [hPi, interior_pi_set Set.finite_univ]
    simp only [Set.mem_pi, Set.mem_univ, interior_Icc, Set.mem_Ioo, forall_true_left]
    intro i; fin_cases i; norm_num [r]
  have hFeas0 : (x₀, v₀) ∈ feasibleParamSet A B C D Gx Gu (Matrix.lqrGain A B R P) Y h 1 := by
    rw [hGain]
    refine ⟨fun _ _ ↦ -(1 / 8 : ℝ), fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i; rw [mem_constraintSet_iff, constrainedOutput_def, mpcStateSeq_zero]
      intro j; fin_cases j <;> simp [C, D, Y, h, x₀] <;> norm_num
    · have hPow : (A - B * !![(1 / 2 : ℝ)]) ^ k = !![(1 / 2 : ℝ) ^ k] := by
        induction k with
        | zero => ext i j; fin_cases i; fin_cases j; simp
        | succ k ih =>
          rw [pow_succ, ih]; ext i j; fin_cases i; fin_cases j; simp [A, B, pow_succ]; ring
      have hStep1 : mpcStateSeq A B x₀ (fun (_ : Fin 1) (_ : Fin 1) ↦ -(1 / 8 : ℝ)) 1 =
          A *ᵥ x₀ + B *ᵥ (fun _ : Fin 1 ↦ -(1 / 8 : ℝ)) := by
        simpa using mpcStateSeq_succ_fin A B x₀ (fun (_ : Fin 1) (_ : Fin 1) ↦ -(1 / 8 : ℝ)) 0
      have hInvPow : 0 ≤ ((2 : ℝ) ^ k)⁻¹ ∧ ((2 : ℝ) ^ k)⁻¹ ≤ 1 :=
        ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩
      rw [mem_constraintSet_iff, constrainedOutput_def, lqrTraj_def, lqrTrackingFeedback_def,
        eqState_def, eqControl_def, hStep1, hPow]
      intro j
      fin_cases j <;> simp [Matrix.mulVec, dotProduct, A, B, C, D, Gx, Gu, Y, h, x₀, v₀] <;>
        nlinarith [hInvPow.1, hInvPow.2]
  exact ⟨hNotSchur, ⟨hStab, hCompact, hZeroInt⟩, hEqBasis, hGzUnit, ⟨hQPos, hRPos⟩,
    hPPos, hDARE, hAss4, hFeas0⟩

end IntendedDomainWitness

end Papers.arxiv_2205_05648
