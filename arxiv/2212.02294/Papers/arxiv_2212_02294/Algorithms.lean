module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Permenter, "Log-domain interior-point
   methods for convex quadratic programming", arXiv:2212.02294,
   https://arxiv.org/abs/2212.02294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02294.CentralPath
public import Papers.arxiv_2212_02294.Divergence
public import Papers.arxiv_2212_02294.DivergenceConvergence
public import Papers.arxiv_2212_02294.NewtonStep
public import Papers.arxiv_2212_02294.ShortStep
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram

import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Long-Step Log-Domain Interior-Point Algorithm and Newton Direction Decomposition

This module formalizes Section 3.2 and the long-step algorithm in
Figure 1 (, right) of Frank Permenter, *Log-domain interior-point methods
for convex quadratic programming*, `arXiv:2212.02294` (submitted 2022-12-05), while re-exporting
Section 3.1 from `Papers.arxiv_2212_02294.ShortStep`:

- `Papers.arxiv_2212_02294.primalDualFeasible_of_norm_newtonDir_le_one`,
  `Papers.arxiv_2212_02294.qpObj_suboptimality_of_norm_newtonDir_le_one`: primal-dual
  feasibility, complementarity $\|s \circ \lambda\|_1 = \mu(m - \|d\|_2^2)$, and weak-duality
  suboptimality when $\|d(v, \mu)\|_\infty \le 1$.
- `Papers.arxiv_2212_02294.longStepMuUpdate`,
  `Papers.arxiv_2212_02294.longStepMuUpdate_of_nonempty`,
  `Papers.arxiv_2212_02294.longStepMuUpdate_of_empty`,
  `Papers.arxiv_2212_02294.longStepIter`,
  `Papers.arxiv_2212_02294.longStep_terminates_and_suboptimal`,
  `Papers.arxiv_2212_02294.exists_isQPPrimalOpt_of_isRegularQP`,
  `Papers.arxiv_2212_02294.longStep_terminates_and_le_optVal`: the long-step algorithm
  (, guarded against an empty feasible-`μ'` set and clamped below at
  $\mu_f$), optimal-value attainment, finite termination, and $\mu_f m$-suboptimality.
- `Papers.arxiv_2212_02294.exists_newtonDir_affine_decomp`,
  `Papers.arxiv_2212_02294.norm_affine_newtonDir_le_one_iff`,
  `Papers.arxiv_2212_02294.leastSquaresMu`, `Papers.arxiv_2212_02294.leastSquaresMu_spec`:
  affine decomposition $d(v, \mu) = d_0 + \mu^{-1/2} d_1$, linear
  inequality characterization of $\|d(v, \mu)\|_\infty \le 1$, and the
  least-squares initial parameter $\mu_{\mathrm{ls}}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- Figure 1 (, `longstep`): the unguarded update
  $\mu \leftarrow \min(\mu, \inf \{ \mu' > 0 : \|d(v, \mu')\|_\infty \le 1 \})$ fails when
  $S := \{ \mu' > 0 : \|d(v, \mu')\|_\infty \le 1 \} = (0, \infty)$ (for instance, at $v_0 = 0$ on
  $\min \{ \frac{1}{2} x^2 : x \ge 0 \}$, where $d(0, \mu') = 0$ for all $\mu' > 0$), giving
  $\inf (0, \infty) = 0 \notin (0, \infty)$ and violating the termination invariant
  $\|d(v_i, \mu_i)\|_\infty \ge 1$ in Theorem 3.2. Moreover, when
  $S = \emptyset$, $\inf \emptyset = +\infty$ mathematically, so $\min(\mu, \inf S)$ must leave
  $\mu$ unchanged (guarding against Lean's totalized `sInf ∅ = 0`). Guarding the empty set and
  clamping below at $\mu_f > 0$,
  `longStepMuUpdate W c A b v μ μ_f := if S.Nonempty then max μ_f (min μ (sInf S)) else μ`,
  preserves $\mu_i \ge \mu_f > 0$ and makes Theorem 3.2 hold unconditionally.
-/

@[expose] public section

namespace Papers.arxiv_2212_02294

open Matrix Set Filter
open scoped BigOperators Topology

section LongStepAndDecomposition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Lemma 3.3: when `‖d(v, μ)‖_∞ ≤ 1` and `μ > 0`, the primal-dual triple
`(x(v, μ), s, λ)` with `s = √μ (e^{-v} - e^{-v} ∘ d)` and `λ = √μ (e^v + e^v ∘ d)` satisfies
primal-dual feasibility and `‖s ∘ λ‖₁ = μ (m - ‖d‖₂²)`. -/
theorem primalDualFeasible_of_norm_newtonDir_le_one
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hd : ‖newtonDir W c A b v μ‖ ≤ 1) :
    let d := newtonDir W c A b v μ
    let x := newtonPoint W c A b v μ
    let lam := Real.sqrt μ • (vecExp v + vecExp v * d)
    let s := Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d)
    A *ᵥ x + b = s ∧
    Aᵀ *ᵥ lam = W *ᵥ x + c ∧
    (∀ i : κ, 0 ≤ lam i) ∧
    (∀ i : κ, 0 ≤ s i) ∧
    ∑ i : κ, |s i * lam i| = μ * ((Fintype.card κ : ℝ) - euclNorm d ^ 2) := by
  intro d x lam s
  have hnd := isNewtonDirection_newtonDir hreg v hμ
  have hsqrt_nn : 0 ≤ Real.sqrt μ := Real.sqrt_nonneg μ
  have hd_coord : ∀ i : κ, -1 ≤ d i ∧ d i ≤ 1 := by
    intro i
    have habs : |d i| ≤ 1 := by
      have h1 : ‖d i‖ ≤ ‖d‖ := norm_le_pi_norm d i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hd
    exact abs_le.mp habs
  have hlam_nn : ∀ i : κ, 0 ≤ lam i := by
    intro i
    simp only [lam, Pi.smul_apply, Pi.add_apply, Pi.mul_apply, vecExp_apply, smul_eq_mul]
    have h1 : 0 ≤ 1 + d i := by linarith [(hd_coord i).1]
    have h2 : Real.exp (v i) + Real.exp (v i) * d i = Real.exp (v i) * (1 + d i) := by ring
    rw [h2]
    exact mul_nonneg hsqrt_nn (mul_nonneg (Real.exp_pos _).le h1)
  have hs_nn : ∀ i : κ, 0 ≤ s i := by
    intro i
    simp only [s, Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, vecExp_apply,
      smul_eq_mul]
    have h1 : 0 ≤ 1 - d i := by linarith [(hd_coord i).2]
    have h2 : Real.exp (-v i) - Real.exp (-v i) * d i = Real.exp (-v i) * (1 - d i) := by ring
    rw [h2]
    exact mul_nonneg hsqrt_nn (mul_nonneg (Real.exp_pos _).le h1)
  have hcomp : ∑ i : κ, |s i * lam i| = μ * ((Fintype.card κ : ℝ) - euclNorm d ^ 2) := by
    have habs_eq : ∀ i : κ, |s i * lam i| = μ * (1 - d i ^ 2) := by
      intro i
      rw [abs_of_nonneg (mul_nonneg (hs_nn i) (hlam_nn i))]
      simp only [s, lam, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.mul_apply,
        vecExp_apply, smul_eq_mul]
      have hexp : Real.exp (-v i) * Real.exp (v i) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsq : Real.sqrt μ * Real.sqrt μ = μ := Real.mul_self_sqrt hμ.le
      calc
        Real.sqrt μ * (Real.exp (-v i) - Real.exp (-v i) * d i) *
            (Real.sqrt μ * (Real.exp (v i) + Real.exp (v i) * d i)) =
          (Real.sqrt μ * Real.sqrt μ) * (Real.exp (-v i) * Real.exp (v i)) * (1 - d i ^ 2) := by
          ring
        _ = μ * (1 - d i ^ 2) := by rw [hsq, hexp, mul_one]
    simp only [habs_eq, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, euclNorm_sq]
  have hATlam : Aᵀ *ᵥ lam = W *ᵥ x + c := by
    dsimp [lam, x, d]
    rw [Matrix.mulVec_smul]
    exact hnd.1
  exact ⟨hnd.2.symm, hATlam, hlam_nn, hs_nn, hcomp⟩

/-- Weak-duality suboptimality bound implied by Lemma 3.3: when
`‖d(v, μ)‖_∞ ≤ 1`, `x(v, μ)` is QP-feasible and `μ m`-suboptimal. -/
theorem qpObj_suboptimality_of_norm_newtonDir_le_one
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hd : ‖newtonDir W c A b v μ‖ ≤ 1) :
    let x := newtonPoint W c A b v μ
    Optimization.IsQPFeasible (-A) b x ∧
    ∀ x_feas : ι → ℝ, Optimization.IsQPFeasible (-A) b x_feas →
      Optimization.qpObj W c x ≤ Optimization.qpObj W c x_feas + μ * (Fintype.card κ : ℝ) := by
  intro x
  obtain ⟨hAx, hATlam, hlam_nn, hs_nn, hcomp⟩ :=
    primalDualFeasible_of_norm_newtonDir_le_one hreg v hμ hd
  let d := newtonDir W c A b v μ
  let lam := Real.sqrt μ • (vecExp v + vecExp v * d)
  let s := Real.sqrt μ • (vecExp (-v) - vecExp (-v) * d)
  have hx_feas : Optimization.IsQPFeasible (-A) b x := by
    rw [Optimization.isQPFeasible_neg_iff]
    intro i
    have hi := congr_fun hAx i
    simp only [Pi.add_apply] at hi
    linarith [hs_nn i]
  refine ⟨hx_feas, fun x_feas hx_feas_in ↦ ?_⟩
  rw [Optimization.isQPFeasible_neg_iff] at hx_feas_in
  have hfeas_dot : 0 ≤ (A *ᵥ x_feas + b) ⬝ᵥ lam :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by simp only [Pi.add_apply]; linarith [hx_feas_in i]) (hlam_nn i)
  have hs_dot : s ⬝ᵥ lam = μ * ((Fintype.card κ : ℝ) - euclNorm d ^ 2) := by
    have h1 : ∑ i : κ, |s i * lam i| = s ⬝ᵥ lam := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (mul_nonneg (hs_nn i) (hlam_nn i))
    linarith
  have hlin_diff : x ⬝ᵥ (W *ᵥ x + c) - x_feas ⬝ᵥ (W *ᵥ x + c) ≤ s ⬝ᵥ lam := by
    have hs_eq : A *ᵥ x + b = s := hAx
    have hid1 : s ⬝ᵥ lam = x ⬝ᵥ (W *ᵥ x + c) + b ⬝ᵥ lam := by
      calc
        s ⬝ᵥ lam = (A *ᵥ x + b) ⬝ᵥ lam := by rw [← hs_eq]
        _ = (A *ᵥ x) ⬝ᵥ lam + b ⬝ᵥ lam := add_dotProduct _ _ _
        _ = lam ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ lam := by rw [dotProduct_comm (A *ᵥ x) lam]
        _ = (lam ᵥ* A) ⬝ᵥ x + b ⬝ᵥ lam := by rw [Matrix.dotProduct_mulVec]
        _ = (Aᵀ *ᵥ lam) ⬝ᵥ x + b ⬝ᵥ lam := by rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ (Aᵀ *ᵥ lam) + b ⬝ᵥ lam := by rw [dotProduct_comm (Aᵀ *ᵥ lam) x]
        _ = x ⬝ᵥ (W *ᵥ x + c) + b ⬝ᵥ lam := by rw [hATlam]
    have hid2 : (A *ᵥ x_feas + b) ⬝ᵥ lam = x_feas ⬝ᵥ (W *ᵥ x + c) + b ⬝ᵥ lam := by
      calc
        (A *ᵥ x_feas + b) ⬝ᵥ lam = (A *ᵥ x_feas) ⬝ᵥ lam + b ⬝ᵥ lam := add_dotProduct _ _ _
        _ = lam ⬝ᵥ (A *ᵥ x_feas) + b ⬝ᵥ lam := by rw [dotProduct_comm (A *ᵥ x_feas) lam]
        _ = (lam ᵥ* A) ⬝ᵥ x_feas + b ⬝ᵥ lam := by rw [Matrix.dotProduct_mulVec]
        _ = (Aᵀ *ᵥ lam) ⬝ᵥ x_feas + b ⬝ᵥ lam := by rw [Matrix.mulVec_transpose]
        _ = x_feas ⬝ᵥ (Aᵀ *ᵥ lam) + b ⬝ᵥ lam := by rw [dotProduct_comm (Aᵀ *ᵥ lam) x_feas]
        _ = x_feas ⬝ᵥ (W *ᵥ x + c) + b ⬝ᵥ lam := by rw [hATlam]
    linarith
  have hW_quad : 0 ≤ (x - x_feas) ⬝ᵥ (W *ᵥ (x - x_feas)) := by
    simpa using hreg.posSemidef_W.dotProduct_mulVec_nonneg (x - x_feas)
  have hW_symm : x ⬝ᵥ (W *ᵥ x_feas) = x_feas ⬝ᵥ (W *ᵥ x) := by
    calc
      x ⬝ᵥ (W *ᵥ x_feas) = (x ᵥ* W) ⬝ᵥ x_feas := Matrix.dotProduct_mulVec x W x_feas
      _ = (Wᵀ *ᵥ x) ⬝ᵥ x_feas := by rw [Matrix.mulVec_transpose]
      _ = x_feas ⬝ᵥ (W *ᵥ x) := by rw [hreg.isSymm_W.eq, dotProduct_comm]
  have hquad_expand : (x - x_feas) ⬝ᵥ (W *ᵥ (x - x_feas)) =
      x ⬝ᵥ (W *ᵥ x) - 2 * (x_feas ⬝ᵥ (W *ᵥ x)) + x_feas ⬝ᵥ (W *ᵥ x_feas) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hW_symm]
    ring
  have hobj_diff : Optimization.qpObj W c x - Optimization.qpObj W c x_feas =
      (x ⬝ᵥ (W *ᵥ x + c) - x_feas ⬝ᵥ (W *ᵥ x + c)) -
        (1 / 2 : ℝ) * ((x - x_feas) ⬝ᵥ (W *ᵥ (x - x_feas))) := by
    simp only [Optimization.qpObj_def, dotProduct_add, dotProduct_comm x c,
      dotProduct_comm x_feas c]
    rw [hquad_expand]
    ring
  have hd_sq_nn : 0 ≤ euclNorm d ^ 2 := sq_nonneg _
  nlinarith

/-- Clamped μ-update of `longstep` (, right):
when `S := { μ' > 0 | ‖d(v, μ')‖_∞ ≤ 1 }` is nonempty, sets `μ ← max(μ_f, min(μ, sInf S))`;
when `S` is empty (`inf ∅ = +∞`), leaves `μ` unchanged. -/
noncomputable def longStepMuUpdate
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (v : κ → ℝ) (μ μ_f : ℝ) : ℝ :=
  let S : Set ℝ := { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1 }
  @ite ℝ S.Nonempty (Classical.propDecidable _) (max μ_f (min μ (sInf S))) μ

/-- When `{ μ' > 0 | ‖d(v, μ')‖_∞ ≤ 1 }` is nonempty, `longStepMuUpdate` reduces to the
clamped infimum `max μ_f (min μ (sInf S))`. -/
theorem longStepMuUpdate_of_nonempty
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {v : κ → ℝ} {μ μ_f : ℝ}
    (hS : { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1 }.Nonempty) :
    longStepMuUpdate W c A b v μ μ_f =
      max μ_f (min μ (sInf { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1 })) := by
  dsimp only [longStepMuUpdate]
  split_ifs
  rfl

/-- When `{ μ' > 0 | ‖d(v, μ')‖_∞ ≤ 1 }` is empty, `longStepMuUpdate` leaves `μ` unchanged. -/
theorem longStepMuUpdate_of_empty
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    {v : κ → ℝ} {μ μ_f : ℝ}
    (hS : ¬ { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1 }.Nonempty) :
    longStepMuUpdate W c A b v μ μ_f = μ := by
  dsimp only [longStepMuUpdate]
  split_ifs
  rfl

/-- Iteration sequence of `longstep` (, right), halting at `(v, μ)`
once `μ ≤ μ_f` and `‖d(v, μ)‖_∞ ≤ 1`. -/
noncomputable def longStepIter
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ_f : ℝ) (v₀ : κ → ℝ) (μ₀ : ℝ) : ℕ → (κ → ℝ) × ℝ
  | 0 => (v₀, μ₀)
  | i + 1 =>
    let p := longStepIter W c A b β μ_f v₀ μ₀ i
    if p.2 ≤ μ_f ∧ ‖newtonDir W c A b p.1 p.2‖ ≤ 1 then p
    else
      let μ' := longStepMuUpdate W c A b p.1 p.2 μ_f
      (dampedNewtonStep W c A b β μ' p.1, μ')

private lemma continuousOn_newtonDir_prod
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) :
    ContinuousOn (fun p : (κ → ℝ) × ℝ ↦ newtonDir W c A b p.1 p.2)
      {p : (κ → ℝ) × ℝ | 0 < p.2} := by
  have hM1 : Continuous (fun p : (κ → ℝ) × ℝ ↦ Aᵀ * scalingDiag p.1) :=
    (continuous_const (y := Aᵀ)).matrix_mul (continuous_scalingDiag.comp continuous_fst)
  have hM : Continuous (fun p : (κ → ℝ) × ℝ ↦ Aᵀ * scalingDiag p.1 * A + W) :=
    (hM1.matrix_mul (continuous_const (y := A))).add (continuous_const (y := W))
  have hdet : ∀ p : (κ → ℝ) × ℝ, (Aᵀ * scalingDiag p.1 * A + W).det ≠ 0 := fun p ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_normalSystem hreg.posSemidef_W hreg.posDef_gram p.1).isUnit).ne_zero
  have hMinv : Continuous (fun p : (κ → ℝ) × ℝ ↦ (Aᵀ * scalingDiag p.1 * A + W)⁻¹) := by
    have heq : (fun p : (κ → ℝ) × ℝ ↦ (Aᵀ * scalingDiag p.1 * A + W)⁻¹) =
        fun p ↦ (Aᵀ * scalingDiag p.1 * A + W).det⁻¹ • (Aᵀ * scalingDiag p.1 * A + W).adjugate := by
      ext p
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact ((Continuous.matrix_det hM).inv₀ hdet).smul (Continuous.matrix_adjugate hM)
  have hexp_v : Continuous (fun p : (κ → ℝ) × ℝ ↦ vecExp p.1) :=
    continuous_pi fun i ↦ Real.continuous_exp.comp ((continuous_apply i).comp continuous_fst)
  have hrhs : Continuous (fun p : (κ → ℝ) × ℝ ↦
      (2 * Real.sqrt p.2) • (Aᵀ *ᵥ vecExp p.1) -
        (c + Aᵀ *ᵥ (scalingDiag p.1 *ᵥ b))) := by
    have hsc : Continuous (fun p : (κ → ℝ) × ℝ ↦ 2 * Real.sqrt p.2) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_snd)
    refine (hsc.smul ((continuous_const (y := Aᵀ)).matrix_mulVec hexp_v)).sub ?_
    refine (continuous_const (y := c)).add ((continuous_const (y := Aᵀ)).matrix_mulVec ?_)
    exact (continuous_scalingDiag.comp continuous_fst).matrix_mulVec (continuous_const (y := b))
  have hnp : Continuous (fun p : (κ → ℝ) × ℝ ↦ newtonPoint W c A b p.1 p.2) :=
    hMinv.matrix_mulVec hrhs
  have hAx : Continuous (fun p : (κ → ℝ) × ℝ ↦ A *ᵥ newtonPoint W c A b p.1 p.2 + b) :=
    ((continuous_const (y := A)).matrix_mulVec hnp).add (continuous_const (y := b))
  have hsc_inv : ContinuousOn (fun p : (κ → ℝ) × ℝ ↦ 1 / Real.sqrt p.2)
      {p : (κ → ℝ) × ℝ | 0 < p.2} :=
    continuousOn_const.div (Real.continuous_sqrt.comp continuous_snd).continuousOn
      fun _ hp ↦ (Real.sqrt_pos.mpr hp).ne'
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hi : ContinuousOn (fun p : (κ → ℝ) × ℝ ↦
      1 - (1 / Real.sqrt p.2) *
        (vecExp p.1 i * (A *ᵥ newtonPoint W c A b p.1 p.2 + b) i))
      {p : (κ → ℝ) × ℝ | 0 < p.2} :=
    continuousOn_const.sub
      (hsc_inv.mul (((continuous_apply i).comp hexp_v).continuousOn.mul
        ((continuous_apply i).comp hAx).continuousOn))
  simpa [newtonDir_def, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] using hi

private lemma norm_newtonDir_eq_one_of_strict_mu_drop
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) {μ μ_f : ℝ} (hμf : 0 < μ_f)
    (hgt : μ_f < longStepMuUpdate W c A b v μ μ_f)
    (hlt : longStepMuUpdate W c A b v μ μ_f < μ) :
    ‖newtonDir W c A b v (longStepMuUpdate W c A b v μ μ_f)‖ = 1 := by
  let S : Set ℝ := { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b v μ'‖ ≤ 1 }
  let μ' := longStepMuUpdate W c A b v μ μ_f
  have hS_ne : S.Nonempty := by
    by_contra hemp
    have hμ'_eq_μ : μ' = μ := longStepMuUpdate_of_empty hemp
    linarith [hlt]
  have hμ'_val : μ' = max μ_f (min μ (sInf S)) := longStepMuUpdate_of_nonempty hS_ne
  have hμ'_eq : μ' = sInf S := by
    have hgt' : μ_f < max μ_f (min μ (sInf S)) := hμ'_val ▸ hgt
    have hlt' : max μ_f (min μ (sInf S)) < μ := hμ'_val ▸ hlt
    have h1 : max μ_f (min μ (sInf S)) = min μ (sInf S) := by
      apply max_eq_right
      by_contra hlt_f
      push Not at hlt_f
      have hmax : max μ_f (min μ (sInf S)) = μ_f := max_eq_left hlt_f.le
      linarith
    have h2 : min μ (sInf S) = sInf S := by
      apply min_eq_right
      by_contra hlt_m
      push Not at hlt_m
      have hmin : min μ (sInf S) = μ := min_eq_left hlt_m.le
      linarith
    exact hμ'_val.trans (h1.trans h2)
  have hμ'_pos : 0 < μ' := lt_trans hμf hgt
  have hS_bdd : BddBelow S := ⟨0, fun r hr ↦ hr.1.le⟩
  have hcont_prod : ContinuousAt (fun p : (κ → ℝ) × ℝ ↦ newtonDir W c A b p.1 p.2) (v, μ') :=
    (continuousOn_newtonDir_prod hreg).continuousAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hμ'_pos)
  have hcont : ContinuousAt (fun r : ℝ ↦ ‖newtonDir W c A b v r‖) μ' :=
    (hcont_prod.comp (continuous_const.prodMk continuous_id).continuousAt).norm
  have hle_one : ‖newtonDir W c A b v μ'‖ ≤ 1 := by
    by_contra hnot
    push Not at hnot
    have hevt : ∀ᶠ r in 𝓝 μ', 1 < ‖newtonDir W c A b v r‖ :=
      hcont.eventually (lt_mem_nhds hnot)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hevt
    obtain ⟨r, hrS, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (by linarith [hμ'_eq] : sInf S < μ' + δ)
    have hμ'_le_r : μ' ≤ r := hμ'_eq ▸ csInf_le hS_bdd hrS
    have hdist : dist r μ' < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hr_gt : 1 < ‖newtonDir W c A b v r‖ := hδ_ball hdist
    linarith [hrS.2]
  have hge_one : 1 ≤ ‖newtonDir W c A b v μ'‖ := by
    by_contra hnot
    push Not at hnot
    have hevt : ∀ᶠ r in 𝓝 μ', ‖newtonDir W c A b v r‖ < 1 :=
      hcont.eventually (gt_mem_nhds hnot)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hevt
    let r := μ' - min (μ' / 2) (δ / 2)
    have hr_pos : 0 < r := by
      have : min (μ' / 2) (δ / 2) ≤ μ' / 2 := min_le_left _ _
      dsimp [r]
      linarith
    have hr_lt_μ' : r < μ' := by
      have : 0 < min (μ' / 2) (δ / 2) := lt_min (half_pos hμ'_pos) (half_pos hδ_pos)
      dsimp [r]
      linarith
    have hdist : dist r μ' < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (μ' / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      dsimp [r]
      linarith
    have hrS : r ∈ S := ⟨hr_pos, (hδ_ball hdist).le⟩
    have hle : μ' ≤ r := hμ'_eq ▸ csInf_le hS_bdd hrS
    linarith
  exact le_antisymm hle_one hge_one

private lemma cosh_add_le_cosh_mul_exp_abs (a b : ℝ) :
    Real.cosh (a + b) ≤ Real.cosh a * Real.exp |b| := by
  rw [Real.cosh_eq, Real.cosh_eq, Real.exp_add]
  have h1 : Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) := by
    have : -(a + b) = -a + -b := by ring
    rw [this, Real.exp_add]
  rw [h1]
  have hb1 : Real.exp b ≤ Real.exp |b| := Real.exp_le_exp.mpr (le_abs_self b)
  have hb2 : Real.exp (-b) ≤ Real.exp |b| := Real.exp_le_exp.mpr (neg_le_abs b)
  have ha1 : 0 ≤ Real.exp a := (Real.exp_pos a).le
  have ha2 : 0 ≤ Real.exp (-a) := (Real.exp_pos (-a)).le
  nlinarith

private lemma dampedStepAlpha_eq
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) :
    dampedStepAlpha W c A b β μ v = max 1 ((1 / (2 * β)) * ‖newtonDir W c A b v μ‖ ^ 2) := rfl

private lemma dampedNewtonStep_eq
    (W : Matrix ι ι ℝ) (c : ι → ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    (β μ : ℝ) (v : κ → ℝ) :
    dampedNewtonStep W c A b β μ v =
      v + (dampedStepAlpha W c A b β μ v)⁻¹ • newtonDir W c A b v μ := rfl

private lemma lineDivergence_eq
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) (μ t : ℝ) :
    lineDivergence hreg v μ t = centeredDivergence hreg μ (v + t • newtonDir W c A b v μ) := rfl

/-- Theorem 3.2: for any step-size parameter `β ∈ [1/2, 1)` and input
`(v₀, μ₀, μ_f)` with `μ₀ > μ_f > 0`, `longstep` terminates at some iteration `T` returning
`(v, μ)` with `μ ≤ μ_f`, `‖d(v, μ)‖_∞ ≤ 1`, and `x(v, μ)` feasible and `μ m`-suboptimal. -/
theorem longStep_terminates_and_suboptimal
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {β μ₀ μ_f : ℝ}
    (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1) (hμf_pos : 0 < μ_f) (hμ₀_gt : μ_f < μ₀)
    (v₀ : κ → ℝ) :
    ∃ T : ℕ,
      let out := longStepIter W c A b β μ_f v₀ μ₀ T
      out.2 ≤ μ_f ∧
      ‖newtonDir W c A b out.1 out.2‖ ≤ 1 ∧
      Optimization.IsQPFeasible (-A) b (newtonPoint W c A b out.1 out.2) ∧
      ∀ x_feas : ι → ℝ, Optimization.IsQPFeasible (-A) b x_feas →
        Optimization.qpObj W c (newtonPoint W c A b out.1 out.2) ≤
          Optimization.qpObj W c x_feas + out.2 * (Fintype.card κ : ℝ) := by
  classical
  have hterm : ∃ T : ℕ,
      let out := longStepIter W c A b β μ_f v₀ μ₀ T
      out.2 ≤ μ_f ∧ ‖newtonDir W c A b out.1 out.2‖ ≤ 1 := by
    by_contra hnot_term
    push Not at hnot_term
    obtain ⟨v, hv_def⟩ : ∃ v : ℕ → κ → ℝ, v = fun i ↦ (longStepIter W c A b β μ_f v₀ μ₀ i).1 :=
      ⟨_, rfl⟩
    obtain ⟨μ, hμ_def⟩ : ∃ μ : ℕ → ℝ, μ = fun i ↦ (longStepIter W c A b β μ_f v₀ μ₀ i).2 :=
      ⟨_, rfl⟩
    have hstep_eq : ∀ i : ℕ,
        μ (i + 1) = longStepMuUpdate W c A b (v i) (μ i) μ_f ∧
        v (i + 1) = dampedNewtonStep W c A b β (μ (i + 1)) (v i) := by
      intro i
      have hnt := hnot_term i
      dsimp only at hnt
      have hif : ¬ (μ i ≤ μ_f ∧ ‖newtonDir W c A b (v i) (μ i)‖ ≤ 1) := by
        rw [hv_def, hμ_def]
        intro h
        exact hnt h
      have hstep1 : μ (i + 1) = longStepMuUpdate W c A b (v i) (μ i) μ_f := by
        rw [hμ_def, hv_def]
        simp only [longStepIter]
        rw [hv_def, hμ_def] at hif
        simp only [hif, ↓reduceIte]
      have hstep2 : v (i + 1) = dampedNewtonStep W c A b β (μ (i + 1)) (v i) := by
        rw [hv_def, hstep1]
        simp only [longStepIter]
        rw [hv_def, hμ_def] at hif ⊢
        simp only [hif, ↓reduceIte]
      exact ⟨hstep1, hstep2⟩
    have hμ0 : μ 0 = μ₀ := by rw [hμ_def]; rfl
    have hnt_all : ∀ i : ℕ, μ i ≤ μ_f → ¬ ‖newtonDir W c A b (v i) (μ i)‖ ≤ 1 := by
      intro i hle
      have hnt := hnot_term i
      dsimp only at hnt
      have hv_i : (longStepIter W c A b β μ_f v₀ μ₀ i).1 = v i := congr_fun hv_def.symm i
      have hμ_i : (longStepIter W c A b β μ_f v₀ μ₀ i).2 = μ i := congr_fun hμ_def.symm i
      rw [hv_i, hμ_i] at hnt
      exact fun hd ↦ hnt ⟨hle, hd⟩
    clear hv_def hμ_def hnot_term
    have hμ_inv : ∀ i : ℕ, μ_f ≤ μ i ∧ μ (i + 1) ≤ μ i := by
      intro i
      induction i with
      | zero =>
        have hμ1 : μ 1 = longStepMuUpdate W c A b (v 0) (μ 0) μ_f := (hstep_eq 0).1
        refine ⟨hμ0 ▸ hμ₀_gt.le, ?_⟩
        rw [hμ1]
        by_cases hS : { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b (v 0) μ'‖ ≤ 1 }.Nonempty
        · rw [longStepMuUpdate_of_nonempty hS]
          exact max_le (hμ0 ▸ hμ₀_gt.le) (min_le_left _ _)
        · rw [longStepMuUpdate_of_empty hS]
      | succ i ih =>
        rcases ih with ⟨hge, _⟩
        have hμi1 : μ (i + 1) = longStepMuUpdate W c A b (v i) (μ i) μ_f := (hstep_eq i).1
        have hge1 : μ_f ≤ μ (i + 1) := by
          rw [hμi1]
          by_cases hS : { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b (v i) μ'‖ ≤ 1 }.Nonempty
          · rw [longStepMuUpdate_of_nonempty hS]
            exact le_max_left _ _
          · rw [longStepMuUpdate_of_empty hS]
            exact hge
        have hμi2 : μ (i + 2) = longStepMuUpdate W c A b (v (i + 1)) (μ (i + 1)) μ_f :=
          (hstep_eq (i + 1)).1
        refine ⟨hge1, ?_⟩
        rw [hμi2]
        by_cases hS : { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b (v (i + 1)) μ'‖ ≤ 1 }.Nonempty
        · rw [longStepMuUpdate_of_nonempty hS]
          exact max_le hge1 (min_le_left _ _)
        · rw [longStepMuUpdate_of_empty hS]
    have hβ₀ : 0 < β := by linarith
    by_cases hfin : ∃ M : ℕ, ∀ i : ℕ, M ≤ i → μ (i + 1) = μ M
    · obtain ⟨M, hM⟩ := hfin
      have hμM_pos : 0 < μ M := lt_of_lt_of_le hμf_pos (hμ_inv M).1
      have hv_iter : ∀ n : ℕ, v (M + n) = dampedNewtonIter W c A b β (μ M) (v M) n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          have hstep := (hstep_eq (M + n)).2
          have hμ_eq : μ (M + n + 1) = μ M := hM (M + n) (Nat.le_add_right M n)
          rw [← Nat.add_assoc, hstep, hμ_eq, ih]
          rfl
      have htend := tendsto_dampedNewtonIter_centeredPoint hreg hβ₀ hβ_hi hμM_pos (v M)
      obtain ⟨v_star, hv_star⟩ : ∃ w : κ → ℝ, w = centeredPoint hreg (μ M) := ⟨_, rfl⟩
      rw [← hv_star] at htend
      have hd_zero : newtonDir W c A b v_star (μ M) = 0 := by
        rw [hv_star]
        exact newtonDir_centeredPoint hreg hμM_pos
      clear hv_star
      have hcont_at : ContinuousAt (fun p : (κ → ℝ) × ℝ ↦ newtonDir W c A b p.1 p.2)
          (v_star, μ M) :=
        (continuousOn_newtonDir_prod hreg).continuousAt
          ((isOpen_lt continuous_const continuous_snd).mem_nhds hμM_pos)
      have hprod : ContinuousAt (fun w : κ → ℝ ↦ (w, μ M)) v_star :=
        continuousAt_id.prodMk continuousAt_const
      have hcont_v : ContinuousAt (fun w : κ → ℝ ↦ ‖newtonDir W c A b w (μ M)‖) v_star := by
        have hc : ContinuousAt ((fun p : (κ → ℝ) × ℝ ↦ newtonDir W c A b p.1 p.2) ∘
            fun w : κ → ℝ ↦ (w, μ M)) v_star :=
          ContinuousAt.comp (g := fun p : (κ → ℝ) × ℝ ↦ newtonDir W c A b p.1 p.2)
            (f := fun w : κ → ℝ ↦ (w, μ M)) hcont_at hprod
        simpa [Function.comp_def] using hc.norm
      have htend_norm : Tendsto
          (fun n : ℕ ↦ ‖newtonDir W c A b (dampedNewtonIter W c A b β (μ M) (v M) n) (μ M)‖)
          atTop (𝓝 0) := by
        have h1 := hcont_v.tendsto.comp htend
        simpa [hd_zero, Function.comp_def] using h1
      obtain ⟨N, hd_N_lt⟩ := (htend_norm.eventually (gt_mem_nhds zero_lt_one)).exists
      have hd_MN_lt : ‖newtonDir W c A b (v (M + N)) (μ M)‖ < 1 := by
        simpa [hv_iter N] using hd_N_lt
      rcases le_or_gt (μ M) μ_f with hμM_le | hμM_gt
      · have hμ_eq : μ (M + N) = μ M := by
          rcases N with _ | n
          · simp
          · exact hM (M + n) (Nat.le_add_right M n)
        have hd_lt : ‖newtonDir W c A b (v (M + N)) (μ (M + N))‖ < 1 := by
          rwa [hμ_eq]
        have hμ_le_f : μ (M + N) ≤ μ_f := by
          rwa [hμ_eq]
        exact absurd hd_lt.le (hnt_all (M + N) hμ_le_f)
      · have hcont_r : ContinuousAt (fun r : ℝ ↦ ‖newtonDir W c A b (v (M + N)) r‖) (μ M) :=
          (((continuousOn_newtonDir_prod hreg).continuousAt
            ((isOpen_lt continuous_const continuous_snd).mem_nhds hμM_pos)).comp
              (continuousAt_const.prodMk continuousAt_id)).norm
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.eventually_nhds_iff.mp (hcont_r.eventually (gt_mem_nhds hd_MN_lt))
        let r := μ M - min ((μ M - μ_f) / 2) (δ / 2)
        have hr_gt_μf : μ_f < r := by
          have : min ((μ M - μ_f) / 2) (δ / 2) ≤ (μ M - μ_f) / 2 := min_le_left _ _
          dsimp [r]
          linarith
        have hr_pos : 0 < r := lt_trans hμf_pos hr_gt_μf
        have hr_lt_μM : r < μ M := by
          have : 0 < min ((μ M - μ_f) / 2) (δ / 2) :=
            lt_min (half_pos (sub_pos.mpr hμM_gt)) (half_pos hδ_pos)
          dsimp [r]
          linarith
        have hr_dist : dist r (μ M) < δ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have : min ((μ M - μ_f) / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
          dsimp [r]
          linarith
        have hdr_le : ‖newtonDir W c A b (v (M + N)) r‖ ≤ 1 := (hδ_ball hr_dist).le
        let S := { μ' : ℝ | 0 < μ' ∧ ‖newtonDir W c A b (v (M + N)) μ'‖ ≤ 1 }
        have hrS : r ∈ S := ⟨hr_pos, hdr_le⟩
        have hS_bdd : BddBelow S := ⟨0, fun x hx ↦ hx.1.le⟩
        have hsInf_le : sInf S ≤ r := csInf_le hS_bdd hrS
        have hμ_next_lt : μ (M + N + 1) < μ M := by
          rw [(hstep_eq (M + N)).1, longStepMuUpdate_of_nonempty ⟨r, hrS⟩]
          apply max_lt hμM_gt
          exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_lt hsInf_le hr_lt_μM)
        have hμ_next_eq : μ (M + N + 1) = μ M := hM (M + N) (Nat.le_add_right M N)
        linarith
    · push Not at hfin
      -- Infinitely many strict μ-decreases
      have hdrop : ∀ m : ℕ, ∃ i : ℕ, m ≤ i ∧ μ (i + 1) < μ i := by
        intro m
        by_contra hno
        push Not at hno
        have hconst : ∀ i : ℕ, m ≤ i → μ (i + 1) = μ m := by
          intro i hmi
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmi
          induction d with
          | zero =>
            simp only [add_zero]
            exact le_antisymm (hμ_inv m).2 (hno m le_rfl)
          | succ d ih =>
            have h1 : m ≤ m + d := Nat.le_add_right m d
            have hstep : μ (m + d + 1 + 1) = μ (m + d + 1) :=
              le_antisymm (hμ_inv (m + d + 1)).2 (hno (m + d + 1) (Nat.le_add_right m (d + 1)))
            rw [← Nat.add_assoc, hstep, ih h1]
        obtain ⟨i, hmi, hne⟩ := hfin m
        exact hne (hconst i hmi)
      -- Construct strictly increasing sequence σ of drop indices
      let nextDrop : ℕ → ℕ := fun m ↦ Nat.find (hdrop m)
      have hnextDrop_ge : ∀ m : ℕ, m ≤ nextDrop m := fun m ↦ (Nat.find_spec (hdrop m)).1
      have hnextDrop_lt : ∀ m : ℕ, μ (nextDrop m + 1) < μ (nextDrop m) :=
        fun m ↦ (Nat.find_spec (hdrop m)).2
      have hnextDrop_min : ∀ m j : ℕ, m ≤ j → j < nextDrop m → μ (j + 1) = μ j := by
        intro m j hmj hj_lt
        have hnot : ¬ (m ≤ j ∧ μ (j + 1) < μ j) := Nat.find_min (hdrop m) hj_lt
        have hge : μ j ≤ μ (j + 1) := by
          by_contra hlt
          exact hnot ⟨hmj, lt_of_not_ge hlt⟩
        exact le_antisymm (hμ_inv j).2 hge
      let σ : ℕ → ℕ := Nat.rec (nextDrop 0) (fun _ prev ↦ nextDrop (prev + 1))
      have hσ_succ_ge : ∀ k : ℕ, σ k + 1 ≤ σ (k + 1) := fun k ↦ hnextDrop_ge (σ k + 1)
      have hσ_drop : ∀ k : ℕ, μ (σ k + 1) < μ (σ k) := by
        intro k
        cases k with
        | zero => exact hnextDrop_lt 0
        | succ k => exact hnextDrop_lt (σ k + 1)
      have hσ_const : ∀ k j : ℕ, σ k + 1 ≤ j → j ≤ σ (k + 1) → μ j = μ (σ k + 1) := by
        intro k j hlo hhi
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlo
        induction d with
        | zero => simp
        | succ d ih =>
          have h1 : σ k + 1 ≤ σ k + 1 + d := Nat.le_add_right _ _
          have hlt : σ k + 1 + d < σ (k + 1) := Nat.lt_of_succ_le hhi
          rw [← Nat.add_assoc, hnextDrop_min (σ k + 1) (σ k + 1 + d) h1 hlt, ih h1 hlt.le]
      let ν : ℕ → ℝ := fun k ↦ μ (σ k + 1)
      have hν_strictAnti : StrictAnti ν := by
        refine strictAnti_nat_of_succ_lt fun k ↦ ?_
        dsimp [ν]
        have heq : μ (σ (k + 1)) = μ (σ k + 1) :=
          hσ_const k (σ (k + 1)) (hσ_succ_ge k) le_rfl
        rw [← heq]
        exact hσ_drop (k + 1)
      have hν_ge : ∀ k : ℕ, μ_f ≤ ν k := fun k ↦ (hμ_inv (σ k + 1)).1
      have hν_gt_μf : ∀ k : ℕ, μ_f < ν (k + 1) := fun k ↦
        lt_of_le_of_lt (hν_ge (k + 2)) (hν_strictAnti (Nat.lt_succ_self (k + 1)))
      have hν_bdd : BddBelow (Set.range ν) := ⟨μ_f, by rintro _ ⟨k, rfl⟩; exact hν_ge k⟩
      let ν_lim : ℝ := ⨅ k : ℕ, ν k
      have hν_tendsto : Tendsto ν atTop (𝓝 ν_lim) :=
        tendsto_atTop_ciInf hν_strictAnti.antitone hν_bdd
      have hν_lim_ge : μ_f ≤ ν_lim := le_ciInf hν_ge
      have hν_lim_pos : 0 < ν_lim := lt_of_lt_of_le hμf_pos hν_lim_ge
      -- For k ≥ 1, ‖d(v_{σ k}, ν k)‖ = 1 and h_k halves at step σ k and stays ≤ on
      -- [σ k + 1, σ(k+1)]
      let h_seq : ℕ → ℝ := fun k ↦ centeredDivergence hreg (ν k) (v (σ k))
      have hd_norm_one : ∀ k : ℕ, ‖newtonDir W c A b (v (σ (k + 1))) (ν (k + 1))‖ = 1 := by
        intro k
        have h1 : ν (k + 1) = longStepMuUpdate W c A b (v (σ (k + 1))) (μ (σ (k + 1))) μ_f :=
          (hstep_eq (σ (k + 1))).1
        have hgt : μ_f < longStepMuUpdate W c A b (v (σ (k + 1))) (μ (σ (k + 1))) μ_f := by
          rw [← h1]
          exact hν_gt_μf k
        have hlt :
            longStepMuUpdate W c A b (v (σ (k + 1))) (μ (σ (k + 1))) μ_f < μ (σ (k + 1)) := by
          rw [← h1]
          exact hσ_drop (k + 1)
        have hnorm := norm_newtonDir_eq_one_of_strict_mu_drop hreg (v (σ (k + 1))) hμf_pos hgt hlt
        rwa [← h1] at hnorm
      have h_half : ∀ k : ℕ,
          centeredDivergence hreg (ν (k + 1)) (v (σ (k + 2))) ≤ (1 / 2 : ℝ) * h_seq (k + 1) := by
        intro k
        have hν_pos : 0 < ν (k + 1) := lt_trans hμf_pos (hν_gt_μf k)
        have hα1 : dampedStepAlpha W c A b β (ν (k + 1)) (v (σ (k + 1))) = 1 := by
          simp only [dampedStepAlpha_eq, hd_norm_one k, one_pow, mul_one]
          exact max_eq_left ((div_le_one (by linarith)).mpr (by linarith))
        have hstep1 : centeredDivergence hreg (ν (k + 1)) (v (σ (k + 1) + 1)) ≤
            (1 / 2 : ℝ) * h_seq (k + 1) := by
          have h1 := (lineDivergence_one_le_of_alpha_eq_one hreg hβ₀ hβ_hi hν_pos
            (v (σ (k + 1))) hα1).1
          rw [hd_norm_one k, one_pow, mul_one] at h1
          have hv_next : v (σ (k + 1) + 1) =
              v (σ (k + 1)) + (1 : ℝ) • newtonDir W c A b (v (σ (k + 1))) (ν (k + 1)) := by
            rw [(hstep_eq (σ (k + 1))).2, dampedNewtonStep_eq, hα1, inv_one]
          simpa [lineDivergence_eq, hv_next, h_seq] using h1
        have hmono_seg : ∀ d : ℕ, σ (k + 1) + 1 + d ≤ σ (k + 2) →
            centeredDivergence hreg (ν (k + 1)) (v (σ (k + 1) + 1 + d)) ≤
              centeredDivergence hreg (ν (k + 1)) (v (σ (k + 1) + 1)) := by
          intro d hd_le
          induction d with
          | zero => simp
          | succ d ih =>
            have hd_prev : σ (k + 1) + 1 + d ≤ σ (k + 2) := Nat.le_of_succ_le hd_le
            have hμ_const : μ (σ (k + 1) + 1 + d + 1) = ν (k + 1) :=
              hσ_const (k + 1) (σ (k + 1) + 1 + d + 1)
                ((Nat.le_add_right (σ (k + 1) + 1) d).trans (Nat.le_succ _)) hd_le
            have hv_step : v (σ (k + 1) + 1 + d + 1) =
                dampedNewtonStep W c A b β (ν (k + 1)) (v (σ (k + 1) + 1 + d)) := by
              rw [(hstep_eq (σ (k + 1) + 1 + d)).2, hμ_const]
            have hdec : centeredDivergence hreg (ν (k + 1))
                (dampedNewtonStep W c A b β (ν (k + 1)) (v (σ (k + 1) + 1 + d))) ≤
                centeredDivergence hreg (ν (k + 1)) (v (σ (k + 1) + 1 + d)) := by
              by_cases heq : v (σ (k + 1) + 1 + d) = centeredPoint hreg (ν (k + 1))
              · have hd0 : newtonDir W c A b (v (σ (k + 1) + 1 + d)) (ν (k + 1)) = 0 := by
                  rw [heq]
                  exact newtonDir_centeredPoint hreg hν_pos
                simp [dampedNewtonStep_eq, hd0]
              · have hlt := (lineDivergence_inv_alpha_lt hreg hβ₀ hβ_hi hν_pos heq).le
                simpa [lineDivergence_eq, dampedNewtonStep_eq] using hlt
            rw [← Nat.add_assoc, hv_step]
            exact hdec.trans (ih hd_prev)
        obtain ⟨d, hd_eq⟩ := Nat.exists_eq_add_of_le (hσ_succ_ge (k + 1))
        have hfinal := hmono_seg d hd_eq.ge
        rw [← hd_eq] at hfinal
        exact hfinal.trans hstep1
      -- Since ν k → ν_lim > 0 and centeredPoint hreg is continuous on Ioi 0, v̂(ν k) converges
      have hcp_cont : ContinuousAt (centeredPoint hreg) ν_lim :=
        (continuousOn_centeredPoint hreg ν_lim hν_lim_pos).continuousAt (Ioi_mem_nhds hν_lim_pos)
      have hcp_tendsto : Tendsto (fun k ↦ centeredPoint hreg (ν k)) atTop
          (𝓝 (centeredPoint hreg ν_lim)) :=
        hcp_cont.tendsto.comp hν_tendsto
      have hcp_diff_tendsto : Tendsto
          (fun k ↦ ‖centeredPoint hreg (ν (k + 1)) - centeredPoint hreg (ν (k + 2))‖)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ centeredPoint hreg (ν (k + 1))) atTop
            (𝓝 (centeredPoint hreg ν_lim)) :=
          hcp_tendsto.comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun k ↦ centeredPoint hreg (ν (k + 2))) atTop
            (𝓝 (centeredPoint hreg ν_lim)) :=
          hcp_tendsto.comp (tendsto_add_atTop_nat 2)
        have hsub := h1.sub h2
        rw [sub_self] at hsub
        simpa using tendsto_iff_norm_sub_tendsto_zero.mp hsub
      -- Show h_seq (k + 1) → 0
      have hh_tendsto_zero : Tendsto (fun k ↦ h_seq (k + 1)) atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro η hη_pos
        let m : ℝ := (Fintype.card κ : ℝ)
        have hm_nn : 0 ≤ m := Nat.cast_nonneg _
        -- Choose ε > 0 small enough that exp ε ≤ 3 / 2 and 2 * m * (exp ε - 1) ≤ η / 8
        have hexp_lim : Tendsto (fun ε : ℝ ↦ Real.exp ε) (𝓝 0) (𝓝 1) := by
          simpa using Real.continuous_exp.tendsto (0 : ℝ)
        have hevt1 : ∀ᶠ ε in 𝓝 (0 : ℝ), Real.exp ε < 3 / 2 :=
          hexp_lim.eventually (gt_mem_nhds (by norm_num))
        have hevt2 : ∀ᶠ ε in 𝓝 (0 : ℝ), 2 * m * (Real.exp ε - 1) < η / 8 := by
          have hlim2 : Tendsto (fun ε : ℝ ↦ 2 * m * (Real.exp ε - 1)) (𝓝 0) (𝓝 0) := by
            have h := (hexp_lim.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul (2 * m)
            simpa using h
          exact hlim2.eventually (gt_mem_nhds (by linarith))
        obtain ⟨ε, ⟨hexp_lt_32, h2m_lt⟩, hε_pos⟩ :=
          (((hevt1.and hevt2).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε)).exists
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hcp_diff_tendsto ε hε_pos
        have hstep_rec : ∀ k : ℕ, K ≤ k →
            h_seq (k + 2) ≤ (3 / 4 : ℝ) * h_seq (k + 1) + η / 8 := by
          intro k hkK
          have hdiff_lt :
              ‖centeredPoint hreg (ν (k + 1)) - centeredPoint hreg (ν (k + 2))‖ < ε := by
            have := hK k hkK
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
            exact this
          have hcosh_step : h_seq (k + 2) + 2 * m ≤
              (centeredDivergence hreg (ν (k + 1)) (v (σ (k + 2))) + 2 * m) * Real.exp ε := by
            dsimp [h_seq, m]
            rw [centeredDivergence_def, centeredDivergence_def]
            rw [divergence_eq_sum_cosh, divergence_eq_sum_cosh]
            have hlhs : -2 * (Fintype.card κ : ℝ) +
                ∑ i : κ, 2 * Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 2)) i) +
                2 * (Fintype.card κ : ℝ) =
                ∑ i : κ, 2 * Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 2)) i) := by
              ring
            have hrhs : (-2 * (Fintype.card κ : ℝ) +
                ∑ i : κ, 2 * Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i) +
                2 * (Fintype.card κ : ℝ)) * Real.exp ε =
                ∑ i : κ, 2 * (Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i) *
                  Real.exp ε) := by
              have : -2 * (Fintype.card κ : ℝ) +
                  ∑ i : κ, 2 * Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i) +
                  2 * (Fintype.card κ : ℝ) =
                  ∑ i : κ, 2 * Real.cosh (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i) := by
                ring
              rw [this, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hlhs, hrhs]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            apply mul_le_mul_of_nonneg_left _ zero_le_two
            have hdecomp : v (σ (k + 2)) i - centeredPoint hreg (ν (k + 2)) i =
                (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i) +
                  (centeredPoint hreg (ν (k + 1)) i - centeredPoint hreg (ν (k + 2)) i) := by ring
            rw [hdecomp]
            have h1 := cosh_add_le_cosh_mul_exp_abs
              (v (σ (k + 2)) i - centeredPoint hreg (ν (k + 1)) i)
              (centeredPoint hreg (ν (k + 1)) i - centeredPoint hreg (ν (k + 2)) i)
            have habs_le : |centeredPoint hreg (ν (k + 1)) i - centeredPoint hreg (ν (k + 2)) i| ≤
                ε := by
              have hpi : ‖(centeredPoint hreg (ν (k + 1)) - centeredPoint hreg (ν (k + 2))) i‖ ≤
                  ‖centeredPoint hreg (ν (k + 1)) - centeredPoint hreg (ν (k + 2))‖ :=
                norm_le_pi_norm _ i
              rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
              linarith
            exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr habs_le)
              (Real.cosh_pos _).le)
          have hh_half_k := h_half k
          have hh_nn : 0 ≤ centeredDivergence hreg (ν (k + 1)) (v (σ (k + 2))) :=
            divergence_nonneg _ _
          have hexp_pos : 0 ≤ Real.exp ε := (Real.exp_pos ε).le
          have h1 : h_seq (k + 2) ≤
              (centeredDivergence hreg (ν (k + 1)) (v (σ (k + 2)))) * Real.exp ε +
                2 * m * (Real.exp ε - 1) := by linarith
          have h2 : centeredDivergence hreg (ν (k + 1)) (v (σ (k + 2))) * Real.exp ε ≤
              ((1 / 2 : ℝ) * h_seq (k + 1)) * (3 / 2 : ℝ) := by
            nlinarith [divergence_nonneg (centeredPoint hreg (ν (k + 1))) (v (σ (k + 1)))]
          linarith
        have hgeo : ∀ n : ℕ, h_seq (K + n + 1) ≤ (3 / 4 : ℝ) ^ n * h_seq (K + 1) + η / 2 := by
          intro n
          induction n with
          | zero =>
            simp only [add_zero, pow_zero, one_mul]
            linarith
          | succ n ih =>
            have hrec := hstep_rec (K + n) (Nat.le_add_right K n)
            have hrew : K + (n + 1) + 1 = K + n + 2 := by omega
            rw [hrew]
            calc
              h_seq (K + n + 2) ≤ (3 / 4 : ℝ) * h_seq (K + n + 1) + η / 8 := hrec
              _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ n * h_seq (K + 1) + η / 2) + η / 8 := by
                linarith
              _ = (3 / 4 : ℝ) ^ (n + 1) * h_seq (K + 1) + η / 2 := by
                rw [pow_succ']
                ring
        have htend_pow : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n * h_seq (K + 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (3 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa using h1.mul_const (h_seq (K + 1))
        obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_pow (η / 2) (half_pos hη_pos)
        refine ⟨K + N₀, fun k hk ↦ ?_⟩
        obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hn_ge : N₀ ≤ N₀ + n := Nat.le_add_right N₀ n
        have hpow_lt : (3 / 4 : ℝ) ^ (N₀ + n) * h_seq (K + 1) < η / 2 := by
          have := hN₀ (N₀ + n) hn_ge
          dsimp [h_seq] at this ⊢
          rw [centeredDivergence_def] at this ⊢
          rw [Real.dist_eq, sub_zero, abs_of_nonneg
            (mul_nonneg (pow_nonneg (by norm_num) (N₀ + n)) (divergence_nonneg _ _))] at this
          exact this
        have hrew_k : K + N₀ + n + 1 = K + (N₀ + n) + 1 := by omega
        rw [hrew_k]
        have hh_nn : 0 ≤ h_seq (K + (N₀ + n) + 1) := by
          dsimp [h_seq]
          rw [centeredDivergence_def]
          exact divergence_nonneg _ _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hh_nn]
        linarith [hgeo (N₀ + n)]
      -- Contradiction: h_seq (k + 1) → 0 implies ‖d(v_{σ(k+1)}, ν(k+1))‖ < 1 for large k
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hh_tendsto_zero (1 / 4 : ℝ) (by norm_num)
      have hh_small : h_seq (K₁ + 1) < 1 / 4 := by
        have := hK₁ K₁ le_rfl
        dsimp [h_seq] at this ⊢
        rw [centeredDivergence_def] at this ⊢
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (divergence_nonneg _ _)] at this
        exact this
      have hν_pos : 0 < ν (K₁ + 1) := lt_trans hμf_pos (hν_gt_μf K₁)
      have hdiv_b := norm_newtonDir_sq_le hreg (v (σ (K₁ + 1))) hν_pos
      let dK := newtonDir W c A b (v (σ (K₁ + 1))) (ν (K₁ + 1))
      have hdK_eucl_le : euclNorm dK ≤ 3 / 4 := by
        have h1 : euclNorm dK ^ 2 ≤ (1 / 4 : ℝ) * (1 + euclNorm dK) := by
          dsimp [dK, h_seq] at hdiv_b hh_small ⊢
          nlinarith [euclNorm_nonneg dK]
        nlinarith [euclNorm_nonneg dK, sq_nonneg (euclNorm dK - 3 / 4)]
      have hdK_pi_le : ‖dK‖ ≤ 3 / 4 := by
        have h1 := piNorm_sq_le_euclNorm_sq dK
        nlinarith [norm_nonneg dK, euclNorm_nonneg dK]
      have hdK_eq1 : ‖dK‖ = 1 := hd_norm_one K₁
      linarith
  obtain ⟨T, hT_mu, hT_norm⟩ := hterm
  have hT_mu_pos : 0 < (longStepIter W c A b β μ_f v₀ μ₀ T).2 := by
    have hpos_inv : ∀ i : ℕ, 0 < (longStepIter W c A b β μ_f v₀ μ₀ i).2 := by
      intro i
      induction i with
      | zero => exact lt_trans hμf_pos hμ₀_gt
      | succ i ih =>
        dsimp [longStepIter]
        split_ifs
        · exact ih
        · by_cases hS :
            { μ' : ℝ | 0 < μ' ∧
              ‖newtonDir W c A b (longStepIter W c A b β μ_f v₀ μ₀ i).1 μ'‖ ≤ 1 }.Nonempty
          · rw [longStepMuUpdate_of_nonempty hS]
            exact lt_of_lt_of_le hμf_pos (le_max_left _ _)
          · rw [longStepMuUpdate_of_empty hS]
            exact ih
    exact hpos_inv T
  obtain ⟨hfeas, hsub⟩ := qpObj_suboptimality_of_norm_newtonDir_le_one hreg
    (longStepIter W c A b β μ_f v₀ μ₀ T).1 hT_mu_pos hT_norm
  exact ⟨T, hT_mu, hT_norm, hfeas, hsub⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Under the standing regularity assumptions, the convex quadratic program
`\min \{ (1/2) xᵀ W x + cᵀ x : A x + b ≥ 0 \}` attains its optimal value at some feasible
point `xStar`. -/
theorem exists_isQPPrimalOpt_of_isRegularQP
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) :
    ∃ xStar : ι → ℝ, Optimization.IsQPPrimalOpt W c (-A) b xStar := by
  obtain ⟨x₀, s₀, hs₀_pos, hs₀_eq⟩ := hreg.strict_feasible
  have hx₀_feas : Optimization.IsQPFeasible (-A) b x₀ := by
    rw [Optimization.isQPFeasible_neg_iff]
    intro i
    have hi := congr_fun hs₀_eq i
    simp only [Pi.add_apply] at hi
    linarith [hs₀_pos i]
  let K : Set (ι → ℝ) :=
    {x : ι → ℝ | Optimization.qpObj W c x ≤ Optimization.qpObj W c x₀ ∧
      Optimization.IsQPFeasible (-A) b x}
  have hK_ne : K.Nonempty := ⟨x₀, le_rfl, hx₀_feas⟩
  have hK_bdd : Bornology.IsBounded K := hreg.bounded_sublevel (Optimization.qpObj W c x₀)
  have hK_eq : K =
      {x : ι → ℝ | Optimization.qpObj W c x ≤ Optimization.qpObj W c x₀} ∩
        Optimization.qpFeasibleSet (-A) b := by
    ext x
    simp [K, Optimization.mem_qpFeasibleSet_iff]
  have hK_closed : IsClosed K := by
    rw [hK_eq]
    exact (isClosed_le (Optimization.continuous_qpObj W c) continuous_const).inter
      (Optimization.isClosed_qpFeasibleSet (-A) b)
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (Optimization.continuous_qpObj W c).continuousOn
  refine ⟨xStar, Optimization.isQPPrimalOpt_iff.mpr ⟨hxStar_mem.2, fun q hq ↦ ?_⟩⟩
  rcases le_or_gt (Optimization.qpObj W c q) (Optimization.qpObj W c x₀) with hq_le | hq_gt
  · exact hxStar_min ⟨hq_le, hq⟩
  · exact hxStar_mem.1.trans hq_gt.le

/-- Corollary of Theorem 3.2: `longstep` terminates at some iteration `T`
returning `(v, μ)` with `μ ≤ μ_f`, `‖d(v, μ)‖_∞ ≤ 1`, and `x(v, μ)` feasible with objective
value within `μ m` of the optimal value `V* = sInf (qpObj W c '' qpFeasibleSet (-A) b)`. -/
theorem longStep_terminates_and_le_optVal
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) {β μ₀ μ_f : ℝ}
    (hβ_lo : 1 / 2 ≤ β) (hβ_hi : β < 1) (hμf_pos : 0 < μ_f) (hμ₀_gt : μ_f < μ₀)
    (v₀ : κ → ℝ) :
    ∃ T : ℕ,
      let out := longStepIter W c A b β μ_f v₀ μ₀ T
      out.2 ≤ μ_f ∧
      ‖newtonDir W c A b out.1 out.2‖ ≤ 1 ∧
      Optimization.IsQPFeasible (-A) b (newtonPoint W c A b out.1 out.2) ∧
      Optimization.qpObj W c (newtonPoint W c A b out.1 out.2) ≤
        sInf (Optimization.qpObj W c '' Optimization.qpFeasibleSet (-A) b) +
          out.2 * (Fintype.card κ : ℝ) := by
  obtain ⟨T, hT_mu, hT_norm, hfeas, hsub⟩ :=
    longStep_terminates_and_suboptimal hreg hβ_lo hβ_hi hμf_pos hμ₀_gt v₀
  obtain ⟨xStar, hxStar⟩ := exists_isQPPrimalOpt_of_isRegularQP hreg
  have hle_sInf : Optimization.qpObj W c xStar ≤
      sInf (Optimization.qpObj W c '' Optimization.qpFeasibleSet (-A) b) := by
    refine le_csInf ⟨Optimization.qpObj W c xStar, xStar,
      Optimization.mem_qpFeasibleSet_iff.mpr hxStar.feasible, rfl⟩ ?_
    rintro _ ⟨q, hq, rfl⟩
    exact hxStar.le_of_feasible (Optimization.mem_qpFeasibleSet_iff.mp hq)
  exact ⟨T, hT_mu, hT_norm, hfeas, (hsub xStar hxStar.feasible).trans (by linarith)⟩

/-- Proposition 3.1: for fixed `v ∈ ℝ^m`, there exist `d₀, d₁ ∈ ℝ^m`
such that `d(v, μ) = d₀ + μ^{-1/2} d₁` for all `μ > 0`. -/
theorem exists_newtonDir_affine_decomp
    {W : Matrix ι ι ℝ} {c : ι → ℝ} {A : Matrix κ ι ℝ} {b : κ → ℝ}
    (hreg : IsRegularQP W c A b) (v : κ → ℝ) :
    ∃ d₀ d₁ : κ → ℝ, ∀ {μ : ℝ}, 0 < μ →
      newtonDir W c A b v μ = d₀ + (Real.sqrt μ)⁻¹ • d₁ := by
  let dhat1 := newtonDir W c A b v 1
  let dhat2 := newtonDir W c A b v (1 / 4)
  let xhat1 := newtonPoint W c A b v 1
  let xhat2 := newtonPoint W c A b v (1 / 4)
  have hnd1 := isNewtonDirection_newtonDir hreg v zero_lt_one
  have hnd2 := isNewtonDirection_newtonDir hreg v (by norm_num : (0 : ℝ) < 1 / 4)
  have hsqrt1 : Real.sqrt 1 = 1 := Real.sqrt_one
  have hsqrt2 : Real.sqrt (1 / 4) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  -- Here k₁ = 1/√1 = 1 and k₂ = 1/√(1/4) = 2, so c₁ = (k₁ - k₂)⁻¹ = -1 and c₀ = -k₂ c₁ = 2
  refine ⟨(2 : ℝ) • dhat1 - dhat2, dhat2 - dhat1, fun {μ} hμ ↦ ?_⟩
  let t : ℝ := 2 - (Real.sqrt μ)⁻¹
  have hlin_d : (2 : ℝ) • dhat1 - dhat2 + (Real.sqrt μ)⁻¹ • (dhat2 - dhat1) =
      t • dhat1 + (1 - t) • dhat2 := by
    ext i
    simp only [t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hlin_d]
  symm
  refine ((isNewtonDirection_iff_eq hreg v hμ (t • dhat1 + (1 - t) • dhat2)
    ((Real.sqrt μ * t) • xhat1 + (Real.sqrt μ * (2 * (1 - t))) • xhat2)).mp ?_).1
  have h1a : Aᵀ *ᵥ (vecExp v + vecExp v * dhat1) = W *ᵥ xhat1 + (1 : ℝ) • c := by
    simpa [dhat1, xhat1, hsqrt1] using hnd1.1
  have h2a : Aᵀ *ᵥ (vecExp v + vecExp v * dhat2) = (2 : ℝ) • (W *ᵥ xhat2) + (2 : ℝ) • c := by
    ext j
    have hj := congr_fun hnd2.1 j
    rw [hsqrt2] at hj
    simp only [dhat2, xhat2, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj ⊢
    linarith
  have h1b : vecExp (-v) - vecExp (-v) * dhat1 = A *ᵥ xhat1 + (1 : ℝ) • b := by
    simpa [dhat1, xhat1, hsqrt1] using hnd1.2
  have h2b : vecExp (-v) - vecExp (-v) * dhat2 = (2 : ℝ) • (A *ᵥ xhat2) + (2 : ℝ) • b := by
    ext i
    have hi := congr_fun hnd2.2 i
    rw [hsqrt2] at hi
    simp only [dhat2, xhat2, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi ⊢
    linarith
  have hk_comb : t * 1 + (1 - t) * 2 = (Real.sqrt μ)⁻¹ := by dsimp [t]; ring
  have hsqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  constructor
  · ext j
    have hj1 := congr_fun h1a j
    have hj2 := congr_fun h2a j
    have hcomb := congr_arg (fun u : κ → ℝ ↦ (Aᵀ *ᵥ u) j) (show
        vecExp v + vecExp v * (t • dhat1 + (1 - t) • dhat2) =
          t • (vecExp v + vecExp v * dhat1) + (1 - t) • (vecExp v + vecExp v * dhat2) by
      ext i
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hj1 hj2
    have hcomb' : (Aᵀ *ᵥ (vecExp v + vecExp v * (t • dhat1 + (1 - t) • dhat2))) j =
        t * (Aᵀ *ᵥ (vecExp v + vecExp v * dhat1)) j +
          (1 - t) * (Aᵀ *ᵥ (vecExp v + vecExp v * dhat2)) j := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hcomb ⊢
      linarith
    have hsc : Real.sqrt μ * (t * 1 + (1 - t) * 2) = 1 := by
      rw [hk_comb, mul_inv_cancel₀ hsqrt_pos.ne']
    calc
      (Real.sqrt μ • (Aᵀ *ᵥ (vecExp v + vecExp v * (t • dhat1 + (1 - t) • dhat2)))) j =
          Real.sqrt μ * (t * (Aᵀ *ᵥ (vecExp v + vecExp v * dhat1)) j +
            (1 - t) * (Aᵀ *ᵥ (vecExp v + vecExp v * dhat2)) j) := by
        simp only [Pi.smul_apply, smul_eq_mul, hcomb']
      _ = Real.sqrt μ * (t * ((W *ᵥ xhat1) j + 1 * c j) +
            (1 - t) * (2 * (W *ᵥ xhat2) j + 2 * c j)) := by rw [hj1, hj2]
      _ = (Real.sqrt μ * t) * (W *ᵥ xhat1) j + (Real.sqrt μ * (2 * (1 - t))) * (W *ᵥ xhat2) j +
            (Real.sqrt μ * (t * 1 + (1 - t) * 2)) * c j := by ring
      _ = (W *ᵥ ((Real.sqrt μ * t) • xhat1 + (Real.sqrt μ * (2 * (1 - t))) • xhat2) + c) j := by
        rw [hsc, one_mul]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · ext i
    have hi1 := congr_fun h1b i
    have hi2 := congr_fun h2b i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2
    have hsc : Real.sqrt μ * (t * 1 + (1 - t) * 2) = 1 := by
      rw [hk_comb, mul_inv_cancel₀ hsqrt_pos.ne']
    calc
      (Real.sqrt μ • (vecExp (-v) - vecExp (-v) * (t • dhat1 + (1 - t) • dhat2))) i =
          Real.sqrt μ * (t * (vecExp (-v) i - vecExp (-v) i * dhat1 i) +
            (1 - t) * (vecExp (-v) i - vecExp (-v) i * dhat2 i)) := by
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
        ring
      _ = Real.sqrt μ * (t * ((A *ᵥ xhat1) i + 1 * b i) +
            (1 - t) * (2 * (A *ᵥ xhat2) i + 2 * b i)) := by rw [hi1, hi2]
      _ = (Real.sqrt μ * t) * (A *ᵥ xhat1) i + (Real.sqrt μ * (2 * (1 - t))) * (A *ᵥ xhat2) i +
            (Real.sqrt μ * (t * 1 + (1 - t) * 2)) * b i := by ring
      _ = (A *ᵥ ((Real.sqrt μ * t) • xhat1 + (Real.sqrt μ * (2 * (1 - t))) • xhat2) + b) i := by
        rw [hsc, one_mul]
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Proposition 3.2:
`‖d₀ + μ^{-1/2} d₁‖_∞ ≤ 1` iff `-𝟏 ≤ d₀ + μ^{-1/2} d₁ ≤ 𝟏` componentwise. -/
theorem norm_affine_newtonDir_le_one_iff (d₀ d₁ : κ → ℝ) (μ : ℝ) :
    ‖d₀ + (Real.sqrt μ)⁻¹ • d₁‖ ≤ 1 ↔
      ∀ i : κ, -1 ≤ (d₀ + (Real.sqrt μ)⁻¹ • d₁) i ∧ (d₀ + (Real.sqrt μ)⁻¹ • d₁) i ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  refine forall_congr' fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Least-squares initial barrier parameter `μ_ls := (‖d₁‖₂² / (-⟪d₀, d₁⟫))²` from
Section 3.2.3. -/
noncomputable def leastSquaresMu (d₀ d₁ : κ → ℝ) : ℝ :=
  (euclNorm d₁ ^ 2 / (-(d₀ ⬝ᵥ d₁))) ^ 2

omit [DecidableEq ι] [DecidableEq κ] in
/-- Section 3.2.3: when `⟪d₀, d₁⟫ < 0`, `μ_ls` is strictly
positive, satisfies `-(⟪d₀, d₁⟫) √μ_ls = ‖d₁‖₂²`, and minimizes `‖d₀ + μ^{-1/2} d₁‖₂²` over all
`μ > 0`. -/
theorem leastSquaresMu_spec {d₀ d₁ : κ → ℝ} (hneg : d₀ ⬝ᵥ d₁ < 0) :
    let μ_ls := leastSquaresMu d₀ d₁
    0 < μ_ls ∧
    -(d₀ ⬝ᵥ d₁) * Real.sqrt μ_ls = euclNorm d₁ ^ 2 ∧
    ∀ {μ : ℝ}, 0 < μ →
      euclNorm (d₀ + (Real.sqrt μ_ls)⁻¹ • d₁) ^ 2 ≤
        euclNorm (d₀ + (Real.sqrt μ)⁻¹ • d₁) ^ 2 := by
  intro μ_ls
  have hden_pos : 0 < -(d₀ ⬝ᵥ d₁) := neg_pos.mpr hneg
  have hd1_ne : d₁ ≠ 0 := by
    rintro rfl
    simp at hneg
  have hd1_pos : 0 < euclNorm d₁ ^ 2 := by
    rw [euclNorm_sq]
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hd1_ne
    exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hratio_pos : 0 < euclNorm d₁ ^ 2 / (-(d₀ ⬝ᵥ d₁)) := div_pos hd1_pos hden_pos
  have hμls_pos : 0 < μ_ls := sq_pos_of_pos hratio_pos
  have hsqrt_eq : Real.sqrt μ_ls = euclNorm d₁ ^ 2 / (-(d₀ ⬝ᵥ d₁)) :=
    Real.sqrt_sq hratio_pos.le
  have hchar : -(d₀ ⬝ᵥ d₁) * Real.sqrt μ_ls = euclNorm d₁ ^ 2 := by
    rw [hsqrt_eq]
    exact mul_div_cancel₀ _ hden_pos.ne'
  refine ⟨hμls_pos, hchar, fun {μ} _ ↦ ?_⟩
  have hexpand : ∀ r : ℝ,
      euclNorm (d₀ + r • d₁) ^ 2 =
        euclNorm d₀ ^ 2 + 2 * (d₀ ⬝ᵥ d₁) * r + euclNorm d₁ ^ 2 * r ^ 2 := by
    intro r
    simp only [euclNorm_sq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexpand, hexpand]
  have hinv_ls : (Real.sqrt μ_ls)⁻¹ = -(d₀ ⬝ᵥ d₁) / euclNorm d₁ ^ 2 := by
    rw [hsqrt_eq, inv_div]
  let s₁ := euclNorm d₁ ^ 2
  have hs₁_pos : 0 < s₁ := hd1_pos
  have hval_ls : euclNorm d₀ ^ 2 + 2 * (d₀ ⬝ᵥ d₁) * (Real.sqrt μ_ls)⁻¹ +
      s₁ * (Real.sqrt μ_ls)⁻¹ ^ 2 =
      euclNorm d₀ ^ 2 - (d₀ ⬝ᵥ d₁) ^ 2 / s₁ := by
    rw [hinv_ls]
    dsimp [s₁]
    field_simp [hs₁_pos.ne']
    ring
  have hval_μ : euclNorm d₀ ^ 2 + 2 * (d₀ ⬝ᵥ d₁) * (Real.sqrt μ)⁻¹ +
      s₁ * (Real.sqrt μ)⁻¹ ^ 2 =
      euclNorm d₀ ^ 2 - (d₀ ⬝ᵥ d₁) ^ 2 / s₁ +
        s₁ * ((Real.sqrt μ)⁻¹ + (d₀ ⬝ᵥ d₁) / s₁) ^ 2 := by
    field_simp [hs₁_pos.ne']
    ring
  change euclNorm d₀ ^ 2 + 2 * (d₀ ⬝ᵥ d₁) * (Real.sqrt μ_ls)⁻¹ +
      s₁ * (Real.sqrt μ_ls)⁻¹ ^ 2 ≤
    euclNorm d₀ ^ 2 + 2 * (d₀ ⬝ᵥ d₁) * (Real.sqrt μ)⁻¹ +
      s₁ * (Real.sqrt μ)⁻¹ ^ 2
  rw [hval_ls, hval_μ]
  have hsq_nn : 0 ≤ s₁ * ((Real.sqrt μ)⁻¹ + (d₀ ⬝ᵥ d₁) / s₁) ^ 2 :=
    mul_nonneg hs₁_pos.le (sq_nonneg _)
  linarith

end LongStepAndDecomposition

end Papers.arxiv_2212_02294
