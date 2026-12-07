module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2207_05597.LiftedReformulation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Global Convergence and Almost-Sure Global Optimality of Lifted (PG2)

Convergence of projected gradient sequences `(PG)`/`(PG2)` with step size `η ∈ (0, 2 / L)` to
stationary points (Lemma 3.4), non-convergence of `(PG2)` to any non-globally-minimal stationary
point outside a finite union of hyperplanes (Theorem 3.5, parts 1 and 2), and probability-one
convergence to a global minimizer of `(D')` under uniform random initialization on `B_{2n}`
(Theorem 3.5).

## Main declarations

- **Descent & stationary point convergence (Lemma 3.4)**: `pgStep_descent`,
  `pgStep_fixed_iff_isTrsStationary`, `tendsto_pgSeq_stationary`,
  `tendsto_liftedPgSeq_stationary`.
- **Escape from non-global stationary points & multiplier finiteness (Theorem 3.5 parts)**:
  `exists_escape_dir_of_nonGlobal_kkt`, `not_tendsto_nonGlobal_of_inner_ne_zero`,
  `finite_nonGlobal_kkt_multipliers`.
- **Main almost-sure global convergence theorem (Theorem 3.5)**: `ae_tendsto_liftedGlobalMin`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Lemma 3.4 (lines 448–450): `tendsto_pgSeq_stationary`, `tendsto_liftedPgSeq_stationary`.
  - Theorem 3.5 (lines 453–572): `exists_escape_dir_of_nonGlobal_kkt`,
    `not_tendsto_nonGlobal_of_inner_ne_zero`, `finite_nonGlobal_kkt_multipliers`,
    `ae_tendsto_liftedGlobalMin`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

/-! ### Lemma 3.4: Convergence of (PG) and (PG2) to Stationary Points -/

section StationaryConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sufficient decrease inequality for one step of `(PG)` on `B_n`. -/
lemma pgStep_descent {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {η : ℝ} (hη : 0 < η) {x : EuclideanSpace ℝ ι} (hx : x ∈ unitBall ι) :
    trsObj H c (pgStep H c η x) - trsObj H c x ≤
      -(1 / η - opNormMat H / 2) * ‖pgStep H c η x - x‖ ^ 2 := by
  let x' := pgStep H c η x
  have hproj : inner ℝ ((x - η • trsGrad H c x) - x') (x - x') ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero (nonempty_unitBall ι) (isClosed_unitBall ι)
      (convex_unitBall ι) (x - η • trsGrad H c x) hx
  have hinner_id : inner ℝ ((x - η • trsGrad H c x) - x') (x - x') =
      ‖x' - x‖ ^ 2 + η * inner ℝ (trsGrad H c x) (x' - x) := by
    have h1 : (x - η • trsGrad H c x) - x' = -(x' - x) - η • trsGrad H c x := by abel
    have h2 : x - x' = -(x' - x) := by abel
    rw [h1, h2, inner_sub_left, inner_neg_left, inner_neg_right, neg_neg,
      real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [hinner_id] at hproj
  have hgrad_le : inner ℝ (trsGrad H c x) (x' - x) ≤ -(1 / η) * ‖x' - x‖ ^ 2 := by
    have h1 : η * inner ℝ (trsGrad H c x) (x' - x) ≤ -‖x' - x‖ ^ 2 := by linarith
    rw [one_div, neg_mul, le_neg]
    have h2 : ‖x' - x‖ ^ 2 ≤ η * (-inner ℝ (trsGrad H c x) (x' - x)) := by linarith
    exact (inv_mul_le_iff₀ hη).mpr h2
  have hdesc := trsObj_descent_of_smooth hH c x x'
  linarith

/-- Fixed points of `pgStep H c η` in `B_n` coincide with KKT stationary points of `(TRS)`. -/
lemma pgStep_fixed_iff_isTrsStationary {H : Matrix ι ι ℝ} (c : ι → ℝ) {η : ℝ} (hη : 0 < η)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ unitBall ι) :
    pgStep H c η x = x ↔ IsTrsStationary H c x := by
  simp only [mem_unitBall_iff] at hx
  constructor
  · intro hfix
    rw [pgStep_eq_ite] at hfix
    dsimp only at hfix
    by_cases hy : ‖x - η • trsGrad H c x‖ ≤ 1
    · rw [ite_eq_left hy] at hfix
      refine ⟨0, ?_⟩
      rw [isTrsKKT_iff]
      refine ⟨le_refl 0, ?_, hx, zero_mul _⟩
      have hg0 : trsGrad H c x = 0 := by
        have h1 : η • trsGrad H c x = 0 := sub_eq_self.mp hfix
        exact (smul_eq_zero.mp h1).resolve_left hη.ne'
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hg0) i
      rw [trsGrad_apply, WithLp.ofLp_zero, Pi.zero_apply] at hi
      simp only [zero_smul, add_zero, Pi.neg_apply]
      linarith only [hi]
    · rw [ite_eq_right hy] at hfix
      push Not at hy
      have hy_pos : 0 < ‖x - η • trsGrad H c x‖ := zero_lt_one.trans hy
      let lam := (‖x - η • trsGrad H c x‖ - 1) / η
      have hlam_pos : 0 < lam := div_pos (by linarith) hη
      have hx_norm : ‖x‖ = 1 := by
        have h1 : ‖‖x - η • trsGrad H c x‖⁻¹ • (x - η • trsGrad H c x)‖ = ‖x‖ :=
          congrArg norm hfix
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
          inv_mul_cancel₀ hy_pos.ne'] at h1
        exact h1.symm
      refine ⟨lam, ?_⟩
      rw [isTrsKKT_iff]
      refine ⟨hlam_pos.le, ?_, hx_norm.le, by simp [hx_norm]⟩
      have hvec : x - η • trsGrad H c x = ‖x - η • trsGrad H c x‖ • x := by
        have h1 := congrArg (fun v : EuclideanSpace ℝ ι ↦ ‖x - η • trsGrad H c x‖ • v) hfix
        rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul] at h1
        exact h1
      ext i
      have hi := congrFun (congrArg WithLp.ofLp hvec) i
      rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        trsGrad_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hi
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply]
      have hlam_eq : lam * η = ‖x - η • trsGrad H c x‖ - 1 := div_mul_cancel₀ _ hη.ne'
      apply mul_left_cancel₀ hη.ne'
      calc η * ((H.mulVec x.ofLp) i + lam * x.ofLp i)
          = x.ofLp i - (x.ofLp i - η * ((H.mulVec x.ofLp) i + c i)) +
              (lam * η) * x.ofLp i - η * c i := by ring
        _ = x.ofLp i - ‖x - η • trsGrad H c x‖ * x.ofLp i +
              (‖x - η • trsGrad H c x‖ - 1) * x.ofLp i - η * c i := by rw [hi, hlam_eq]
        _ = η * (-c i) := by ring
  · rintro ⟨lam, hKKT⟩
    rw [isTrsKKT_iff] at hKKT
    rcases hKKT with ⟨hlam_nn, hstat, hx_le, hcompl⟩
    have hy_eq : x - η • trsGrad H c x = (1 + η * lam) • x := by
      ext i
      have hi := congrFun hstat i
      simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.neg_apply] at hi
      rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        trsGrad_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc x.ofLp i - η * ((H.mulVec x.ofLp) i + c i)
          = x.ofLp i -
              η * (((H.mulVec x.ofLp) i + lam * x.ofLp i + c i) - lam * x.ofLp i) := by ring
        _ = x.ofLp i - η * (0 - lam * x.ofLp i) := by rw [hi, neg_add_cancel]
        _ = (1 + η * lam) * x.ofLp i := by ring
    rw [pgStep_eq_ite]
    dsimp only
    rw [hy_eq]
    by_cases hlam0 : lam = 0
    · simp [hlam0, hx_le]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_nn (Ne.symm hlam0)
      have hx_norm : ‖x‖ = 1 := by
        have h0 : ‖x‖ - 1 = 0 := (mul_eq_zero.mp hcompl).resolve_left hlam_pos.ne'
        linarith
      have h1_pos : 0 < 1 + η * lam := by positivity
      have hnorm_y : ‖(1 + η * lam) • x‖ = 1 + η * lam := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1_pos, hx_norm, mul_one]
      rw [ite_eq_right (by linarith [mul_pos hη hlam_pos]), hnorm_y, smul_smul,
        inv_mul_cancel₀ h1_pos.ne', one_smul]

/-- Two-KKT-point objective difference identity:
`2 (q(x̃) - q(x̄)) = (lam̃ - lam̄) (⟪x̄, x̃⟫ - 1)`. -/
private lemma two_mul_trsObj_sub_of_kkt {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c : ι → ℝ}
    {xBar xTilde : EuclideanSpace ℝ ι} {lamBar lamTilde : ℝ}
    (hBar : IsTrsKKT H c xBar lamBar) (hTilde : IsTrsKKT H c xTilde lamTilde) :
    2 * (trsObj H c xTilde - trsObj H c xBar) =
      (lamTilde - lamBar) * (inner ℝ xBar xTilde - 1) := by
  rw [isTrsKKT_iff] at hBar hTilde
  have hvalBar : 2 * trsObj H c xBar = dotProduct c xBar.ofLp - lamBar := by
    have h1 : dotProduct xBar.ofLp ((H + lamBar • 1).mulVec xBar.ofLp) =
        dotProduct xBar.ofLp (-c) := congrArg (dotProduct xBar.ofLp) hBar.2.1
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← norm_euclidean_sq, dotProduct_neg, dotProduct_comm xBar.ofLp c] at h1
    have hcompl : lamBar * ‖xBar‖ ^ 2 = lamBar := by
      have : lamBar * (‖xBar‖ - 1) * (‖xBar‖ + 1) = 0 := by rw [hBar.2.2.2, zero_mul]
      linarith
    rw [trsObj_def]
    linarith only [h1, hcompl]
  have hvalTilde : 2 * trsObj H c xTilde = dotProduct c xTilde.ofLp - lamTilde := by
    have h1 : dotProduct xTilde.ofLp ((H + lamTilde • 1).mulVec xTilde.ofLp) =
        dotProduct xTilde.ofLp (-c) := congrArg (dotProduct xTilde.ofLp) hTilde.2.1
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      ← norm_euclidean_sq, dotProduct_neg, dotProduct_comm xTilde.ofLp c] at h1
    have hcompl : lamTilde * ‖xTilde‖ ^ 2 = lamTilde := by
      have : lamTilde * (‖xTilde‖ - 1) * (‖xTilde‖ + 1) = 0 := by rw [hTilde.2.2.2, zero_mul]
      linarith
    rw [trsObj_def]
    linarith only [h1, hcompl]
  have hcross1 : dotProduct xTilde.ofLp ((H + lamBar • 1).mulVec xBar.ofLp) =
      -dotProduct c xTilde.ofLp := by
    rw [hBar.2.1, dotProduct_neg, dotProduct_comm]
  have hcross2 : dotProduct xBar.ofLp ((H + lamTilde • 1).mulVec xTilde.ofLp) =
      -dotProduct c xBar.ofLp := by
    rw [hTilde.2.1, dotProduct_neg, dotProduct_comm]
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    at hcross1 hcross2
  have hsym := dotProduct_mulVec_comm hH xTilde.ofLp xBar.ofLp
  rw [inner_euclidean_eq_dotProduct, dotProduct_comm xBar.ofLp xTilde.ofLp]
  calc 2 * (trsObj H c xTilde - trsObj H c xBar)
      = (dotProduct c xTilde.ofLp - lamTilde) - (dotProduct c xBar.ofLp - lamBar) := by
          linarith only [hvalBar, hvalTilde]
    _ = -(dotProduct xTilde.ofLp (H.mulVec xBar.ofLp) +
            lamBar * dotProduct xTilde.ofLp xBar.ofLp) -
          lamTilde +
          (dotProduct xBar.ofLp (H.mulVec xTilde.ofLp) +
            lamTilde * dotProduct xBar.ofLp xTilde.ofLp) +
          lamBar := by
          linarith only [hcross1, hcross2]
    _ = (lamTilde - lamBar) * (dotProduct xTilde.ofLp xBar.ofLp - 1) := by
          rw [hsym, dotProduct_comm xBar.ofLp xTilde.ofLp]; ring

/-- Spectral coordinate relation for `(H + μ • 1) *ᵥ v` in the eigenbasis `U` of `H`. -/
private lemma eigenbasis_shifted_mulVec {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (μ : ℝ) (v : ι → ℝ) (j : ι) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    Uᵀ.mulVec ((H + μ • 1).mulVec v) j = (hH.eigenvalues j + μ) * Uᵀ.mulVec v j := by
  intro U
  obtain ⟨hUtU, _, hdecomp⟩ := isHermitian_spectral_real hH
  rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hHmul : Uᵀ.mulVec (H.mulVec v) =
      Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec v) := by
    calc
      Uᵀ.mulVec (H.mulVec v)
          = Uᵀ.mulVec ((U * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec v) := by rw [← hdecomp]
      _ = ((Uᵀ * U) * Matrix.diagonal hH.eigenvalues * Uᵀ).mulVec v := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = Matrix.diagonal hH.eigenvalues *ᵥ (Uᵀ.mulVec v) := by
            rw [hUtU, Matrix.one_mul, mulVec_mulVec]
  rw [hHmul, Matrix.mulVec_diagonal]
  ring

/-- Equal-multiplier cluster points of `(PG)` agree on every eigen-coordinate of `H`. -/
private lemma eigenbasis_coord_eq_of_same_multiplier {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {η : ℝ} (hη0 : 0 < η) {x₀ xBar xTilde : EuclideanSpace ℝ ι} {μ : ℝ}
    (hKKT_bar : IsTrsKKT H c xBar μ) (hKKT_tilde : IsTrsKKT H c xTilde μ)
    (hxBar_cp : MapClusterPt xBar atTop (pgSeq H c η x₀))
    (hxTilde_cp : MapClusterPt xTilde atTop (pgSeq H c η x₀)) (j : ι) :
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    Uᵀ.mulVec xTilde.ofLp j = Uᵀ.mulVec xBar.ofLp j := by
  intro U
  rw [isTrsKKT_iff] at hKKT_bar hKKT_tilde
  rcases hKKT_bar with ⟨hμ_nn, hstat_bar, _, hcompl_bar⟩
  rcases hKKT_tilde with ⟨_, hstat_tilde, _, hcompl_tilde⟩
  by_cases hj : hH.eigenvalues j + μ ≠ 0
  · have hdiff : (H + μ • 1).mulVec (xTilde.ofLp - xBar.ofLp) = 0 := by
      rw [mulVec_sub, hstat_tilde, hstat_bar, sub_self]
    have hspec := eigenbasis_shifted_mulVec hH μ (xTilde.ofLp - xBar.ofLp) j
    dsimp only at hspec
    rw [hdiff, mulVec_zero, Pi.zero_apply, mulVec_sub, Pi.sub_apply] at hspec
    have hsub0 : Uᵀ.mulVec xTilde.ofLp j - Uᵀ.mulVec xBar.ofLp j = 0 :=
      (mul_eq_zero.mp hspec.symm).resolve_left hj
    exact sub_eq_zero.mp hsub0
  · push Not at hj
    let x := pgSeq H c η x₀
    let r : ℕ → ℝ := fun k ↦ max ‖x k - η • trsGrad H c (x k)‖ 1
    have hr_ge1 : ∀ k : ℕ, 1 ≤ r k := fun k ↦ le_max_right _ _
    have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ zero_lt_one.trans_le (hr_ge1 k)
    have hstep_vec : ∀ k : ℕ, x (k + 1) = (r k)⁻¹ • (x k - η • trsGrad H c (x k)) := by
      intro k
      dsimp only [x]
      rw [pgSeq_succ, pgStep_eq_ite]
      dsimp only [r, x]
      by_cases hy : ‖pgSeq H c η x₀ k - η • trsGrad H c (pgSeq H c η x₀ k)‖ ≤ 1
      · rw [ite_eq_left hy, max_eq_right hy, inv_one, one_smul]
      · rw [ite_eq_right hy, max_eq_left (le_of_not_ge hy)]
    have hc_orth : ∀ i : ι, hH.eigenvalues i + μ = 0 → Uᵀ.mulVec c i = 0 := by
      intro i hi
      have hspec := eigenbasis_shifted_mulVec hH μ xBar.ofLp i
      dsimp only at hspec
      rw [hstat_bar, mulVec_neg, Pi.neg_apply, hi, zero_mul] at hspec
      linarith only [hspec]
    have hcoord_step : ∀ (k : ℕ) (i : ι), hH.eigenvalues i + μ = 0 →
        Uᵀ.mulVec (x (k + 1)).ofLp i = ((1 + η * μ) / r k) * Uᵀ.mulVec (x k).ofLp i := by
      intro k i hi
      have hof : (x (k + 1)).ofLp =
          (r k)⁻¹ • ((x k).ofLp - η • (H.mulVec (x k).ofLp + c)) := by
        rw [hstep_vec k]
        ext m
        rw [WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
          Pi.smul_apply, trsGrad_apply]
        rfl
      rw [hof, mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_sub, Pi.sub_apply,
        mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_add, Pi.add_apply, hc_orth i hi,
        add_zero]
      have hH_coord : Uᵀ.mulVec (H.mulVec (x k).ofLp) i = (-μ) * Uᵀ.mulVec (x k).ofLp i := by
        have hspec := eigenbasis_shifted_mulVec hH μ (x k).ofLp i
        dsimp only at hspec
        rw [add_mulVec, smul_mulVec, one_mulVec, mulVec_add, mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, hi, zero_mul] at hspec
        linarith only [hspec]
      rw [hH_coord]
      ring
    let α : ℕ → ℝ := fun k ↦ (1 + η * μ) ^ k / ∏ m ∈ Finset.range k, r m
    have hα_pos : ∀ k : ℕ, 0 < α k := by
      intro k
      have h1 : 0 < 1 + η * μ := by positivity
      have hprod : 0 < ∏ m ∈ Finset.range k, r m := Finset.prod_pos fun m _ ↦ hr_pos m
      exact div_pos (pow_pos h1 k) hprod
    have hcoord_pow : ∀ (k : ℕ) (i : ι), hH.eigenvalues i + μ = 0 →
        Uᵀ.mulVec (x k).ofLp i = α k * Uᵀ.mulVec x₀.ofLp i := by
      intro k i hi
      induction k with
      | zero => simp [α, x]
      | succ k ih =>
        rw [hcoord_step k i hi, ih]
        dsimp only [α]
        rw [pow_succ, Finset.prod_range_succ]
        field_simp [(hr_pos k).ne', (Finset.prod_pos fun m _ ↦ hr_pos m).ne']
    by_cases hx0_j : Uᵀ.mulVec x₀.ofLp j = 0
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxBar_cp.tendsto_subseq
      obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hxTilde_cp.tendsto_subseq
      have hcont_eval : Continuous (fun z : EuclideanSpace ℝ ι ↦ Uᵀ.mulVec z.ofLp j) := by
        simp only [mulVec, dotProduct]
        have heval : ∀ m : ι, Continuous (fun z : EuclideanSpace ℝ ι ↦ z.ofLp m) :=
          fun m ↦ (continuous_apply m).comp (EuclideanSpace.equiv ι ℝ).continuous
        fun_prop
      have hbar0 : Uᵀ.mulVec xBar.ofLp j = 0 := by
        have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp j) atTop
            (𝓝 (Uᵀ.mulVec xBar.ofLp j)) := (hcont_eval.tendsto xBar).comp hφ_lim
        have h2 : (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp j) = fun _ ↦ 0 := by
          ext n; rw [hcoord_pow (φ n) j hj, hx0_j, mul_zero]
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      have htilde0 : Uᵀ.mulVec xTilde.ofLp j = 0 := by
        have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp j) atTop
            (𝓝 (Uᵀ.mulVec xTilde.ofLp j)) := (hcont_eval.tendsto xTilde).comp hψ_lim
        have h2 : (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp j) = fun _ ↦ 0 := by
          ext n; rw [hcoord_pow (ψ n) j hj, hx0_j, mul_zero]
        rw [h2] at h1
        exact tendsto_nhds_unique h1 tendsto_const_nhds
      rw [hbar0, htilde0]
    · obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxBar_cp.tendsto_subseq
      obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hxTilde_cp.tendsto_subseq
      have hcont_eval : ∀ i : ι, Continuous (fun z : EuclideanSpace ℝ ι ↦ Uᵀ.mulVec z.ofLp i) := by
        intro i
        simp only [mulVec, dotProduct]
        have heval : ∀ m : ι, Continuous (fun z : EuclideanSpace ℝ ι ↦ z.ofLp m) :=
          fun m ↦ (continuous_apply m).comp (EuclideanSpace.equiv ι ℝ).continuous
        fun_prop
      let αBar := Uᵀ.mulVec xBar.ofLp j / Uᵀ.mulVec x₀.ofLp j
      let αTilde := Uᵀ.mulVec xTilde.ofLp j / Uᵀ.mulVec x₀.ofLp j
      have hαBar_lim : Tendsto (fun n ↦ α (φ n)) atTop (𝓝 αBar) := by
        have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp j / Uᵀ.mulVec x₀.ofLp j) atTop
            (𝓝 αBar) := ((hcont_eval j).tendsto xBar).comp hφ_lim |>.div_const _
        have h2 : (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp j / Uᵀ.mulVec x₀.ofLp j) =
            fun n ↦ α (φ n) := by
          ext n; rw [hcoord_pow (φ n) j hj, mul_div_cancel_right₀ _ hx0_j]
        rwa [h2] at h1
      have hαTilde_lim : Tendsto (fun n ↦ α (ψ n)) atTop (𝓝 αTilde) := by
        have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp j / Uᵀ.mulVec x₀.ofLp j) atTop
            (𝓝 αTilde) := ((hcont_eval j).tendsto xTilde).comp hψ_lim |>.div_const _
        have h2 : (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp j / Uᵀ.mulVec x₀.ofLp j) =
            fun n ↦ α (ψ n) := by
          ext n; rw [hcoord_pow (ψ n) j hj, mul_div_cancel_right₀ _ hx0_j]
        rwa [h2] at h1
      suffices hα_eq : αTilde = αBar by
        dsimp only [αTilde, αBar] at hα_eq
        exact (div_left_inj₀ hx0_j).mp hα_eq
      by_cases hμ0 : μ = 0
      · have hα_anti : Antitone α := by
          refine antitone_nat_of_succ_le fun k ↦ ?_
          dsimp only [α]
          rw [hμ0, mul_zero, add_zero, one_pow, one_pow, Finset.prod_range_succ]
          have hprod_pos : 0 < ∏ m ∈ Finset.range k, r m := Finset.prod_pos fun m _ ↦ hr_pos m
          rw [div_le_div_iff₀ (mul_pos hprod_pos (hr_pos k)) hprod_pos, one_mul, one_mul]
          exact le_mul_of_one_le_right hprod_pos.le (hr_ge1 k)
        have hα_bdd : BddBelow (Set.range α) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hα_pos k).le⟩
        have hα_lim := tendsto_atTop_ciInf hα_anti hα_bdd
        have h1 := tendsto_nhds_unique hαBar_lim (hα_lim.comp hφ_mono.tendsto_atTop)
        have h2 := tendsto_nhds_unique hαTilde_lim (hα_lim.comp hψ_mono.tendsto_atTop)
        rw [h2, h1]
      · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
        have hnormBar : ‖xBar‖ = 1 := by
          have h0 : ‖xBar‖ - 1 = 0 := (mul_eq_zero.mp hcompl_bar).resolve_left hμ_pos.ne'
          linarith
        have hnormTilde : ‖xTilde‖ = 1 := by
          have h0 : ‖xTilde‖ - 1 = 0 := (mul_eq_zero.mp hcompl_tilde).resolve_left hμ_pos.ne'
          linarith
        have hαBar_nn : 0 ≤ αBar :=
          ge_of_tendsto' hαBar_lim fun n ↦ (hα_pos (φ n)).le
        have hαTilde_nn : 0 ≤ αTilde :=
          ge_of_tendsto' hαTilde_lim fun n ↦ (hα_pos (ψ n)).le
        have hcoord_ker : ∀ i : ι, hH.eigenvalues i + μ = 0 →
            Uᵀ.mulVec xBar.ofLp i = αBar * Uᵀ.mulVec x₀.ofLp i ∧
            Uᵀ.mulVec xTilde.ofLp i = αTilde * Uᵀ.mulVec x₀.ofLp i := by
          intro i hi
          constructor
          · have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp i) atTop
                (𝓝 (Uᵀ.mulVec xBar.ofLp i)) := ((hcont_eval i).tendsto xBar).comp hφ_lim
            have h2 := hαBar_lim.mul_const (Uᵀ.mulVec x₀.ofLp i)
            have heq : (fun n ↦ Uᵀ.mulVec (x (φ n)).ofLp i) =
                fun n ↦ α (φ n) * Uᵀ.mulVec x₀.ofLp i := by
              ext n; exact hcoord_pow (φ n) i hi
            rw [heq] at h1
            exact tendsto_nhds_unique h1 h2
          · have h1 : Tendsto (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp i) atTop
                (𝓝 (Uᵀ.mulVec xTilde.ofLp i)) := ((hcont_eval i).tendsto xTilde).comp hψ_lim
            have h2 := hαTilde_lim.mul_const (Uᵀ.mulVec x₀.ofLp i)
            have heq : (fun n ↦ Uᵀ.mulVec (x (ψ n)).ofLp i) =
                fun n ↦ α (ψ n) * Uᵀ.mulVec x₀.ofLp i := by
              ext n; exact hcoord_pow (ψ n) i hi
            rw [heq] at h1
            exact tendsto_nhds_unique h1 h2
        obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
        have hsumBar : ∑ i, (Uᵀ.mulVec xBar.ofLp i) ^ 2 = 1 := by
          have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec xBar.ofLp)
          rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq, hnormBar, one_pow] at ho
          simpa only [dotProduct, pow_two] using ho.symm
        have hsumTilde : ∑ i, (Uᵀ.mulVec xTilde.ofLp i) ^ 2 = 1 := by
          have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec xTilde.ofLp)
          rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq, hnormTilde, one_pow] at ho
          simpa only [dotProduct, pow_two] using ho.symm
        have hsum_diff :
            (αTilde ^ 2 - αBar ^ 2) * ∑ i ∈ Finset.univ.filter (fun i ↦ hH.eigenvalues i + μ = 0),
              (Uᵀ.mulVec x₀.ofLp i) ^ 2 = 0 := by
          have hzero : ∑ i, ((Uᵀ.mulVec xTilde.ofLp i) ^ 2 - (Uᵀ.mulVec xBar.ofLp i) ^ 2) = 0 := by
            rw [Finset.sum_sub_distrib, hsumTilde, hsumBar, sub_self]
          rw [Finset.mul_sum, Finset.sum_filter]
          have hsum_eq : ∑ i, (if hH.eigenvalues i + μ = 0 then
              (αTilde ^ 2 - αBar ^ 2) * (Uᵀ.mulVec x₀.ofLp i) ^ 2 else 0) =
              ∑ i, ((Uᵀ.mulVec xTilde.ofLp i) ^ 2 - (Uᵀ.mulVec xBar.ofLp i) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : hH.eigenvalues i + μ = 0
            · rw [ite_eq_left hi]
              rcases hcoord_ker i hi with ⟨hb, ht⟩
              rw [hb, ht]
              ring
            · rw [ite_eq_right hi]
              have hdiff : (H + μ • 1).mulVec (xTilde.ofLp - xBar.ofLp) = 0 := by
                rw [mulVec_sub, hstat_tilde, hstat_bar, sub_self]
              have hspec := eigenbasis_shifted_mulVec hH μ (xTilde.ofLp - xBar.ofLp) i
              dsimp only at hspec
              rw [hdiff, mulVec_zero, Pi.zero_apply, mulVec_sub, Pi.sub_apply] at hspec
              have heq_i : Uᵀ.mulVec xTilde.ofLp i = Uᵀ.mulVec xBar.ofLp i :=
                sub_eq_zero.mp ((mul_eq_zero.mp hspec.symm).resolve_left hi)
              rw [heq_i, sub_self]
          rw [hsum_eq, hzero]
        have hker_sum_pos :
            0 < ∑ i ∈ Finset.univ.filter (fun i ↦ hH.eigenvalues i + μ = 0),
              (Uᵀ.mulVec x₀.ofLp i) ^ 2 := by
          refine Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, sq_pos_of_ne_zero hx0_j⟩
        have hsq_eq : αTilde ^ 2 = αBar ^ 2 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hsum_diff).resolve_right hker_sum_pos.ne')
        nlinarith

/-- **Lemma 3.4**: for `0 < L`, `opNormMat H ≤ L`, `0 < η < 2 / L`, and
`x₀ ∈ B_n`, the sequence `{x^k}` generated by `(PG)` converges to a stationary point of `(TRS)`. -/
theorem tendsto_pgSeq_stationary {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ unitBall ι) :
    ∃ xBar : EuclideanSpace ℝ ι, IsTrsStationary H c xBar ∧
      Tendsto (pgSeq H c η x₀) atTop (𝓝 xBar) := by
  let x := pgSeq H c η x₀
  have hcoeff_pos : 0 < 1 / η - opNormMat H / 2 := by
    have h1 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
    have h2 : η * opNormMat H ≤ η * L := mul_le_mul_of_nonneg_left hHL hη0.le
    have h3 : opNormMat H / 2 < 1 / η := by
      rw [div_lt_div_iff₀ two_pos hη0]
      linarith
    linarith
  have hdesc_step : ∀ k : ℕ,
      (1 / η - opNormMat H / 2) * ‖x (k + 1) - x k‖ ^ 2 ≤
        trsObj H c (x k) - trsObj H c (x (k + 1)) := by
    intro k
    have h1 := pgStep_descent hH c hη0 (pgSeq_mem_unitBall (H := H) (c := c) (η := η) hx₀ k)
    dsimp only [x]
    rw [pgSeq_succ]
    linarith
  have hanti : Antitone (fun k ↦ trsObj H c (x k)) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have h1 := hdesc_step k
    have hnn : 0 ≤ (1 / η - opNormMat H / 2) * ‖x (k + 1) - x k‖ ^ 2 := by positivity
    linarith
  have hcont_obj : Continuous (trsObj H c) := continuous_trsObj H c
  obtain ⟨m_lb, hm_lb⟩ := ((isCompact_unitBall ι).image hcont_obj).bddBelow
  have hbdd : BddBelow (Set.range (fun k ↦ trsObj H c (x k))) := by
    refine ⟨m_lb, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hm_lb ⟨x k, pgSeq_mem_unitBall hx₀ k, rfl⟩
  have hobj_tendsto : Tendsto (fun k ↦ trsObj H c (x k)) atTop
      (𝓝 (⨅ k, trsObj H c (x k))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hstep_tendsto : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have hdiff_tendsto :
        Tendsto (fun k ↦ trsObj H c (x k) - trsObj H c (x (k + 1))) atTop (𝓝 0) := by
      simpa using hobj_tendsto.sub (hobj_tendsto.comp (tendsto_add_atTop_nat 1))
    have hsq_tendsto : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
        (h := fun k ↦ (trsObj H c (x k) - trsObj H c (x (k + 1))) / (1 / η - opNormMat H / 2))
        tendsto_const_nhds (by simpa using hdiff_tendsto.div_const _) ?_ ?_
      · filter_upwards with k; positivity
      · filter_upwards with k; rw [le_div_iff₀ hcoeff_pos]; linarith [hdesc_step k]
    rw [Metric.tendsto_nhds] at hsq_tendsto ⊢
    intro ε hε
    filter_upwards [hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (x (k + 1) - x k)]
  have hcont_grad : Continuous (trsGrad H c) := by
    have heq : trsGrad H c = fun z ↦
        (EuclideanSpace.equiv ι ℝ).symm (fun i ↦ H.mulVec z.ofLp i + c i) := by
      ext z i; exact trsGrad_apply H c z i
    rw [heq]
    refine (EuclideanSpace.equiv ι ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    simp only [mulVec, dotProduct]
    have heval : ∀ j : ι, Continuous (fun z : EuclideanSpace ℝ ι ↦ z.ofLp j) :=
      fun j ↦ (continuous_apply j).comp (EuclideanSpace.equiv ι ℝ).continuous
    fun_prop
  have hcont_pg : Continuous (pgStep H c η) := by
    rw [funext fun z ↦ pgStep_def H c η z]
    exact (Optimization.continuous_metricProj (unitBall ι)).comp
      (continuous_id.sub ((continuous_const (y := η)).smul hcont_grad))
  have hcluster_stat : ∀ z : EuclideanSpace ℝ ι, MapClusterPt z atTop x →
      z ∈ unitBall ι ∧ IsTrsStationary H c z ∧ trsObj H c z = ⨅ k, trsObj H c (x k) := by
    intro z hz
    have hz_ball : z ∈ unitBall ι :=
      (isClosed_unitBall ι).mem_of_mapClusterPt hz (Eventually.of_forall (pgSeq_mem_unitBall hx₀))
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hz.tendsto_subseq
    have hφ_succ : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 z) := by
      have hdiff : Tendsto (fun n ↦ x (φ n + 1) - x (φ n)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hstep_tendsto.comp hφ_mono.tendsto_atTop
      simpa using hφ_lim.add hdiff
    have hpg_lim : Tendsto (fun n ↦ pgStep H c η (x (φ n))) atTop (𝓝 (pgStep H c η z)) :=
      (hcont_pg.tendsto z).comp hφ_lim
    have hfix : pgStep H c η z = z := tendsto_nhds_unique hpg_lim hφ_succ
    have hstat := (pgStep_fixed_iff_isTrsStationary c hη0 hz_ball).mp hfix
    have hval := tendsto_nhds_unique ((hcont_obj.tendsto z).comp hφ_lim)
      (hobj_tendsto.comp hφ_mono.tendsto_atTop)
    exact ⟨hz_ball, hstat, hval⟩
  obtain ⟨xBar, hxBar_mem, hxBar_cp⟩ :=
    (isCompact_unitBall ι) (f := Filter.map (pgSeq H c η x₀) atTop)
      (tendsto_principal.mpr (Eventually.of_forall (pgSeq_mem_unitBall hx₀)))
  obtain ⟨_, hxBar_stat, hxBar_val⟩ := hcluster_stat xBar hxBar_cp
  refine ⟨xBar, hxBar_stat, ?_⟩
  refine (isCompact_unitBall ι).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (pgSeq_mem_unitBall hx₀)) ?_
  intro xTilde _ hxTilde_cp
  obtain ⟨hxTilde_ball, hxTilde_stat, hxTilde_val⟩ := hcluster_stat xTilde hxTilde_cp
  obtain ⟨lamBar, hKKT_bar⟩ := hxBar_stat
  obtain ⟨lamTilde, hKKT_tilde⟩ := hxTilde_stat
  have hprod0 : (lamTilde - lamBar) * (inner ℝ xBar xTilde - 1) = 0 := by
    have h2 := two_mul_trsObj_sub_of_kkt hH hKKT_bar hKKT_tilde
    linarith
  rcases mul_eq_zero.mp hprod0 with hlam_eq | hinner1
  · have hμ : lamTilde = lamBar := sub_eq_zero.mp hlam_eq
    rw [hμ] at hKKT_tilde
    let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
    obtain ⟨_, hUUt, _⟩ := isHermitian_spectral_real hH
    have hcoord : Uᵀ.mulVec xTilde.ofLp = Uᵀ.mulVec xBar.ofLp :=
      funext fun j ↦ eigenbasis_coord_eq_of_same_multiplier hH hη0
        hKKT_bar hKKT_tilde hxBar_cp hxTilde_cp j
    ext i
    have h1 : xTilde.ofLp = U.mulVec (Uᵀ.mulVec xTilde.ofLp) := by
      rw [mulVec_mulVec, hUUt, one_mulVec]
    have h2 : xBar.ofLp = U.mulVec (Uᵀ.mulVec xBar.ofLp) := by
      rw [mulVec_mulVec, hUUt, one_mulVec]
    rw [h1, h2, hcoord]
  · have hinner_eq : inner ℝ xBar xTilde = 1 := sub_eq_zero.mp hinner1
    have hle : inner ℝ xBar xTilde ≤ ‖xBar‖ * ‖xTilde‖ := real_inner_le_norm xBar xTilde
    have hxB1 : ‖xBar‖ ≤ 1 := (mem_unitBall_iff ι xBar).mp hxBar_mem
    have hxT1 : ‖xTilde‖ ≤ 1 := (mem_unitBall_iff ι xTilde).mp hxTilde_ball
    have hnorm_eq : ‖xTilde - xBar‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, real_inner_comm]
      nlinarith [norm_nonneg xBar, norm_nonneg xTilde]
    have hnorm0 : ‖xTilde - xBar‖ = 0 := sq_eq_zero_iff.mp hnorm_eq
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- **Lemma 3.4 for `(PG2)`**: for `0 < L`, `opNormMat H ≤ L`, `0 < η < 2 / L`,
and `z₀ ∈ B_{2n}`, the sequence `{z^k}` generated by `(PG2)` converges to a stationary point of
`(D')`. -/
theorem tendsto_liftedPgSeq_stationary {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (c : ι → ℝ)
    {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    {z₀ : EuclideanSpace ℝ (ι ⊕ ι)} (hz₀ : z₀ ∈ unitBall (ι ⊕ ι)) :
    ∃ zBar : EuclideanSpace ℝ (ι ⊕ ι), IsTrsStationary (liftMat H) (liftVec c) zBar ∧
      Tendsto (liftedPgSeq H c η z₀) atTop (𝓝 zBar) := by
  have hHL' : opNormMat (liftMat H) ≤ L := by rwa [opNormMat_liftMat]
  exact tendsto_pgSeq_stationary (liftMat_isHermitian hH) (liftVec c) hL hHL' hη0 hηL hz₀

end StationaryConvergence

/-! ### Theorem 3.5: Escape Directions, Finite Multipliers, and Almost-Sure Optimality -/

section AlmostSureGlobalConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma liftMat_mulVec_sum (H : Matrix ι ι ℝ) (u v : ι → ℝ) :
    (liftMat H).mulVec (Sum.elim u v) = Sum.elim (H.mulVec u) (H.mulVec v) := by
  ext s
  rcases s with i | i <;>
    simp [liftMat_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- **Theorem 3.5, escape-direction construction**: at any non-globally-minimal
KKT point `(z̄, lam̄/2)` of `(D')`, `λ₁ + lam̄ < 0` and there exists a nonzero minimum-eigenvalue
eigenvector `v̄` of `A + lam̄ I` orthogonal to both `z̄` and `a`. -/
theorem exists_escape_dir_of_nonGlobal_kkt [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {zBar : EuclideanSpace ℝ (ι ⊕ ι)} {lamBar : ℝ}
    (hKKT : IsTrsKKT (liftMat H) (liftVec c) zBar lamBar)
    (hnotMin : ¬ IsLiftedGlobalMin H c zBar) :
    minEig H + lamBar < 0 ∧
      ∃ vBar : EuclideanSpace ℝ (ι ⊕ ι),
        vBar ≠ 0 ∧
        (liftMat H + lamBar • 1).mulVec vBar.ofLp = (minEig H + lamBar) • vBar.ofLp ∧
        inner ℝ vBar zBar = 0 ∧
        dotProduct vBar.ofLp (liftVec c) = 0 := by
  have hA := liftMat_isHermitian hH
  have hlam1_lt : minEig H + lamBar < 0 := by
    by_contra hge
    push Not at hge
    have hge' : -minEig (liftMat H) ≤ lamBar := by
      rw [minEig_liftMat hH]
      linarith
    exact hnotMin (isTrsGlobalMin_of_kkt_ge_neg_minEig hA hKKT hge')
  refine ⟨hlam1_lt, ?_⟩
  have hB : (liftMat H + lamBar • 1).IsHermitian := shifted_isHermitian hA lamBar
  let e : EuclideanSpace ℝ (ι ⊕ ι) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    (EuclideanSpace.equiv (ι ⊕ ι) ℝ).toLinearEquiv
  let f₁ : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] (ι ⊕ ι → ℝ) :=
    ((liftMat H + lamBar • 1) - (minEig H + lamBar) • 1).toLin'.comp e.toLinearMap
  let f₂ : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ dotProduct v.ofLp ((liftMat H + lamBar • 1).pinv.mulVec (liftVec c))
      map_add' := fun u v ↦ add_dotProduct _ _ _
      map_smul' := fun r v ↦ by simp [smul_dotProduct] }
  generalize hV₁ : LinearMap.ker f₁ = V₁
  generalize hV₂ : LinearMap.ker f₂ = V₂
  have hV₂_dim : Module.finrank ℝ (EuclideanSpace ℝ (ι ⊕ ι)) ≤ Module.finrank ℝ V₂ + 1 := by
    have hsum := LinearMap.finrank_range_add_finrank_ker f₂
    rw [hV₂] at hsum
    have hrange : Module.finrank ℝ (LinearMap.range f₂) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range f₂)
    omega
  obtain ⟨w, hw_ne, hw_eig⟩ := exists_eigenvector_minEig hH
  let vL : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim w 0)
  let vR : EuclideanSpace ℝ (ι ⊕ ι) := WithLp.toLp 2 (Sum.elim 0 w)
  have hvL_mem : vL ∈ V₁ := by
    rw [← hV₁, LinearMap.mem_ker]
    change ((liftMat H + lamBar • 1) - (minEig H + lamBar) • 1).mulVec (Sum.elim w 0) = 0
    rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, liftMat_mulVec_sum, hw_eig]
    ext s
    rcases s with i | i <;> simp; ring
  have hvR_mem : vR ∈ V₁ := by
    rw [← hV₁, LinearMap.mem_ker]
    change ((liftMat H + lamBar • 1) - (minEig H + lamBar) • 1).mulVec (Sum.elim 0 w) = 0
    rw [sub_mulVec, add_mulVec, smul_mulVec, smul_mulVec, liftMat_mulVec_sum, hw_eig]
    ext s
    rcases s with i | i <;> simp; ring
  have hV₁_dim : 2 ≤ Module.finrank ℝ V₁ := by
    let b : Fin 2 → V₁ := ![⟨vL, hvL_mem⟩, ⟨vR, hvR_mem⟩]
    have hli : LinearIndependent ℝ b := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg0 : (g 0 • vL + g 1 • vR).ofLp = 0 := by
        have hsum : (g 0 • b 0 + g 1 • b 1).val = 0 := by
          have : ∑ i : Fin 2, g i • b i = 0 := hg
          rw [Fin.sum_univ_two] at this
          exact congrArg Subtype.val this
        exact congrArg WithLp.ofLp hsum
      intro k
      fin_cases k
      · by_contra h0
        apply hw_ne
        ext i
        have hi := congrFun hg0 (Sum.inl i)
        simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          vL, vR, Sum.elim_inl, mul_zero, add_zero, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left h0
      · by_contra h1
        apply hw_ne
        ext i
        have hi := congrFun hg0 (Sum.inr i)
        simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          vL, vR, Sum.elim_inr, mul_zero, zero_add, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left h1
    simpa using hli.fintype_card_le_finrank
  have hinf_pos : 0 < Module.finrank ℝ ↥(V₁ ⊓ V₂) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
    have hsup : Module.finrank ℝ ↥(V₁ ⊔ V₂) ≤ Module.finrank ℝ (EuclideanSpace ℝ (ι ⊕ ι)) :=
      Submodule.finrank_le _
    omega
  have hinf_ne_bot : V₁ ⊓ V₂ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    exact lt_irrefl 0 hinf_pos
  obtain ⟨vBar, hvBar_mem, hvBar_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
  rcases Submodule.mem_inf.mp hvBar_mem with ⟨hv1, hv2⟩
  rw [← hV₁, LinearMap.mem_ker] at hv1
  have hv_eig : (liftMat H + lamBar • 1).mulVec vBar.ofLp = (minEig H + lamBar) • vBar.ofLp := by
    change ((liftMat H + lamBar • 1) - (minEig H + lamBar) • 1).mulVec vBar.ofLp = 0 at hv1
    rw [sub_mulVec, smul_mulVec, one_mulVec] at hv1
    exact sub_eq_zero.mp hv1
  rw [← hV₂, LinearMap.mem_ker] at hv2
  change dotProduct vBar.ofLp ((liftMat H + lamBar • 1).pinv.mulVec (liftVec c)) = 0 at hv2
  rw [isTrsKKT_iff] at hKKT
  have hstat : (liftMat H + lamBar • 1).mulVec zBar.ofLp = -liftVec c := hKKT.2.1
  have hB_pinv_a :
      (liftMat H + lamBar • 1).mulVec ((liftMat H + lamBar • 1).pinv.mulVec (liftVec c)) =
        liftVec c := by
    have ha_eq : liftVec c = (liftMat H + lamBar • 1).mulVec (-zBar.ofLp) := by
      rw [mulVec_neg, hstat, neg_neg]
    rw [ha_eq, mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self]
  have hinner_zBar : inner ℝ vBar zBar = 0 := by
    have h1 : (minEig H + lamBar) * inner ℝ vBar zBar =
        dotProduct vBar.ofLp ((liftMat H + lamBar • 1).mulVec
          (zBar.ofLp + (liftMat H + lamBar • 1).pinv.mulVec (liftVec c))) := by
      rw [inner_euclidean_eq_dotProduct, dotProduct_mulVec_comm hB, hv_eig, dotProduct_smul,
        smul_eq_mul, dotProduct_comm vBar.ofLp]
      congr 1
      rw [add_dotProduct,
        dotProduct_comm ((liftMat H + lamBar • 1).pinv.mulVec (liftVec c)) vBar.ofLp,
        hv2, add_zero]
    rw [mulVec_add, hstat, hB_pinv_a, neg_add_cancel, dotProduct_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hlam1_lt.ne
  have hv_c : dotProduct vBar.ofLp (liftVec c) = 0 := by
    have h1 : dotProduct vBar.ofLp ((liftMat H + lamBar • 1).mulVec zBar.ofLp) =
        (minEig H + lamBar) * inner ℝ vBar zBar := by
      rw [dotProduct_mulVec_comm hB, hv_eig, dotProduct_smul, smul_eq_mul,
        inner_euclidean_eq_dotProduct, dotProduct_comm vBar.ofLp zBar.ofLp]
    rw [hstat, dotProduct_neg, hinner_zBar, mul_zero] at h1
    linarith only [h1]
  exact ⟨vBar, hvBar_ne, hv_eig, hinner_zBar, hv_c⟩

/-- **Theorem 3.5, first part**: if `inner ℝ vBar z₀ ≠ 0`, then `(PG2)` cannot
converge to `zBar`. -/
theorem not_tendsto_nonGlobal_of_inner_ne_zero [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {η : ℝ} (hη0 : 0 < η) {z₀ zBar : EuclideanSpace ℝ (ι ⊕ ι)} {lamBar : ℝ}
    (hKKT : IsTrsKKT (liftMat H) (liftVec c) zBar lamBar)
    (hnotMin : ¬ IsLiftedGlobalMin H c zBar)
    {vBar : EuclideanSpace ℝ (ι ⊕ ι)}
    (hv_eig : (liftMat H + lamBar • 1).mulVec vBar.ofLp = (minEig H + lamBar) • vBar.ofLp)
    (hv_zBar : inner ℝ vBar zBar = 0)
    (hv_c : dotProduct vBar.ofLp (liftVec c) = 0)
    (hv_z0 : inner ℝ vBar z₀ ≠ 0) :
    ¬ Tendsto (liftedPgSeq H c η z₀) atTop (𝓝 zBar) := by
  intro hz_lim
  have hcont_inner : Continuous (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦ |inner ℝ vBar w|) :=
    (continuous_const.inner continuous_id).abs
  have hcont_grad : Continuous (trsGrad (liftMat H) (liftVec c)) := by
    have heq : trsGrad (liftMat H) (liftVec c) = fun w ↦
        (EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm
          (fun s ↦ (liftMat H).mulVec w.ofLp s + liftVec c s) := by
      ext w s; exact trsGrad_apply _ _ w s
    rw [heq]
    refine (EuclideanSpace.equiv (ι ⊕ ι) ℝ).symm.continuous.comp (continuous_pi fun s ↦ ?_)
    simp only [mulVec, dotProduct]
    have heval : ∀ t : ι ⊕ ι, Continuous (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦ w.ofLp t) :=
      fun t ↦ (continuous_apply t).comp (EuclideanSpace.equiv (ι ⊕ ι) ℝ).continuous
    fun_prop
  have hcont_r : Continuous (fun w : EuclideanSpace ℝ (ι ⊕ ι) ↦
      max ‖w - η • trsGrad (liftMat H) (liftVec c) w‖ 1) :=
    (continuous_id.sub ((continuous_const (y := η)).smul hcont_grad)).norm.max continuous_const
  have hA := liftMat_isHermitian hH
  have hlam1_lt : minEig H + lamBar < 0 := by
    by_contra hge
    push Not at hge
    have hge' : -minEig (liftMat H) ≤ lamBar := by rw [minEig_liftMat hH]; linarith
    exact hnotMin (isTrsGlobalMin_of_kkt_ge_neg_minEig hA hKKT hge')
  have hvA : (liftMat H).mulVec vBar.ofLp = minEig H • vBar.ofLp := by
    ext s
    have hs := congrFun hv_eig s
    simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      at hs ⊢
    linarith only [hs]
  generalize hr : (fun k ↦ max ‖liftedPgSeq H c η z₀ k -
    η • trsGrad (liftMat H) (liftVec c) (liftedPgSeq H c η z₀ k)‖ 1) = r
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by
    rw [← hr]; exact zero_lt_one.trans_le (le_max_right _ _)
  generalize hnum : 1 - η * minEig H = num
  have hstep_inner : ∀ k : ℕ,
      inner ℝ vBar (liftedPgSeq H c η z₀ (k + 1)) =
        (num / r k) * inner ℝ vBar (liftedPgSeq H c η z₀ k) := by
    intro k
    have hz_succ : liftedPgSeq H c η z₀ (k + 1) =
        (r k)⁻¹ • (liftedPgSeq H c η z₀ k -
          η • trsGrad (liftMat H) (liftVec c) (liftedPgSeq H c η z₀ k)) := by
      change pgSeq (liftMat H) (liftVec c) η z₀ (k + 1) = _
      rw [pgSeq_succ, pgStep_eq_ite, ← hr]
      dsimp only
      have hdef : pgSeq (liftMat H) (liftVec c) η z₀ k = liftedPgSeq H c η z₀ k := rfl
      rw [hdef]
      by_cases hy : ‖liftedPgSeq H c η z₀ k -
          η • trsGrad (liftMat H) (liftVec c) (liftedPgSeq H c η z₀ k)‖ ≤ 1
      · rw [ite_eq_left hy, max_eq_right hy, inv_one, one_smul]
      · rw [ite_eq_right hy, max_eq_left (le_of_not_ge hy)]
    have hgrad_inner :
        inner ℝ vBar (trsGrad (liftMat H) (liftVec c) (liftedPgSeq H c η z₀ k)) =
          minEig H * inner ℝ vBar (liftedPgSeq H c η z₀ k) := by
      rw [inner_euclidean_eq_dotProduct, inner_euclidean_eq_dotProduct]
      have hof : (trsGrad (liftMat H) (liftVec c) (liftedPgSeq H c η z₀ k)).ofLp =
          (liftMat H).mulVec (liftedPgSeq H c η z₀ k).ofLp + liftVec c := by
        ext s; exact trsGrad_apply _ _ _ s
      rw [hof, dotProduct_add, hv_c, add_zero, dotProduct_mulVec_comm hA, hvA,
        dotProduct_smul, smul_eq_mul, dotProduct_comm (liftedPgSeq H c η z₀ k).ofLp vBar.ofLp]
    rw [hz_succ, real_inner_smul_right, inner_sub_right, real_inner_smul_right, hgrad_inner, ← hnum]
    ring
  rw [isTrsKKT_iff] at hKKT
  rcases hKKT with ⟨hlam_nn, hstat, hnorm_le, _⟩
  generalize hden : max ((1 + η * lamBar) * ‖zBar‖) 1 = den
  have hden_pos : 0 < den := by rw [← hden]; exact zero_lt_one.trans_le (le_max_right _ _)
  have hden_lt_num : den < num := by
    rw [← hden, ← hnum]
    have h1 : 1 + η * lamBar < 1 - η * minEig H := by nlinarith
    have h2 : 0 ≤ 1 + η * lamBar := by positivity
    have h3 : (1 + η * lamBar) * ‖zBar‖ ≤ 1 + η * lamBar := by nlinarith
    have h1_le : 1 ≤ 1 + η * lamBar := by nlinarith
    exact max_lt (lt_of_le_of_lt h3 h1) (lt_of_le_of_lt h1_le h1)
  have hr_lim : Tendsto r atTop (𝓝 den) := by
    have hbar_val : max ‖zBar - η • trsGrad (liftMat H) (liftVec c) zBar‖ 1 = den := by
      have hvec : zBar - η • trsGrad (liftMat H) (liftVec c) zBar = (1 + η * lamBar) • zBar := by
        ext s
        have hs := congrFun hstat s
        simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.neg_apply] at hs
        rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
          trsGrad_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        calc zBar.ofLp s - η * ((liftMat H *ᵥ zBar.ofLp) s + liftVec c s)
            = zBar.ofLp s -
                η * (((liftMat H *ᵥ zBar.ofLp) s + lamBar * zBar.ofLp s + liftVec c s) -
                  lamBar * zBar.ofLp s) := by ring
          _ = zBar.ofLp s - η * (0 - lamBar * zBar.ofLp s) := by rw [hs, neg_add_cancel]
          _ = (1 + η * lamBar) * zBar.ofLp s := by ring
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hden]
    rw [← hr, ← hbar_val]
    exact (hcont_r.tendsto zBar).comp hz_lim
  have hratio_lim : Tendsto (fun k ↦ num / r k) atTop (𝓝 (num / den)) :=
    tendsto_const_nhds.div hr_lim hden_pos.ne'
  have hnum_gt1 : 1 < num := lt_of_le_of_lt (hden ▸ le_max_right _ 1) hden_lt_num
  have hratio_gt1 : 1 < num / den := (one_lt_div hden_pos).mpr hden_lt_num
  generalize hρ : (num / den + 1) / 2 = ρ
  have hρ_gt1 : 1 < ρ := by rw [← hρ]; linarith
  have hρ_lt : ρ < num / den := by rw [← hρ]; linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hratio_lim.eventually (lt_mem_nhds hρ_lt))
  have hne_all : ∀ k : ℕ, inner ℝ vBar (liftedPgSeq H c η z₀ k) ≠ 0 := by
    intro k
    induction k with
    | zero => exact hv_z0
    | succ k ih =>
      rw [hstep_inner k]
      exact mul_ne_zero (div_ne_zero (by linarith) (hr_pos k).ne') ih
  have hgrow : ∀ m : ℕ,
      |inner ℝ vBar (liftedPgSeq H c η z₀ N)| ≤ |inner ℝ vBar (liftedPgSeq H c η z₀ (N + m))| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, hstep_inner (N + m), abs_mul]
      have hratio_ge : ρ ≤ num / r (N + m) := (hN (N + m) (Nat.le_add_right N m)).le
      have hratio_nn : 0 ≤ num / r (N + m) := by linarith
      rw [abs_of_nonneg hratio_nn]
      nlinarith [abs_nonneg (inner ℝ vBar (liftedPgSeq H c η z₀ (N + m)))]
  have hinner_lim :
      Tendsto (fun m ↦ |inner ℝ vBar (liftedPgSeq H c η z₀ (N + m))|) atTop (𝓝 0) := by
    have hseq_sub : Tendsto (fun m ↦ liftedPgSeq H c η z₀ (N + m)) atTop (𝓝 zBar) := by
      simpa only [Function.comp_def, Nat.add_comm N] using hz_lim.comp (tendsto_add_atTop_nat N)
    have h1 : Tendsto (fun m ↦ |inner ℝ vBar (liftedPgSeq H c η z₀ (N + m))|) atTop
        (𝓝 |inner ℝ vBar zBar|) :=
      (hcont_inner.tendsto zBar).comp hseq_sub
    rwa [hv_zBar, abs_zero] at h1
  have hle0 : |inner ℝ vBar (liftedPgSeq H c η z₀ N)| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hinner_lim (Eventually.of_forall hgrow)
  exact not_lt_of_ge hle0 (abs_pos.mpr (hne_all N))

/-- Elementary strict convexity of `lam ↦ 1 / (β + lam) ^ 2` on any convex set where `β + lam`
never vanishes. -/
private lemma strictConvexOn_inv_add_sq {I : Set ℝ} (hI : Convex ℝ I) (β : ℝ)
    (hne : ∀ x ∈ I, β + x ≠ 0) :
    StrictConvexOn ℝ I (fun x ↦ 1 / (β + x) ^ 2) := by
  refine ⟨hI, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hux : β + x ≠ 0 := hne x hx
  have huy : β + y ≠ 0 := hne y hy
  have huw : β + (a * x + b * y) ≠ 0 := hne _ (hI hx hy ha.le hb.le hab)
  have hsame_sign : 0 < (β + x) * (β + y) := by
    by_contra hle
    push Not at hle
    have hlt : (β + x) * (β + y) < 0 := lt_of_le_of_ne hle (mul_ne_zero hux huy)
    have hdiff : (β + x) - (β + y) ≠ 0 := by
      intro h
      exact hxy (by linarith)
    let t := (β + x) / ((β + x) - (β + y))
    have ht0 : 0 ≤ t := by
      rcases lt_or_gt_of_ne hux with hx_neg | hx_pos
      · have hy_pos : 0 < β + y := by nlinarith
        exact div_nonneg_of_nonpos hx_neg.le (by linarith)
      · have hy_neg : β + y < 0 := by nlinarith
        exact div_nonneg hx_pos.le (by linarith)
    have ht1 : t ≤ 1 := by
      rcases lt_or_gt_of_ne hux with hx_neg | hx_pos
      · have hy_pos : 0 < β + y := by nlinarith
        rw [div_le_iff_of_neg (by linarith)]
        linarith
      · have hy_neg : β + y < 0 := by nlinarith
        rw [div_le_one (by linarith)]
        linarith
    have hz_mem : (1 - t) * x + t * y ∈ I := hI hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    have hz_zero : β + ((1 - t) * x + t * y) = 0 := by
      dsimp only [t]
      field_simp [hdiff]
      ring
    exact hne _ hz_mem hz_zero
  set u := β + x
  set v := β + y
  set w := a * u + b * v
  have hw_eq : β + (a * x + b * y) = w := by
    dsimp only [w, u, v]
    rw [eq_sub_of_add_eq' hab]
    ring
  simp only [smul_eq_mul, one_div]
  rw [hw_eq]
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hux
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero huy
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero (hw_eq ▸ huw)
  rw [← sub_pos]
  have hnum_pos :
      0 < a * b * (u - v) ^ 2 * (a * (u ^ 2 + 2 * u * v) + b * (v ^ 2 + 2 * u * v)) := by
    have huv_ne : u - v ≠ 0 := by
      dsimp only [u, v]
      intro h
      exact hxy (by linarith)
    have hq1 : 0 < u ^ 2 + 2 * u * v := by nlinarith
    have hq2 : 0 < v ^ 2 + 2 * u * v := by nlinarith
    positivity
  have hpos_div : 0 <
      (a * b * (u - v) ^ 2 * (a * (u ^ 2 + 2 * u * v) + b * (v ^ 2 + 2 * u * v))) /
        (u ^ 2 * v ^ 2 * w ^ 2) :=
    div_pos hnum_pos (by positivity)
  have hid : a * (u ^ 2)⁻¹ + b * (v ^ 2)⁻¹ - (w ^ 2)⁻¹ =
      (a * b * (u - v) ^ 2 * (a * (u ^ 2 + 2 * u * v) + b * (v ^ 2 + 2 * u * v))) /
        (u ^ 2 * v ^ 2 * w ^ 2) := by
    field_simp [hux, huy, (hw_eq ▸ huw : w ≠ 0)]
    dsimp only [w]
    rw [eq_sub_of_add_eq' hab]
    ring
  rwa [hid]

omit [DecidableEq ι] in
/-- Strict convexity of `Optimization.secularFun ev b 1` on any convex set disjoint from
`{-ev i | i}` when `b ≠ 0`. -/
private lemma strictConvexOn_secularFun_of_ne_zero (ev b : ι → ℝ) (hb : b ≠ 0)
    {I : Set ℝ} (hI : Convex ℝ I) (hne : ∀ i : ι, ∀ x ∈ I, ev i + x ≠ 0) :
    StrictConvexOn ℝ I (Optimization.secularFun ev b 1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := Function.ne_iff.mp hb
  refine ⟨hI, fun x hx y hy hxy a b' ha hb' hab' ↦ ?_⟩
  rw [Optimization.secularFun_def, Optimization.secularFun_def, Optimization.secularFun_def]
  simp only [smul_eq_mul, one_pow]
  have hsum_lt : ∑ i : ι, (b i) ^ 2 / (ev i + (a * x + b' * y)) ^ 2 <
      ∑ i : ι, (a * ((b i) ^ 2 / (ev i + x) ^ 2) + b' * ((b i) ^ 2 / (ev i + y) ^ 2)) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hsc := (strictConvexOn_inv_add_sq hI (ev i) (hne i)).2 hx hy hxy ha hb' hab'
      simp only [smul_eq_mul, one_div] at hsc
      have hmul : (b i) ^ 2 * ((ev i + (a * x + b' * y)) ^ 2)⁻¹ ≤
          (b i) ^ 2 * (a * ((ev i + x) ^ 2)⁻¹ + b' * ((ev i + y) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hsc.le (sq_nonneg (b i))
      convert hmul using 1 <;> ring
    · have hsc := (strictConvexOn_inv_add_sq hI (ev i₀) (hne i₀)).2 hx hy hxy ha hb' hab'
      simp only [smul_eq_mul, one_div] at hsc
      have hmul : (b i₀) ^ 2 * ((ev i₀ + (a * x + b' * y)) ^ 2)⁻¹ <
          (b i₀) ^ 2 * (a * ((ev i₀ + x) ^ 2)⁻¹ + b' * ((ev i₀ + y) ^ 2)⁻¹) :=
        mul_lt_mul_of_pos_left hsc (sq_pos_of_ne_zero hi₀)
      convert hmul using 1 <;> ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_lt
  linarith

/-- A strictly convex function on an interval `[lo, hi]` cannot have three distinct roots in
`[lo, hi]`. -/
private lemma not_three_roots_of_strictConvexOn_Icc {f : ℝ → ℝ} {lo mid hi : ℝ}
    (hlo : lo < mid) (hhi : mid < hi) (hsc : StrictConvexOn ℝ (Set.Icc lo hi) f)
    (hflo : f lo = 0) (hfmid : f mid = 0) (hfhi : f hi = 0) : False := by
  let a := (hi - mid) / (hi - lo)
  let b := (mid - lo) / (hi - lo)
  have hden : 0 < hi - lo := by linarith
  have ha : 0 < a := div_pos (by linarith) hden
  have hb : 0 < b := div_pos (by linarith) hden
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hden.ne']; ring
  have hmid_eq : a * lo + b * hi = mid := by dsimp only [a, b]; field_simp [hden.ne']; ring
  have hlt := hsc.2 ⟨le_refl lo, by linarith⟩ ⟨by linarith, le_refl hi⟩ (by linarith) ha hb hab
  simp only [smul_eq_mul] at hlt
  rw [hmid_eq, hfmid, hflo, hfhi] at hlt
  linarith

/-- **Theorem 3.5, second part**: `(D')` has only finitely many KKT multipliers
corresponding to non-globally-minimal stationary points. -/
theorem finite_nonGlobal_kkt_multipliers {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) :
    {lamBar : ℝ | ∃ zBar : EuclideanSpace ℝ (ι ⊕ ι),
      IsTrsKKT (liftMat H) (liftVec c) zBar lamBar ∧ ¬ IsLiftedGlobalMin H c zBar}.Finite := by
  let U : Matrix ι ι ℝ := hH.eigenvectorUnitary
  let ev : ι → ℝ := hH.eigenvalues
  let b : ι → ℝ := Uᵀ.mulVec c
  let S_eig : Set ℝ := Set.range (fun i : ι ↦ -ev i)
  have hS_eig_fin : S_eig.Finite := Set.finite_range _
  let S_roots : Set ℝ := {lam : ℝ | lam ∉ S_eig ∧ Optimization.secularFun ev b 1 lam = 0}
  have hS_roots_fin : S_roots.Finite := by
    by_cases hb0 : b = 0
    · have hempty : S_roots = ∅ := by
        ext lam
        simp [S_roots, hb0]
      rw [hempty]
      exact Set.finite_empty
    · by_contra hinf
      rw [← Set.Infinite] at hinf
      let k := hS_eig_fin.toFinset.card
      obtain ⟨R, hR_sub, hR_card⟩ := hinf.exists_subset_card_eq (2 * k + 3)
      let r : Fin (2 * k + 3) ↪o ℝ := R.orderEmbOfFin hR_card
      have hr_mem : ∀ idx : Fin (2 * k + 3), r idx ∈ S_roots :=
        fun idx ↦ hR_sub (R.orderEmbOfFin_mem hR_card idx)
      have hex_pole : ∀ m : Fin (k + 1),
          ∃ p ∈ hS_eig_fin.toFinset,
            r ⟨2 * m.1, by omega⟩ < p ∧ p < r ⟨2 * m.1 + 2, by omega⟩ := by
        intro m
        let idx0 : Fin (2 * k + 3) := ⟨2 * m.1, by omega⟩
        let idx1 : Fin (2 * k + 3) := ⟨2 * m.1 + 1, by omega⟩
        let idx2 : Fin (2 * k + 3) := ⟨2 * m.1 + 2, by omega⟩
        have hlt01 : r idx0 < r idx1 := r.strictMono (by simp [idx0, idx1])
        have hlt12 : r idx1 < r idx2 := r.strictMono (by simp [idx1, idx2])
        by_contra hno
        push Not at hno
        have hdisj : ∀ i : ι, ∀ x ∈ Set.Icc (r idx0) (r idx2), ev i + x ≠ 0 := by
          intro i x hx hzero
          have hx_eq : x = -ev i := by linarith
          have hp_mem : -ev i ∈ hS_eig_fin.toFinset :=
            hS_eig_fin.mem_toFinset.mpr ⟨i, rfl⟩
          have hle0 : r idx0 ≤ -ev i := hx_eq ▸ hx.1
          have hle2 : -ev i ≤ r idx2 := hx_eq ▸ hx.2
          rcases eq_or_lt_of_le hle0 with heq0 | hgt0
          · exact (hr_mem idx0).1 (heq0 ▸ ⟨i, rfl⟩)
          · have hge := hno (-ev i) hp_mem hgt0
            rcases eq_or_lt_of_le hle2 with heq2 | hlt2
            · exact (hr_mem idx2).1 (heq2 ▸ ⟨i, rfl⟩)
            · exact not_lt_of_ge hge hlt2
        have hsc := strictConvexOn_secularFun_of_ne_zero ev b hb0 (convex_Icc _ _) hdisj
        exact not_three_roots_of_strictConvexOn_Icc hlt01 hlt12 hsc
          (hr_mem idx0).2 (hr_mem idx1).2 (hr_mem idx2).2
      choose p hp_mem hp_gt hp_lt using hex_pole
      have hp_inj : Function.Injective p := by
        intro m₁ m₂ heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : r ⟨2 * m₁.1 + 2, by omega⟩ ≤ r ⟨2 * m₂.1, by omega⟩ :=
            r.monotone (by simp; omega)
          linarith [hp_lt m₁, hp_gt m₂]
        · have hle : r ⟨2 * m₂.1 + 2, by omega⟩ ≤ r ⟨2 * m₁.1, by omega⟩ :=
            r.monotone (by simp; omega)
          linarith [hp_lt m₂, hp_gt m₁]
      have hcard_le : Fintype.card (Fin (k + 1)) ≤ hS_eig_fin.toFinset.card :=
        Finset.card_le_card_of_injOn p (fun m _ ↦ hp_mem m) (fun m₁ _ m₂ _ h ↦ hp_inj h)
      simp only [Fintype.card_fin] at hcard_le
      omega
  refine ((Set.finite_singleton 0).union (hS_eig_fin.union hS_roots_fin)).subset ?_
  rintro lamBar ⟨zBar, hKKT, _⟩
  by_cases h0 : lamBar = 0
  · exact Or.inl h0
  · right
    by_cases heig : lamBar ∈ S_eig
    · exact Or.inl heig
    · right
      refine ⟨heig, ?_⟩
      rw [isTrsKKT_iff] at hKKT
      rcases hKKT with ⟨hlam_nn, hstat, _, hcompl⟩
      have hlam_pos : 0 < lamBar := lt_of_le_of_ne hlam_nn (Ne.symm h0)
      have hz_norm : ‖zBar‖ = 1 := by
        have hsub0 : ‖zBar‖ - 1 = 0 := (mul_eq_zero.mp hcompl).resolve_left hlam_pos.ne'
        linarith
      let xBar := liftedFst zBar
      let yBar := liftedSnd zBar
      have hstat_x : (H + lamBar • 1).mulVec xBar.ofLp = -c := by
        ext i
        have hi := congrFun hstat (Sum.inl i)
        have hz_eq : zBar.ofLp = Sum.elim xBar.ofLp yBar.ofLp :=
          congrArg WithLp.ofLp (pairToLifted_liftedFst_liftedSnd zBar).symm
        rw [hz_eq, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec_sum] at hi
        simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
      have hstat_y : (H + lamBar • 1).mulVec yBar.ofLp = 0 := by
        ext i
        have hi := congrFun hstat (Sum.inr i)
        have hz_eq : zBar.ofLp = Sum.elim xBar.ofLp yBar.ofLp :=
          congrArg WithLp.ofLp (pairToLifted_liftedFst_liftedSnd zBar).symm
        rw [hz_eq, add_mulVec, smul_mulVec, one_mulVec, liftMat_mulVec_sum] at hi
        simpa [add_mulVec, smul_mulVec, one_mulVec] using hi
      have hev_ne : ∀ i : ι, ev i + lamBar ≠ 0 := fun i hi ↦ heig ⟨i, by linarith⟩
      obtain ⟨hUtU, hUUt, _⟩ := isHermitian_spectral_real hH
      have hyBar0 : yBar = 0 := by
        have hcoord : Uᵀ.mulVec yBar.ofLp = 0 := by
          ext j
          have hspec := eigenbasis_shifted_mulVec hH lamBar yBar.ofLp j
          dsimp only at hspec
          rw [hstat_y, mulVec_zero, Pi.zero_apply] at hspec
          exact (mul_eq_zero.mp hspec.symm).resolve_left (hev_ne j)
        have h1 : yBar.ofLp = U.mulVec (Uᵀ.mulVec yBar.ofLp) := by
          rw [mulVec_mulVec, hUUt, one_mulVec]
        ext i
        rw [h1, hcoord, mulVec_zero, WithLp.ofLp_zero]
      have hxBar_norm : ‖xBar‖ ^ 2 = 1 := by
        have hsq := norm_lifted_sq zBar
        change ‖zBar‖ ^ 2 = ‖xBar‖ ^ 2 + ‖yBar‖ ^ 2 at hsq
        rw [hyBar0, norm_zero, zero_pow two_ne_zero, add_zero, hz_norm, one_pow] at hsq
        exact hsq.symm
      have hxBar_coord : ∀ i : ι, Uᵀ.mulVec xBar.ofLp i = -b i / (ev i + lamBar) := by
        intro i
        have hspec := eigenbasis_shifted_mulVec hH lamBar xBar.ofLp i
        dsimp only [U, ev] at hspec
        rw [hstat_x, mulVec_neg, Pi.neg_apply] at hspec
        dsimp only [b, U]
        rw [eq_div_iff (hev_ne i)]
        linarith only [hspec]
      rw [Optimization.secularFun_def, one_pow, sub_eq_zero]
      have hsum_x : ∑ i : ι, (Uᵀ.mulVec xBar.ofLp i) ^ 2 = 1 := by
        have ho := dotProduct_orthogonal_mulVec hUtU (Uᵀ.mulVec xBar.ofLp)
        rw [mulVec_mulVec, hUUt, one_mulVec, ← norm_euclidean_sq, hxBar_norm] at ho
        simpa only [dotProduct, pow_two] using ho.symm
      rw [← hsum_x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hxBar_coord i]
      simp only [div_pow, neg_sq]

/-- **Theorem 3.5**: for `0 < L`, `opNormMat H ≤ L`, `0 < η < 2 / L`, and
uniform random initialization `z₀ ∈ B_{2n}`, the sequence `{z^k}_{k=0}^∞` generated by `(PG2)`
converges to a global minimizer of `(D')` with probability one (`volume`-almost everywhere on
`B_{2n}`). -/
theorem ae_tendsto_liftedGlobalMin [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    ∀ᵐ z₀ ∂(volume.restrict (unitBall (ι ⊕ ι))),
      ∃ zStar : EuclideanSpace ℝ (ι ⊕ ι),
        IsLiftedGlobalMin H c zStar ∧ Tendsto (liftedPgSeq H c η z₀) atTop (𝓝 zStar) := by
  let M : Set ℝ := {lamBar : ℝ | ∃ zBar : EuclideanSpace ℝ (ι ⊕ ι),
    IsTrsKKT (liftMat H) (liftVec c) zBar lamBar ∧ ¬ IsLiftedGlobalMin H c zBar}
  have hM_fin : M.Finite := finite_nonGlobal_kkt_multipliers hH c
  have hex_v : ∀ lamBar : ℝ, ∃ vBar : EuclideanSpace ℝ (ι ⊕ ι),
      lamBar ∈ M →
        vBar ≠ 0 ∧
        (liftMat H + lamBar • 1).mulVec vBar.ofLp = (minEig H + lamBar) • vBar.ofLp ∧
        dotProduct vBar.ofLp (liftVec c) = 0 := by
    intro lamBar
    by_cases hmem : lamBar ∈ M
    · obtain ⟨zW, hKKT_W, hnotMin_W⟩ := hmem
      obtain ⟨_, vBar, hv_ne, hv_eig, _, hv_c⟩ :=
        exists_escape_dir_of_nonGlobal_kkt hH hKKT_W hnotMin_W
      exact ⟨vBar, fun _ ↦ ⟨hv_ne, hv_eig, hv_c⟩⟩
    · exact ⟨0, fun h ↦ (hmem h).elim⟩
  choose v_of hv_of using hex_v
  let W : ℝ → Submodule ℝ (EuclideanSpace ℝ (ι ⊕ ι)) := fun lamBar ↦
    { carrier := {z | inner ℝ (v_of lamBar) z = 0}
      add_mem' := fun {u w} hu hw ↦ by
        simp only [Set.mem_ofPred_eq] at hu hw ⊢
        rw [inner_add_right, hu, hw, add_zero]
      zero_mem' := by simp
      smul_mem' := fun r {z} hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz ⊢
        rw [real_inner_smul_right, hz, mul_zero] }
  let Z : Set (EuclideanSpace ℝ (ι ⊕ ι)) :=
    ⋃ lamBar ∈ M, (W lamBar : Set (EuclideanSpace ℝ (ι ⊕ ι)))
  have hZ_null : volume Z = 0 := by
    rw [measure_biUnion_null_iff hM_fin.countable]
    intro lamBar hmem
    obtain ⟨hv_ne, _, _⟩ := hv_of lamBar hmem
    have hW_ne_top : W lamBar ≠ ⊤ := by
      intro htop
      have hv_mem : v_of lamBar ∈ W lamBar := htop ▸ Submodule.mem_top
      change inner ℝ (v_of lamBar) (v_of lamBar) = 0 at hv_mem
      exact hv_ne (inner_self_eq_zero.mp hv_mem)
    exact Measure.addHaar_submodule volume (W lamBar) hW_ne_top
  have hZ_restrict_null : volume.restrict (unitBall (ι ⊕ ι)) Z = 0 :=
    nonpos_iff_eq_zero.mp (hZ_null ▸ Measure.restrict_apply_le _ _)
  have hae_ball : ∀ᵐ z₀ ∂(volume.restrict (unitBall (ι ⊕ ι))), z₀ ∈ unitBall (ι ⊕ ι) :=
    ae_restrict_mem (isClosed_unitBall (ι ⊕ ι)).measurableSet
  have hae_notZ : ∀ᵐ z₀ ∂(volume.restrict (unitBall (ι ⊕ ι))), z₀ ∉ Z :=
    compl_mem_ae_iff.mpr hZ_restrict_null
  filter_upwards [hae_ball, hae_notZ] with z₀ hz₀ hnotZ
  obtain ⟨zBar, hstat, hlim⟩ := tendsto_liftedPgSeq_stationary hH c hL hHL hη0 hηL hz₀
  refine ⟨zBar, ?_, hlim⟩
  by_contra hnotMin
  obtain ⟨lamBar, hKKT⟩ := hstat
  have hmemM : lamBar ∈ M := ⟨zBar, hKKT, hnotMin⟩
  obtain ⟨_, hv_eig, hv_c⟩ := hv_of lamBar hmemM
  have hA := liftMat_isHermitian hH
  have hlam1_lt : minEig H + lamBar < 0 := by
    by_contra hge
    push Not at hge
    have hge' : -minEig (liftMat H) ≤ lamBar := by rw [minEig_liftMat hH]; linarith
    exact hnotMin (isTrsGlobalMin_of_kkt_ge_neg_minEig hA hKKT hge')
  have hv_zBar : inner ℝ (v_of lamBar) zBar = 0 := by
    have hB := shifted_isHermitian hA lamBar
    have hKKT' := hKKT
    rw [isTrsKKT_iff] at hKKT'
    have h1 : (minEig H + lamBar) * inner ℝ (v_of lamBar) zBar =
        dotProduct (v_of lamBar).ofLp ((liftMat H + lamBar • 1).mulVec zBar.ofLp) := by
      rw [dotProduct_mulVec_comm hB, hv_eig, dotProduct_smul, smul_eq_mul,
        inner_euclidean_eq_dotProduct, dotProduct_comm (v_of lamBar).ofLp zBar.ofLp]
    rw [hKKT'.2.1, dotProduct_neg, hv_c, neg_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hlam1_lt.ne
  have hv_z0 : inner ℝ (v_of lamBar) z₀ = 0 := by
    by_contra hne0
    exact not_tendsto_nonGlobal_of_inner_ne_zero hH hη0 hKKT hnotMin hv_eig hv_zBar hv_c hne0 hlim
  exact hnotZ (Set.mem_biUnion hmemM hv_z0)

end AlmostSureGlobalConvergence

end Papers.arxiv_2207_05597
