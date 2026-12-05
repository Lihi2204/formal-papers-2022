module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09206.MPC.RobustMPC

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Robust MPC Stability, Finite-Time Entry into Positive Invariance, and Witness

Formalization of Appendix D
and Remark  from `arXiv:2210.09206v1`, together with a concrete open-loop
unstable `Fin 2` witness `exists_nontrivial_robustMPC_witness`.

## Main declarations

- `Papers.arxiv_2210_09206.disturbanceInvariant_step`,
  `rmpc_step_feasible_and_lyapunov_decrease`.
- `Papers.arxiv_2210_09206.exists_pos_quad_lower_bound_mpcValue`,
  `exists_pos_quad_upper_bound_mpcValue`.
- `Papers.arxiv_2210_09206.rmpcDisturbedTraj`, `rmpcDisturbedTraj_zero`,
  `rmpcDisturbedTraj_succ`, `rmpc_robust_exponential_stability`,
  `rmpc_disturbed_traj_bounded`, `exists_time_to_posInvariant`,
  `exists_nontrivial_robustMPC_witness`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Appendix D: `disturbanceInvariant_step`.
- Appendix D: `rmpc_step_feasible_and_lyapunov_decrease`.
- Section 4.1 & Appendix D:
  `rmpcDisturbedTraj`, `rmpc_robust_exponential_stability`.
- Section 4.1: `exists_time_to_posInvariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter Set Topology
open scoped Matrix InnerProductSpace Pointwise

section RobustStability
variable {n m : Type*} [Fintype n] [Fintype m]

private lemma real_norm_sq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq x

private lemma quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg x.ofLp

/-- **Proposition ** (Mayne et al. 2001, Prop. 1):
tube invariance under disturbance-invariant feedback. -/
theorem disturbanceInvariant_step {A : Matrix n n ℝ} {B : Matrix n m ℝ} {K : Matrix m n ℝ}
    {W Δ : Set (EuclideanSpace ℝ n)} (hΔ : IsDisturbanceInvariant (A + B * K) W Δ)
    {x xbar : EuclideanSpace ℝ n} {u : EuclideanSpace ℝ m} {w : EuclideanSpace ℝ n}
    (hx : x - xbar ∈ Δ) (hw : w ∈ W) :
    (matCLM A x + matCLM B (u + matCLM K (x - xbar)) + w) - (matCLM A xbar + matCLM B u) ∈ Δ := by
  rw [show (matCLM A x + matCLM B (u + matCLM K (x - xbar)) + w) - (matCLM A xbar + matCLM B u) =
      matCLM (A + B * K) (x - xbar) + w by
    apply WithLp.ofLp_injective 2; simp only [WithLp.ofLp_sub, WithLp.ofLp_add, ofLp_matCLM,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring]
  exact hΔ.2 (x - xbar) hx w hw

private lemma rmpcValue_le_of_isRMPCAdmissible {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ}
    {Xbar : Set (EuclideanSpace ℝ n)} {Ubar : Set (EuclideanSpace ℝ m)}
    {Obar Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed Xbar) (hX_cv : Convex ℝ Xbar)
    (hU_cl : IsClosed Ubar) (hU_cv : Convex ℝ Ubar) (hO_cl : IsClosed Obar) (hO_cv : Convex ℝ Obar)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hP : Plqr.PosSemidef) (N : ℕ) {x x₀ : EuclideanSpace ℝ n}
    {u : Fin (N + 1) → EuclideanSpace ℝ m}
    (hadm : IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) x x₀ u) :
    rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x ≤ mpcCost A B Q R Plqr (N + 1) x₀ u :=
  isMinOn_iff.mp (isRMPCAdmissible_and_isMinOn_rmpcOptPair hX_cl hX_cv hU_cl hU_cv hO_cl hO_cv
    hΔ_cl hΔ_cv hQ hR hP N ⟨x₀, (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar
      (N + 1) x₀).mpr ⟨u, hadm.1⟩, x - x₀, hadm.2, add_sub_cancel x₀ x⟩).2 (x₀, u) hadm

private lemma rmpc_tube_props [DecidableEq n] [DecidableEq m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)}
    {U : Set (EuclideanSpace ℝ m)} {Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X)
    (hX_cv : Convex ℝ X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr) :
    let K := klqr A B R Plqr; let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ); let Obar := maxLQRPosInvariant A B K Xbar Ubar
    Plqr.PosSemidef ∧ IsClosed Xbar ∧ Convex ℝ Xbar ∧ IsClosed Ubar ∧ Convex ℝ Ubar ∧
      IsClosed Obar ∧ Convex ℝ Obar := by
  have hXb_cl := isClosed_pontryaginDiff (Y := Δ) hX_cl
  have hUb_cl := isClosed_pontryaginDiff (Y := matCLM (klqr A B R Plqr) '' Δ) hU_cl
  exact ⟨(Matrix.isStabilizingDARE_iff.mp hDARE).1, hXb_cl, convex_pontryaginDiff (Y := Δ) hX_cv,
    hUb_cl, convex_pontryaginDiff (Y := matCLM (klqr A B R Plqr) '' Δ) hU_cv,
    isClosed_maxLQRPosInvariant hXb_cl hUb_cl,
    convex_maxLQRPosInvariant (convex_pontryaginDiff hX_cv) (convex_pontryaginDiff hU_cv)⟩

/-- **Lemma **: one-step feasibility and Lyapunov decrease for Robust MPC. -/
theorem rmpc_step_feasible_and_lyapunov_decrease [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X) (hX_cv : Convex ℝ X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hQ : Q.PosDef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ) (N : ℕ) {x w : EuclideanSpace ℝ n}
    (hx : x ∈ mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) (maxLQRPosInvariant A B (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ)
    (hw : w ∈ W) :
    let K := klqr A B R Plqr; let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ); let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let x₀ := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x
    let u₀ := rmpcOptSeq A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x
    let x₁ := matCLM A x₀ + matCLM B (u₀ 0)
    let xPlus := matCLM A x + matCLM B (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x) + w
    x ∈ X ∧ rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x ∈ U ∧
      xPlus ∈ mpcFeasibleDom A B Xbar Ubar Obar (N + 1) + Δ ∧
      IsRMPCAdmissible A B Xbar Ubar Obar Δ (N + 1) xPlus x₁ (mpcShiftSeq A B K x₀ u₀) ∧
      rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) xPlus -
        rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x ≤
        -stageCost Q R x₀ (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) x₀) := by
  intro K Xbar Ubar Obar x₀ u₀ x₁ xPlus
  obtain ⟨hP, hXb_cl, hXb_cv, hUb_cl, hUb_cv, hOb_cl, hOb_cv⟩ :=
    rmpc_tube_props (Δ := Δ) hX_cl hX_cv hU_cl hU_cv hDARE
  obtain ⟨hadm, -⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
    hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv hΔ_cl hΔ_cv hQ hR hP N hx
  have hπ_eq' : rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) x =
      u₀ 0 + matCLM K (x - x₀) := by rw [rmpcPolicy_succ]
  have hdiff_mem : xPlus - x₁ ∈ Δ := by
    dsimp only [xPlus, x₁]; rw [hπ_eq']; exact disturbanceInvariant_step hΔ hadm.2 hw
  have hshift_mpc := isMPCAdmissible_mpcShiftSeq hadm.1
  refine ⟨(add_sub_cancel x₀ x) ▸ pontryaginDiff_add_subset X Δ ⟨x₀, (hadm.1.1 0).1, x - x₀,
    hadm.2, rfl⟩, hπ_eq' ▸ pontryaginDiff_add_subset U (matCLM K '' Δ)
    ⟨u₀ 0, (hadm.1.1 0).2, matCLM K (x - x₀), ⟨x - x₀, hadm.2, rfl⟩, rfl⟩,
    ⟨x₁, (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) x₁).mpr
      ⟨_, hshift_mpc⟩, xPlus - x₁, hdiff_mem, add_sub_cancel x₁ xPlus⟩,
    ⟨hshift_mpc, hdiff_mem⟩, ?_⟩
  have hbell := (mpcValue_step_le_sub_stageCost hXb_cl hXb_cv hUb_cl hUb_cv hQ.posSemidef hR hDARE N
    ((mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) x₀).mpr
      ⟨_, hadm.1⟩)).1
  have href := rmpcValue_eq_mpcValue_ref
    hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv hΔ_cl hΔ_cv hQ hR hP N hx
  have hcost_shift : mpcCost A B Q R Plqr (N + 1) x₁ (mpcShiftSeq A B K x₀ u₀) =
      rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1) x -
        stageCost Q R x₀ (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) x₀) := by
    rw [href.2, ← hbell, ← href.1, mpcPolicy_succ, ← href.1]
  have hle_plus := rmpcValue_le_of_isRMPCAdmissible hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv
    hΔ_cl hΔ_cv hQ hR hP N (⟨hshift_mpc, hdiff_mem⟩ : IsRMPCAdmissible _ _ _ _ _ _ _ _ _ _)
  linarith

private lemma exists_quad_upper_bound {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) :
    ∃ b > 0, ∀ x : EuclideanSpace ℝ ι, x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) ≤ b * ‖x‖ ^ 2 := by
  classical
  have hS1 : (S + 1).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (hS.isHermitian.isSymm.add Matrix.isSymm_one)) fun v hv ↦ by
      simpa [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add] using add_pos_of_nonneg_of_pos
        (Matrix.PosSemidef.dotProduct_mulVec_nonneg hS v)
        (Matrix.dotProduct_star_self_pos_iff.mpr hv)
  obtain ⟨_, b, -, hb, hbds⟩ := exists_pos_quad_bounds hS1
  refine ⟨b, hb, fun x ↦ ?_⟩
  have h1 := (hbds x).2
  have h2 : x.ofLp ⬝ᵥ ((S + 1) *ᵥ x.ofLp) = x.ofLp ⬝ᵥ (S *ᵥ x.ofLp) + x.ofLp ⬝ᵥ x.ofLp := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  have h3 : 0 ≤ x.ofLp ⬝ᵥ x.ofLp := by rw [← real_norm_sq_euclidean]; positivity
  linarith

/-- Uniform quadratic lower bound for `stageCost` and `mpcValue`. -/
theorem exists_pos_quad_lower_bound_mpcValue {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {Pf : Matrix n n ℝ} (X : Set (EuclideanSpace ℝ n))
    (U : Set (EuclideanSpace ℝ m)) (Xf : Set (EuclideanSpace ℝ n)) (hQ : Q.PosDef)
    (hR : R.PosSemidef) (hPf : Pf.PosSemidef) (N : ℕ) :
    ∃ c > 0, (∀ x u, c * ‖x‖ ^ 2 ≤ stageCost Q R x u) ∧
      ∀ x ∈ mpcFeasibleDom A B X U Xf (N + 1),
        c * ‖x‖ ^ 2 ≤ mpcValue A B Q R Pf X U Xf (N + 1) x := by
  obtain ⟨c, _, hc, _, hbds⟩ := exists_pos_quad_bounds hQ
  refine ⟨c, hc, fun x u ↦ ?_, fun x _ ↦ ?_⟩
  · rw [stageCost_def]; linarith [(hbds x).1, quad_nonneg hR u]
  · rw [mpcValue_def, mpcCost_succ_horizon, stageCost_def]
    have hrest := mpcCost_nonneg (A := A) (B := B) hQ.posSemidef hR hPf N
      (matCLM A x + matCLM B (mpcOptSeq A B Q R Pf X U Xf (N + 1) x 0))
      (fun i : Fin N ↦ mpcOptSeq A B Q R Pf X U Xf (N + 1) x i.succ)
    linarith [(hbds x).1, quad_nonneg hR (mpcOptSeq A B Q R Pf X U Xf (N + 1) x 0)]

/-- Uniform quadratic upper bound for `mpcValue` on `mpcFeasibleDom`. -/
theorem exists_pos_quad_upper_bound_mpcValue [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    (hX_cl : IsClosed X) (hX_cv : Convex ℝ X) (hX_bdd : Bornology.IsBounded X)
    (hU_cl : IsClosed U) (hU_cv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hO0 : (0 : EuclideanSpace ℝ n) ∈ interior (maxLQRPosInvariant A B (klqr A B R Plqr) X U))
    (N : ℕ) : let K := klqr A B R Plqr; let O := maxLQRPosInvariant A B K X U
    ∃ C > 0, ∀ x ∈ mpcFeasibleDom A B X U O (N + 1),
      mpcValue A B Q R Plqr X U O (N + 1) x ≤ C * ‖x‖ ^ 2 := by
  intro K O; obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hO0)
  have hP := (Matrix.isStabilizingDARE_iff.mp hDARE).1
  obtain ⟨Bx, hBx⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  obtain ⟨Bu, hBu⟩ := hU_bdd.subset_closedBall (0 : EuclideanSpace ℝ m)
  obtain ⟨bQ, hbQ, hQ_le⟩ := exists_quad_upper_bound hQ
  obtain ⟨bR, hbR, hR_le⟩ := exists_quad_upper_bound hR.posSemidef
  obtain ⟨bP, hbP, hP_le⟩ := exists_quad_upper_bound hP
  let Bx' := max Bx 0; let Bu' := max Bu 0
  let Mval := (N + 1 : ℝ) * (bQ * Bx' ^ 2 + bR * Bu' ^ 2) + bP * Bx' ^ 2
  let rHalf := r / 2; have hrHalf_pos : 0 < rHalf := half_pos hr_pos
  let C := max bP (Mval / rHalf ^ 2) + 1; refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  by_cases hxr : ‖x‖ < r
  · rw [(mpcValue_eq_quad_of_mem_maxLQRPosInvariant hX_cl hX_cv hU_cl hU_cv hQ hR hDARE (N + 1)
      (hr_sub (by simpa [Metric.mem_ball, dist_zero_right] using hxr))).2]
    exact (hP_le x).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))
  · push Not at hxr
    let u := mpcOptSeq A B Q R Plqr X U O (N + 1) x
    obtain ⟨hadm, -⟩ := isMPCAdmissible_and_isMinOn_mpcOptSeq hX_cl hX_cv hU_cl hU_cv
      (isClosed_maxLQRPosInvariant hX_cl hU_cl) (convex_maxLQRPosInvariant hX_cv hU_cv)
      hQ hR hP (N + 1) hx
    have hterm_norm : ‖linearTraj A B x u (N + 1)‖ ≤ Bx' := by
      have h1 : ‖linearTraj A B x u (N + 1)‖ ≤ Bx := by
        simpa [dist_zero_right] using hBx ((isGreatest_maxLQRPosInvariant A B K X U).1.1 hadm.2)
      exact h1.trans (le_max_left _ _)
    have hsum_le : (∑ k : Fin (N + 1), stageCost Q R (linearTraj A B x u k.1) (u k)) ≤
        (N + 1 : ℝ) * (bQ * Bx' ^ 2 + bR * Bu' ^ 2) := by
      calc _ ≤ ∑ _k : Fin (N + 1), (bQ * Bx' ^ 2 + bR * Bu' ^ 2) := Finset.sum_le_sum fun k _ ↦ by
            have hxk : ‖linearTraj A B x u k.1‖ ≤ Bx' := (show ‖_‖ ≤ Bx from by
              simpa [dist_zero_right] using hBx (hadm.1 k).1).trans (le_max_left _ _)
            have huk : ‖u k‖ ≤ Bu' := (show ‖_‖ ≤ Bu from by
              simpa [dist_zero_right] using hBu (hadm.1 k).2).trans (le_max_left _ _)
            rw [stageCost_def]; have h1 := hQ_le (linearTraj A B x u k.1); have h2 := hR_le (u k)
            have h1' : bQ * ‖linearTraj A B x u k.1‖ ^ 2 ≤ bQ * Bx' ^ 2 := by gcongr
            have h2' : bR * ‖u k‖ ^ 2 ≤ bR * Bu' ^ 2 := by gcongr
            linarith
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_add, Nat.cast_one]
    have hval_le : mpcValue A B Q R Plqr X U O (N + 1) x ≤ Mval := by
      rw [mpcValue_def, mpcCost_def]; have h3 := hP_le (linearTraj A B x u (N + 1))
      have h3' : bP * ‖linearTraj A B x u (N + 1)‖ ^ 2 ≤ bP * Bx' ^ 2 := by gcongr
      dsimp only [Mval]; linarith
    have hr_sq : rHalf ^ 2 ≤ ‖x‖ ^ 2 := by
      have hr2 : rHalf ≤ r := by dsimp [rHalf]; linarith
      nlinarith [hr2.trans hxr, hrHalf_pos.le]
    have hMval_nn : 0 ≤ Mval := by positivity
    calc mpcValue A B Q R Plqr X U O (N + 1) x ≤ Mval := hval_le
      _ = (Mval / rHalf ^ 2) * rHalf ^ 2 := by field_simp [hrHalf_pos.ne']
      _ ≤ (Mval / rHalf ^ 2) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hr_sq (by positivity)
      _ ≤ C * ‖x‖ ^ 2 := by
          gcongr; exact (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)

/-- Closed-loop disturbed state trajectory generated by `rmpcPolicy`. -/
noncomputable def rmpcDisturbedTraj (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ) (Xbar : Set (EuclideanSpace ℝ n))
    (Ubar : Set (EuclideanSpace ℝ m)) (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ)
    (xInit : EuclideanSpace ℝ n) (w : ℕ → EuclideanSpace ℝ n) : ℕ → EuclideanSpace ℝ n
  | 0 => xInit
  | t + 1 => let xt := rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ N xInit w t
      matCLM A xt + matCLM B (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ N xt) + w t
@[simp, grind =] lemma rmpcDisturbedTraj_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ) (xInit : EuclideanSpace ℝ n)
    (w : ℕ → EuclideanSpace ℝ n) : rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ N xInit w 0 =
      xInit := rfl
@[simp, grind =] lemma rmpcDisturbedTraj_succ (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (Plqr : Matrix n n ℝ) (K : Matrix m n ℝ)
    (Xbar : Set (EuclideanSpace ℝ n)) (Ubar : Set (EuclideanSpace ℝ m))
    (Obar Δ : Set (EuclideanSpace ℝ n)) (N : ℕ) (xInit : EuclideanSpace ℝ n)
    (w : ℕ → EuclideanSpace ℝ n) (t : ℕ) :
    rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ N xInit w (t + 1) =
      matCLM A (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ N xInit w t) +
        matCLM B (rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ N
          (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ N xInit w t)) + w t := rfl

/-- **Proposition ** (Mayne et al. 2005, Prop. 3 & Thm. 1):
for $x_{\mathrm{init}} \in (\bar{\mathcal{X}}_0 \oplus \Delta) \cap X$ and $w_t \in \mathcal{W}$,
the Robust MPC trajectory remains feasible and
$\|\bar x_0(x_t)\| \le M \zeta^t \|\bar x_0(x_{\mathrm{init}})\|$. -/
theorem rmpc_robust_exponential_stability [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X) (hX_cv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef)
    (hR : R.PosDef) (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    (N : ℕ) :
    let K := klqr A B R Plqr; let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ); let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, ∃ M > 0, ∀ xInit ∈ (X0bar + Δ) ∩ X, ∀ w : ℕ → EuclideanSpace ℝ n,
      (∀ t, w t ∈ W) → (∀ t, rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t ∈
          (X0bar + Δ) ∩ X ∧ rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1)
          (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t) ∈ U) ∧
        ∀ t, ‖rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1)
            (rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t)‖ ≤
          M * ζ ^ t * ‖rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) xInit‖ := by
  intro K Xbar Ubar Obar X0bar
  obtain ⟨hP, hXb_cl, hXb_cv, hUb_cl, hUb_cv, hOb_cl, hOb_cv⟩ :=
    rmpc_tube_props (Δ := Δ) hX_cl hX_cv hU_cl hU_cv hDARE
  have hOb0 : (0 : EuclideanSpace ℝ n) ∈ interior Obar := zero_mem_interior_maxLQRPosInvariant
    hXb0 hUb0 (by simpa [K] using (Matrix.isStabilizingDARE_iff.mp hDARE).2.2)
  obtain ⟨c, hc, hstage_lb, hval_lb⟩ := exists_pos_quad_lower_bound_mpcValue
    (A := A) (B := B) (Pf := Plqr) Xbar Ubar Obar hQ hR.posSemidef hP N
  obtain ⟨C₀, -, hval_ub⟩ := exists_pos_quad_upper_bound_mpcValue hXb_cl hXb_cv
    (hX_bdd.subset fun _ hx ↦ hx.1) hUb_cl hUb_cv (hU_bdd.subset fun _ hu ↦ hu.1)
    hQ.posSemidef hR hDARE hOb0 N
  let C := max C₀ (c + 1)
  have hc_lt_C : c < C := by dsimp [C]; linarith [le_max_right C₀ (c + 1)]
  have hC_pos : 0 < C := hc.trans hc_lt_C; let γ := 1 - c / C
  have hγ_pos : 0 < γ := by dsimp [γ]; rw [sub_pos, div_lt_one hC_pos]; exact hc_lt_C
  have hγ_lt : γ < 1 := by dsimp [γ]; linarith [div_pos hc hC_pos]
  let ζ := √γ
  refine ⟨ζ, ⟨Real.sqrt_pos.mpr hγ_pos, (Real.sqrt_lt' (by norm_num)).mpr (by simpa using hγ_lt)⟩,
    √(C / c), Real.sqrt_pos.mpr (div_pos hC_pos hc), fun xInit hxInit w hw ↦ ?_⟩
  let traj := rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w
  let V := rmpcValue A B Q R Plqr Xbar Ubar Obar Δ (N + 1)
  let xr := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1)
  have hfeast : ∀ t : ℕ, traj t ∈ (X0bar + Δ) ∩ X ∧
      rmpcPolicy A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) (traj t) ∈ U := fun t ↦ by
    induction t with
    | zero => exact ⟨hxInit, (rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
        hΔ_cl hΔ_cv hQ hR hDARE hΔ N hxInit.1 (hw 0)).2.1⟩
    | succ t ih =>
      have ht1 := (rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
        hΔ_cl hΔ_cv hQ hR hDARE hΔ N ih.1.1 (hw t)).2.2.1
      have hnext := rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
        hΔ_cl hΔ_cv hQ hR hDARE hΔ N ht1 (hw (t + 1))
      exact ⟨⟨ht1, hnext.1⟩, hnext.2.1⟩
  have ref_dom : ∀ {y}, y ∈ X0bar + Δ → xr y ∈ X0bar := fun {y} hy ↦
    (mem_mpcFeasibleDom_iff_exists_isMPCAdmissible A B Xbar Ubar Obar (N + 1) _).mpr
      ⟨_, (isRMPCAdmissible_and_isMinOn_rmpcOptPair hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv
        hΔ_cl hΔ_cv hQ hR hP N hy).1.1⟩
  have V_eq : ∀ {y}, y ∈ X0bar + Δ → V y =
      mpcValue A B Q R Plqr Xbar Ubar Obar (N + 1) (xr y) := fun {y} hy ↦
    (rmpcValue_eq_mpcValue_ref hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv hΔ_cl hΔ_cv hQ hR hP N
      hy).2
  have hV_decay : ∀ s : ℕ, V (traj (s + 1)) ≤ γ * V (traj s) := fun s ↦ by
    have hs := (hfeast s).1.1
    have hdec := (rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
      hΔ_cl hΔ_cv hQ hR hDARE hΔ N hs (hw s)).2.2.2.2
    have hub : V (traj s) ≤ C * ‖xr (traj s)‖ ^ 2 := by
      rw [V_eq hs]; exact (hval_ub _ (ref_dom hs)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hst := hstage_lb (xr (traj s))
      (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) (xr (traj s)))
    have hdiv_le : (c / C) * V (traj s) ≤ c * ‖xr (traj s)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hub (by positivity)).trans_eq (by field_simp [hC_pos.ne'])
    change V (traj (s + 1)) - V (traj s) ≤ -stageCost Q R (xr (traj s))
      (mpcPolicy A B Q R Plqr Xbar Ubar Obar (N + 1) (xr (traj s))) at hdec
    dsimp only [γ]; linarith
  have hV_pow : ∀ s : ℕ, V (traj s) ≤ γ ^ s * V xInit := fun s ↦ by
    induction s with | zero => simp [traj] | succ s ih =>
      calc V (traj (s + 1)) ≤ γ * V (traj s) := hV_decay s
        _ ≤ γ * (γ ^ s * V xInit) := mul_le_mul_of_nonneg_left ih hγ_pos.le
        _ = γ ^ (s + 1) * V xInit := by rw [pow_succ']; ring
  refine ⟨hfeast, fun t ↦ ?_⟩
  have hVt_lb : c * ‖xr (traj t)‖ ^ 2 ≤ V (traj t) := by
    rw [V_eq (hfeast t).1.1]; exact hval_lb _ (ref_dom (hfeast t).1.1)
  have hV0_ub : V xInit ≤ C * ‖xr xInit‖ ^ 2 := by
    rw [V_eq hxInit.1]; exact (hval_ub _ (ref_dom hxInit.1)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  have hsq_le : ‖xr (traj t)‖ ^ 2 ≤ (C / c) * γ ^ t * ‖xr xInit‖ ^ 2 := by
    have h1 := hVt_lb.trans ((hV_pow t).trans
      (mul_le_mul_of_nonneg_left hV0_ub (pow_nonneg hγ_pos.le t)))
    calc ‖xr (traj t)‖ ^ 2 = c⁻¹ * (c * ‖xr (traj t)‖ ^ 2) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * (γ ^ t * (C * ‖xr xInit‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      _ = (C / c) * γ ^ t * ‖xr xInit‖ ^ 2 := by ring
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  have hpow_sqrt : ∀ k : ℕ, √(γ ^ k) = ζ ^ k := fun k ↦ by
    dsimp only [ζ]; induction k with | zero => simp | succ k ih =>
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hγ_pos.le k), ih, pow_succ]
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), hpow_sqrt t] at hsqrt_le
  exact hsqrt_le

/-- **Boundedness of disturbed Robust MPC trajectories**. -/
theorem rmpc_disturbed_traj_bounded [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X) (hX_cv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ) (N : ℕ) :
    let K := klqr A B R Plqr; let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ); let Obar := maxLQRPosInvariant A B K Xbar Ubar
    let X0bar := mpcFeasibleDom A B Xbar Ubar Obar (N + 1)
    ∃ Bx > 0, ∀ xInit ∈ (X0bar + Δ) ∩ X, ∀ w : ℕ → EuclideanSpace ℝ n, (∀ t, w t ∈ W) →
      ∀ t, ‖rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t‖ ≤ Bx := by
  intro K Xbar Ubar Obar X0bar
  obtain ⟨Bx, hBx⟩ := hX_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  refine ⟨max Bx 1, by positivity, fun xInit hxInit w hw t ↦ ?_⟩
  have hfeas : ∀ s, rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w s ∈
      (X0bar + Δ) ∩ X := fun s ↦ by
    induction s with | zero => exact hxInit | succ s ihs =>
      have h1 := rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
        hΔ_cl hΔ_cv hQ hR hDARE hΔ N ihs.1 (hw s)
      exact ⟨h1.2.2.1, (rmpc_step_feasible_and_lyapunov_decrease hX_cl hX_cv hU_cl hU_cv
        hΔ_cl hΔ_cv hQ hR hDARE hΔ N h1.2.2.1 (hw (s + 1))).1⟩
  exact (show ‖_‖ ≤ Bx from by simpa [dist_zero_right] using hBx (hfeas t).2).trans
    (le_max_left _ _)

/-- **Remark **: finite-time entry into $\bar{\mathcal{O}}_\infty$ from any
bounded subset $S \subseteq (\bar{\mathcal{X}}_0 \oplus \Delta) \cap X$, yielding
`1 ≤ τStar` such that for all `t ≥ τStar`, both `xr x_t ∈ Obar ⊖ Δ` and `x_t ∈ Obar`. -/
theorem exists_time_to_posInvariant [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {Plqr : Matrix n n ℝ} {X : Set (EuclideanSpace ℝ n)} {U : Set (EuclideanSpace ℝ m)}
    {W Δ : Set (EuclideanSpace ℝ n)} (hX_cl : IsClosed X) (hX_cv : Convex ℝ X)
    (hX_bdd : Bornology.IsBounded X) (hU_cl : IsClosed U) (hU_cv : Convex ℝ U)
    (hU_bdd : Bornology.IsBounded U) (hΔ_cl : IsClosed Δ) (hΔ_cv : Convex ℝ Δ)
    (hΔ_bdd : Bornology.IsBounded Δ) (hQ : Q.PosDef) (hR : R.PosDef)
    (hDARE : Matrix.IsStabilizingDARE A B Q R Plqr)
    (hΔ : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ)
    (hXb0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff X Δ))
    (hUb0 : (0 : EuclideanSpace ℝ m) ∈ interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)))
    (hOΔ0 : (0 : EuclideanSpace ℝ n) ∈ interior (pontryaginDiff (maxLQRPosInvariant A B
      (klqr A B R Plqr) (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ))
    (N : ℕ) {S : Set (EuclideanSpace ℝ n)}
    (hS_sub : S ⊆ (mpcFeasibleDom A B (pontryaginDiff X Δ)
      (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) (maxLQRPosInvariant A B (klqr A B R Plqr)
      (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) (N + 1) + Δ) ∩ X)
    (hS_bdd : Bornology.IsBounded S) :
    let K := klqr A B R Plqr; let Xbar := pontryaginDiff X Δ
    let Ubar := pontryaginDiff U (matCLM K '' Δ); let Obar := maxLQRPosInvariant A B K Xbar Ubar
    ∃ τStar : ℕ, 1 ≤ τStar ∧ ∀ xInit ∈ S, ∀ w : ℕ → EuclideanSpace ℝ n, (∀ t, w t ∈ W) →
      ∀ t ≥ τStar,
        let xt := rmpcDisturbedTraj A B Q R Plqr K Xbar Ubar Obar Δ (N + 1) xInit w t
        rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1) xt ∈ pontryaginDiff Obar Δ ∧
          xt ∈ Obar := by
  intro K Xbar Ubar Obar
  obtain ⟨hP, hXb_cl, hXb_cv, hUb_cl, hUb_cv, hOb_cl, hOb_cv⟩ :=
    rmpc_tube_props (Δ := Δ) hX_cl hX_cv hU_cl hU_cv hDARE
  obtain ⟨ζ, hζ, M, hM, hstab⟩ := rmpc_robust_exponential_stability
    hX_cl hX_cv hX_bdd hU_cl hU_cv hU_bdd hΔ_cl hΔ_cv hQ hR hDARE hΔ hXb0 hUb0 N
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hOΔ0)
  obtain ⟨BS, hBS⟩ := hS_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  obtain ⟨BΔ, hBΔ⟩ := hΔ_bdd.subset_closedBall (0 : EuclideanSpace ℝ n)
  let R₀ := max BS 0 + max BΔ 0 + 1
  have htend : Tendsto (fun t : ℕ ↦ M * ζ ^ t * R₀) atTop (𝓝 0) := by
    simpa [mul_assoc] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hζ.1.le hζ.2).const_mul M).mul_const R₀
  obtain ⟨τ₀, hτ₀⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 r hr_pos)
  refine ⟨max τ₀ 1, le_max_right _ _, fun xInit hxS w hw t ht ↦ ?_⟩; intro xt
  let xr := rmpcRefState A B Q R Plqr Xbar Ubar Obar Δ (N + 1)
  have hfeas := (hstab xInit (hS_sub hxS) w hw).1
  obtain ⟨hadm_init, -⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
    hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv hΔ_cl hΔ_cv hQ hR hP N (hS_sub hxS).1
  have hxInit_norm : ‖xInit‖ ≤ max BS 0 :=
    (show ‖xInit‖ ≤ BS from by simpa [dist_zero_right] using hBS hxS).trans (le_max_left _ _)
  have hdiff_norm : ‖xInit - xr xInit‖ ≤ max BΔ 0 :=
    (show ‖_‖ ≤ BΔ from by simpa [dist_zero_right] using hBΔ hadm_init.2).trans (le_max_left _ _)
  have href_init_le : ‖xr xInit‖ ≤ R₀ := by
    have htri : ‖xr xInit‖ ≤ ‖xInit‖ + ‖xInit - xr xInit‖ := by
      conv_lhs => rw [show xr xInit = xInit - (xInit - xr xInit) by abel]
      exact norm_sub_le _ _
    dsimp only [R₀] at htri ⊢; linarith
  have hτ_t := hτ₀ t ((le_max_left τ₀ 1).trans ht)
  have href_mem : xr xt ∈ pontryaginDiff Obar Δ := hr_sub (by
    simpa [Metric.mem_ball, dist_zero_right] using ((hstab xInit (hS_sub hxS) w hw).2 t).trans
      (mul_le_mul_of_nonneg_left href_init_le (mul_nonneg hM.le
        (pow_nonneg hζ.1.le t))) |>.trans_lt hτ_t)
  obtain ⟨hadm_t, -⟩ := isRMPCAdmissible_and_isMinOn_rmpcOptPair
    hXb_cl hXb_cv hUb_cl hUb_cv hOb_cl hOb_cv hΔ_cl hΔ_cv hQ hR hP N (hfeas t).1.1
  exact ⟨href_mem, (add_sub_cancel _ xt) ▸ pontryaginDiff_add_subset Obar Δ
    ⟨_, href_mem, _, hadm_t.2, rfl⟩⟩

/-- **Concrete nontrivial intended-domain witness** on `EuclideanSpace ℝ (Fin 2)` with an
open-loop unstable plant $A = \frac{11}{10} I_2$, $B = I_2$, $Q = I_2$, $R = I_2$. -/
theorem exists_nontrivial_robustMPC_witness :
    ∃ (A B Q R Plqr : Matrix (Fin 2) (Fin 2) ℝ)
      (X W Δ : Set (EuclideanSpace ℝ (Fin 2))) (U : Set (EuclideanSpace ℝ (Fin 2))),
      ¬ A.IsSchurStable ∧ Q.PosDef ∧ R.PosDef ∧ Matrix.IsStabilizingDARE A B Q R Plqr ∧
      IsClosed X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧ IsClosed U ∧ Convex ℝ U ∧
      Bornology.IsBounded U ∧ IsClosed Δ ∧ Convex ℝ Δ ∧ Bornology.IsBounded Δ ∧
      IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (pontryaginDiff X Δ) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        interior (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (pontryaginDiff (maxLQRPosInvariant A B
        (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (11 / 10 : ℝ) • 1; let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1; let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let p : ℝ := (121 + √54641) / 200; let Plqr : Matrix (Fin 2) (Fin 2) ℝ := p • 1
  have hsqrt_gt : (233 : ℝ) < √54641 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : √54641 < (234 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_gt : 3 / 2 < p := by dsimp [p]; linarith
  have hp_sq : p ^ 2 - (121 / 100 : ℝ) * p - 1 = 0 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 54641)]
  have h1p_ne : 1 + p ≠ 0 := by linarith
  have hS : Matrix.lqrControlHessian B R Plqr = (1 + p) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrControlHessian_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      add_smul, one_smul]
  let : Invertible (1 + p) := invertibleOfNonzero h1p_ne
  have hS_inv : (Matrix.lqrControlHessian B R Plqr)⁻¹ =
      (1 + p)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [hS, Matrix.inv_smul (1 : Matrix (Fin 2) (Fin 2) ℝ) (1 + p) (by simp), inv_one, invOf_eq_inv]
  have hdare : Matrix.riccatiStep A B Q R Plqr = Plqr := by
    rw [Matrix.riccatiStep_def, hS_inv]; simp only [A, B, Q, Plqr, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, smul_smul]
    rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    simp only [smul_smul, mul_one, ← add_smul, ← sub_smul]
    congr 1; field_simp [h1p_ne]; linarith [hp_sq]
  have hgain : Matrix.lqrGain A B R Plqr =
      ((1 + p)⁻¹ * (p * (11 / 10))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.lqrGain_def, hS_inv]; simp only [A, B, Plqr, Matrix.transpose_one, Matrix.mul_one,
      Matrix.mul_smul, smul_smul]; congr 1; ring
  have hcl : A + B * klqr A B R Plqr = (11 / (10 * (1 + p))) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_mul_klqr, Matrix.one_mul, hgain]; simp only [A, ← sub_smul]
    congr 1; field_simp [h1p_ne]; ring
  have hcl_norm : |11 / (10 * (1 + p))| < 1 / 2 := by
    rw [abs_of_pos (by positivity), div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hcl_stab : (A - B * Matrix.lqrGain A B R Plqr).IsSchurStable := by
    rw [← add_mul_klqr, hcl]; exact Matrix.isSchurStable_smul_one (hcl_norm.trans (by norm_num))
  have hA_not_stab : ¬ A.IsSchurStable := fun h ↦ by
    have hpow : ∀ k : ℕ, (A ^ k) 0 0 = (11 / 10 : ℝ) ^ k := fun k ↦ by simp [A, smul_pow]
    linarith [ge_of_tendsto (by simpa [hpow] using tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (Matrix.isSchurStable_iff.mp h) 0) 0 : Tendsto (fun k : ℕ ↦ (11 / 10 : ℝ) ^ k) atTop (𝓝 0))
      (Eventually.of_forall fun k : ℕ ↦ one_le_pow₀ (by norm_num))]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
  let U : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
  let W : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 10)
  let Δ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 (1 / 2)
  have hK_op : ‖matCLM (klqr A B R Plqr)‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
      rw [show matCLM (klqr A B R Plqr) x = (-((1 + p)⁻¹ * (p * (11 / 10)))) • x by
        rw [klqr_def, hgain, ← neg_smul, matCLM_smul, matCLM_one]; rfl, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_neg, abs_of_pos (by positivity)]; field_simp [h1p_ne]; linarith)
        (norm_nonneg x)
  have hball_pdiff : ∀ {r₁ r₂ : ℝ} {S T : Set (EuclideanSpace ℝ (Fin 2))}, r₂ ≤ r₁ →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₁ ⊆ S → (∀ y ∈ T, ‖y‖ ≤ r₁ - r₂) →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ ⊆ pontryaginDiff S T :=
    fun hle hS hT x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine ⟨hS (by rw [Metric.mem_closedBall, dist_zero_right]; linarith), fun y hy ↦ ?_⟩
      apply hS; rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le x y).trans (by linarith [hT y hy])
  have hXb_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 9 ⊆ pontryaginDiff X Δ :=
    hball_pdiff (by norm_num) Subset.rfl fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy; linarith
  have hUb_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 9 ⊆
      pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ) :=
    hball_pdiff (by norm_num) Subset.rfl fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      exact ((ContinuousLinearMap.le_opNorm _ y).trans
        (mul_le_mul hK_op hy (norm_nonneg y) (by norm_num))).trans (by norm_num)
  have hO_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 ⊆ maxLQRPosInvariant A B
      (klqr A B R Plqr) (pontryaginDiff X Δ) (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ)) :=
    fun x hx t ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      have hxt : ‖matCLM ((A + B * klqr A B R Plqr) ^ t) x‖ ≤ 4 := by
        rw [show matCLM ((A + B * klqr A B R Plqr) ^ t) x = (11 / (10 * (1 + p))) ^ t • x by
          rw [hcl, smul_pow, one_pow, matCLM_smul, matCLM_one]; rfl, norm_smul, Real.norm_eq_abs,
          abs_pow]
        have hle1 : |11 / (10 * (1 + p))| ^ t ≤ 1 :=
          pow_le_one₀ (abs_nonneg _) (hcl_norm.le.trans (by norm_num))
        nlinarith [norm_nonneg x]
      refine ⟨hXb_ball (by rw [Metric.mem_closedBall, dist_zero_right]; linarith), hUb_ball ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hK_op hxt (norm_nonneg _)
        (by norm_num))).trans (by norm_num)
  have hOΔ_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 ⊆ pontryaginDiff
      (maxLQRPosInvariant A B (klqr A B R Plqr) (pontryaginDiff X Δ)
        (pontryaginDiff U (matCLM (klqr A B R Plqr) '' Δ))) Δ :=
    hball_pdiff (by norm_num) hO_ball fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy; linarith
  have hΔ_inv : IsDisturbanceInvariant (A + B * klqr A B R Plqr) W Δ :=
    ⟨mem_interior.mpr ⟨Metric.ball 0 (1 / 2), Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩, fun z hz w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hz hw ⊢
      have hclz : ‖matCLM (A + B * klqr A B R Plqr) z‖ ≤ (1 / 2) * (1 / 2) := by
        rw [show matCLM (A + B * klqr A B R Plqr) z = (11 / (10 * (1 + p))) • z by
          rw [hcl, matCLM_smul, matCLM_one]; rfl, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hcl_norm.le hz (norm_nonneg z) (by norm_num)
      exact (norm_add_le _ _).trans (by linarith)⟩
  refine ⟨A, B, Q, R, Plqr, X, W, Δ, U, hA_not_stab, Matrix.PosDef.one, Matrix.PosDef.one,
    ⟨(Matrix.PosDef.one.smul hp_pos).posSemidef, hdare, hcl_stab⟩,
    Metric.isClosed_closedBall, convex_closedBall 0 10, Metric.isBounded_closedBall,
    Metric.isClosed_closedBall, convex_closedBall 0 10, Metric.isBounded_closedBall,
    Metric.isClosed_closedBall, convex_closedBall 0 (1 / 2), Metric.isBounded_closedBall, hΔ_inv,
    mem_interior.mpr ⟨Metric.ball 0 9, Metric.ball_subset_closedBall.trans hXb_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩,
    mem_interior.mpr ⟨Metric.ball 0 9, Metric.ball_subset_closedBall.trans hUb_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩,
    mem_interior.mpr ⟨Metric.ball 0 3, Metric.ball_subset_closedBall.trans hOΔ_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩

end RobustStability

end Papers.arxiv_2210_09206
