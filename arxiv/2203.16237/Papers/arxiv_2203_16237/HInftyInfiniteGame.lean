module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16237.HInftyRiccati

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infinite-Horizon $\mathcal{H}_{\infty}$ Saddle-Point Optimality at $w^\star$

Formalizes the infinite-horizon worst-case disturbance properties from Section II-A
(`main.tex:236-253`) and Section II-B (`main.tex:360`) of Aren Karapetyan, Andrea Iannelli, and
John Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`):

- Closed-loop trajectory equivalence between $u^\infty = -K^\infty x$ under $w^\star$ and the
  worst-case state evolution $x_{t+1}^\infty = \Lambda(\gamma, M)^{-1} A x_t^\infty$
  (`main.tex:251`).
- Square-summability (`IsL2Signal`) of the infinite-horizon worst-case disturbance $w^\star$.
- Vanishing infinite-horizon dynamic regret $\mathcal{R}(u^\infty, w^\star) = 0$
  (`main.tex:360`).
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology Matrix

section PrivateHelpers

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma posSemidef_transpose_mul_mul {n m : Type*} [Finite n] [Fintype m]
    (M : Matrix m n ℝ) {S : Matrix m m ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same M

private lemma dotProduct_transpose_mul_mul_mulVec {n m : Type*} [Fintype n] [Fintype m]
    (M : Matrix m n ℝ) (S : Matrix m m ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * S * M) *ᵥ x) = (M *ᵥ x) ⬝ᵥ (S *ᵥ (M *ᵥ x)) := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x Mᵀ (S *ᵥ (M *ᵥ x)), vecMul_transpose]

private lemma dotProduct_mulVec_left {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix m n ℝ) (x : n → ℝ) (y : m → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_mulVec, vecMul_transpose]

private lemma isSymm_add_dotProduct_mulVec_add {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (x y : n → ℝ) :
    (x + y) ⬝ᵥ (M *ᵥ (x + y)) =
      x ⬝ᵥ (M *ᵥ x) + 2 * (x ⬝ᵥ (M *ᵥ y)) + y ⬝ᵥ (M *ᵥ y) := by
  have hsymm : y ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ y) := by
    rw [dotProduct_mulVec]
    conv_lhs => rw [← hM.eq]
    rw [vecMul_transpose, dotProduct_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hsymm]
  ring

private lemma finiteHorizonCost_nonneg {n m : Type*} [Fintype n] [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {QT : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (T : ℕ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → n → ℝ) :
    0 ≤ finiteHorizonCost A B Q R QT T x₀ u w := by
  rw [finiteHorizonCost_def]
  refine add_nonneg (posSemidef_quad_nonneg hQT _) (Finset.sum_nonneg fun t _ ↦ ?_)
  exact add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR.posSemidef _)

end PrivateHelpers

/-! ### Infinite-horizon saddle-point optimality at $w^\star$ -/

section InfiniteSaddlePoint

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Along the infinite-horizon worst-case disturbance $w^\star$, the closed-loop trajectory under
the static feedback gain $K^\infty$ coincides with $x_t^\infty$ for all $t \ge 0$
(`main.tex:251`). -/
theorem hinfWorstTrajectoryInf_eq_disturbedTrajectory (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (R : Matrix m m ℝ) (γ : ℝ) (M : Matrix n n ℝ)
    (hL : IsUnit (hinfLambdaStep B R γ M)) (x₀ : n → ℝ) (t : ℕ) :
    hinfWorstTrajectoryInf A B R γ M x₀ t =
      disturbedTrajectory A B x₀
        (policyControl A B x₀ (staticFeedbackPolicy (hinfFeedbackGain A B R γ M))
          (hinfWorstDisturbanceInf A B R γ M x₀))
        (hinfWorstDisturbanceInf A B R γ M x₀) t := by
  let KInf := hinfFeedbackGain A B R γ M
  let μ := staticFeedbackPolicy KInf
  let wStar := hinfWorstDisturbanceInf A B R γ M x₀
  let uInf := policyControl A B x₀ μ wStar
  have hpol : ∀ s : ℕ,
      policyTrajectory A B x₀ μ wStar s = disturbedTrajectory A B x₀ uInf wStar s := by
    intro s
    induction s with
    | zero => rw [policyTrajectory_zero, disturbedTrajectory_zero]
    | succ s ih =>
      rw [policyTrajectory_succ, disturbedTrajectory_succ, ih]
      rfl
  induction t with
  | zero => rw [hinfWorstTrajectoryInf_zero, disturbedTrajectory_zero]
  | succ t ih =>
    have hu_t : uInf t = -(KInf *ᵥ hinfWorstTrajectoryInf A B R γ M x₀ t) := by
      dsimp only [uInf, μ]
      rw [policyControl_apply, staticFeedbackPolicy_apply, hpol t, ← ih]
    rw [hinfWorstTrajectoryInf_succ, disturbedTrajectory_succ, ← ih]
    change hinfSaddleStep A B R γ M *ᵥ hinfWorstTrajectoryInf A B R γ M x₀ t =
      A *ᵥ hinfWorstTrajectoryInf A B R γ M x₀ t + B *ᵥ uInf t + wStar t
    dsimp only [wStar]
    rw [hu_t, hinfWorstDisturbanceInf_def, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec,
      ← sub_mulVec, ← add_mulVec, hinfClosedLoop_add_worstDisturbance A B R γ M hL]

/-- Under a stabilizing $\mathcal{H}_\infty$ ARE solution, the infinite-horizon worst-case
disturbance $w^\star$ has finite $\ell_2$ energy (`IsL2Signal w^\star`). -/
theorem isL2Signal_hinfWorstDisturbanceInf {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    (hARE : IsHInfStabilizingARE A B Q R γ M) (x₀ : n → ℝ) :
    IsL2Signal (hinfWorstDisturbanceInf A B R γ M x₀) := by
  rw [isL2Signal_def]
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat]
  obtain ⟨C₀, hC₀, ρ, hρ, hbound⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hARE.2
  let W : Matrix n n ℝ := γ⁻¹ ^ 2 • (M * hinfSaddleStep A B R γ M)
  let Cw : ℝ := ‖W.toEuclideanLin.toContinuousLinearMap‖
  have hterm : ∀ t : ℕ,
      ‖WithLp.toLp 2 (hinfWorstDisturbanceInf A B R γ M x₀ t)‖ ^ (2 : ℝ) ≤
        (Cw * C₀ * ‖WithLp.toLp 2 x₀‖) ^ 2 * (ρ ^ 2) ^ t := by
    intro t
    rw [Real.rpow_two]
    have hnorm : ‖WithLp.toLp 2 (hinfWorstDisturbanceInf A B R γ M x₀ t)‖ ≤
        Cw * C₀ * ‖WithLp.toLp 2 x₀‖ * ρ ^ t := by
      have hvec : WithLp.toLp 2 (hinfWorstDisturbanceInf A B R γ M x₀ t) =
          W.toEuclideanLin.toContinuousLinearMap
            (WithLp.toLp 2 ((hinfSaddleStep A B R γ M ^ t) *ᵥ x₀)) := rfl
      rw [hvec]
      calc
        ‖W.toEuclideanLin.toContinuousLinearMap
            (WithLp.toLp 2 ((hinfSaddleStep A B R γ M ^ t) *ᵥ x₀))‖
            ≤ Cw * ‖WithLp.toLp 2 ((hinfSaddleStep A B R γ M ^ t) *ᵥ x₀)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cw * (C₀ * ρ ^ t * ‖WithLp.toLp 2 x₀‖) :=
              mul_le_mul_of_nonneg_left (hbound t x₀) (norm_nonneg _)
        _ = Cw * C₀ * ‖WithLp.toLp 2 x₀‖ * ρ ^ t := by ring
    have hnonneg : 0 ≤ ‖WithLp.toLp 2 (hinfWorstDisturbanceInf A B R γ M x₀ t)‖ :=
      norm_nonneg _
    calc
      ‖WithLp.toLp 2 (hinfWorstDisturbanceInf A B R γ M x₀ t)‖ ^ (2 : ℕ)
          ≤ (Cw * C₀ * ‖WithLp.toLp 2 x₀‖ * ρ ^ t) ^ 2 :=
            pow_le_pow_left₀ hnonneg hnorm 2
      _ = (Cw * C₀ * ‖WithLp.toLp 2 x₀‖) ^ 2 * (ρ ^ 2) ^ t := by ring
  have hρ2_nonneg : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2]
  exact Summable.of_nonneg_of_le (fun _ ↦ by rw [Real.rpow_two]; exact sq_nonneg _) hterm
    ((summable_geometric_of_lt_one hρ2_nonneg hρ2_lt).mul_left _)

/-- Infinite-horizon dynamic regret vanishes at the worst-case disturbance $w^\star$:
$\mathcal{R}(u^\infty, w^\star) = 0$ (`main.tex:360`). -/
theorem infDynamicRegret_hinf_worstDisturbance {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {QT : Matrix n n ℝ} {γ : ℝ} {M : Matrix n n ℝ}
    {p : Type*} [Fintype p] {C : Matrix p n ℝ}
    (hARE : IsHInfStabilizingARE A B Q R γ M)
    (hQ : Q = Cᵀ * C) (hR : R.PosDef) (hQT : QT.PosSemidef)
    (hdet : Matrix.IsDetectable A C) (x₀ : n → ℝ) :
    infDynamicRegret A B Q R QT x₀
        (policyControl A B x₀ (staticFeedbackPolicy (hinfFeedbackGain A B R γ M))
          (hinfWorstDisturbanceInf A B R γ M x₀))
        (hinfWorstDisturbanceInf A B R γ M x₀) = 0 := by
  classical
  have hQpsd : Q.PosSemidef := by
    rw [hQ]
    simpa only [Matrix.mul_one] using posSemidef_transpose_mul_mul C PosSemidef.one
  have hQsymm : Q.IsSymm := hQpsd.isHermitian.isSymm
  have hRsymm : R.IsSymm := hR.isHermitian.isSymm
  have hQTsymm : QT.IsSymm := hQT.isHermitian.isSymm
  have hMsymm : M.IsSymm := hARE.1.2.1.isHermitian.isSymm
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR.isUnit
  have hL : IsUnit (hinfLambdaStep B R γ M) :=
    isUnit_hinfLambdaStep B hARE.1.1 hR hARE.1.2.1 hARE.1.2.2.1
  let KInf := hinfFeedbackGain A B R γ M
  let S := hinfSaddleStep A B R γ M
  let wStar := hinfWorstDisturbanceInf A B R γ M x₀
  let uInf := policyControl A B x₀ (staticFeedbackPolicy KInf) wStar
  let xInf := hinfWorstTrajectoryInf A B R γ M x₀
  obtain ⟨Ld, hLd⟩ := Matrix.isDetectable_iff.mp hdet
  let AL : Matrix n n ℝ := A - Ld * C
  obtain ⟨CL, hCL, ρL, hρL, hboundL⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hLd
  obtain ⟨CS, hCS, ρS, hρS, hboundS⟩ :=
    Matrix.isSchurStable_iff_exists_mulVec_norm_bound.mp hARE.2
  obtain ⟨G, hG⟩ := hR.exists_generalLinearGroup_mul_transpose_eq
  let Gm : Matrix m m ℝ := (G : Matrix m m ℝ)
  let Ginv : Matrix m m ℝ := ((G⁻¹ : Matrix.GeneralLinearGroup m ℝ) : Matrix m m ℝ)
  let cLC : ℝ := ‖Ld.toEuclideanLin.toContinuousLinearMap‖
  let cBG : ℝ := ‖(B * Ginvᵀ).toEuclideanLin.toContinuousLinearMap‖
  let geomL : ℝ := CL ^ 2 * (1 - ρL ^ 2)⁻¹
  let cF : ℝ := 2 * max (cLC ^ 2) (cBG ^ 2)
  let cQuad : ℝ := geomL * cF
  let cTerm : ℝ := ‖(QT - M).toEuclideanLin.toContinuousLinearMap‖
  have hregret_bounds : ∀ N : ℕ,
      0 ≤ finDynamicRegret A B Q R QT N x₀ uInf wStar ∧
        finDynamicRegret A B Q R QT N x₀ uInf wStar ≤
          cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 := by
    intro N
    refine ⟨?_, ?_⟩
    · rw [finDynamicRegret_def, sub_nonneg]
      refine csInf_le ⟨0, ?_⟩ ⟨uInf, rfl⟩
      rintro _ ⟨u, rfl⟩
      exact finiteHorizonCost_nonneg hQpsd hR hQT N x₀ u wStar
    · rw [finDynamicRegret_def, finOfflineOptimalCost_def]
      have hle_u : ∀ u : ℕ → m → ℝ,
          finiteHorizonCost A B Q R QT N x₀ uInf wStar -
            cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 ≤
            finiteHorizonCost A B Q R QT N x₀ u wStar := by
        intro u
        let x := disturbedTrajectory A B x₀ u wStar
        let dx := disturbedTrajectory A B 0 (u - uInf) 0
        have hdx_eq : ∀ t : ℕ, x t = xInf t + dx t := by
          intro t
          dsimp only [x, xInf, dx]
          rw [hinfWorstTrajectoryInf_eq_disturbedTrajectory A B R γ M hL x₀ t]
          have h1 : x₀ = x₀ + (0 : n → ℝ) := (add_zero x₀).symm
          have h2 : u = uInf + (u - uInf) := (add_sub_cancel uInf u).symm
          have h3 : wStar = wStar + (0 : ℕ → n → ℝ) := (add_zero wStar).symm
          conv_lhs => rw [h1, h2, h3]
          exact disturbedTrajectory_add A B x₀ 0 uInf (u - uInf) wStar 0 t
        have hstep : ∀ t : ℕ,
            dx (t + 1) ⬝ᵥ (M *ᵥ xInf (t + 1)) - dx t ⬝ᵥ (M *ᵥ xInf t) +
              dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t) = 0 := by
          intro t
          have huInf_t : uInf t = -(KInf *ᵥ xInf t) := by
            have hpol_t :
                policyTrajectory A B x₀ (staticFeedbackPolicy KInf) wStar t = xInf t := by
              dsimp only [xInf]
              rw [hinfWorstTrajectoryInf_eq_disturbedTrajectory A B R γ M hL x₀ t]
              clear hdx_eq
              induction t with
              | zero => rw [policyTrajectory_zero, disturbedTrajectory_zero]
              | succ s ih =>
                rw [policyTrajectory_succ, disturbedTrajectory_succ, ih]
                rfl
            dsimp only [uInf]
            rw [policyControl_apply, staticFeedbackPolicy_apply, hpol_t]
          have hdx_succ : dx (t + 1) = A *ᵥ dx t + B *ᵥ (u t - uInf t) := by
            dsimp only [dx]
            rw [disturbedTrajectory_succ, Pi.sub_apply, Pi.zero_apply, add_zero]
          have hxInf_succ : xInf (t + 1) = S *ᵥ xInf t :=
            hinfWorstTrajectoryInf_succ A B R γ M x₀ t
          rw [hxInf_succ, hdx_succ, add_dotProduct,
            dotProduct_mulVec_left A (dx t) (M *ᵥ (S *ᵥ xInf t)),
            dotProduct_mulVec_left B (u t - uInf t) (M *ᵥ (S *ᵥ xInf t)),
            huInf_t, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec]
          have hR_cancel : R *ᵥ (-(KInf *ᵥ xInf t)) = -((Bᵀ * M * S) *ᵥ xInf t) := by
            rw [mulVec_neg, mulVec_mulVec]
            congr 1
            dsimp only [KInf, S]
            rw [hinfFeedbackGain_def, hinfSaddleStep_def]
            simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv R hRdet, Matrix.one_mul]
          have hRicc_x : M *ᵥ xInf t = (Q + Aᵀ * M * S) *ᵥ xInf t := by
            conv_lhs => rw [← hARE.1.2.2.2]
            rw [hinfRiccatiStep_def]
            congr 1
            dsimp only [S]
            rw [hinfSaddleStep_def]
            simp only [Matrix.mul_assoc]
          rw [hR_cancel, dotProduct_neg, hRicc_x, add_mulVec, dotProduct_add]
          ring
        have htele : ∀ k : ℕ,
            dx k ⬝ᵥ (M *ᵥ xInf k) +
              ∑ t ∈ Finset.range k,
                (dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t)) = 0 := by
          intro k
          induction k with
          | zero => simp [dx]
          | succ k ih =>
            rw [Finset.sum_range_succ]
            have hst := hstep k
            linarith
        let Jd := ∑ t ∈ Finset.range N,
          (dx t ⬝ᵥ (Q *ᵥ dx t) + (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t)))
        have hcost_diff : finiteHorizonCost A B Q R QT N x₀ u wStar -
            finiteHorizonCost A B Q R QT N x₀ uInf wStar =
            dx N ⬝ᵥ (QT *ᵥ dx N) + Jd + 2 * (dx N ⬝ᵥ ((QT - M) *ᵥ xInf N)) := by
          rw [finiteHorizonCost_def, finiteHorizonCost_def]
          have hxInf_N : disturbedTrajectory A B x₀ uInf wStar N = xInf N := by
            dsimp only [xInf]
            exact (hinfWorstTrajectoryInf_eq_disturbedTrajectory A B R γ M hL x₀ N).symm
          have hxInf_sum : (∑ t ∈ Finset.range N,
              (disturbedTrajectory A B x₀ uInf wStar t ⬝ᵥ
                (Q *ᵥ disturbedTrajectory A B x₀ uInf wStar t) + uInf t ⬝ᵥ (R *ᵥ uInf t))) =
              ∑ t ∈ Finset.range N, (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            dsimp only [xInf]
            rw [hinfWorstTrajectoryInf_eq_disturbedTrajectory A B R γ M hL x₀ t]
          have hterm : x N ⬝ᵥ (QT *ᵥ x N) - xInf N ⬝ᵥ (QT *ᵥ xInf N) =
              dx N ⬝ᵥ (QT *ᵥ dx N) + 2 * (dx N ⬝ᵥ (QT *ᵥ xInf N)) := by
            have hsymm : xInf N ⬝ᵥ (QT *ᵥ dx N) = dx N ⬝ᵥ (QT *ᵥ xInf N) := by
              rw [dotProduct_comm, dotProduct_mulVec]
              conv_rhs => rw [← hQTsymm.eq, vecMul_transpose]
            rw [hdx_eq N, isSymm_add_dotProduct_mulVec_add hQTsymm, hsymm]
            ring
          have hsum : (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) -
              (∑ t ∈ Finset.range N, (xInf t ⬝ᵥ (Q *ᵥ xInf t) + uInf t ⬝ᵥ (R *ᵥ uInf t))) =
              Jd + 2 * ∑ t ∈ Finset.range N,
                (dx t ⬝ᵥ (Q *ᵥ xInf t) + (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t)) := by
            dsimp only [Jd]
            rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hu_eq : u t = uInf t + (u t - uInf t) := (add_sub_cancel (uInf t) (u t)).symm
            have hsymmQ : xInf t ⬝ᵥ (Q *ᵥ dx t) = dx t ⬝ᵥ (Q *ᵥ xInf t) := by
              rw [dotProduct_comm, dotProduct_mulVec]
              conv_rhs => rw [← hQsymm.eq, vecMul_transpose]
            have hsymmR : uInf t ⬝ᵥ (R *ᵥ (u t - uInf t)) = (u t - uInf t) ⬝ᵥ (R *ᵥ uInf t) := by
              rw [dotProduct_comm, dotProduct_mulVec]
              conv_rhs => rw [← hRsymm.eq, vecMul_transpose]
            rw [hdx_eq t]
            conv_lhs => rw [hu_eq]
            rw [isSymm_add_dotProduct_mulVec_add hQsymm, isSymm_add_dotProduct_mulVec_add hRsymm,
              hsymmQ, hsymmR]
            linarith
          have hcross_N := htele N
          have hQTM : dx N ⬝ᵥ ((QT - M) *ᵥ xInf N) =
              dx N ⬝ᵥ (QT *ᵥ xInf N) - dx N ⬝ᵥ (M *ᵥ xInf N) := by
            rw [sub_mulVec, dotProduct_sub]
          change x N ⬝ᵥ (QT *ᵥ x N) +
              (∑ t ∈ Finset.range N, (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) -
              (disturbedTrajectory A B x₀ uInf wStar N ⬝ᵥ
                (QT *ᵥ disturbedTrajectory A B x₀ uInf wStar N) +
                ∑ t ∈ Finset.range N,
                  (disturbedTrajectory A B x₀ uInf wStar t ⬝ᵥ
                    (Q *ᵥ disturbedTrajectory A B x₀ uInf wStar t) +
                    uInf t ⬝ᵥ (R *ᵥ uInf t))) =
            dx N ⬝ᵥ (QT *ᵥ dx N) + Jd + 2 * (dx N ⬝ᵥ ((QT - M) *ᵥ xInf N))
          rw [hxInf_N, hxInf_sum, hQTM]
          linarith
        have hJd_nonneg : 0 ≤ Jd := Finset.sum_nonneg fun t _ ↦
          add_nonneg (posSemidef_quad_nonneg hQpsd _) (posSemidef_quad_nonneg hR.posSemidef _)
        let f : ℕ → n → ℝ := fun t ↦ Ld *ᵥ (C *ᵥ dx t) + B *ᵥ (u t - uInf t)
        have hdx_duhamel : ∀ k : ℕ,
            dx k = ∑ t ∈ Finset.range k, (AL ^ (k - 1 - t)) *ᵥ f t := by
          intro k
          induction k with
          | zero => simp [dx]
          | succ k ih =>
            have hstep_AL : dx (k + 1) = AL *ᵥ dx k + f k := by
              have hdx_s : dx (k + 1) = A *ᵥ dx k + B *ᵥ (u k - uInf k) := by
                dsimp only [dx]
                rw [disturbedTrajectory_succ, Pi.sub_apply, Pi.zero_apply, add_zero]
              rw [hdx_s]
              dsimp only [AL, f]
              rw [sub_mulVec, mulVec_mulVec]
              abel
            rw [hstep_AL, ih, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
              one_mulVec, mulVec_sum]
            congr 1
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            have htk : t < k := Finset.mem_range.mp ht
            have hidx : k - t = (k - 1 - t) + 1 := by omega
            rw [hidx, pow_succ', mulVec_mulVec]
        have hf_bound : ∀ t : ℕ,
            ‖WithLp.toLp 2 (f t)‖ ^ 2 ≤
              cF * (dx t ⬝ᵥ (Q *ᵥ dx t) + (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t))) := by
          intro t
          have hC_norm : ‖WithLp.toLp 2 (C *ᵥ dx t)‖ ^ 2 = dx t ⬝ᵥ (Q *ᵥ dx t) := by
            have hQ1 : Q = Cᵀ * (1 : Matrix p p ℝ) * C := by rw [Matrix.mul_one, hQ]
            rw [EuclideanSpace.norm_sq_eq, hQ1, dotProduct_transpose_mul_mul_mulVec, one_mulVec]
            simp [dotProduct, sq]
          have hG_norm : ‖WithLp.toLp 2 (Gmᵀ *ᵥ (u t - uInf t))‖ ^ 2 =
              (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t)) := by
            have hR_eq : (Gmᵀ)ᵀ * (1 : Matrix m m ℝ) * Gmᵀ = R := by
              rw [transpose_transpose, Matrix.mul_one, hG]
            rw [EuclideanSpace.norm_sq_eq, ← hR_eq, dotProduct_transpose_mul_mul_mulVec,
              one_mulVec]
            simp [dotProduct, sq]
          have hBu_eq : B *ᵥ (u t - uInf t) = (B * Ginvᵀ) *ᵥ (Gmᵀ *ᵥ (u t - uInf t)) := by
            have hGGinv : Gm * Ginv = 1 := by
              dsimp only [Gm, Ginv]
              exact congrArg (fun g : Matrix.GeneralLinearGroup m ℝ ↦ (g : Matrix m m ℝ))
                (mul_inv_cancel G)
            have hGinvTG : Ginvᵀ * Gmᵀ = 1 := by
              rw [← transpose_mul, hGGinv, transpose_one]
            rw [mulVec_mulVec, Matrix.mul_assoc B Ginvᵀ Gmᵀ, hGinvTG, Matrix.mul_one]
          have h1 : ‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ ^ 2 ≤ cLC ^ 2 * (dx t ⬝ᵥ (Q *ᵥ dx t)) := by
            rw [← hC_norm]
            have hle : ‖Ld.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (C *ᵥ dx t))‖ ≤
                cLC * ‖WithLp.toLp 2 (C *ᵥ dx t)‖ := ContinuousLinearMap.le_opNorm _ _
            calc
              ‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ ^ 2
                  ≤ (cLC * ‖WithLp.toLp 2 (C *ᵥ dx t)‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = cLC ^ 2 * ‖WithLp.toLp 2 (C *ᵥ dx t)‖ ^ 2 := by ring
          have h2 : ‖WithLp.toLp 2 (B *ᵥ (u t - uInf t))‖ ^ 2 ≤
              cBG ^ 2 * ((u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t))) := by
            rw [hBu_eq, ← hG_norm]
            have hle : ‖(B * Ginvᵀ).toEuclideanLin.toContinuousLinearMap
                (WithLp.toLp 2 (Gmᵀ *ᵥ (u t - uInf t)))‖ ≤
                cBG * ‖WithLp.toLp 2 (Gmᵀ *ᵥ (u t - uInf t))‖ := ContinuousLinearMap.le_opNorm _ _
            calc
              ‖WithLp.toLp 2 ((B * Ginvᵀ) *ᵥ (Gmᵀ *ᵥ (u t - uInf t)))‖ ^ 2
                  ≤ (cBG * ‖WithLp.toLp 2 (Gmᵀ *ᵥ (u t - uInf t))‖) ^ 2 :=
                    pow_le_pow_left₀ (norm_nonneg _) hle 2
              _ = cBG ^ 2 * ‖WithLp.toLp 2 (Gmᵀ *ᵥ (u t - uInf t))‖ ^ 2 := by ring
          have htri : ‖WithLp.toLp 2 (f t)‖ ^ 2 ≤
              2 * ‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ ^ 2 +
                2 * ‖WithLp.toLp 2 (B *ᵥ (u t - uInf t))‖ ^ 2 := by
            have hadd : WithLp.toLp 2 (f t) =
                WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t)) + WithLp.toLp 2 (B *ᵥ (u t - uInf t)) := rfl
            rw [hadd]
            have hle := norm_add_le (WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t)))
              (WithLp.toLp 2 (B *ᵥ (u t - uInf t)))
            have hsq : ‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t)) +
                WithLp.toLp 2 (B *ᵥ (u t - uInf t))‖ ^ 2 ≤
                (‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ +
                  ‖WithLp.toLp 2 (B *ᵥ (u t - uInf t))‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hle 2
            nlinarith [sq_nonneg (‖WithLp.toLp 2 (Ld *ᵥ (C *ᵥ dx t))‖ -
              ‖WithLp.toLp 2 (B *ᵥ (u t - uInf t))‖)]
          have hq_nn : 0 ≤ dx t ⬝ᵥ (Q *ᵥ dx t) := posSemidef_quad_nonneg hQpsd _
          have hr_nn : 0 ≤ (u t - uInf t) ⬝ᵥ (R *ᵥ (u t - uInf t)) :=
            posSemidef_quad_nonneg hR.posSemidef _
          dsimp only [cF]
          nlinarith [le_max_left (cLC ^ 2) (cBG ^ 2), le_max_right (cLC ^ 2) (cBG ^ 2)]
        have hdxN_sq : ‖WithLp.toLp 2 (dx N)‖ ^ 2 ≤ cQuad * Jd := by
          have htoLp : WithLp.toLp 2 (dx N) =
              ∑ t ∈ Finset.range N, WithLp.toLp 2 ((AL ^ (N - 1 - t)) *ᵥ f t) := by
            ext i
            simp [hdx_duhamel N]
          have hsum_le : ‖WithLp.toLp 2 (dx N)‖ ≤
              ∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) * ‖WithLp.toLp 2 (f t)‖ := by
            rw [htoLp]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
            exact hboundL (N - 1 - t) (f t)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
            (fun t ↦ CL * ρL ^ (N - 1 - t)) (fun t ↦ ‖WithLp.toLp 2 (f t)‖)
          have hgeom_le : (∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) ^ 2) ≤ geomL := by
            have hρL2_nonneg : 0 ≤ ρL ^ 2 := sq_nonneg ρL
            have hρL2_lt : ρL ^ 2 < 1 := by nlinarith [hρL.1, hρL.2]
            have hrew : (∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) ^ 2) =
                CL ^ 2 * ∑ t ∈ Finset.range N, (ρL ^ 2) ^ (N - 1 - t) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ by ring
            have hsub : (∑ t ∈ Finset.range N, (ρL ^ 2) ^ (N - 1 - t)) =
                ∑ k ∈ Finset.range N, (ρL ^ 2) ^ k := by
              refine Finset.sum_bij (fun t _ ↦ N - 1 - t)
                (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
                (fun t₁ ht₁ t₂ ht₂ heq ↦ by
                  have h1 := Finset.mem_range.mp ht₁
                  have h2 := Finset.mem_range.mp ht₂
                  omega)
                (fun k hk ↦ ⟨N - 1 - k, Finset.mem_range.mpr
                  (by have := Finset.mem_range.mp hk; omega), by
                  have := Finset.mem_range.mp hk; omega⟩)
                (fun _ _ ↦ rfl)
            have htsum : (∑ k ∈ Finset.range N, (ρL ^ 2) ^ k) ≤ ∑' k : ℕ, (ρL ^ 2) ^ k :=
              (summable_geometric_of_lt_one hρL2_nonneg hρL2_lt).sum_le_tsum
                (Finset.range N) (fun _ _ ↦ by positivity)
            rw [tsum_geometric_of_lt_one hρL2_nonneg hρL2_lt] at htsum
            dsimp only [geomL]
            rw [hrew, hsub]
            exact mul_le_mul_of_nonneg_left htsum (sq_nonneg CL)
          have hf_sum : (∑ t ∈ Finset.range N, ‖WithLp.toLp 2 (f t)‖ ^ 2) ≤ cF * Jd := by
            dsimp only [Jd]
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun t _ ↦ hf_bound t
          have hgeom_nn : 0 ≤ ∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hf_nn : 0 ≤ ∑ t ∈ Finset.range N, ‖WithLp.toLp 2 (f t)‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hgeomL_nn : 0 ≤ geomL := by
            dsimp only [geomL]
            have : 0 < 1 - ρL ^ 2 := by nlinarith [hρL.1, hρL.2]
            positivity
          calc
            ‖WithLp.toLp 2 (dx N)‖ ^ 2
                ≤ (∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) * ‖WithLp.toLp 2 (f t)‖) ^ 2 :=
                  pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
            _ ≤ (∑ t ∈ Finset.range N, (CL * ρL ^ (N - 1 - t)) ^ 2) *
                  (∑ t ∈ Finset.range N, ‖WithLp.toLp 2 (f t)‖ ^ 2) := hcs
            _ ≤ geomL * (cF * Jd) := mul_le_mul hgeom_le hf_sum hf_nn hgeomL_nn
            _ = cQuad * Jd := by ring
        have hcross_bound : |dx N ⬝ᵥ ((QT - M) *ᵥ xInf N)| ≤
            cTerm * ‖WithLp.toLp 2 (xInf N)‖ * ‖WithLp.toLp 2 (dx N)‖ := by
          have hinner : dx N ⬝ᵥ ((QT - M) *ᵥ xInf N) =
              @inner ℝ (EuclideanSpace ℝ n) _ (WithLp.toLp 2 (dx N))
                ((QT - M).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (xInf N))) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            rfl
          rw [hinner]
          calc
            |@inner ℝ (EuclideanSpace ℝ n) _ (WithLp.toLp 2 (dx N))
                ((QT - M).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (xInf N)))|
                ≤ ‖WithLp.toLp 2 (dx N)‖ *
                    ‖(QT - M).toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 (xInf N))‖ :=
                  abs_real_inner_le_norm _ _
            _ ≤ ‖WithLp.toLp 2 (dx N)‖ * (cTerm * ‖WithLp.toLp 2 (xInf N)‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = cTerm * ‖WithLp.toLp 2 (xInf N)‖ * ‖WithLp.toLp 2 (dx N)‖ := by ring
        have hamgm : 2 * (cTerm * ‖WithLp.toLp 2 (xInf N)‖ * ‖WithLp.toLp 2 (dx N)‖) ≤
            Jd + cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 := by
          by_cases hcQ : cQuad = 0
          · have hdx0 : ‖WithLp.toLp 2 (dx N)‖ = 0 := by
              have hle0 : ‖WithLp.toLp 2 (dx N)‖ ^ 2 ≤ 0 := by simpa [hcQ] using hdxN_sq
              nlinarith [sq_nonneg ‖WithLp.toLp 2 (dx N)‖]
            rw [hcQ, hdx0]
            linarith
          · have hcQ_pos : 0 < cQuad := by
              have : 0 ≤ cQuad := by
                dsimp only [cQuad, geomL, cF]
                have : 0 < 1 - ρL ^ 2 := by nlinarith [hρL.1, hρL.2]
                positivity
              exact lt_of_le_of_ne this (Ne.symm hcQ)
            have hsqrt_ne : √cQuad ≠ 0 := (Real.sqrt_pos.mpr hcQ_pos).ne'
            have hmul : (cTerm * ‖WithLp.toLp 2 (xInf N)‖ * √cQuad) *
                (‖WithLp.toLp 2 (dx N)‖ / √cQuad) =
                cTerm * ‖WithLp.toLp 2 (xInf N)‖ * ‖WithLp.toLp 2 (dx N)‖ := by
              field_simp [hsqrt_ne]
            have hsq_div : (‖WithLp.toLp 2 (dx N)‖ / √cQuad) ^ 2 ≤ Jd := by
              rw [div_pow, Real.sq_sqrt hcQ_pos.le, div_le_iff₀ hcQ_pos]
              linarith
            have hsq_term : (cTerm * ‖WithLp.toLp 2 (xInf N)‖ * √cQuad) ^ 2 =
                cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 := by
              calc
                (cTerm * ‖WithLp.toLp 2 (xInf N)‖ * √cQuad) ^ 2
                    = (√cQuad) ^ 2 * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 := by ring
                _ = cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 := by
                      rw [Real.sq_sqrt hcQ_pos.le]
            nlinarith [sq_nonneg (cTerm * ‖WithLp.toLp 2 (xInf N)‖ * √cQuad -
              ‖WithLp.toLp 2 (dx N)‖ / √cQuad)]
        have hQT_nn : 0 ≤ dx N ⬝ᵥ (QT *ᵥ dx N) := posSemidef_quad_nonneg hQT _
        have habs_le := neg_abs_le (dx N ⬝ᵥ ((QT - M) *ᵥ xInf N))
        linarith
      have hsub_le : finiteHorizonCost A B Q R QT N x₀ uInf wStar -
          cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2 ≤
          sInf (Set.range fun u : ℕ → m → ℝ ↦ finiteHorizonCost A B Q R QT N x₀ u wStar) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨u, rfl⟩
        exact hle_u u
      linarith
  have htendsto_upper :
      Tendsto (fun N : ℕ ↦ cQuad * cTerm ^ 2 * ‖WithLp.toLp 2 (xInf N)‖ ^ 2) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ ↦ ρS ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρS.1.le hρS.2
    have hnorm_tendsto : Tendsto (fun N : ℕ ↦ ‖WithLp.toLp 2 (xInf N)‖) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hpow.const_mul (CS * ‖WithLp.toLp 2 x₀‖)))
        (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      have hx_eq : xInf N = (S ^ N) *ᵥ x₀ := rfl
      rw [hx_eq]
      calc
        ‖WithLp.toLp 2 ((S ^ N) *ᵥ x₀)‖ ≤ CS * ρS ^ N * ‖WithLp.toLp 2 x₀‖ := hboundS N x₀
        _ = CS * ‖WithLp.toLp 2 x₀‖ * ρS ^ N := by ring
    have hsq_tendsto : Tendsto (fun N : ℕ ↦ ‖WithLp.toLp 2 (xInf N)‖ ^ 2) atTop (𝓝 0) := by
      simpa using hnorm_tendsto.pow 2
    simpa using hsq_tendsto.const_mul (cQuad * cTerm ^ 2)
  have htendsto_regret :
      Tendsto (fun N : ℕ ↦ finDynamicRegret A B Q R QT N x₀ uInf wStar) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htendsto_upper
      (fun N ↦ (hregret_bounds N).1) (fun N ↦ (hregret_bounds N).2)
  exact htendsto_regret.limUnder_eq

end InfiniteSaddlePoint

end Papers.arxiv_2203_16237
