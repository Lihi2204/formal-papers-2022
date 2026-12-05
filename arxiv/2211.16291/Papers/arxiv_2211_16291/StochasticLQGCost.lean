module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Probability.LinearQuadraticGaussian.LinearItoMoment
public import Papers.arxiv_2211_16291.FeedbackStability

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Closed-Loop White-Noise LQG Itô SDE, Covariance ODE, and Cesàro Cost Limit

This module formalizes the time-domain stochastic interpretation of the normalized LQG control
cost (`arxiv.tex` Assumption 2 and equations (4)–(7)):

1. **White-noise closed-loop Itô SDE (`closedLoopWhiteNoiseSDE`)**: models the plant and controller
   driven by independent white-noise disturbances `(w, v)` on `MultiWienerSpace (m ⊕ p)`, proves
   strong `L²` well-posedness via `linearItoSDE`, and equates the state second-moment matrix
   `vecCrossMoment P (X t) (X t)` with `Matrix.ouCovariance A_cl B_cl S₀ t` via the matrix
   differential equation `P' = A_cl P + P A_clᵀ + B_cl B_clᵀ`.
2. **Time-averaged LQG cost limit (`tendsto_timeAverage_lqgCost_eq_trace_gramian`)**: proves via
   Fubini and the Cesàro limit that under internal stability (`IsInternallyStabilizing`),
   `T⁻¹ ∫₀ᵀ E[‖C x_t‖² + ‖u_t‖²] dt → tr((C_clᵀ C_cl) infiniteControllabilityGramian A_cl B_cl)`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2211_16291

/-! ### 1. White-Noise Closed-Loop Itô SDE and Covariance ODE -/

section ClosedLoopSDE

variable {Ω n q m p : Type*}

/-- Constant column diffusion family `k ↦ B_cl(:, k)` for an additive white-noise linear Itô SDE
`dX_t = A_cl X_t dt + B_cl dW_t`. -/
def additiveNoiseDiff (B_cl : Matrix n m ℝ) :
    m → ℝ≥0 → Ω → EuclideanSpace ℝ n :=
  fun k _ _ ↦ WithLp.toLp 2 fun i ↦ B_cl i k

theorem additiveNoiseDiff_def (B_cl : Matrix n m ℝ) (k : m) (s : ℝ≥0) (ω : Ω) :
    additiveNoiseDiff B_cl k s ω = WithLp.toLp 2 (fun i ↦ B_cl i k) :=
  rfl

/-- Canonical closed-loop white-noise state trajectory `X` on `MultiWienerSpace (m ⊕ p)` under
Assumption 2 (`arxiv.tex` (1), (3), Assumption 2). -/
def closedLoopWhiteNoiseSDE [Fintype n] [Fintype q] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ)
    (X₀ : MultiWienerSpace (m ⊕ p) → EuclideanSpace ℝ (n ⊕ q)) :
    ℝ≥0 → MultiWienerSpace (m ⊕ p) → EuclideanSpace ℝ (n ⊕ q) :=
  linearItoSDE (multiWienerFiltration (m ⊕ p)) (multiWienerCoord (κ := m ⊕ p))
    (multiWienerMeasure (m ⊕ p)) isFilteredPreBrownianReal_multiWienerCoord
    (fun _ ↦ closedLoopA A B C A_K B_K C_K) 0 0
    (additiveNoiseDiff (closedLoopB B B_K)) X₀

/-- Plant-state slice `x(t, ω) ∈ ℝ^n` of a closed-loop state vector `X(t, ω) ∈ ℝ^{n ⊕ q}`. -/
def lqgPlantState (X : ℝ≥0 → Ω → EuclideanSpace ℝ (n ⊕ q)) (t : ℝ≥0) (ω : Ω) : n → ℝ :=
  fun i ↦ (X t ω).ofLp (Sum.inl i)

/-- Controller-state slice `ξ(t, ω) ∈ ℝ^q` of a closed-loop state vector `X(t, ω) ∈ ℝ^{n ⊕ q}`. -/
def lqgCtrlState (X : ℝ≥0 → Ω → EuclideanSpace ℝ (n ⊕ q)) (t : ℝ≥0) (ω : Ω) : q → ℝ :=
  fun j ↦ (X t ω).ofLp (Sum.inr j)

theorem closedLoopWhiteNoiseSDE_isSolution [Fintype n] [Fintype q] [Fintype m] [Fintype p]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix p n ℝ)
    (A_K : Matrix q q ℝ) (B_K : Matrix q p ℝ) (C_K : Matrix m q ℝ)
    {X₀ : MultiWienerSpace (m ⊕ p) → EuclideanSpace ℝ (n ⊕ q)}
    (hX₀_meas : StronglyMeasurable[multiWienerFiltration (m ⊕ p) 0] X₀)
    (hX₀_lp : MemLp X₀ 2 (multiWienerMeasure (m ⊕ p))) :
    IsLinearItoSDESolution (multiWienerFiltration (m ⊕ p)) (multiWienerCoord (κ := m ⊕ p))
      (multiWienerMeasure (m ⊕ p)) isFilteredPreBrownianReal_multiWienerCoord
      (fun _ ↦ closedLoopA A B C A_K B_K C_K) 0 0
      (additiveNoiseDiff (closedLoopB B B_K)) X₀
      (closedLoopWhiteNoiseSDE A B C A_K B_K C_K X₀) := by
  let P := multiWienerMeasure (m ⊕ p)
  let ℱ := multiWienerFiltration (m ⊕ p)
  have hW_cont : ∀ k : m ⊕ p, ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hA_bdd : ∀ T : ℝ≥0, ∀ i j : n ⊕ q,
      BddAbove ((fun _ : ℝ≥0 ↦ |closedLoopA A B C A_K B_K C_K i j|) '' Set.Icc 0 T) :=
    fun _ i j ↦ ⟨|closedLoopA A B C A_K B_K C_K i j|, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hC_bdd : ∀ T : ℝ≥0, ∀ _ : m ⊕ p, ∀ i j : n ⊕ q,
      BddAbove ((fun _ : ℝ≥0 ↦ |(0 : Matrix (n ⊕ q) (n ⊕ q) ℝ) i j|) '' Set.Icc 0 T) :=
    fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩
  have hb0 (i : n ⊕ q) : BrownianIntegrable ℱ P (fun s ω ↦
      ((0 : ℝ≥0 → MultiWienerSpace (m ⊕ p) → EuclideanSpace ℝ (n ⊕ q)) s ω).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const 0⟩
  have hσ (k : m ⊕ p) (i : n ⊕ q) : BrownianIntegrable ℱ P
      (fun s ω ↦ (additiveNoiseDiff (closedLoopB B B_K) k s ω).ofLp i) :=
    (brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  exact isLinearItoSDESolution_linearItoSDE isFilteredPreBrownianReal_multiWienerCoord
    hW_cont measurable_const hA_bdd hb0 (fun _ ↦ measurable_const) hC_bdd hσ hX₀_meas hX₀_lp

private lemma sum_vecMulVec_col {N M : Type*} [Fintype M] (B : Matrix N M ℝ) :
    (∑ k : M, Matrix.vecMulVec (fun i ↦ B i k) (fun i ↦ B i k)) = B * Bᵀ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma setIntegral_Ioc_coe_nnvolume_real (g : ℝ → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma hasDerivAt_ouCovariance {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (A : Matrix N N ℝ) (B : Matrix N M ℝ) (S₀ : Matrix N N ℝ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasDerivAt (Matrix.ouCovariance A B S₀)
      (A * Matrix.ouCovariance A B S₀ t + Matrix.ouCovariance A B S₀ t * Aᵀ + B * Bᵀ) t := by
  open scoped Matrix.Norms.L2Operator in
  have h1 := Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose A S₀ t
  have h2 := Matrix.hasDerivAt_continuousControllabilityGramian A B t
  have hgram : NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) =
      A * Matrix.continuousControllabilityGramian A B t +
        Matrix.continuousControllabilityGramian A B t * Aᵀ + B * Bᵀ := by
    rw [Matrix.mul_continuousControllabilityGramian_add_mul_transpose A B t]
    abel
  refine (h1.add h2).congr_deriv ?_
  rw [hgram, Matrix.ouCovariance_def, Matrix.mul_add, Matrix.add_mul]
  abel

private lemma hasDerivAt_exp_neg_smul_matrix {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (-(NormedSpace.exp ((-t) • A) * A)) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix N N ℝ) := .restrictScalars ℚ ℝ _
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A)))
      (NormedSpace.exp (t • (-A)) * (-A)) t :=
    hasDerivAt_exp_smul_const (-A) t
  have hfn : (fun s : ℝ ↦ NormedSpace.exp (s • (-A))) =
      fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
    funext s; rw [smul_neg, neg_smul]
  rw [hfn] at hexp
  refine hexp.congr_deriv ?_
  rw [smul_neg, neg_smul, Matrix.mul_neg]

private lemma hasDerivAt_exp_neg_smul_matrix' {N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix N N ℝ) (t : ℝ) :
    open scoped Matrix.Norms.L2Operator in
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (-(A * NormedSpace.exp ((-t) • A))) t := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix N N ℝ) := .restrictScalars ℚ ℝ _
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A)))
      ((-A) * NormedSpace.exp (t • (-A))) t :=
    hasDerivAt_exp_smul_const' (-A) t
  have hfn : (fun s : ℝ ↦ NormedSpace.exp (s • (-A))) =
      fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
    funext s; rw [smul_neg, neg_smul]
  rw [hfn] at hexp
  refine hexp.congr_deriv ?_
  rw [smul_neg, neg_smul, Matrix.neg_mul]

/-- **Additive-noise linear SDE covariance evolution**: any `IsLinearItoSDESolution` of
`dX_t = A₀ X_t dt + B₀ dW_t` driven by pairwise cross-orthogonal Brownian motions has state
second-moment matrix equal to `Matrix.ouCovariance A₀ B₀ (vecCrossMoment P X₀ X₀) t`. -/
theorem vecCrossMoment_additiveNoiseSDE_eq_ouCovariance
    {Ω N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : M → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : M, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A₀ : Matrix N N ℝ} {B₀ : Matrix N M ℝ}
    {X₀ : Ω → EuclideanSpace ℝ N} {X : ℝ≥0 → Ω → EuclideanSpace ℝ N}
    (hX : IsLinearItoSDESolution ℱ W P hW (fun _ ↦ A₀) 0 0 (additiveNoiseDiff B₀) X₀ X)
    (t : ℝ≥0) :
    vecCrossMoment P (X t) (X t) = Matrix.ouCovariance A₀ B₀ (vecCrossMoment P X₀ X₀) t := by
  classical
  let P_mat (s : ℝ≥0) : Matrix N N ℝ := vecCrossMoment P (X s) (X s)
  let S₀ : Matrix N N ℝ := vecCrossMoment P X₀ X₀
  have hP_int_eq (s : ℝ≥0) (i k : N) :
      P_mat s i k = S₀ i k + ∫ u in Set.Ioc 0 s,
        (A₀ * P_mat u + P_mat u * A₀ᵀ + B₀ * B₀ᵀ) i k ∂nnvolume := by
    have hv := hX.isVectorMultiItoProcess
    have hibp := hv.vecCrossMoment_sub_apply hW_cont hW_orth hv s i k
    have hint : ∫ u in Set.Ioc 0 s,
        (vecCrossMoment P (X u)
            (fun ω ↦ WithLp.toLp 2 (A₀ *ᵥ (X u ω).ofLp) +
              (0 : ℝ≥0 → Ω → EuclideanSpace ℝ N) u ω) i k
          + vecCrossMoment P
              (fun ω ↦ WithLp.toLp 2 (A₀ *ᵥ (X u ω).ofLp) +
                (0 : ℝ≥0 → Ω → EuclideanSpace ℝ N) u ω) (X u) i k
          + ∑ j : M, vecCrossMoment P
              (fun ω ↦ WithLp.toLp 2 ((0 : M → ℝ≥0 → Matrix N N ℝ) j u *ᵥ (X u ω).ofLp) +
                additiveNoiseDiff B₀ j u ω)
              (fun ω ↦ WithLp.toLp 2 ((0 : M → ℝ≥0 → Matrix N N ℝ) j u *ᵥ (X u ω).ofLp) +
                additiveNoiseDiff B₀ j u ω) i k) ∂nnvolume =
        ∫ u in Set.Ioc 0 s, (A₀ * P_mat u + P_mat u * A₀ᵀ + B₀ * B₀ᵀ) i k ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
      have h0z : (WithLp.toLp 2 (0 : N → ℝ) : EuclideanSpace ℝ N) = 0 := rfl
      simp only [Pi.zero_apply, add_zero, Matrix.zero_mulVec, h0z, zero_add]
      have hlp_u : MemLp (X u) 2 P := hX.memLp u
      have h1 : vecCrossMoment P (X u) (fun ω ↦ WithLp.toLp 2 (A₀ *ᵥ (X u ω).ofLp)) =
          P_mat u * A₀ᵀ := by
        have hm := vecCrossMoment_mulVec (1 : Matrix N N ℝ) A₀ hlp_u hlp_u
        simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.one_mul] using hm
      have h2 : vecCrossMoment P (fun ω ↦ WithLp.toLp 2 (A₀ *ᵥ (X u ω).ofLp)) (X u) =
          A₀ * P_mat u := by
        have hm := vecCrossMoment_mulVec A₀ (1 : Matrix N N ℝ) hlp_u hlp_u
        simpa only [Matrix.one_mulVec, WithLp.toLp_ofLp, Matrix.transpose_one, Matrix.mul_one]
          using hm
      have h3 (j : M) : vecCrossMoment P (additiveNoiseDiff B₀ j u) (additiveNoiseDiff B₀ j u) =
          Matrix.vecMulVec (fun i' ↦ B₀ i' j) (fun i' ↦ B₀ i' j) :=
        vecCrossMoment_const P _ _
      rw [congrFun (congrFun h1 i) k, congrFun (congrFun h2 i) k]
      simp_rw [fun j ↦ congrFun (congrFun (h3 j) i) k]
      rw [← Matrix.sum_apply, sum_vecMulVec_col B₀]
      simp only [Matrix.add_apply]
      ring
    have h : P_mat s i k - S₀ i k =
        ∫ u in Set.Ioc 0 s, (A₀ * P_mat u + P_mat u * A₀ᵀ + B₀ * B₀ᵀ) i k ∂nnvolume :=
      hibp.trans hint
    linarith
  have hP_pi_cont : Continuous (fun u : ℝ ↦ P_mat u.toNNReal) :=
    (hX.isVectorMultiItoProcess.continuous_vecCrossMoment hW_cont hW_orth
      hX.isVectorMultiItoProcess).comp continuous_real_toNNReal
  let G (u : ℝ) : Matrix N N ℝ :=
    A₀ * P_mat u.toNNReal + P_mat u.toNNReal * A₀ᵀ + B₀ * B₀ᵀ
  have hG_entry_cont (i k : N) : Continuous fun u : ℝ ↦ G u i k := by
    have hM : Continuous G :=
      ((continuous_const.matrix_mul hP_pi_cont).add
        (hP_pi_cont.matrix_mul continuous_const)).add continuous_const
    exact (continuous_apply k).comp ((continuous_apply i).comp hM)
  let F (u : ℝ) : Matrix N N ℝ :=
    Matrix.of fun i k ↦ S₀ i k + ∫ x in (0 : ℝ)..u, G x i k
  have hF_eq (u : ℝ) (hu : 0 ≤ u) : P_mat u.toNNReal = F u := by
    ext i k
    have hs := hP_int_eq u.toNNReal i k
    have hcoe : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu
    have hint_eq : ∫ r in Set.Ioc 0 u.toNNReal,
        (A₀ * P_mat r + P_mat r * A₀ᵀ + B₀ * B₀ᵀ) i k ∂nnvolume =
        ∫ x in (0 : ℝ)..u, G x i k := by
      have hs_rew (r : ℝ≥0) :
          (A₀ * P_mat r + P_mat r * A₀ᵀ + B₀ * B₀ᵀ) i k = G (r : ℝ) i k := by
        simp only [G, Real.toNNReal_coe]
      simp_rw [hs_rew]
      rw [setIntegral_Ioc_coe_nnvolume_real (fun x ↦ G x i k) u.toNNReal, hcoe]
    rw [hs, hint_eq]
    rfl
  open scoped Matrix.Norms.L2Operator in
  have hF_deriv (u : ℝ) : HasDerivAt F (G u) u := by
    have hcoord (i k : N) : HasDerivAt (fun r : ℝ ↦ F r i k) (G u i k) u := by
      have hint_d := intervalIntegral.integral_hasDerivAt_right
        ((hG_entry_cont i k).intervalIntegrable 0 u)
        ((hG_entry_cont i k).stronglyMeasurableAtFilter volume (𝓝 u))
        (hG_entry_cont i k).continuousAt
      simpa only [F, Matrix.of_apply, zero_add] using hint_d.const_add (S₀ i k)
    have hdecomp : F = fun r ↦ ∑ i : N, ∑ k : N, F r i k • Matrix.single i k (1 : ℝ) := by
      ext r i k
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    have hderiv_sum : HasDerivAt
        (fun r ↦ ∑ i : N, ∑ k : N, F r i k • Matrix.single i k (1 : ℝ))
        (∑ i : N, ∑ k : N, G u i k • Matrix.single i k (1 : ℝ)) u :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun k _ ↦
        (hcoord i k).smul_const (Matrix.single i k (1 : ℝ))
    have hG_decomp : (∑ i : N, ∑ k : N, G u i k • Matrix.single i k (1 : ℝ)) = G u := by
      ext i k
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single i (fun a _ ha ↦ by simp [ha])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      simp
    rwa [← hdecomp, hG_decomp] at hderiv_sum
  open scoped Matrix.Norms.L2Operator in
  let D (u : ℝ) : Matrix N N ℝ := F u - Matrix.ouCovariance A₀ B₀ S₀ u
  open scoped Matrix.Norms.L2Operator in
  let g (u : ℝ) : Matrix N N ℝ :=
    NormedSpace.exp ((-u) • A₀) * D u * NormedSpace.exp ((-u) • A₀ᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hg_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt g 0 u := by
    have hD_deriv : HasDerivAt D (A₀ * D u + D u * A₀ᵀ) u := by
      have hsub := (hF_deriv u).sub (hasDerivAt_ouCovariance A₀ B₀ S₀ u)
      refine hsub.congr_deriv ?_
      have hGu : G u = A₀ * F u + F u * A₀ᵀ + B₀ * B₀ᵀ := by
        dsimp only [G]; rw [hF_eq u hu.le]
      rw [hGu]
      dsimp only [D]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hg_d := ((hasDerivAt_exp_neg_smul_matrix A₀ u).mul hD_deriv).mul
      (hasDerivAt_exp_neg_smul_matrix' A₀ᵀ u)
    refine hg_d.congr_deriv ?_
    dsimp only [Pi.mul_apply]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    abel
  open scoped Matrix.Norms.L2Operator in
  have hg_cont : Continuous g := by
    let : NormedAlgebra ℚ (Matrix N N ℝ) := .restrictScalars ℚ ℝ _
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun u ↦ (hF_deriv u).continuousAt
    have hO_cont : Continuous (Matrix.ouCovariance A₀ B₀ S₀) :=
      continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_ouCovariance A₀ B₀ S₀ u).continuousAt
    have hexp1 : Continuous fun u : ℝ ↦ NormedSpace.exp ((-u) • A₀) :=
      NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
    have hexp2 : Continuous fun u : ℝ ↦ NormedSpace.exp ((-u) • A₀ᵀ) :=
      NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
    exact (hexp1.mul (hF_cont.sub hO_cont)).mul hexp2
  open scoped Matrix.Norms.L2Operator in
  have hgt_eq : g (t : ℝ) = g 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
      hg_cont.continuousOn (fun r hr ↦ hg_deriv r hr.1)
      ((continuous_const : Continuous fun _ : ℝ ↦ (0 : Matrix N N ℝ)).intervalIntegrable 0 t)
    simp only [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm)
  open scoped Matrix.Norms.L2Operator in
  have hg0 : g 0 = 0 := by
    have hF0 : F 0 = S₀ := by
      ext i k; simp [F]
    simp [g, D, hF0]
  open scoped Matrix.Norms.L2Operator in
  have hgt_zero : g (t : ℝ) = 0 := hgt_eq.trans hg0
  open scoped Matrix.Norms.L2Operator in
  have hD_zero : D (t : ℝ) = 0 := by
    have hcommL : Commute ((t : ℝ) • A₀) ((-(t : ℝ)) • A₀) :=
      ((Commute.refl A₀).smul_left _).smul_right _
    have hcommR : Commute ((-(t : ℝ)) • A₀ᵀ) ((t : ℝ) • A₀ᵀ) :=
      ((Commute.refl A₀ᵀ).smul_left _).smul_right _
    have hinvL : NormedSpace.exp ((t : ℝ) • A₀) * NormedSpace.exp ((-(t : ℝ)) • A₀) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcommL, ← add_smul, add_neg_cancel, zero_smul,
        NormedSpace.exp_zero]
    have hinvR : NormedSpace.exp ((-(t : ℝ)) • A₀ᵀ) * NormedSpace.exp ((t : ℝ) • A₀ᵀ) = 1 := by
      rw [← Matrix.exp_add_of_commute _ _ hcommR, ← add_smul, neg_add_cancel, zero_smul,
        NormedSpace.exp_zero]
    calc D (t : ℝ)
        = (NormedSpace.exp ((t : ℝ) • A₀) * NormedSpace.exp ((-(t : ℝ)) • A₀)) *
            D (t : ℝ) * (NormedSpace.exp ((-(t : ℝ)) • A₀ᵀ) *
              NormedSpace.exp ((t : ℝ) • A₀ᵀ)) := by
          rw [hinvL, hinvR, Matrix.one_mul, Matrix.mul_one]
      _ = NormedSpace.exp ((t : ℝ) • A₀) * g (t : ℝ) * NormedSpace.exp ((t : ℝ) • A₀ᵀ) := by
          dsimp only [g]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hgt_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hFt := sub_eq_zero.mp hD_zero
  calc vecCrossMoment P (X t) (X t)
      = P_mat (t : ℝ).toNNReal := by simp [P_mat]
    _ = F (t : ℝ) := hF_eq (t : ℝ) t.coe_nonneg
    _ = Matrix.ouCovariance A₀ B₀ S₀ (t : ℝ) := hFt

end ClosedLoopSDE

/-! ### 2. Instantaneous Expected Cost and Cesàro Limit -/

section CesaroLQG

private lemma quadForm_closedLoopC_eq {n q m p : Type*} [Fintype n] [Fintype q]
    [Fintype m] [Fintype p] (C : Matrix p n ℝ) (C_K : Matrix m q ℝ) (X : EuclideanSpace ℝ (n ⊕ q)) :
    (X.ofLp ⬝ᵥ (((closedLoopC C C_K)ᵀ * closedLoopC C C_K) *ᵥ X.ofLp)) =
      (C *ᵥ (fun i ↦ X.ofLp (Sum.inl i))) ⬝ᵥ (C *ᵥ (fun i ↦ X.ofLp (Sum.inl i))) +
        (C_K *ᵥ (fun j ↦ X.ofLp (Sum.inr j))) ⬝ᵥ (C_K *ᵥ (fun j ↦ X.ofLp (Sum.inr j))) := by
  have hCcl : closedLoopC C C_K *ᵥ X.ofLp =
      Sum.elim (C *ᵥ fun i ↦ X.ofLp (Sum.inl i)) (C_K *ᵥ fun j ↦ X.ofLp (Sum.inr j)) := by
    ext (i | j) <;>
      simp [closedLoopC_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  calc X.ofLp ⬝ᵥ (((closedLoopC C C_K)ᵀ * closedLoopC C C_K) *ᵥ X.ofLp)
      = X.ofLp ⬝ᵥ ((closedLoopC C C_K)ᵀ *ᵥ (closedLoopC C C_K *ᵥ X.ofLp)) := by
        rw [Matrix.mulVec_mulVec]
    _ = (closedLoopC C C_K *ᵥ X.ofLp) ⬝ᵥ (closedLoopC C C_K *ᵥ X.ofLp) := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = _ := by
        rw [hCcl]
        simp [dotProduct, Fintype.sum_sum_type]

private lemma quadForm_abs_le_frob_mul_normSq {N : Type*} [Fintype N]
    (Q : Matrix N N ℝ) (v : EuclideanSpace ℝ N) :
    ‖v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)‖ ≤ Real.sqrt (∑ i : N, ∑ j : N, (Q i j) ^ 2) * ‖v‖ ^ 2 := by
  let w : EuclideanSpace ℝ N := WithLp.toLp 2 (Q *ᵥ v.ofLp)
  let S : ℝ := ∑ i : N, ∑ j : N, (Q i j) ^ 2
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs : |v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)| ≤ ‖v‖ * ‖w‖ := by
    have hinner : v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) = @inner ℝ (EuclideanSpace ℝ N) _ w v := by
      simp [PiLp.inner_apply, dotProduct, w, mul_comm]
    rw [hinner]
    simpa [mul_comm] using abs_real_inner_le_norm w v
  have hw_sq : ‖w‖ ^ 2 ≤ S * ‖v‖ ^ 2 := by
    have hv : ∑ j : N, (v.ofLp j) ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hw : ‖w‖ ^ 2 = ∑ i : N, ((Q *ᵥ v.ofLp) i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [w]
    rw [hw, ← hv]
    calc ∑ i : N, ((Q *ᵥ v.ofLp) i) ^ 2
        = ∑ i : N, (∑ j : N, Q i j * v.ofLp j) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ i : N, (∑ j : N, (Q i j) ^ 2) * ∑ j : N, (v.ofLp j) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Q i) v.ofLp
      _ = S * ∑ j : N, (v.ofLp j) ^ 2 := by rw [← Finset.sum_mul]
  have hw_le : ‖w‖ ≤ Real.sqrt S * ‖v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w)]
    refine (Real.sqrt_le_sqrt hw_sq).trans_eq ?_
    rw [Real.sqrt_mul hS_nn, Real.sqrt_sq (norm_nonneg v)]
  calc ‖v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)‖
      = |v.ofLp ⬝ᵥ (Q *ᵥ v.ofLp)| := Real.norm_eq_abs _
    _ ≤ ‖v‖ * ‖w‖ := hcs
    _ ≤ ‖v‖ * (Real.sqrt S * ‖v‖) := mul_le_mul_of_nonneg_left hw_le (norm_nonneg v)
    _ = Real.sqrt S * ‖v‖ ^ 2 := by ring

private lemma tendsto_cesaro_of_continuousOn_of_tendsto {f : ℝ → ℝ} {L : ℝ}
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf_lim : Tendsto f atTop (𝓝 L)) :
    Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε / 2) (by linarith)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hint_const : IntegrableOn (fun t ↦ f t - L) (Set.Icc 0 M) volume :=
    ((hf_cont.mono Set.Icc_subset_Ici_self).sub continuousOn_const).integrableOn_compact
      isCompact_Icc
  let C₀ : ℝ := ∫ t in Set.Icc (0 : ℝ) M, |f t - L|
  have hC₀_nn : 0 ≤ C₀ := integral_nonneg fun _ ↦ abs_nonneg _
  let T₀ : ℝ := max (M + 1) (2 * C₀ / ε + 1)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := by
    have : 1 ≤ T₀ := le_trans (by linarith) (le_max_left _ _)
    linarith
  have hMT : M ≤ T := by
    have : M + 1 ≤ T := (le_max_left _ _).trans hT
    linarith
  have hf_ii : IntervalIntegrable f volume 0 T :=
    (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hT_pos.le
  have hsub_ii : IntervalIntegrable (fun t ↦ f t - L) volume 0 T :=
    hf_ii.sub intervalIntegrable_const
  have hdist : dist (T⁻¹ * ∫ t in (0 : ℝ)..T, f t) L =
      |T⁻¹ * ∫ t in (0 : ℝ)..T, (f t - L)| := by
    rw [Real.dist_eq, intervalIntegral.integral_sub hf_ii intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hT_pos.ne']
  rw [hdist, abs_mul, abs_of_pos (inv_pos.mpr hT_pos)]
  have hM_mem : M ∈ Set.uIcc 0 T :=
    ⟨(min_le_left 0 T).trans hM_nn, hMT.trans (le_max_right 0 T)⟩
  have hsplit : ∫ t in (0 : ℝ)..T, (f t - L) =
      (∫ t in (0 : ℝ)..M, (f t - L)) + ∫ t in M..T, (f t - L) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hsub_ii.mono_set (Set.uIcc_subset_uIcc_left hM_mem))
      (hsub_ii.mono_set (Set.uIcc_subset_uIcc_right hM_mem))).symm
  have hpart1 : |∫ t in (0 : ℝ)..M, (f t - L)| ≤ C₀ := by
    rw [intervalIntegral.integral_of_le hM_nn]
    calc ‖∫ t in Set.Ioc 0 M, (f t - L)‖
        ≤ ∫ t in Set.Ioc 0 M, ‖f t - L‖ := norm_integral_le_integral_norm _
      _ = C₀ := by
          rw [integral_Ioc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
          rfl
  have hpart2 : |∫ t in M..T, (f t - L)| ≤ (ε / 2) * (T - M) := by
    rw [intervalIntegral.integral_of_le hMT]
    calc ‖∫ t in Set.Ioc M T, (f t - L)‖
        ≤ ∫ t in Set.Ioc M T, ‖f t - L‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _t in Set.Ioc M T, (ε / 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have hM₀t : M₀ ≤ t := (le_max_left M₀ 0).trans ht.1.le
          exact (hM₀ t hM₀t).le
      _ = (ε / 2) * (T - M) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hMT), mul_comm]
  have hbound : T⁻¹ * |∫ t in (0 : ℝ)..T, (f t - L)| ≤ T⁻¹ * C₀ + (ε / 2) * ((T - M) / T) := by
    calc T⁻¹ * |∫ t in (0 : ℝ)..T, (f t - L)|
        ≤ T⁻¹ * (|∫ t in (0 : ℝ)..M, (f t - L)| + |∫ t in M..T, (f t - L)|) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (inv_pos.mpr hT_pos).le
      _ ≤ T⁻¹ * (C₀ + (ε / 2) * (T - M)) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (inv_pos.mpr hT_pos).le
      _ = T⁻¹ * C₀ + (ε / 2) * ((T - M) / T) := by ring
  have h1 : T⁻¹ * C₀ < ε / 2 := by
    have hT_big : 2 * C₀ / ε < T := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hT)
    rw [inv_mul_eq_div, div_lt_iff₀ hT_pos]
    have hmul := mul_lt_mul_of_pos_left hT_big (half_pos hε)
    have hsimp : (ε / 2) * (2 * C₀ / ε) = C₀ := by field_simp
    linarith
  have h2 : (ε / 2) * ((T - M) / T) ≤ ε / 2 := by
    refine mul_le_of_le_one_right (half_pos hε).le ?_
    rw [div_le_one hT_pos]
    linarith
  linarith

/-- Finite-horizon time-averaged expected LQG cost equals the Cesàro average of
`tr((C_clᵀ C_cl) ouCovariance A_cl B_cl S₀ t)`, converging as `T → +∞` to
`tr((C_clᵀ C_cl) infiniteControllabilityGramian A_cl B_cl)`. -/
theorem tendsto_timeAverage_lqgCost_eq_trace_gramian
    {Ω n q m p : Type*} [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype m] [Fintype p]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : (m ⊕ p) → ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hW : ∀ k : m ⊕ p, IsFilteredPreBrownianReal ℱ (W k) P}
    (hW_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    {X₀ : Ω → EuclideanSpace ℝ (n ⊕ q)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (n ⊕ q)}
    (hX : IsLinearItoSDESolution ℱ W P hW
      (fun _ ↦ closedLoopA A B C A_K B_K C_K) 0 0
      (additiveNoiseDiff (closedLoopB B B_K)) X₀ X) :
    let A_cl := closedLoopA A B C A_K B_K C_K
    let B_cl := closedLoopB B B_K
    let C_cl := closedLoopC C C_K
    let S₀ := vecCrossMoment P X₀ X₀
    (∀ T : ℝ, 0 < T →
      T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
        ((C *ᵥ lqgPlantState X t.toNNReal ω) ⬝ᵥ
            (C *ᵥ lqgPlantState X t.toNNReal ω) +
          (C_K *ᵥ lqgCtrlState X t.toNNReal ω) ⬝ᵥ
            (C_K *ᵥ lqgCtrlState X t.toNNReal ω))) ∂P =
        T⁻¹ * ∫ t in (0 : ℝ)..T,
          ((C_clᵀ * C_cl) * Matrix.ouCovariance A_cl B_cl S₀ t).trace) ∧
      Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
        ((C *ᵥ lqgPlantState X t.toNNReal ω) ⬝ᵥ
            (C *ᵥ lqgPlantState X t.toNNReal ω) +
          (C_K *ᵥ lqgCtrlState X t.toNNReal ω) ⬝ᵥ
            (C_K *ᵥ lqgCtrlState X t.toNNReal ω))) ∂P)
        atTop (𝓝 (((C_clᵀ * C_cl) * Matrix.infiniteControllabilityGramian A_cl B_cl).trace)) := by
  intro A_cl B_cl C_cl S₀
  let Q : Matrix (n ⊕ q) (n ⊕ q) ℝ := C_clᵀ * C_cl
  let g (s : ℝ≥0) (ω : Ω) : ℝ := (X s ω).ofLp ⬝ᵥ (Q *ᵥ (X s ω).ofLp)
  have hquad (s : ℝ≥0) (ω : Ω) :
      (C *ᵥ lqgPlantState X s ω) ⬝ᵥ (C *ᵥ lqgPlantState X s ω) +
        (C_K *ᵥ lqgCtrlState X s ω) ⬝ᵥ (C_K *ᵥ lqgCtrlState X s ω) = g s ω :=
    (quadForm_closedLoopC_eq C C_K (X s ω)).symm
  have hcov (s : ℝ≥0) : ∫ ω, g s ω ∂P = (Q * Matrix.ouCovariance A_cl B_cl S₀ s).trace := by
    rw [integral_dotProduct_mulVec_eq_trace_vecCrossMoment Q (hX.memLp s),
      vecCrossMoment_additiveNoiseSDE_eq_ouCovariance hW_cont hW_orth hX s]
  have hfinite (T : ℝ) (hT : 0 < T) :
      T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T, g t.toNNReal ω) ∂P =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (Q * Matrix.ouCovariance A_cl B_cl S₀ t).trace := by
    congr 1
    let T_nn : ℝ≥0 := T.toNNReal
    have hT_coe : (T_nn : ℝ) = T := Real.coe_toNNReal T hT.le
    have hX_tm := hX.memLp_timeMeasure hW_cont T_nn
    have hX_sq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖X p.1 p.2‖ ^ 2) ((timeMeasure T_nn).prod P) :=
      (memLp_two_iff_integrable_sq_norm hX_tm.aestronglyMeasurable).mp hX_tm
    have hg_meas : AEStronglyMeasurable (Function.uncurry g) ((timeMeasure T_nn).prod P) := by
      have hsm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2).ofLp) := by
        have hpred := hX.isStronglyPredictable.mono ℱ.predictable_le_prod
        exact ((PiLp.continuous_ofLp 2 fun _ : n ⊕ q ↦ ℝ).comp_stronglyMeasurable hpred)
      have hq : Continuous (fun v : n ⊕ q → ℝ ↦ v ⬝ᵥ (Q *ᵥ v)) :=
        continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
      exact (hq.comp_stronglyMeasurable hsm).aestronglyMeasurable
    have hg_int : Integrable (Function.uncurry g) ((timeMeasure T_nn).prod P) := by
      let K_Q : ℝ := Real.sqrt (∑ i, ∑ j, (Q i j) ^ 2)
      refine (hX_sq.const_mul K_Q).mono hg_meas (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
      exact quadForm_abs_le_frob_mul_normSq Q (X p.1 p.2)
    have hfub : ∫ ω, (∫ s in Set.Ioc 0 T_nn, g s ω ∂nnvolume) ∂P =
        ∫ s in Set.Ioc 0 T_nn, (∫ ω, g s ω ∂P) ∂nnvolume := by
      rw [← timeMeasure_eq_nnvolume_restrict]
      exact (integral_prod_symm (Function.uncurry g) hg_int).symm.trans
        (integral_prod (Function.uncurry g) hg_int)
    have hlhs : ∫ ω, (∫ s in Set.Ioc 0 T_nn, g s ω ∂nnvolume) ∂P =
        ∫ ω, (∫ t in (0 : ℝ)..T, g t.toNNReal ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hX.ae_continuous] with ω _
      have heq_t : (fun s : ℝ≥0 ↦ g s ω) = fun s : ℝ≥0 ↦ g (s : ℝ).toNNReal ω :=
        funext fun s ↦ by simp
      rw [heq_t, setIntegral_Ioc_coe_nnvolume_real (fun t ↦ g t.toNNReal ω) T_nn, hT_coe]
    have hrhs : ∫ s in Set.Ioc 0 T_nn, (∫ ω, g s ω ∂P) ∂nnvolume =
        ∫ t in (0 : ℝ)..T, (Q * Matrix.ouCovariance A_cl B_cl S₀ t).trace := by
      have heq_s : (fun s : ℝ≥0 ↦ ∫ ω, g s ω ∂P) =
          fun s : ℝ≥0 ↦ (Q * Matrix.ouCovariance A_cl B_cl S₀ (s : ℝ)).trace :=
        funext hcov
      rw [heq_s, setIntegral_Ioc_coe_nnvolume_real
        (fun t ↦ (Q * Matrix.ouCovariance A_cl B_cl S₀ t).trace) T_nn, hT_coe]
    rw [← hlhs, hfub, hrhs]
  have hfinite' (T : ℝ) (hT : 0 < T) :
      T⁻¹ * ∫ ω, (∫ t in (0 : ℝ)..T,
        ((C *ᵥ lqgPlantState X t.toNNReal ω) ⬝ᵥ (C *ᵥ lqgPlantState X t.toNNReal ω) +
          (C_K *ᵥ lqgCtrlState X t.toNNReal ω) ⬝ᵥ (C_K *ᵥ lqgCtrlState X t.toNNReal ω))) ∂P =
        T⁻¹ * ∫ t in (0 : ℝ)..T, (Q * Matrix.ouCovariance A_cl B_cl S₀ t).trace := by
    simp_rw [hquad]
    exact hfinite T hT
  refine ⟨hfinite', ?_⟩
  let φ (t : ℝ) : ℝ := (Q * Matrix.ouCovariance A_cl B_cl S₀ t).trace
  have hφ_cont : Continuous φ := by
    open scoped Matrix.Norms.L2Operator in
    have hO_cont : Continuous (Matrix.ouCovariance A_cl B_cl S₀) :=
      continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_ouCovariance A_cl B_cl S₀ t).continuousAt
    have htr_cont : Continuous (fun M : Matrix (n ⊕ q) (n ⊕ q) ℝ ↦ (Q * M).trace) := by
      open scoped Matrix.Norms.L2Operator in
      have heq : (fun M : Matrix (n ⊕ q) (n ⊕ q) ℝ ↦ (Q * M).trace) =
          fun M ↦ ∑ i, ∑ j, Q i j * M j i := by
        ext M; simp [Matrix.trace, Matrix.mul_apply]
      have hcoord (i j : n ⊕ q) : Continuous (fun M : Matrix (n ⊕ q) (n ⊕ q) ℝ ↦ M j i) := by
        open scoped Matrix.Norms.L2Operator in
        refine Metric.continuous_iff.mpr fun M ε hε ↦ ⟨ε, hε, fun N hN ↦ ?_⟩
        rw [dist_eq_norm] at hN
        have hle : dist (N j i) (M j i) ≤ ‖N - M‖ := by
          simpa only [Real.dist_eq, Real.norm_eq_abs, Matrix.sub_apply] using
            Matrix.norm_apply_le_l2_opNorm (N - M) j i
        exact hle.trans_lt hN
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (hcoord i j)
    exact htr_cont.comp hO_cont
  have hφ_lim :
      Tendsto φ atTop (𝓝 ((Q * Matrix.infiniteControllabilityGramian A_cl B_cl).trace)) := by
    have htr_pi : Continuous (fun M : Matrix (n ⊕ q) (n ⊕ q) ℝ ↦ (Q * M).trace) := by
      have heq : (fun M : Matrix (n ⊕ q) (n ⊕ q) ℝ ↦ (Q * M).trace) =
          fun M ↦ ∑ i, ∑ j, Q i j * M j i := by
        ext M; simp [Matrix.trace, Matrix.mul_apply]
      rw [heq]
      exact continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
    exact htr_pi.continuousAt.tendsto.comp (hstab.tendsto_ouCovariance B_cl S₀)
  have hces := tendsto_cesaro_of_continuousOn_of_tendsto hφ_cont.continuousOn hφ_lim
  refine hces.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (hfinite' T hT).symm

end CesaroLQG

end Papers.arxiv_2211_16291
