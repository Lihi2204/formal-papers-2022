module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Thi Khanh Hien, Dimitri Papadimitriou,
   "Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling constraints",
   arXiv:2201.07657, https://arxiv.org/abs/2201.07657. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07657.ClusterAndBoundedness

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Multiblock ADMM: Assumption 2 and Iteration Complexity

Residual bounds and $O(1 / \varepsilon^2)$ iteration complexity to an $\varepsilon$-stationary
point from Le Thi Khanh Hien and Dimitri Papadimitriou, *Multiblock ADMM for nonsmooth nonconvex
optimization with nonlinear coupling constraints* (`arXiv:2201.07657`, Section 3.2). Global
convergence under the Kurdyka--Łojasiewicz property is formalized in
`Papers.arxiv_2201_07657.GlobalConvergence`.

## Main declarations

- `Papers.arxiv_2201_07657.AssumptionU`: Assumption 2 (`assump:u_i`, eqs. (`assume:partial`) and
  (`eq:l1`)) giving block-wise limiting subdifferential sum rules and subgradient closeness.
- `Papers.arxiv_2201_07657.prop_iteration_complexity`: Proposition 5
  (`prop:iteration_complexity`, eqs. (`R_i_rate`) and (`min_rate`)) bounding the primal, dual, and
  feasibility residuals and the minimum squared iterate step over `Finset.Icc 1 (K - 1)`.
- `Papers.arxiv_2201_07657.eps_stationary_complexity`: $O(1 / \varepsilon^2)$ iteration
  complexity corollary (`mADMM.tex:739-742`) for `Problem.IsEpsStationary`.

## Source correspondence

- `mADMM.tex`: Assumption 2 (`assump:u_i`, (30)–(31)),
  Proposition 5 (`prop:iteration_complexity`, (32)–(33)), and lines 739–742.

## Formalization Notes

- In Proposition 5 (`mADMM.tex:720`), `‖Δω^{k+1}‖ / β ≤ ‖B^* Δω^{k+1}‖ / (β σ_B)` uses `σ_B` in
  place of `√σ_B` under `(A3)` (`σ_B = λ_min(B B^*) > 0`); we state the exact factor
  `1 / (β * √σ_B)` valid for all `σ_B > 0`.
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

/-! ### Assumption 2: Block Subdifferential Sum Rules and Subgradient Closeness -/

/-- Assumption 2 (`assump:u_i`, eqs. (`assume:partial`) and (`eq:l1`)): block-wise limiting
subdifferential sum rules for `u_i(·, z) + g_i` and `f + g_i`, together with subgradient closeness
between `∂_{x_i} u_i(x_i^{k+1}, x^{k,i-1}, y^k, ω^k)` and `∂_{x_i} φ_β(x^{k+1}, y^k, ω^k)`. -/
structure AssumptionU {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β : ℝ)
    (u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ)
    (LBar : Fin m → ℝ)
    (x : ℕ → PiLp 2 E) (y : ℕ → Y) (ω : ℕ → W) : Prop where
  /-- Nonnegativity of the subgradient closeness constants `LBar i ≥ 0`. -/
  LBar_nonneg : ∀ i : Fin m, 0 ≤ LBar i
  /-- Sum rule `∂_{x_i}(u_i(x_i, z) + g_i(x_i)) = ∂_{x_i} u_i(x_i, z) + ∂ g_i(x_i)` for
  `x_i ∈ dom(g_i)` (`assume:partial`, first identity). -/
  sum_rule_u : ∀ (i : Fin m) (z : PiLp 2 E × Y × W) (xi : E i),
    P.g i xi ≠ ⊤ →
    VariationalAnalysis.limitingSubdiff (fun w : E i ↦ (u i w z : EReal) + P.g i w) xi =
      {ζ : E i →L[ℝ] ℝ |
        ∃ S ∈ VariationalAnalysis.limitingSubdiff (fun w : E i ↦ (u i w z : EReal)) xi,
        ∃ T ∈ VariationalAnalysis.limitingSubdiff (P.g i) xi,
        ζ = S + T}
  /-- Sum rule `∂_{x_i}(f(x) + g_i(x_i)) = ∂_{x_i} f(x) + ∂ g_i(x_i)` for `x_i ∈ dom(g_i)`
  (`assume:partial`, second identity). -/
  sum_rule_fg : ∀ (i : Fin m) (x' : PiLp 2 E),
    P.g i (x'.ofLp i) ≠ ⊤ →
    blockLimitingSubdiff (fun x'' : PiLp 2 E ↦ (P.f x'' : EReal) + P.g i (x''.ofLp i)) i x' =
      {ζ : E i →L[ℝ] ℝ |
        ∃ S ∈ blockLimitingSubdiff (fun x'' : PiLp 2 E ↦ (P.f x'' : EReal)) i x',
        ∃ T ∈ VariationalAnalysis.limitingSubdiff (P.g i) (x'.ofLp i),
        ζ = S + T}
  /-- Subgradient closeness (`eq:l1`): every `S_i^k ∈ ∂_{x_i} u_i(x_i^{k+1}, x^{k,i-1}, y^k, ω^k)`
  is within `LBar i * ‖x^{k+1} - x^{k,i-1}‖` of some
  `S̄_i^k ∈ ∂_{x_i} φ_β(x^{k+1}, y^k, ω^k)`. -/
  subgrad_close : ∀ (k : ℕ) (i : Fin m) (S : E i →L[ℝ] ℝ),
    S ∈ VariationalAnalysis.limitingSubdiff
      (fun w : E i ↦ (u i w (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) : EReal))
      ((x (k + 1)).ofLp i) →
    ∃ SBar ∈ blockLimitingSubdiff
      (fun x' : PiLp 2 E ↦ (P.smoothLag β x' (y k) (ω k) : EReal)) i (x (k + 1)),
      ‖S - SBar‖ ≤ LBar i * ‖x (k + 1) - cyclicPoint (x k) (x (k + 1)) (i : ℕ)‖

section

variable {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  {P : Problem m E Y W} {β L_h σ_B ν μ_B δTilde : ℝ}
  {u : ∀ i : Fin m, E i → PiLp 2 E × Y × W → ℝ}
  {η : Fin m → PiLp 2 E × Y × W → ℝ → ℝ}
  {D : ∀ i : Fin m, E i → E i → ℝ}
  {underlineEta LBar : Fin m → ℝ}
  {x : ℕ → PiLp 2 E} {y : ℕ → Y} {ω : ℕ → W}

/-! ### Private Smooth Calculus and Bound Helpers -/

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  nlinarith [mul_nonneg (sub_pos.2 hlt).le (by linarith : 0 ≤ a + b)]

private noncomputable def singleBlockCLM (i : Fin m) : E i →L[ℝ] PiLp 2 E :=
  (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin m ↦
      if h : j = i then h ▸ ContinuousLinearMap.id ℝ (E i) else 0)

omit [∀ i, CompleteSpace (E i)] in
private lemma singleBlockCLM_apply (i : Fin m) (dxi : E i) :
    @singleBlockCLM m E _ _ i dxi = blockUpdate (0 : PiLp 2 E) i dxi := by
  ext j; by_cases h : j = i
  · subst h; simp [singleBlockCLM, blockUpdate_def]
  · simp [singleBlockCLM, blockUpdate_def, h]

omit [∀ i, CompleteSpace (E i)] in
private lemma norm_singleBlockCLM_le (E : Fin m → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (i : Fin m) :
    ‖@singleBlockCLM m E _ _ i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun dxi ↦ ?_
  rw [singleBlockCLM_apply, one_mul]
  simpa using (norm_blockUpdate_sub_self (0 : PiLp 2 E) i dxi).le

omit [∀ i, CompleteSpace (E i)] in
private lemma hasFDerivAt_blockUpdate (x' : PiLp 2 E) (i : Fin m) (xi : E i) :
    HasFDerivAt (blockUpdate x' i) (@singleBlockCLM m E _ _ i) xi := by
  have heq : blockUpdate x' i =
      (fun _ : E i ↦ blockUpdate x' i 0) + (@singleBlockCLM m E _ _ i : E i → PiLp 2 E) := by
    ext w j; simp only [Pi.add_apply, singleBlockCLM_apply]
    by_cases h : j = i
    · subst h; simp [blockUpdate_def]
    · simp [blockUpdate_def, h]
  rw [heq]
  simpa using (hasFDerivAt_const (blockUpdate x' i 0) xi).add
    (@singleBlockCLM m E _ _ i).hasFDerivAt

omit [∀ i, CompleteSpace (E i)] in
private lemma contDiff_blockUpdate (x' : PiLp 2 E) (i : Fin m) :
    ContDiff ℝ 1 (blockUpdate x' i) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun w ↦ (hasFDerivAt_blockUpdate x' i w).differentiableAt, ?_⟩
  have hf : fderiv ℝ (blockUpdate x' i) = fun _ ↦ @singleBlockCLM m E _ _ i := by
    ext w dxi; rw [(hasFDerivAt_blockUpdate x' i w).fderiv]
  rw [hf]; exact continuous_const

private lemma hasFDerivAt_blockSmoothLag_rem (hA : StandingAssumptions P L_h σ_B ν)
    (β : ℝ) (x' : PiLp 2 E) (y' : Y) (ω' : W) (i : Fin m) :
    ContDiff ℝ 1 (fun xi : E i ↦
      P.h y' + ⟪ω', P.φ (blockUpdate x' i xi) + P.B y'⟫_ℝ +
        (β / 2) * ‖P.φ (blockUpdate x' i xi) + P.B y'‖ ^ 2) ∧
    fderiv ℝ (fun xi : E i ↦
      P.h y' + ⟪ω', P.φ (blockUpdate x' i xi) + P.B y'⟫_ℝ +
        (β / 2) * ‖P.φ (blockUpdate x' i xi) + P.B y'‖ ^ 2) (x'.ofLp i) =
      innerSL ℝ (P.partialPhiAdj i x' (ω' + β • (P.φ x' + P.B y'))) := by
  let r : E i → W := fun xi ↦ P.φ (blockUpdate x' i xi) + P.B y'
  have hr_cd : ContDiff ℝ 1 r :=
    (hA.φ_contDiff.comp (contDiff_blockUpdate x' i)).add contDiff_const
  have hcd : ContDiff ℝ 1 (fun xi : E i ↦
      P.h y' + ⟪ω', r xi⟫_ℝ + (β / 2) * ‖r xi‖ ^ 2) :=
    (contDiff_const.add (contDiff_const.inner (𝕜 := ℝ) hr_cd)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top |>.comp hr_cd))
  let Dφ : E i →L[ℝ] W := fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate x' i xi)) (x'.ofLp i)
  have hDφ : Dφ = (fderiv ℝ P.φ (blockUpdate x' i (x'.ofLp i))).comp
      (@singleBlockCLM m E _ _ i) :=
    (((hA.φ_contDiff.differentiable one_ne_zero
      (blockUpdate x' i (x'.ofLp i))).hasFDerivAt.comp (x'.ofLp i)
      (hasFDerivAt_blockUpdate x' i (x'.ofLp i)))).fderiv
  have hr_fd : HasFDerivAt r Dφ (x'.ofLp i) := by
    convert ((hA.φ_contDiff.differentiable one_ne_zero
      (blockUpdate x' i (x'.ofLp i))).hasFDerivAt.comp (x'.ofLp i)
      (hasFDerivAt_blockUpdate x' i (x'.ofLp i))).add
      (hasFDerivAt_const (P.B y') (x'.ofLp i)) using 1
    · ext xi; rfl
    · rw [add_zero, hDφ]
  have hr0 : r (x'.ofLp i) = P.φ x' + P.B y' := by simp [r]
  have hbil_fd : HasFDerivAt (fun xi : E i ↦ ⟪ω', r xi⟫_ℝ)
      ((innerSL ℝ ω').comp Dφ) (x'.ofLp i) := by
    convert (hasFDerivAt_const ω' (x'.ofLp i)).inner (𝕜 := ℝ) hr_fd using 1
    ext dxi; simp [fderivInnerCLM_apply]
  have hnsq_fd : HasFDerivAt (fun xi : E i ↦ ‖r xi‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (P.φ x' + P.B y')).comp Dφ)) (x'.ofLp i) := by
    convert hr_fd.inner (𝕜 := ℝ) hr_fd using 1
    · ext xi; exact (real_inner_self_eq_norm_sq (r xi)).symm
    · ext dxi
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply, hr0, real_inner_comm (Dφ dxi)]
      ring
  have htot : HasFDerivAt (fun xi : E i ↦ P.h y' + ⟪ω', r xi⟫_ℝ + (β / 2) * ‖r xi‖ ^ 2)
      ((0 + (innerSL ℝ ω').comp Dφ) +
        (β / 2) • ((2 : ℝ) • ((innerSL ℝ (P.φ x' + P.B y')).comp Dφ))) (x'.ofLp i) :=
    ((hasFDerivAt_const (P.h y') (x'.ofLp i)).add hbil_fd).add (hnsq_fd.const_smul (β / 2))
  refine ⟨hcd, ?_⟩
  rw [htot.fderiv]
  ext dxi
  simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, Problem.partialPhiAdj_def,
    ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  ring

private lemma blockLimitingSubdiff_objectiveF_eq
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) (i : Fin m) :
    blockLimitingSubdiff P.objectiveF i (x k) =
      blockLimitingSubdiff (fun x' : PiLp 2 E ↦ (P.f x' : EReal) + P.g i (x'.ofLp i)) i (x k) := by
  rw [blockLimitingSubdiff_def, blockLimitingSubdiff_def]
  have hfun : (fun xi : E i ↦ P.objectiveF (blockUpdate (x k) i xi)) =
      fun xi : E i ↦
        ((P.f (blockUpdate (x k) i xi) : EReal) + P.g i xi) +
          ((∑ j ∈ Finset.univ.erase i, (P.g j ((x k).ofLp j)).toReal : ℝ) : EReal) := by
    ext xi
    rw [Problem.objectiveF_def, Problem.sepG_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i), blockUpdate_ofLp_same,
      ereal_coe_finset_sum]
    have herase : ∑ j ∈ Finset.univ.erase i, P.g j ((blockUpdate (x k) i xi).ofLp j) =
        ∑ j ∈ Finset.univ.erase i, ((P.g j ((x k).ofLp j)).toReal : EReal) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [blockUpdate_ofLp_ne (x k) (Finset.mem_erase.1 hj).1 xi]
        exact (EReal.coe_toReal (T.x_dom k j hk) (hA.g_ne_bot j ((x k).ofLp j))).symm
    rw [herase]; ac_rfl
  rw [hfun]
  ext ζ
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
    fderiv_const_apply, sub_zero]
  simp

private lemma exists_opNorm_partialPhiAdj_bound [∀ i, FiniteDimensional ℝ (E i)]
    (hA : StandingAssumptions P L_h σ_B ν)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k))) :
    ∃ M_φ > (0 : ℝ), ∀ (k : ℕ) (i : Fin m), ‖P.partialPhiAdj i (x k)‖ ≤ M_φ := by
  have : FiniteDimensional ℝ (PiLp 2 E) :=
    Module.Finite.equiv (PiLp.continuousLinearEquiv 2 ℝ E).symm.toLinearEquiv
  have hBx : Bornology.IsBounded (Set.range x) := by
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_ball ((0 : PiLp 2 E), (0 : Y)) |>.1 hBounded
    rw [Metric.isBounded_iff_subset_ball (0 : PiLp 2 E)]
    refine ⟨max R 0 + 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hb := hR ⟨k, rfl⟩
    simp only [Metric.mem_ball, Prod.dist_eq, dist_zero_right, max_lt_iff] at hb ⊢
    exact hb.1.trans_le (by linarith [le_max_left R 0])
  have hcomp : IsCompact (closure (Set.range x)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hBx.closure
  have hcont : ContinuousOn (fun z : PiLp 2 E ↦ ‖fderiv ℝ P.φ z‖) (closure (Set.range x)) :=
    ((hA.φ_contDiff.continuous_fderiv one_ne_zero).norm).continuousOn
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨max B₀ 1, by positivity, fun k i ↦ ?_⟩
  have hfd_eq : fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate (x k) i xi)) ((x k).ofLp i) =
      (fderiv ℝ P.φ (x k)).comp (@singleBlockCLM m E _ _ i) := by
    have h1 := ((hA.φ_contDiff.differentiable one_ne_zero
      (blockUpdate (x k) i ((x k).ofLp i))).hasFDerivAt.comp ((x k).ofLp i)
      (hasFDerivAt_blockUpdate (x k) i ((x k).ofLp i))).fderiv
    rw [blockUpdate_self] at h1; exact h1
  calc ‖P.partialPhiAdj i (x k)‖
      = ‖(fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate (x k) i xi)) ((x k).ofLp i)).adjoint‖ := rfl
    _ = ‖fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate (x k) i xi)) ((x k).ofLp i)‖ :=
        LinearIsometryEquiv.norm_map _ _
    _ = ‖(fderiv ℝ P.φ (x k)).comp (@singleBlockCLM m E _ _ i)‖ := by rw [hfd_eq]
    _ ≤ ‖fderiv ℝ P.φ (x k)‖ * ‖@singleBlockCLM m E _ _ i‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ P.φ (x k)‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_singleBlockCLM_le E i)
          (norm_nonneg (fderiv ℝ P.φ (x k)))
    _ = ‖fderiv ℝ P.φ (x k)‖ := mul_one _
    _ ≤ B₀ := by
        have hmem := hB₀ (x k) (subset_closure ⟨k, rfl⟩)
        rwa [Real.norm_of_nonneg (norm_nonneg (fderiv ℝ P.φ (x k)))] at hmem
    _ ≤ max B₀ 1 := le_max_left B₀ 1

/-! ### Proposition 5: Residual Bounds and $O(1 / \varepsilon^2)$ Iteration Complexity -/

private lemma grad_y_res_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) (j : ℕ) :
    ‖gradient P.h (y (j + 1)) + P.B.adjoint (ω (j + 1))‖ ≤
      (2 * L_h) * ‖y (j + 1) - y j‖ := by
  have hadj : P.B.adjoint (ω (j + 1)) = -gradient P.h (y j) - L_h • (y (j + 1) - y j) := by
    rw [← sub_eq_zero]; convert ySurrogate_grad_eq_zero T j using 1; abel
  rw [hadj]
  calc ‖gradient P.h (y (j + 1)) + (-gradient P.h (y j) - L_h • (y (j + 1) - y j))‖
      = ‖(gradient P.h (y (j + 1)) - gradient P.h (y j)) - L_h • (y (j + 1) - y j)‖ := by
          congr 1; abel
    _ ≤ ‖gradient P.h (y (j + 1)) - gradient P.h (y j)‖ + ‖L_h • (y (j + 1) - y j)‖ :=
          norm_sub_le _ _
    _ ≤ L_h * ‖y (j + 1) - y j‖ + L_h * ‖y (j + 1) - y j‖ := by
          rw [norm_smul, Real.norm_of_nonneg hA.L_h_pos.le]; gcongr; exact hA.h_grad_lip _ _
    _ = (2 * L_h) * ‖y (j + 1) - y j‖ := by ring

private lemma block_subgrad_res_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    {M_φ : ℝ} (hMφ_nn : 0 ≤ M_φ)
    (hMφ : ∀ (k : ℕ) (i : Fin m), ‖P.partialPhiAdj i (x k)‖ ≤ M_φ)
    (j : ℕ) (i : Fin m) :
    ∃ χi : E i,
      innerSL ℝ χi ∈ blockLimitingSubdiff P.objectiveF i (x (j + 1)) ∧
      ‖χi + P.partialPhiAdj i (x (j + 1)) (ω (j + 1))‖ ≤
        LBar i * ‖x (j + 1) - x j‖ + β * M_φ * ‖P.B‖ * ‖y (j + 1) - y j‖ := by
  have hβ := T.β_pos
  let zj : PiLp 2 E × Y × W := (cyclicPoint (x j) (x (j + 1)) (i : ℕ), y j, ω j)
  let xiNext : E i := (x (j + 1)).ofLp i
  have hdom : P.g i xiNext ≠ ⊤ := T.x_dom (j + 1) i (Nat.le_add_left 1 j)
  have hbot : P.g i xiNext ≠ ⊥ := hA.g_ne_bot i xiNext
  have h0_mem : (0 : E i →L[ℝ] ℝ) ∈
      VariationalAnalysis.limitingSubdiff (fun w : E i ↦ (u i w zj : EReal) + P.g i w) xiNext :=
    VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (by rw [← EReal.coe_toReal hdom hbot, ← EReal.coe_add]; exact EReal.coe_ne_bot _)
      (by rw [← EReal.coe_toReal hdom hbot, ← EReal.coe_add]; exact EReal.coe_ne_top _)
      (Filter.Eventually.of_forall (T.x_update j i))
  rw [hU.sum_rule_u i zj xiNext hdom] at h0_mem
  rcases h0_mem with ⟨Si, hSi, Ti, hTi, hST0⟩
  obtain ⟨SBar, hSBar, hclose⟩ := hU.subgrad_close j i Si hSi
  have hTS_le : ‖Ti + SBar‖ ≤ LBar i * ‖x (j + 1) - x j‖ := by
    have heq : Ti + SBar = SBar - Si := by
      have : Si = -Ti := eq_neg_of_add_eq_zero_left hST0.symm; rw [this]; abel
    rw [heq, norm_sub_rev]
    exact hclose.trans (mul_le_mul_of_nonneg_left
      (norm_sub_cyclicPoint_le (x j) (x (j + 1)) (i : ℕ)) (hU.LBar_nonneg i))
  let coup : E i → ℝ := fun xi ↦
    P.h (y j) + ⟪ω j, P.φ (blockUpdate (x (j + 1)) i xi) + P.B (y j)⟫_ℝ +
      (β / 2) * ‖P.φ (blockUpdate (x (j + 1)) i xi) + P.B (y j)‖ ^ 2
  obtain ⟨hcoup_cd, hcoup_fd⟩ :=
    hasFDerivAt_blockSmoothLag_rem hA β (x (j + 1)) (y j) (ω j) i
  have hsmooth_eq : (fun xi : E i ↦ (P.smoothLag β (blockUpdate (x (j + 1)) i xi)
      (y j) (ω j) : EReal)) =
      fun xi : E i ↦ (P.f (blockUpdate (x (j + 1)) i xi) : EReal) + (coup xi : EReal) := by
    ext xi; rw [Problem.smoothLag_def, ← EReal.coe_add]; dsimp only [coup]; congr 1; ring
  rw [blockLimitingSubdiff_def, hsmooth_eq,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hcoup_cd.contDiffAt] at hSBar
  let wAdj : E i :=
    P.partialPhiAdj i (x (j + 1)) (ω j + β • (P.φ (x (j + 1)) + P.B (y j)))
  have hξ_mem : SBar - innerSL ℝ wAdj ∈
      blockLimitingSubdiff (fun x' : PiLp 2 E ↦ (P.f x' : EReal)) i (x (j + 1)) := by
    rw [blockLimitingSubdiff_def]; rwa [hcoup_fd] at hSBar
  have hχ_lin : (SBar - innerSL ℝ wAdj) + Ti ∈
      blockLimitingSubdiff P.objectiveF i (x (j + 1)) := by
    rw [blockLimitingSubdiff_objectiveF_eq hA T (Nat.le_add_left 1 j) i,
      hU.sum_rule_fg i (x (j + 1)) hdom]
    exact ⟨SBar - innerSL ℝ wAdj, hξ_mem, Ti, hTi, rfl⟩
  let χi : E i := (toDual ℝ (E i)).symm ((SBar - innerSL ℝ wAdj) + Ti)
  have hχ_dual : innerSL ℝ χi = (SBar - innerSL ℝ wAdj) + Ti :=
    (toDual ℝ (E i)).apply_symm_apply _
  refine ⟨χi, by rwa [hχ_dual], ?_⟩
  have hω_rel : ω j + β • (P.φ (x (j + 1)) + P.B (y j)) =
      ω (j + 1) + β • P.B (y j - y (j + 1)) := by
    rw [T.ω_update j, map_sub]; module
  have hwAdj_eq : wAdj = P.partialPhiAdj i (x (j + 1)) (ω (j + 1)) +
      β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1))) := by
    dsimp only [wAdj]; rw [hω_rel, map_add, map_smul]
  have hres_eq : innerSL ℝ (χi + P.partialPhiAdj i (x (j + 1)) (ω (j + 1))) =
      (Ti + SBar) - innerSL ℝ (β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1)))) := by
    ext v
    have h1 := congrArg (· v) hχ_dual
    simp only [innerSL_apply_apply, inner_add_left, add_apply, sub_apply, hwAdj_eq] at h1 ⊢
    linarith
  have hny : ‖y j - y (j + 1)‖ = ‖y (j + 1) - y j‖ := norm_sub_rev _ _
  calc ‖χi + P.partialPhiAdj i (x (j + 1)) (ω (j + 1))‖
      = ‖innerSL ℝ (χi + P.partialPhiAdj i (x (j + 1)) (ω (j + 1)))‖ :=
          ((toDual ℝ (E i)).norm_map _).symm
    _ = ‖(Ti + SBar) -
          innerSL ℝ (β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1))))‖ := by
          rw [hres_eq]
    _ ≤ ‖Ti + SBar‖ +
          ‖innerSL ℝ (β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1))))‖ :=
          norm_sub_le _ _
    _ = ‖Ti + SBar‖ + ‖β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1)))‖ := by
          rw [show innerSL ℝ (β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1)))) =
            toDual ℝ (E i) (β • P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1)))) from rfl,
            (toDual ℝ (E i)).norm_map]
    _ ≤ LBar i * ‖x (j + 1) - x j‖ + β * M_φ * ‖P.B‖ * ‖y (j + 1) - y j‖ := by
          refine add_le_add hTS_le ?_
          rw [norm_smul, Real.norm_of_nonneg hβ.le]
          calc β * ‖P.partialPhiAdj i (x (j + 1)) (P.B (y j - y (j + 1)))‖
              ≤ β * (‖P.partialPhiAdj i (x (j + 1))‖ * ‖P.B (y j - y (j + 1))‖) :=
                mul_le_mul_of_nonneg_left ((P.partialPhiAdj i _).le_opNorm _) hβ.le
            _ ≤ β * (M_φ * (‖P.B‖ * ‖y (j + 1) - y j‖)) := by
                have h1 := hMφ (j + 1) i
                have h2 := P.B.le_opNorm (y j - y (j + 1))
                rw [hny] at h2
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul h1 h2 (norm_nonneg _) hMφ_nn) hβ.le
            _ = β * M_φ * ‖P.B‖ * ‖y (j + 1) - y j‖ := by ring

private lemma feasibility_res_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) (j : ℕ) :
    ‖P.φ (x (j + 1)) + P.B (y (j + 1))‖ ≤
      (1 / (β * Real.sqrt σ_B)) * ‖P.B.adjoint (ω (j + 1) - ω j)‖ ∧
    (1 ≤ j →
      ‖P.φ (x (j + 1)) + P.B (y (j + 1))‖ ≤
        (Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)) *
          (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖)) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  have hsqrt_pos : 0 < Real.sqrt σ_B := Real.sqrt_pos.2 hσ
  have hRc_adj : ‖P.φ (x (j + 1)) + P.B (y (j + 1))‖ ≤
      (1 / (β * Real.sqrt σ_B)) * ‖P.B.adjoint (ω (j + 1) - ω j)‖ := by
    have hω_eq : P.φ (x (j + 1)) + P.B (y (j + 1)) = (1 / β) • (ω (j + 1) - ω j) := by
      rw [T.ω_update j, add_sub_cancel_left, smul_smul, one_div_mul_cancel hβ.ne', one_smul]
    have hsq : (Real.sqrt σ_B * ‖ω (j + 1) - ω j‖) ^ 2 ≤ ‖P.B.adjoint (ω (j + 1) - ω j)‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hσ.le]; exact hA.B_adjoint_bound (ω (j + 1) - ω j)
    rw [hω_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (1 / β) * ‖ω (j + 1) - ω j‖
        ≤ (1 / β) * (‖P.B.adjoint (ω (j + 1) - ω j)‖ / Real.sqrt σ_B) :=
          mul_le_mul_of_nonneg_left
            ((le_div_iff₀' hsqrt_pos).2 (le_of_sq_le_sq_of_nonneg hsq (norm_nonneg _)))
            (by positivity)
      _ = (1 / (β * Real.sqrt σ_B)) * ‖P.B.adjoint (ω (j + 1) - ω j)‖ := by
          field_simp [hβ.ne', hsqrt_pos.ne']
  refine ⟨hRc_adj, fun hj1 ↦ ?_⟩
  have hdual_le : ‖P.B.adjoint (ω (j + 1) - ω j)‖ ≤
      Real.sqrt 15 * L_h * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖) := by
    have hsq : ‖P.B.adjoint (ω (j + 1) - ω j)‖ ^ 2 ≤
        (Real.sqrt 15 * L_h * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖)) ^ 2 := by
      calc ‖P.B.adjoint (ω (j + 1) - ω j)‖ ^ 2
          ≤ 3 * ((L_h ^ 2 + (2 * L_h) ^ 2) * ‖y (j + 1) - y j‖ ^ 2 +
              (2 * L_h) ^ 2 * ‖y j - y (j - 1)‖ ^ 2) := prop_recursive1_dual hA T hj1
        _ ≤ 15 * L_h ^ 2 * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖) ^ 2 := by
              nlinarith [sq_nonneg L_h, mul_nonneg (norm_nonneg (y (j + 1) - y j))
                (norm_nonneg (y j - y (j - 1))), sq_nonneg ‖y j - y (j - 1)‖]
        _ = (Real.sqrt 15 * L_h * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖)) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    exact le_of_sq_le_sq_of_nonneg hsq (by positivity)
  calc ‖P.φ (x (j + 1)) + P.B (y (j + 1))‖
      ≤ (1 / (β * Real.sqrt σ_B)) * ‖P.B.adjoint (ω (j + 1) - ω j)‖ := hRc_adj
    _ ≤ (1 / (β * Real.sqrt σ_B)) *
          (Real.sqrt 15 * L_h * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖)) :=
        mul_le_mul_of_nonneg_left hdual_le (by positivity)
    _ = (Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)) *
          (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖) := by
        field_simp [hβ.ne', hsqrt_pos.ne']

private lemma min_step_inf_le [NeZero m]
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2) :
    let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
    let C_iter : ℝ :=
      P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B) * ‖y 1 - y 0‖ ^ 2
    0 < ηTilde ∧ 0 ≤ C_iter ∧
      ∀ (K : ℕ) (hk2 : 2 ≤ K),
        Finset.inf' (Finset.Icc 1 (K - 1))
          ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_sub_one_of_lt hk2⟩⟩
          (fun j ↦ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
            (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)) *
              (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)) ≤
          C_iter / ((K : ℝ) - 1) := by
  dsimp only
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  have hδ1 : 0 < δTilde - 1 := sub_pos.2 hParam.δTilde_gt_one
  let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
  have hη_pos : 0 < ηTilde :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hParam.underlineEta_pos i
  obtain ⟨_, hmain_rec, hnu_rec, _, _, _, _, _⟩ := prop_delta_converge hA T hParam
  have hsum_bound : ∀ K : ℕ, 2 ≤ K →
      ∑ j ∈ Finset.Icc 1 (K - 1),
        ((1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
          (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)) *
            (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)) ≤
        P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
          3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν +
          3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B) * ‖y 1 - y 0‖ ^ 2 := by
    intro K hk2
    have hlow_top : (ν : EReal) +
        ((∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
            underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) +
          3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) *
            ∑ k ∈ Finset.Icc 1 (K - 1), ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) ≤
        P.augLag β (x 1) (y 1) (ω 1) +
          ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 : ℝ) : EReal) :=
      (add_le_add_left (hnu_rec (K + 1) (by omega)) _).trans (hmain_rec K (by omega))
    rw [Problem.augLag_def, Problem.sepG_def,
      show ∑ i : Fin m, P.g i ((x 1).ofLp i) =
        ((∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal : ℝ) : EReal) by
        rw [ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun i _ ↦
          (EReal.coe_toReal (T.x_dom 1 i le_rfl) (hA.g_ne_bot i _)).symm,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hlow_top
    have hx_term : ∑ j ∈ Finset.Icc 1 (K - 1), (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 ≤
        ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
          underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) := by
      calc ∑ j ∈ Finset.Icc 1 (K - 1), (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2
          ≤ ∑ j ∈ Finset.Icc 1 (K - 1), ∑ i : Fin m,
              underlineEta i * D i ((x (j + 1)).ofLp i) ((x j).ofLp i) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hpi : ‖x (j + 1) - x j‖ ^ 2 =
                ∑ i : Fin m, ‖(x (j + 1)).ofLp i - (x j).ofLp i‖ ^ 2 := by
              simp only [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_sub, Pi.sub_apply]
            rw [hpi, Finset.mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [hD]
            have heta_le : ηTilde ≤ underlineEta i := Finset.inf'_le _ (Finset.mem_univ i)
            nlinarith [sq_nonneg ‖(x (j + 1)).ofLp i - (x j).ofLp i‖]
        _ ≤ ∑ k ∈ Finset.Icc 1 K, ∑ i : Fin m,
              underlineEta i * D i ((x (k + 1)).ofLp i) ((x k).ofLp i) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.sub_le K 1)) fun k _ _ ↦
              Finset.sum_nonneg fun i _ ↦ by rw [hD]; have := hParam.underlineEta_pos i; positivity
    have hy_shift : ∑ j ∈ Finset.Icc 1 (K - 1), ‖y j - y (j - 1)‖ ^ 2 ≤
        ‖y 1 - y 0‖ ^ 2 + ∑ j ∈ Finset.Icc 1 (K - 1), ‖y (j + 1) - y j‖ ^ 2 := by
      have hIcc : Finset.Icc 1 (K - 1) = insert 1 (Finset.Icc 2 (K - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]; simp only [Nat.sub_self]
      have hbij : ∑ j ∈ Finset.Icc 2 (K - 1), ‖y j - y (j - 1)‖ ^ 2 =
          ∑ j ∈ Finset.Icc 1 (K - 2), ‖y (j + 1) - y j‖ ^ 2 := by
        refine Finset.sum_nbij (fun j ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
          dsimp only at h; omega
        · intro j hj; simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by dsimp only; omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have hsub : j - 1 + 1 = j := by omega
          rw [hsub]
      have hsub_le : ∑ j ∈ Finset.Icc 2 (K - 1), ‖y j - y (j - 1)‖ ^ 2 ≤
          ∑ j ∈ Finset.Icc 1 (K - 1), ‖y (j + 1) - y j‖ ^ 2 := by
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by omega)) fun _ _ _ ↦ sq_nonneg _
      rw [← hIcc]
      exact add_le_add_right hsub_le _
    set cy : ℝ := 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)
    have hcy_pos : 0 < cy := by positivity
    have hcy_double : 2 * cy = 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) := by
      dsimp only [cy]; ring
    have hy_term : ∑ j ∈ Finset.Icc 1 (K - 1),
        cy * (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2) ≤
        (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B)) *
          ∑ j ∈ Finset.Icc 1 (K - 1), ‖y (j + 1) - y j‖ ^ 2 + cy * ‖y 1 - y 0‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hcy_double]
      nlinarith [mul_le_mul_of_nonneg_left hy_shift hcy_pos.le]
    rw [Finset.sum_add_distrib]; dsimp only [cy] at hy_term; linarith
  have hC_nonneg : 0 ≤
      P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B) * ‖y 1 - y 0‖ ^ 2 := by
    have h2 := hsum_bound 2 le_rfl
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc 1 (2 - 1),
        ((1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
          (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)) *
            (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  refine ⟨hη_pos, hC_nonneg, fun K hk2 ↦ ?_⟩
  let s : Finset ℕ := Finset.Icc 1 (K - 1)
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_sub_one_of_lt hk2⟩⟩
  let f : ℕ → ℝ := fun j ↦ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
    (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)) *
      (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)
  have hcard : (s.card : ℝ) = (K : ℝ) - 1 := by
    have hc : s.card = K - 1 := by simp [s, Nat.card_Icc]
    rw [hc, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hk2
    linarith
  have hinf_mul : ((K : ℝ) - 1) * Finset.inf' s hs_ne f ≤ ∑ j ∈ s, f j := by
    rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj ↦ Finset.inf'_le f hj
  exact (le_div_iff₀' hKm1_pos).2 (hinf_mul.trans (hsum_bound K hk2))

/-- Proposition 5 (`prop:iteration_complexity`, eqs. (`R_i_rate`) and (`min_rate`)):
residual bounds `R_y^k`, `R_i^k`, `R_c^k` for `k ≥ 1` and `O(1 / (K - 1))` minimum squared step
bound over `Finset.Icc 1 (K - 1)` for `K ≥ 2`. -/
theorem prop_iteration_complexity [NeZero m] [∀ i, FiniteDimensional ℝ (E i)]
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k))) :
    let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
    let C_iter : ℝ :=
      P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B) * ‖y 1 - y 0‖ ^ 2
    ∃ (M_φ : ℝ), 0 < M_φ ∧
      (∀ (k : ℕ) (i : Fin m), ‖P.partialPhiAdj i (x k)‖ ≤ M_φ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ χ : ∀ i : Fin m, E i,
          (∀ i : Fin m, innerSL ℝ (χ i) ∈ blockLimitingSubdiff P.objectiveF i (x k)) ∧
          ‖gradient P.h (y k) + P.B.adjoint (ω k)‖ ≤ (2 * L_h) * ‖y k - y (k - 1)‖ ∧
          (∀ i : Fin m,
            ‖χ i + P.partialPhiAdj i (x k) (ω k)‖ ≤
              LBar i * ‖x k - x (k - 1)‖ + β * M_φ * ‖P.B‖ * ‖y k - y (k - 1)‖) ∧
          (k = 1 →
            ‖P.φ (x 1) + P.B (y 1)‖ ≤
              (1 / (β * Real.sqrt σ_B)) * ‖P.B.adjoint (ω 1 - ω 0)‖) ∧
          (2 ≤ k →
            ‖P.φ (x k) + P.B (y k)‖ ≤
              (Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)) *
                (‖y k - y (k - 1)‖ + ‖y (k - 1) - y (k - 2)‖))) ∧
      (0 < ηTilde ∧ 0 ≤ C_iter ∧
        ∀ (K : ℕ) (hk2 : 2 ≤ K),
          Finset.inf' (Finset.Icc 1 (K - 1))
            ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_sub_one_of_lt hk2⟩⟩
            (fun j ↦ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
              (3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)) *
                (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)) ≤
            C_iter / ((K : ℝ) - 1)) := by
  dsimp only
  obtain ⟨M_φ, hMφ_pos, hMφ⟩ := exists_opNorm_partialPhiAdj_bound hA hBounded
  refine ⟨M_φ, hMφ_pos, hMφ, ?_, min_step_inf_le hA T hParam hD⟩
  intro k hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm]
  simp only [Nat.add_sub_cancel]
  choose χ hχ_sub hχ_bound using block_subgrad_res_le hA T hU hMφ_pos.le hMφ j
  obtain ⟨hRc1, hRc2⟩ := feasibility_res_le hA T j
  refine ⟨χ, hχ_sub, grad_y_res_le hA T j, hχ_bound, ?_, fun hj2 ↦ hRc2 (by omega)⟩
  intro hj1; have hj0 : j = 0 := by omega
  subst hj0; simpa using hRc1

/-- Corollary of Proposition 5 (`mADMM.tex:739-742`): for every `ε > 0`, Algorithm 1 finds an
`ε`-stationary point `(x k, y k)` (`Problem.IsEpsStationary`) in `O(1 / ε ^ 2)` iterations. -/
theorem eps_stationary_complexity [NeZero m] [∀ i, FiniteDimensional ℝ (E i)]
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k))) :
    ∃ C_stat > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ C_stat / ε ^ 2 + 2 ∧ P.IsEpsStationary ε (x k) (y k) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  have hδ1 : 0 < δTilde - 1 := sub_pos.2 hParam.δTilde_gt_one
  obtain ⟨M_φ, hMφ_pos, _, hres, hη_pos, hC_nn, hinf⟩ :=
    prop_iteration_complexity hA T hParam hU hD hBounded
  let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
  let C_iter : ℝ :=
    P.smoothLag β (x 1) (y 1) (ω 1) + ∑ i : Fin m, (P.g i ((x 1).ofLp i)).toReal +
      3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y 1 - y 0‖ ^ 2 - ν +
      3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B) * ‖y 1 - y 0‖ ^ 2
  let cy : ℝ := 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (2 * β * σ_B)
  have hcy_pos : 0 < cy := by positivity
  let LBarMax : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty LBar
  have hLBar_le : ∀ i : Fin m, LBar i ≤ LBarMax := fun i ↦ Finset.le_sup' LBar (Finset.mem_univ i)
  have hLBarMax_nn : 0 ≤ LBarMax :=
    (hU.LBar_nonneg (Classical.arbitrary (Fin m))).trans (hLBar_le _)
  let Cc : ℝ := Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)
  have hCc_pos : 0 < Cc := by positivity
  let M_step : ℝ := max (1 / Real.sqrt ((1 / 2) * ηTilde)) (1 / Real.sqrt cy)
  have hMstep_pos : 0 < M_step := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_res : ℝ := (LBarMax + β * M_φ * ‖P.B‖ + 2 * L_h + 2 * Cc) * M_step + 1
  have hCres_pos : 0 < C_res := by positivity
  refine ⟨C_res ^ 2 * (C_iter + 1), by positivity, fun ε hε ↦ ?_⟩
  let rhs : ℝ := C_res ^ 2 * (C_iter + 1) / ε ^ 2
  have hrhs_nn : 0 ≤ rhs := by dsimp only [rhs]; positivity
  let N : ℕ := Nat.floor rhs + 1
  have hN_lo : rhs < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one rhs
  have hN_hi : (N : ℝ) ≤ rhs + 1 := by
    dsimp only [N]; push_cast
    linarith [Nat.floor_le hrhs_nn]
  let K : ℕ := N + 1
  have hK2 : 2 ≤ K := by dsimp only [K, N]; omega
  let s : Finset ℕ := Finset.Icc 1 (K - 1)
  have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, Nat.le_sub_one_of_lt hK2⟩⟩
  let f : ℕ → ℝ := fun j ↦ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 +
    cy * (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2)
  obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf' hs_ne f
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj_mem).1
  have hjK : j ≤ K - 1 := (Finset.mem_Icc.1 hj_mem).2
  have hfj_le : f j ≤ C_iter / ((K : ℝ) - 1) := by rw [← hj_eq]; exact hinf K hK2
  have hfj_nn : 0 ≤ f j := by dsimp only [f]; positivity
  have hx_step : ‖x (j + 1) - x j‖ ≤ M_step * Real.sqrt (f j) := by
    have hsq : ‖x (j + 1) - x j‖ ^ 2 ≤ f j / ((1 / 2) * ηTilde) := by
      rw [le_div_iff₀' (by positivity)]; dsimp only [f]
      linarith [show 0 ≤ cy * (‖y (j + 1) - y j‖ ^ 2 + ‖y j - y (j - 1)‖ ^ 2) by positivity]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div hfj_nn, div_eq_mul_inv, mul_comm,
      ← one_div] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hy_step : ∀ d : ℝ, d ^ 2 ≤ f j / cy → d ≤ M_step * Real.sqrt (f j) := by
    intro d hd
    have h1 := Real.le_sqrt_of_sq_le hd
    rw [Real.sqrt_div hfj_nn, div_eq_mul_inv, mul_comm, ← one_div] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))
  have hy1_step : ‖y (j + 1) - y j‖ ≤ M_step * Real.sqrt (f j) := hy_step _ (by
    rw [le_div_iff₀' hcy_pos]; dsimp only [f]
    nlinarith [show 0 ≤ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 by positivity,
      sq_nonneg ‖y j - y (j - 1)‖])
  have hy0_step : ‖y j - y (j - 1)‖ ≤ M_step * Real.sqrt (f j) := hy_step _ (by
    rw [le_div_iff₀' hcy_pos]; dsimp only [f]
    nlinarith [show 0 ≤ (1 / 2) * ηTilde * ‖x (j + 1) - x j‖ ^ 2 by positivity,
      sq_nonneg ‖y (j + 1) - y j‖])
  have hfj_eps : f j ≤ (ε / C_res) ^ 2 := by
    have hN_le : rhs ≤ (K : ℝ) - 1 := by
      have hK_sub : (N : ℝ) = (K : ℝ) - 1 := by dsimp [K]; push_cast; ring
      linarith
    have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
      linarith
    calc f j ≤ C_iter / ((K : ℝ) - 1) := hfj_le
      _ ≤ (C_iter + 1) / ((K : ℝ) - 1) := div_le_div_of_nonneg_right (by linarith) hKm1_pos.le
      _ ≤ (C_iter + 1) / rhs :=
          div_le_div_of_nonneg_left (by linarith) (by dsimp only [rhs]; positivity) hN_le
      _ = (ε / C_res) ^ 2 := by
          have hci : C_iter + 1 ≠ 0 := by linarith
          dsimp only [rhs]; field_simp [hCres_pos.ne', hε.ne', hci]
  have hsqrt_le : Real.sqrt (f j) ≤ ε / C_res := by
    have h1 := Real.sqrt_le_sqrt hfj_eps
    rwa [Real.sqrt_sq (div_pos hε hCres_pos).le] at h1
  obtain ⟨χ, hχ_sub, hRy, hχ_bound, _, hRc2⟩ := hres (j + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hRy hχ_bound hRc2
  have hk_cast : ((j + 1 : ℕ) : ℝ) ≤ C_res ^ 2 * (C_iter + 1) / ε ^ 2 + 2 := by
    have hjK' : ((j + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show j + 1 ≤ K by omega)
    have hK_eq : (K : ℝ) = (N : ℝ) + 1 := by dsimp [K]; push_cast; ring
    have hK_hi : (K : ℝ) ≤ rhs + 2 := by linarith
    exact hjK'.trans hK_hi
  have hM_le_C : ∀ coeff : ℝ, 0 ≤ coeff →
      coeff ≤ LBarMax + β * M_φ * ‖P.B‖ + 2 * L_h + 2 * Cc →
      coeff * (M_step * Real.sqrt (f j)) ≤ ε := by
    intro coeff hcoeff_nn hcoeff_le
    calc coeff * (M_step * Real.sqrt (f j))
        = (coeff * M_step) * Real.sqrt (f j) := by ring
      _ ≤ C_res * Real.sqrt (f j) := by
          have : coeff * M_step ≤ C_res := by
            dsimp only [C_res]
            exact (mul_le_mul_of_nonneg_right hcoeff_le hMstep_pos.le).trans (by linarith)
          exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ ≤ C_res * (ε / C_res) := mul_le_mul_of_nonneg_left hsqrt_le hCres_pos.le
      _ = ε := mul_div_cancel₀ ε hCres_pos.ne'
  refine ⟨j + 1, by omega, hk_cast, ω (j + 1), χ, hχ_sub, ?_, ?_, ?_⟩
  · intro i
    have hlin : (LBarMax + β * M_φ * ‖P.B‖) * (M_step * Real.sqrt (f j)) ≤ ε :=
      hM_le_C _ (by positivity) (by linarith [hL.le])
    calc ‖χ i + P.partialPhiAdj i (x (j + 1)) (ω (j + 1))‖
        ≤ LBar i * ‖x (j + 1) - x j‖ + β * M_φ * ‖P.B‖ * ‖y (j + 1) - y j‖ := hχ_bound i
      _ ≤ LBarMax * (M_step * Real.sqrt (f j)) +
            β * M_φ * ‖P.B‖ * (M_step * Real.sqrt (f j)) := by gcongr; exact hLBar_le i
      _ = (LBarMax + β * M_φ * ‖P.B‖) * (M_step * Real.sqrt (f j)) := by ring
      _ ≤ ε := hlin
  · have hlin : (2 * L_h) * (M_step * Real.sqrt (f j)) ≤ ε :=
      hM_le_C _ (by positivity) (by
        linarith [mul_nonneg (mul_nonneg hβ.le hMφ_pos.le) (norm_nonneg P.B)])
    calc ‖gradient P.h (y (j + 1)) + P.B.adjoint (ω (j + 1))‖
        ≤ (2 * L_h) * ‖y (j + 1) - y j‖ := hRy
      _ ≤ (2 * L_h) * (M_step * Real.sqrt (f j)) := by gcongr
      _ ≤ ε := hlin
  · have hlin : (2 * Cc) * (M_step * Real.sqrt (f j)) ≤ ε :=
      hM_le_C _ (by positivity) (by
        linarith [mul_nonneg (mul_nonneg hβ.le hMφ_pos.le) (norm_nonneg P.B)])
    calc ‖P.φ (x (j + 1)) + P.B (y (j + 1))‖
        ≤ Cc * (‖y (j + 1) - y j‖ + ‖y j - y (j - 1)‖) := hRc2 (by omega)
      _ ≤ Cc * (M_step * Real.sqrt (f j) + M_step * Real.sqrt (f j)) := by gcongr
      _ = (2 * Cc) * (M_step * Real.sqrt (f j)) := by ring
      _ ≤ ε := hlin

end

end Papers.arxiv_2201_07657

end
