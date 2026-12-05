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
public import Papers.arxiv_2201_07657.IterationComplexity
public import PaperLib.Optimization.FirstOrder.DiscreteKLRate

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Multiblock ADMM: Lyapunov Merit Function and Kurdyka--Łojasiewicz Descent Conditions

Lyapunov merit function `L̃_β` and verification of the three Bolte--Sabach--Teboulle /
Attouch--Bolte Kurdyka--Łojasiewicz (KŁ) descent conditions (sufficient decrease, relative
subgradient error bound, and cluster-point value continuity) from Le Thi Khanh Hien and Dimitri
Papadimitriou, *Multiblock ADMM for nonsmooth nonconvex optimization with nonlinear coupling
constraints* (`arXiv:2201.07657`, Section 3.3 and Appendix A.3).

## Main declarations

- `Papers.arxiv_2201_07657.lyapunovFunc`: Lyapunov merit function
  `L̃_β(x, y, ω, ỹ) = L_β(x, y, ω) + (3 δ̂² / (β σ_B)) ‖y - ỹ‖²` from (37) (`eq:lyapunov`).
- `Papers.arxiv_2201_07657.lyapunovFunc_suff_decrease`: sufficient decrease (38) of `L̃_β`
  along the trajectory (`mADMM.tex:1076-1081`).
- `Papers.arxiv_2201_07657.lyapunovFunc_subgrad_bound`: limiting subgradient norm bound (39)
  of `L̃_β` at `(x^k, y^k, ω^k, y^{k-1})` (`mADMM.tex:1082-1093`).
- `Papers.arxiv_2201_07657.lyapunovFunc_tendsto_of_subseq`: continuity of `L̃_β` along any
  convergent subsequence (`mADMM.tex:1094-1102`).
- `Papers.arxiv_2201_07657.exists_uniform_lojasiewicz_of_isCompact`: uniformization of the KŁ
  property over a compact cluster set (`mADMM.tex:1103-1108`).

## Source correspondence

- `mADMM.tex`: Section 3.3 ((37)) and Appendix A.3
  (`proof-global`, lines 1067–1108).
-/

public section

namespace Papers.arxiv_2201_07657

open Filter Topology InnerProductSpace

/-! ### Lyapunov Merit Function -/

/-- Lyapunov merit function
`L̃_β(x, y, ω, ỹ) := L_β(x, y, ω) + (3 δ̂² / (β σ_B)) ‖y - ỹ‖²` from (37) (`eq:lyapunov`),
with `δ̂ = 2 L_h`. -/
@[expose] noncomputable def lyapunovFunc {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β L_h σ_B : ℝ)
    (w : PiLp 2 E × Y × W × Y) : EReal :=
  P.augLag β w.1 w.2.1 w.2.2.1 +
    ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖w.2.1 - w.2.2.2‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `lyapunovFunc`. -/
theorem lyapunovFunc_def {m : ℕ} {E : Fin m → Type*} {Y W : Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (P : Problem m E Y W) (β L_h σ_B : ℝ)
    (x : PiLp 2 E) (y : Y) (ω : W) (yTilde : Y) :
    lyapunovFunc P β L_h σ_B (x, y, ω, yTilde) =
      P.augLag β x y ω +
        ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y - yTilde‖ ^ 2 : ℝ) : EReal) := rfl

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

/-! ### Private Smooth Calculus, Telescoping, and Norm Helpers -/

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

omit [∀ i, CompleteSpace (E i)] [CompleteSpace Y] [CompleteSpace W] in
private lemma sepG_eq_coe {x' : PiLp 2 E}
    (hbot : ∀ i : Fin m, P.g i (x'.ofLp i) ≠ ⊥)
    (htop : ∀ i : Fin m, P.g i (x'.ofLp i) ≠ ⊤) :
    P.sepG x' = ((∑ i : Fin m, (P.g i (x'.ofLp i)).toReal : ℝ) : EReal) := by
  rw [Problem.sepG_def, ereal_coe_finset_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (htop i) (hbot i)).symm

private lemma augLag_eq_coe_of_one_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    P.augLag β (x k) (y k) (ω k) =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal : ℝ) : EReal) := by
  rw [Problem.augLag_def, sepG_eq_coe (fun i ↦ hA.g_ne_bot i _) (fun i ↦ T.x_dom k i hk),
    ← EReal.coe_add]

private lemma lyapunovFunc_eq_coe_of_one_le
    (hA : StandingAssumptions P L_h σ_B ν)
    (T : MADMMTrajectory P β L_h u x y ω) {k : ℕ} (hk : 1 ≤ k) :
    lyapunovFunc P β L_h σ_B (x k, y k, ω k, y (k - 1)) =
      ((P.smoothLag β (x k) (y k) (ω k) +
        ∑ i : Fin m, (P.g i ((x k).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) := by
  rw [lyapunovFunc_def, augLag_eq_coe_of_one_le hA T hk, ← EReal.coe_add]

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) :
    a ≤ b := by
  by_contra hlt; push Not at hlt
  nlinarith [mul_nonneg (sub_pos.2 hlt).le (by linarith : 0 ≤ a + b)]

private lemma tele_sum_range (f : ℕ → ℝ) (k n : ℕ) :
    ∑ j ∈ Finset.range n, (f (k + j) - f (k + j + 1)) = f k - f (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show k + (n + 1) = k + n + 1 by ring]; ring


private lemma tendsto_finset_sum' {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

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

omit [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] in
private lemma blockUpdate_zero_sum (dx : PiLp 2 E) :
    ∑ i : Fin m, blockUpdate (0 : PiLp 2 E) i (dx.ofLp i) = dx := by
  refine PiLp.ext fun j ↦ ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; rw [blockUpdate_ofLp_ne _ hij.symm]; simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma contDiff_h_of_grad_lip (hA : StandingAssumptions P L_h σ_B ν) :
    ContDiff ℝ 1 P.h := by
  rw [contDiff_one_iff_fderiv]; refine ⟨hA.h_diff, ?_⟩
  have hfderiv : fderiv ℝ P.h = fun y' : Y ↦ innerSL ℝ (gradient P.h y') := by
    ext y' v
    rw [(hA.h_diff y').hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply, innerSL_apply_apply]
  rw [hfderiv]
  exact (innerSL ℝ).continuous.comp (LipschitzWith.of_dist_le_mul (K := ⟨L_h, hA.L_h_pos.le⟩)
    fun y₁ y₂ ↦ by simp only [dist_eq_norm]; exact hA.h_grad_lip y₁ y₂).continuous

private lemma fderiv_phi_blockUpdate (hA : StandingAssumptions P L_h σ_B ν)
    (x' : PiLp 2 E) (i : Fin m) :
    fderiv ℝ (fun xi : E i ↦ P.φ (blockUpdate x' i xi)) (x'.ofLp i) =
      (fderiv ℝ P.φ x').comp (@singleBlockCLM m E _ _ i) := by
  have h1 := ((hA.φ_contDiff.differentiable one_ne_zero
    (blockUpdate x' i (x'.ofLp i))).hasFDerivAt.comp (x'.ofLp i)
    (hasFDerivAt_blockUpdate x' i (x'.ofLp i))).fderiv
  rwa [blockUpdate_self] at h1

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
  rw [htot.fderiv]; ext dxi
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
  rw [hfun]; ext ζ
  rw [VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt contDiffAt_const,
    fderiv_const_apply, sub_zero]
  simp



/-- Sufficient decrease (38) (`mADMM.tex:1076-1081`) of the Lyapunov merit function
`lyapunovFunc P β L_h σ_B` along the trajectory `{(x^k, y^k, ω^k, y^{k-1})}` for `k ≥ 1`. -/
theorem lyapunovFunc_suff_decrease [NeZero m]
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2) {k : ℕ} (hk : 1 ≤ k) :
    let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
    (lyapunovFunc P β L_h σ_B (x (k + 1), y (k + 1), ω (k + 1), y k)).toReal +
      (1 / 2) * ηTilde * ‖x (k + 1) - x k‖ ^ 2 +
      3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (k + 1) - y k‖ ^ 2 ≤
    (lyapunovFunc P β L_h σ_B (x k, y k, ω k, y (k - 1))).toReal := by
  dsimp only
  let ηTilde : ℝ := Finset.inf' Finset.univ Finset.univ_nonempty underlineEta
  obtain ⟨hA_rec, _, _, _, _, _, _, _⟩ := prop_delta_converge hA T hParam
  have h1 := hA_rec k hk
  have hLHat_eq : lyapunovAugLag P β L_h σ_B δTilde x y ω (k + 1) =
      ((P.smoothLag β (x (k + 1)) (y (k + 1)) (ω (k + 1)) +
        ∑ i : Fin m, (P.g i ((x (k + 1)).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (k + 1) - y k‖ ^ 2 +
        3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (k + 1) - y k‖ ^ 2 : ℝ) : EReal) := by
    rw [lyapunovAugLag_def, augLag_eq_coe_of_one_le hA T (Nat.le_add_left 1 k), ← EReal.coe_add]
    congr 1; simp only [Nat.add_sub_cancel]; ring
  rw [hLHat_eq,
    show P.augLag β (x k) (y k) (ω k) +
        ((3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y k - y (k - 1)‖ ^ 2 : ℝ) : EReal) =
      lyapunovFunc P β L_h σ_B (x k, y k, ω k, y (k - 1)) from rfl,
    lyapunovFunc_eq_coe_of_one_le hA T hk, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  have hL_next := lyapunovFunc_eq_coe_of_one_le hA T (Nat.le_add_left 1 k)
  simp only [Nat.add_sub_cancel] at hL_next
  rw [hL_next, lyapunovFunc_eq_coe_of_one_le hA T hk, EReal.toReal_coe, EReal.toReal_coe]
  have hx_ge : (1 / 2) * ηTilde * ‖x (k + 1) - x k‖ ^ 2 ≤
      ∑ i : Fin m, η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β *
        D i ((x (k + 1)).ofLp i) ((x k).ofLp i) := by
    have hpi : ‖x (k + 1) - x k‖ ^ 2 = ∑ i : Fin m, ‖(x (k + 1)).ofLp i - (x k).ofLp i‖ ^ 2 := by
      simp only [PiLp.norm_sq_eq_of_L2, WithLp.ofLp_sub, Pi.sub_apply]
    rw [hpi, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hD]
    have heta_le : ηTilde ≤ η i (cyclicPoint (x k) (x (k + 1)) (i : ℕ), y k, ω k) β :=
      (Finset.inf'_le _ (Finset.mem_univ i)).trans (hParam.η_ge k i)
    nlinarith [sq_nonneg ‖(x (k + 1)).ofLp i - (x k).ofLp i‖]
  linarith

/-- Relative error / subgradient bound (39) (`mADMM.tex:1082-1093`): for every `k ≥ 2`,
there exists `ξ̃^k ∈ ∂ L̃_β(x^k, y^k, ω^k, y^{k-1})` whose norm is bounded by
`b₀ * (‖x^k - x^{k-1}‖ + ‖y^k - y^{k-1}‖ + ‖y^{k-1} - y^{k-2}‖)`. -/
theorem lyapunovFunc_subgrad_bound [NeZero m] [∀ i, FiniteDimensional ℝ (E i)]
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hU : AssumptionU P β u LBar x y ω)
    (hD : ∀ (i : Fin m) (a b : E i), D i a b = (1 / 2) * ‖a - b‖ ^ 2)
    (hBounded : Bornology.IsBounded (Set.range fun k ↦ (x k, y k))) :
    ∃ b₀ > (0 : ℝ), ∀ k : ℕ, 2 ≤ k →
      ∃ ξTilde ∈ VariationalAnalysis.limitingSubdiff (lyapunovFunc P β L_h σ_B)
        (x k, y k, ω k, y (k - 1)),
        ‖ξTilde‖ ≤ b₀ * (‖x k - x (k - 1)‖ + ‖y k - y (k - 1)‖ + ‖y (k - 1) - y (k - 2)‖) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  obtain ⟨M_φ, hMφ_pos, hMφ, hres, _, _, _⟩ :=
    prop_iteration_complexity hA T hParam hU hD hBounded
  let cy : ℝ := 3 * (2 * L_h) ^ 2 / (β * σ_B)
  let Cc : ℝ := Real.sqrt 15 * L_h / (β * Real.sqrt σ_B)
  have hcy_pos : 0 < cy := by positivity
  have hCc_pos : 0 < Cc := by positivity
  let pX : (PiLp 2 E × Y × W × Y) →L[ℝ] PiLp 2 E :=
    ContinuousLinearMap.fst ℝ (PiLp 2 E) (Y × W × Y)
  let pY : (PiLp 2 E × Y × W × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.fst ℝ Y (W × Y)).comp (ContinuousLinearMap.snd ℝ (PiLp 2 E) (Y × W × Y))
  let pW : (PiLp 2 E × Y × W × Y) →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W Y).comp
      ((ContinuousLinearMap.snd ℝ Y (W × Y)).comp
        (ContinuousLinearMap.snd ℝ (PiLp 2 E) (Y × W × Y)))
  let pYT : (PiLp 2 E × Y × W × Y) →L[ℝ] Y :=
    (ContinuousLinearMap.snd ℝ W Y).comp
      ((ContinuousLinearMap.snd ℝ Y (W × Y)).comp
        (ContinuousLinearMap.snd ℝ (PiLp 2 E) (Y × W × Y)))
  let r : PiLp 2 E × Y × W × Y → W := fun z ↦ P.φ z.1 + P.B z.2.1
  let q : PiLp 2 E × Y × W × Y → ℝ := fun z ↦
    P.h z.2.1 + ⟪z.2.2.1, r z⟫_ℝ + (β / 2) * ‖r z‖ ^ 2 + cy * ‖z.2.1 - z.2.2.2‖ ^ 2
  have hr_cd : ContDiff ℝ 1 r :=
    (hA.φ_contDiff.comp pX.contDiff).add (P.B.contDiff.comp pY.contDiff)
  have hq_cd : ContDiff ℝ 1 q :=
    show ContDiff ℝ 1 (fun z : PiLp 2 E × Y × W × Y ↦
        ((P.h (pY z) + ⟪pW z, r z⟫_ℝ) +
          (β / 2) * ‖r z‖ ^ 2) + cy * ‖(pY - pYT) z‖ ^ 2) from
      ((((contDiff_h_of_grad_lip hA).comp pY.contDiff).add (pW.contDiff.inner (𝕜 := ℝ) hr_cd)).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top |>.comp hr_cd))).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).of_le le_top |>.comp (pY - pYT).contDiff))
  have hq_fd : ∀ z, HasFDerivAt q
      ((((innerSL ℝ (gradient P.h z.2.1)).comp pY +
        (fderivInnerCLM ℝ (z.2.2.1, r z)).comp
          (pW.prod ((fderiv ℝ P.φ z.1).comp pX + P.B.comp pY))) +
        (β / 2) • ((2 : ℝ) • ((innerSL ℝ (r z)).comp
            ((fderiv ℝ P.φ z.1).comp pX + P.B.comp pY)))) +
        cy • ((2 : ℝ) • ((innerSL ℝ (z.2.1 - z.2.2.2)).comp (pY - pYT)))) z := fun z ↦ by
    have hr_f : HasFDerivAt r ((fderiv ℝ P.φ z.1).comp pX + P.B.comp pY) z :=
      ((hA.φ_contDiff.differentiable one_ne_zero z.1).hasFDerivAt.comp z pX.hasFDerivAt).add
        (P.B.hasFDerivAt.comp z pY.hasFDerivAt)
    have hnsq1_f : HasFDerivAt (fun w ↦ ‖r w‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (r z)).comp ((fderiv ℝ P.φ z.1).comp pX + P.B.comp pY))) z := by
      refine ((hr_f.inner (𝕜 := ℝ) hr_f).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply, real_inner_comm (r z)]
        ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq (r w)).symm)
    have hnsq2_f : HasFDerivAt (fun w ↦ ‖w.2.1 - w.2.2.2‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (z.2.1 - z.2.2.2)).comp (pY - pYT))) z := by
      have hd := (pY.hasFDerivAt (x := z)).sub (pYT.hasFDerivAt (x := z))
      refine ((hd.inner (𝕜 := ℝ) hd).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ by
        have hsubz : (⇑pY - ⇑pYT) z = z.2.1 - z.2.2.2 := rfl
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          innerSL_apply_apply, smul_eq_mul, fderivInnerCLM_apply, hsubz,
          real_inner_comm (z.2.1 - z.2.2.2)]
        ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ (real_inner_self_eq_norm_sq (w.2.1 - w.2.2.2)).symm)
    exact ((((hA.h_diff z.2.1).hasGradientAt.hasFDerivAt.comp z pY.hasFDerivAt).add
      (pW.hasFDerivAt.inner (𝕜 := ℝ) hr_f)).add
      (hnsq1_f.const_mul (β / 2))).add (hnsq2_f.const_mul cy)
  let LBarSum : ℝ := ∑ i : Fin m, LBar i
  have hLBarSum_nn : 0 ≤ LBarSum := Finset.sum_nonneg fun i _ ↦ hU.LBar_nonneg i
  let mCard : ℝ := (Fintype.card (Fin m) : ℝ)
  let b₀ : ℝ := LBarSum + mCard * (β * M_φ * ‖P.B‖ + β * M_φ * Cc) +
    (2 * L_h + β * ‖P.B.adjoint‖ * Cc + 2 * cy) + Cc + 2 * cy + 1
  have hb₀_pos : 0 < b₀ := by positivity
  refine ⟨b₀, hb₀_pos, fun k hk2 ↦ ?_⟩
  obtain ⟨χ, hχ_sub, hRy, hχ_bound, _, hRc2⟩ := hres k (by omega)
  let wk : PiLp 2 E × Y × W × Y := (x k, y k, ω k, y (k - 1))
  let v : PiLp 2 E := WithLp.toLp 2 χ
  let ζ₀ : (PiLp 2 E × Y × W × Y) →L[ℝ] ℝ := (innerSL ℝ v).comp pX
  have hζ₀_mem : ζ₀ ∈ VariationalAnalysis.limitingSubdiff
      (fun z : PiLp 2 E × Y × W × Y ↦ P.objectiveF z.1) wk := by
    rw [VariationalAnalysis.mem_limitingSubdiff_comp_fst_iff]
    refine ⟨?_, ContinuousLinearMap.ext fun _ ↦ by simp [ζ₀, pX]⟩
    have hinl : ζ₀.comp (ContinuousLinearMap.inl ℝ (PiLp 2 E) (Y × W × Y)) = innerSL ℝ v := by
      ext dx; simp [ζ₀, pX]
    rw [hinl]; exact hA.subdiff_F_prod (x k) v hχ_sub
  let ξTilde : (PiLp 2 E × Y × W × Y) →L[ℝ] ℝ := ζ₀ + fderiv ℝ q wk
  have hlyap_eq : lyapunovFunc P β L_h σ_B =
      fun z : PiLp 2 E × Y × W × Y ↦ P.objectiveF z.1 + (q z : EReal) := by
    ext z; rw [lyapunovFunc_def, Problem.augLag_def, Problem.objectiveF_def, Problem.smoothLag_def]
    dsimp only [q, r, cy]; simp only [EReal.coe_add]; ac_rfl
  refine ⟨ξTilde, ?_, ?_⟩
  · rw [hlyap_eq,
      VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hq_cd.contDiffAt,
      show ξTilde - fderiv ℝ q wk = ζ₀ from add_sub_cancel_right _ _]
    exact hζ₀_mem
  let s : ℝ := ‖x k - x (k - 1)‖ + ‖y k - y (k - 1)‖ + ‖y (k - 1) - y (k - 2)‖
  have hs_nn : 0 ≤ s := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hb₀_pos.le hs_nn)
    fun ⟨dx, dy, dω, dyT⟩ ↦ ?_
  have hdx_le : ‖dx‖ ≤ ‖(dx, dy, dω, dyT)‖ := norm_fst_le (dx, dy, dω, dyT)
  have hdy_le : ‖dy‖ ≤ ‖(dx, dy, dω, dyT)‖ :=
    (norm_fst_le (dy, dω, dyT)).trans (norm_snd_le (dx, dy, dω, dyT))
  have hdω_le : ‖dω‖ ≤ ‖(dx, dy, dω, dyT)‖ :=
    (norm_fst_le (dω, dyT)).trans
      ((norm_snd_le (dy, dω, dyT)).trans (norm_snd_le (dx, dy, dω, dyT)))
  have hdyT_le : ‖dyT‖ ≤ ‖(dx, dy, dω, dyT)‖ :=
    (norm_snd_le (dω, dyT)).trans
      ((norm_snd_le (dy, dω, dyT)).trans (norm_snd_le (dx, dy, dω, dyT)))
  have hφ_split : ⟪ω k + β • r wk, fderiv ℝ P.φ (x k) dx⟫_ℝ =
      ∑ i : Fin m, ⟪P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ := by
    have hsum_dx : fderiv ℝ P.φ (x k) dx =
        ∑ i : Fin m, fderiv ℝ P.φ (x k) (blockUpdate (0 : PiLp 2 E) i (dx.ofLp i)) := by
      conv_lhs => rw [← blockUpdate_zero_sum dx]
      exact map_sum (fderiv ℝ P.φ (x k)) _ Finset.univ
    rw [hsum_dx, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Problem.partialPhiAdj_def, fderiv_phi_blockUpdate hA,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply, singleBlockCLM_apply]
  have heval : ξTilde (dx, dy, dω, dyT) =
      (∑ i : Fin m, ⟪χ i + P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ) +
      ⟪(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
        (2 * cy) • (y k - y (k - 1)), dy⟫_ℝ +
      ⟪r wk, dω⟫_ℝ - (2 * cy) * ⟪y k - y (k - 1), dyT⟫_ℝ := by
    change ζ₀ (dx, dy, dω, dyT) + fderiv ℝ q wk (dx, dy, dω, dyT) = _
    rw [(hq_fd wk).fderiv]
    simp only [ζ₀, pX, pY, pW, pYT, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.prod_apply, innerSL_apply_apply, fderivInnerCLM_apply,
      smul_eq_mul, PiLp.inner_apply, v, wk]
    have hφ_split' : ⟪ω k, fderiv ℝ P.φ (x k) dx⟫_ℝ +
        β * ⟪r (x k, y k, ω k, y (k - 1)), fderiv ℝ P.φ (x k) dx⟫_ℝ =
        ∑ i : Fin m,
          ⟪P.partialPhiAdj i (x k) (ω k + β • r (x k, y k, ω k, y (k - 1))), dx.ofLp i⟫_ℝ := by
      simpa only [inner_add_left, inner_smul_left, RCLike.conj_to_real] using hφ_split
    have hsum := Finset.sum_add_distrib (s := Finset.univ)
      (f := fun i : Fin m ↦ ⟪χ i, dx.ofLp i⟫_ℝ)
      (g := fun i : Fin m ↦
        ⟪P.partialPhiAdj i (x k) (ω k + β • r (x k, y k, ω k, y (k - 1))), dx.ofLp i⟫_ℝ)
    simp only [inner_add_right, inner_add_left, inner_smul_left, inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left, RCLike.conj_to_real]
    linarith [hφ_split', hsum, real_inner_comm dω (r (x k, y k, ω k, y (k - 1)))]
  have hr_le : ‖r wk‖ ≤ Cc * s :=
    (hRc2 hk2).trans (mul_le_mul_of_nonneg_left
      (by dsimp only [s]; linarith [norm_nonneg (x k - x (k - 1))]) hCc_pos.le)
  have hx_part : |∑ i : Fin m, ⟪χ i + P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ| ≤
      (LBarSum + mCard * (β * M_φ * ‖P.B‖ + β * M_φ * Cc)) * s * ‖(dx, dy, dω, dyT)‖ := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)).trans ?_
    calc ∑ i : Fin m, ‖χ i + P.partialPhiAdj i (x k) (ω k + β • r wk)‖ * ‖dx.ofLp i‖
        ≤ ∑ i : Fin m, ((LBar i + β * M_φ * ‖P.B‖ + β * M_φ * Cc) * s) * ‖(dx, dy, dω, dyT)‖ := by
          refine Finset.sum_le_sum fun i _ ↦
            mul_le_mul ?_ ((PiLp.norm_apply_le dx i).trans hdx_le)
              (norm_nonneg _) (by have := hU.LBar_nonneg i; positivity)
          have hdec : χ i + P.partialPhiAdj i (x k) (ω k + β • r wk) =
              (χ i + P.partialPhiAdj i (x k) (ω k)) + β • P.partialPhiAdj i (x k) (r wk) := by
            rw [map_add, map_smul]; abel
          have h2 : ‖β • P.partialPhiAdj i (x k) (r wk)‖ ≤ β * M_φ * Cc * s := by
            rw [norm_smul, Real.norm_of_nonneg hβ.le]
            calc β * ‖P.partialPhiAdj i (x k) (r wk)‖
                ≤ β * (‖P.partialPhiAdj i (x k)‖ * ‖r wk‖) :=
                  mul_le_mul_of_nonneg_left ((P.partialPhiAdj i _).le_opNorm _) hβ.le
              _ ≤ β * (M_φ * (Cc * s)) := by have := hMφ k i; gcongr
              _ = _ := by ring
          have h1 := hχ_bound i
          have h1s : LBar i * ‖x k - x (k - 1)‖ + β * M_φ * ‖P.B‖ * ‖y k - y (k - 1)‖ ≤
              (LBar i + β * M_φ * ‖P.B‖) * s := by
            have hcoeff_nn : 0 ≤ β * M_φ * ‖P.B‖ :=
              mul_nonneg (mul_nonneg hβ.le hMφ_pos.le) (norm_nonneg P.B)
            have hL_i := hU.LBar_nonneg i
            dsimp only [s]
            nlinarith [norm_nonneg (x k - x (k - 1)), norm_nonneg (y k - y (k - 1)),
              norm_nonneg (y (k - 1) - y (k - 2))]
          rw [hdec]
          have htri := norm_add_le (χ i + P.partialPhiAdj i (x k) (ω k))
            (β • P.partialPhiAdj i (x k) (r wk))
          linarith
      _ = _ := by
          simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, LBarSum, mCard]; ring
  have hy_part : |⟪(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
      (2 * cy) • (y k - y (k - 1)), dy⟫_ℝ| ≤
      (2 * L_h + β * ‖P.B.adjoint‖ * Cc + 2 * cy) * s * ‖(dx, dy, dω, dyT)‖ := by
    have hv_le : ‖(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
        (2 * cy) • (y k - y (k - 1))‖ ≤ (2 * L_h + β * ‖P.B.adjoint‖ * Cc + 2 * cy) * s := by
      have h3 : ‖β • P.B.adjoint (r wk)‖ ≤ β * ‖P.B.adjoint‖ * Cc * s := by
        rw [norm_smul, Real.norm_of_nonneg hβ.le]
        exact (mul_le_mul_of_nonneg_left ((P.B.adjoint.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hr_le (norm_nonneg _))) hβ.le).trans_eq (by ring)
      have hys : ‖y k - y (k - 1)‖ ≤ s := by
        dsimp only [s]
        linarith [norm_nonneg (x k - x (k - 1)), norm_nonneg (y (k - 1) - y (k - 2))]
      have h4 : ‖(2 * cy) • (y k - y (k - 1))‖ ≤ (2 * cy) * s := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hys (by positivity)
      have h1 := hRy.trans (mul_le_mul_of_nonneg_left hys (by positivity))
      have h2 := norm_add_le ((gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk))
        ((2 * cy) • (y k - y (k - 1)))
      have h2' := norm_add_le (gradient P.h (y k) + P.B.adjoint (ω k)) (β • P.B.adjoint (r wk))
      linarith
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hv_le hdy_le (norm_nonneg _) (by positivity))
  have hω_part : |⟪r wk, dω⟫_ℝ| ≤ Cc * s * ‖(dx, dy, dω, dyT)‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hr_le hdω_le (norm_nonneg _) (by positivity))
  have hyT_part : |(2 * cy) * ⟪y k - y (k - 1), dyT⟫_ℝ| ≤ (2 * cy) * s * ‖(dx, dy, dω, dyT)‖ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * cy)]
    have hy_le : ‖y k - y (k - 1)‖ ≤ s := by
      dsimp only [s]; linarith [norm_nonneg (x k - x (k - 1)), norm_nonneg (y (k - 1) - y (k - 2))]
    calc (2 * cy) * |⟪y k - y (k - 1), dyT⟫_ℝ|
        ≤ (2 * cy) * (‖y k - y (k - 1)‖ * ‖dyT‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (y k - y (k - 1)) dyT) (by positivity)
      _ ≤ (2 * cy) * (s * ‖(dx, dy, dω, dyT)‖) := by gcongr
      _ = (2 * cy) * s * ‖(dx, dy, dω, dyT)‖ := by ring
  rw [Real.norm_eq_abs, heval]
  have habs1 := abs_sub
    ((∑ i : Fin m, ⟪χ i + P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ) +
      ⟪(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
        (2 * cy) • (y k - y (k - 1)), dy⟫_ℝ + ⟪r wk, dω⟫_ℝ)
    ((2 * cy) * ⟪y k - y (k - 1), dyT⟫_ℝ)
  have habs2 := abs_add_le
    ((∑ i : Fin m, ⟪χ i + P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ) +
      ⟪(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
        (2 * cy) • (y k - y (k - 1)), dy⟫_ℝ)
    ⟪r wk, dω⟫_ℝ
  have habs3 := abs_add_le
    (∑ i : Fin m, ⟪χ i + P.partialPhiAdj i (x k) (ω k + β • r wk), dx.ofLp i⟫_ℝ)
    ⟪(gradient P.h (y k) + P.B.adjoint (ω k)) + β • P.B.adjoint (r wk) +
      (2 * cy) • (y k - y (k - 1)), dy⟫_ℝ
  have hcoeff : LBarSum + mCard * (β * M_φ * ‖P.B‖ + β * M_φ * Cc) +
      (2 * L_h + β * ‖P.B.adjoint‖ * Cc + 2 * cy) + Cc + 2 * cy ≤ b₀ := by dsimp only [b₀]; linarith
  have hmul : _ ≤ b₀ * (s * ‖(dx, dy, dω, dyT)‖) :=
    mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hs_nn (norm_nonneg _))
  change _ ≤ b₀ * s * ‖(dx, dy, dω, dyT)‖
  linarith [habs1, habs2, habs3, hx_part, hy_part, hω_part, hyT_part]

private lemma subseq_prev_tendsto {α : Type*} [NormedAddCommGroup α]
    {z : ℕ → α} {zStar : α} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hz_lim : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 zStar))
    (hz_diff : Tendsto (fun k ↦ ‖z (k + 1) - z k‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ z (φ n - 1)) atTop (𝓝 zStar) := by
  have hdiff_sub : Tendsto (fun n ↦ z (φ n) - z (φ n - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz_diff ε hε
    refine ⟨N + 1, fun n hn ↦ ?_⟩
    have hle : N + 1 ≤ φ n := hn.trans (hφ.id_le n)
    have hsub : φ n - 1 + 1 = φ n := by omega
    have h1 := hN (φ n - 1) (by omega)
    rw [hsub] at h1
    simpa only [Real.dist_eq, sub_zero, abs_norm] using h1
  simpa only [sub_sub_cancel, sub_zero] using hz_lim.sub hdiff_sub

/-- Continuity condition (`mADMM.tex:1094-1102`): if `(x^{φ n}, y^{φ n}, ω^{φ n}, y^{φ n - 1})`
converges to `wStar`, then `L̃_β(wStar)` is finite and
`L̃_β(x^{φ n}, y^{φ n}, ω^{φ n}, y^{φ n - 1})` converges to `L̃_β(wStar)`. -/
theorem lyapunovFunc_tendsto_of_subseq
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {wStar : PiLp 2 E × Y × W × Y}
    (hw_lim : Tendsto (fun n ↦ (x (φ n), y (φ n), ω (φ n), y (φ n - 1))) atTop (𝓝 wStar)) :
    lyapunovFunc P β L_h σ_B wStar ≠ ⊥ ∧
    lyapunovFunc P β L_h σ_B wStar ≠ ⊤ ∧
    Tendsto (fun n ↦ (lyapunovFunc P β L_h σ_B (x (φ n), y (φ n), ω (φ n), y (φ n - 1))).toReal)
      atTop (𝓝 (lyapunovFunc P β L_h σ_B wStar).toReal) := by
  obtain ⟨_, _, _, _, _, hx_diff, hy_diff, hω_diff⟩ := prop_delta_converge hA T hParam
  have hx_lim : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 wStar.1) :=
    continuous_fst.continuousAt.tendsto.comp hw_lim
  have hy_lim : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 wStar.2.1) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hw_lim
  have hω_lim : Tendsto (fun n ↦ ω (φ n)) atTop (𝓝 wStar.2.2.1) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hw_lim
  have hz_prev_lim : ∀ i : Fin m, Tendsto
      (fun n ↦ (cyclicPoint (x (φ n - 1)) (x (φ n)) (i : ℕ), y (φ n - 1), ω (φ n - 1)))
      atTop (𝓝 (wStar.1, wStar.2.1, wStar.2.2.1)) := fun i ↦ by
    have hcyc : Tendsto (fun n ↦ cyclicPoint (x (φ n - 1)) (x (φ n)) (i : ℕ))
        atTop (𝓝 wStar.1) := by
      have hprev := subseq_prev_tendsto hφ hx_lim hx_diff
      have hdist : Tendsto (fun n ↦ ‖x (φ n) - cyclicPoint (x (φ n - 1)) (x (φ n)) (i : ℕ)‖)
          atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ norm_sub_cyclicPoint_le (x (φ n - 1)) (x (φ n)) (i : ℕ))
          (tendsto_zero_iff_norm_tendsto_zero.1 (by simpa only [sub_self] using hx_lim.sub hprev))
      simpa only [sub_sub_cancel, sub_zero] using
        hx_lim.sub (tendsto_zero_iff_norm_tendsto_zero.2 hdist)
    exact hcyc.prodMk_nhds ((subseq_prev_tendsto hφ hy_lim hy_diff).prodMk_nhds
      (subseq_prev_tendsto hφ hω_lim hω_diff))
  have hxi_lim : ∀ i : Fin m, Tendsto (fun n ↦ (x (φ n)).ofLp i) atTop (𝓝 (wStar.1.ofLp i)) :=
    fun i ↦ (((continuous_apply i).comp
      (PiLp.continuousLinearEquiv 2 ℝ E).continuous).tendsto wStar.1).comp hx_lim
  have hu_tend : ∀ (i : Fin m) (xi : E i),
      Tendsto (fun n ↦ u i ((x (φ n)).ofLp i)
          (cyclicPoint (x (φ n - 1)) (x (φ n)) (i : ℕ), y (φ n - 1), ω (φ n - 1)))
        atTop (𝓝 (P.smoothLag β wStar.1 wStar.2.1 wStar.2.2.1)) ∧
      Tendsto (fun n ↦ u i xi
          (cyclicPoint (x (φ n - 1)) (x (φ n)) (i : ℕ), y (φ n - 1), ω (φ n - 1)))
        atTop (𝓝 (u i xi (wStar.1, wStar.2.1, wStar.2.2.1))) := fun i xi ↦ by
    have hu_cont := (T.is_surrogate i).continuous
    refine ⟨?_, (hu_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds (hz_prev_lim i))⟩
    rw [← (T.is_surrogate i).self_eq (wStar.1, wStar.2.1, wStar.2.2.1)]
    exact (hu_cont.tendsto _).comp ((hxi_lim i).prodMk_nhds (hz_prev_lim i))
  have hg_ne_top : ∀ i : Fin m, P.g i (wStar.1.ofLp i) ≠ ⊤ := fun i htop ↦ by
    obtain ⟨hu_lhs, hu_rhs⟩ := hu_tend i ((x 1).ofLp i)
    set L : ℝ := u i ((x 1).ofLp i) (wStar.1, wStar.2.1, wStar.2.2.1) +
      (P.g i ((x 1).ofLp i)).toReal - P.smoothLag β wStar.1 wStar.2.1 wStar.2.2.1 + 1
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu_lhs (1 / 4) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hu_rhs (1 / 4) (by norm_num)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 ((hxi_lim i).eventually
      (hA.g_lsc i (wStar.1.ofLp i) (L : EReal)
        (by dsimp only; rw [htop]; exact EReal.coe_lt_top L)))
    set n := max (max N₁ N₂) (max N₃ 1)
    have hφn1 : 1 ≤ φ n := by have := hφ.id_le n; simp only [id_eq] at this; omega
    have hsub : φ n - 1 + 1 = φ n := by omega
    have hmin := T.x_update (φ n - 1) i ((x 1).ofLp i)
    rw [hsub] at hmin
    have htn := T.x_dom (φ n) i hφn1; have hbn := hA.g_ne_bot i ((x (φ n)).ofLp i)
    rw [← EReal.coe_toReal htn hbn, ← EReal.coe_toReal (T.x_dom 1 i le_rfl) (hA.g_ne_bot i _),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
    have hlt_g : (L : EReal) < ((P.g i ((x (φ n)).ofLp i)).toReal : EReal) := by
      rw [EReal.coe_toReal htn hbn]; exact hN₃ n ((le_max_left N₃ 1).trans (le_max_right _ _))
    rw [EReal.coe_lt_coe_iff] at hlt_g
    have hb1 := Real.dist_eq _ _ ▸ hN₁ n ((le_max_left N₁ N₂).trans (le_max_left _ _))
    have hb2 := Real.dist_eq _ _ ▸ hN₂ n ((le_max_right N₁ N₂).trans (le_max_left _ _))
    rw [abs_lt] at hb1 hb2; dsimp only [L] at hlt_g hb1 hb2; linarith
  have hg_tendsto : ∀ i : Fin m,
      Tendsto (fun n ↦ (P.g i ((x (φ n)).ofLp i)).toReal) atTop
        (𝓝 (P.g i (wStar.1.ofLp i)).toReal) := fun i ↦ by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hstar_bot := hA.g_ne_bot i (wStar.1.ofLp i); have hstar_top := hg_ne_top i
    have hlsc : ∀ᶠ n in atTop,
        (P.g i (wStar.1.ofLp i)).toReal - ε < (P.g i ((x (φ n)).ofLp i)).toReal := by
      have hlt : (((P.g i (wStar.1.ofLp i)).toReal - ε : ℝ) : EReal) < P.g i (wStar.1.ofLp i) := by
        conv_rhs => rw [← EReal.coe_toReal hstar_top hstar_bot]
        rw [EReal.coe_lt_coe_iff]; linarith
      filter_upwards [(hxi_lim i).eventually (hA.g_lsc i (wStar.1.ofLp i) _ hlt),
        eventually_ge_atTop 1] with n hn _
      have hφn1 : 1 ≤ φ n := by have := hφ.id_le n; simp only [id_eq] at this; omega
      rw [← EReal.coe_toReal (T.x_dom (φ n) i hφn1) (hA.g_ne_bot i _)] at hn
      exact EReal.coe_lt_coe_iff.1 hn
    obtain ⟨hu_lhs, hu_rhs⟩ := hu_tend i (wStar.1.ofLp i)
    rw [(T.is_surrogate i).self_eq (wStar.1, wStar.2.1, wStar.2.2.1)] at hu_rhs
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu_lhs (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hu_rhs (ε / 4) (by linarith)
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 hlsc
    refine ⟨max (max N₁ N₂) (max N₃ 1), fun n hn ↦ ?_⟩
    have hφn1 : 1 ≤ φ n := by have := hφ.id_le n; simp only [id_eq] at this; omega
    have hsub : φ n - 1 + 1 = φ n := by omega
    have hmin := T.x_update (φ n - 1) i (wStar.1.ofLp i); rw [hsub] at hmin
    rw [← EReal.coe_toReal (T.x_dom (φ n) i hφn1) (hA.g_ne_bot i _),
      ← EReal.coe_toReal hstar_top hstar_bot, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmin
    have hb1 := Real.dist_eq _ _ ▸ hN₁ n (by omega)
    have hb2 := Real.dist_eq _ _ ▸ hN₂ n (by omega)
    have hlow := hN₃ n (by omega)
    rw [abs_lt] at hb1 hb2; rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hwStar_eq : lyapunovFunc P β L_h σ_B wStar =
      ((P.smoothLag β wStar.1 wStar.2.1 wStar.2.2.1 +
        ∑ i : Fin m, (P.g i (wStar.1.ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖wStar.2.1 - wStar.2.2.2‖ ^ 2 : ℝ) : EReal) := by
    rw [lyapunovFunc_def, Problem.augLag_def,
      sepG_eq_coe (fun i ↦ hA.g_ne_bot i _) hg_ne_top, ← EReal.coe_add, ← EReal.coe_add]
  have hsmooth_cont : Continuous
      (fun z : PiLp 2 E × Y × W × Y ↦ P.smoothLag β z.1 z.2.1 z.2.2.1) := by
    simp_rw [Problem.smoothLag_def]
    exact (((hA.f_cont.comp continuous_fst).add
      (hA.h_diff.continuous.comp (continuous_fst.comp continuous_snd))).add
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).inner (𝕜 := ℝ)
        ((hA.φ_contDiff.continuous.comp continuous_fst).add
          (P.B.continuous.comp (continuous_fst.comp continuous_snd))))).add
      (continuous_const.mul
        (((hA.φ_contDiff.continuous.comp continuous_fst).add
          (P.B.continuous.comp (continuous_fst.comp continuous_snd))).norm.pow 2))
  have hpen_cont : Continuous
      (fun z : PiLp 2 E × Y × W × Y ↦
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖z.2.1 - z.2.2.2‖ ^ 2) :=
    continuous_const.mul
      (((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp (continuous_snd.comp continuous_snd))).norm.pow 2)
  have hlim_real : Tendsto
      (fun n ↦ P.smoothLag β (x (φ n)) (y (φ n)) (ω (φ n)) +
        ∑ i : Fin m, (P.g i ((x (φ n)).ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (φ n) - y (φ n - 1)‖ ^ 2)
      atTop
      (𝓝 (P.smoothLag β wStar.1 wStar.2.1 wStar.2.2.1 +
        ∑ i : Fin m, (P.g i (wStar.1.ofLp i)).toReal +
        3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖wStar.2.1 - wStar.2.2.2‖ ^ 2)) :=
    (((hsmooth_cont.tendsto wStar).comp hw_lim).add
      (tendsto_finset_sum' Finset.univ fun i _ ↦ hg_tendsto i)).add
      ((hpen_cont.tendsto wStar).comp hw_lim)
  refine ⟨by rw [hwStar_eq]; exact EReal.coe_ne_bot _,
    by rw [hwStar_eq]; exact EReal.coe_ne_top _, ?_⟩
  rw [hwStar_eq, EReal.toReal_coe]
  refine hlim_real.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
  have hφn1 : 1 ≤ φ n := by have := hφ.id_le n; simp only [id_eq] at this; omega
  dsimp only; rw [lyapunovFunc_eq_coe_of_one_le hA T hφn1, EReal.toReal_coe]

/-- Compactness and attraction of the cluster point set `Ω` of a bounded sequence in a
proper normed space (`mADMM.tex:1094-1096`). -/
theorem clusterSet_compact_and_infDist_tendsto
    {H : Type*} [NormedAddCommGroup H] [ProperSpace H] {w : ℕ → H}
    (hBw : Bornology.IsBounded (Set.range w)) :
    let Ω : Set H := {w₀ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ w (φ n)) atTop (𝓝 w₀)}
    Ω.Nonempty ∧ IsCompact Ω ∧ Tendsto (fun k ↦ Metric.infDist (w k) Ω) atTop (𝓝 0) := by
  dsimp only
  let Ω : Set H := {w₀ | ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n ↦ w (φ n)) atTop (𝓝 w₀)}
  have hcl_comp : IsCompact (closure (Set.range w)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hBw.closure
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨w₀, _, φ, hφ, hlim⟩ := hcl_comp.tendsto_subseq fun k ↦ subset_closure ⟨k, rfl⟩
    exact ⟨w₀, φ, hφ, hlim⟩
  have hΩ_closed : IsClosed Ω := by
    rw [← isSeqClosed_iff_isClosed]; intro u w₀ hu hlim
    have hex : ∀ (n m : ℕ), ∃ k : ℕ, m < k ∧ dist (w k) (u n) < 1 / ((n : ℝ) + 1) := fun n m ↦ by
      obtain ⟨φ, hφ, hφlim⟩ := hu n
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hφlim (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨φ (max N (m + 1)),
        lt_of_lt_of_le (Nat.lt_succ_self m) ((le_max_right N (m + 1)).trans (hφ.id_le _)),
        hN _ (le_max_left _ _)⟩
    let ψ : ℕ → ℕ := Nat.rec (hex 0 0).choose fun n prev ↦ (hex (n + 1) prev).choose
    have hψ_mono : StrictMono ψ :=
      strictMono_nat_of_lt_succ fun n ↦ (hex (n + 1) (ψ n)).choose_spec.1
    have hψ_dist : ∀ n : ℕ, dist (w (ψ n)) (u n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      cases n with
      | zero => exact (hex 0 0).choose_spec.2
      | succ n => exact (hex (n + 1) (ψ n)).choose_spec.2
    refine ⟨ψ, hψ_mono, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hd1 : dist (w (ψ n)) (u n) < ε / 2 := by
      have hk2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
      exact (hψ_dist n).trans_le (le_trans (by gcongr) hN₂.le)
    calc dist (w (ψ n)) w₀ ≤ dist (w (ψ n)) (u n) + dist (u n) w₀ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hd1 (hN₁ n ((le_max_left N₁ N₂).trans hn))
      _ = ε := add_halves ε
  have hΩ_comp : IsCompact Ω :=
    hcl_comp.of_isClosed_subset hΩ_closed fun w₀ ⟨φ, _, hlim⟩ ↦
      isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ subset_closure ⟨φ n, rfl⟩)
  refine ⟨hΩ_ne, hΩ_comp, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ Metric.infDist (w k) Ω := fun N ↦ by
    obtain ⟨k, hk, hge⟩ := hnot N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hge; exact ⟨k, hk, hge⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := (hex (φ n + 1)).choose_spec.1; change φ n < (hex (φ n + 1)).choose; omega
  have hφ_ge : ∀ n : ℕ, ε ≤ Metric.infDist (w (φ n)) Ω := fun n ↦ by
    cases n with
    | zero => exact (hex 0).choose_spec.2
    | succ n => exact (hex (φ n + 1)).choose_spec.2
  obtain ⟨w₀, _, ψ, hψ, hsub⟩ := hcl_comp.tendsto_subseq fun n ↦ subset_closure ⟨φ n, rfl⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hsub ε hε
  have hw₀_mem : w₀ ∈ Ω := ⟨φ ∘ ψ, hφ_mono.comp hψ, hsub⟩
  have hlt := (Metric.infDist_le_dist_of_mem hw₀_mem).trans_lt (hN N le_rfl)
  dsimp only [Function.comp_apply] at hlt
  linarith [hφ_ge (ψ N), hlt]

/-- Uniformization of the Kurdyka--Łojasiewicz property (`mADMM.tex:1103-1108`) over a
nonempty compact set `Ω` on which `Φ` takes constant finite value `c_star`. -/
theorem exists_uniform_lojasiewicz_of_isCompact
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Φ : H → EReal} {Ω : Set H} {c_star σL : ℝ}
    (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty) (hσL : σL ∈ Set.Ico 0 1)
    (hconst : ∀ w₀ ∈ Ω, Φ w₀ = (c_star : EReal))
    (hkl : ∀ w₀ ∈ Ω, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∃ c > (0 : ℝ),
      VariationalAnalysis.SatisfiesSubdiffKLOn Φ (Metric.ball w₀ r)
        (Φ w₀).toReal η (TauCeti.lojasiewiczProfile c σL)) :
    ∃ ε > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ C_kl > (0 : ℝ),
      VariationalAnalysis.SatisfiesSubdiffKLOn Φ {z : H | Metric.infDist z Ω < ε}
        c_star η₀ (TauCeti.lojasiewiczProfile C_kl σL) := by
  have hex : ∀ w : Ω, ∃ (r η c : ℝ), 0 < r ∧ 0 < η ∧ 0 < c ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn Φ (Metric.ball w.1 r)
        c_star η (TauCeti.lojasiewiczProfile c σL) := fun w ↦ by
    obtain ⟨r, hr, η, hη, c, hc, hsat⟩ := hkl w.1 w.2
    rw [hconst w.1 w.2, EReal.toReal_coe] at hsat
    exact ⟨r, η, c, hr, hη, hc, hsat⟩
  choose r η c hr_pos hη_pos hc_pos hsat using hex
  obtain ⟨s, hs_cover⟩ := hΩ_comp.elim_finite_subcover
    (fun w : Ω ↦ Metric.ball w.1 (r w / 2)) (fun _ ↦ Metric.isOpen_ball)
    fun w hw ↦ Set.mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨w, hw⟩))⟩
  have hs_ne : s.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hΩ_ne; obtain ⟨w, hw, _⟩ := Set.mem_iUnion₂.1 (hs_cover hw₀); exact ⟨w, hw⟩
  let ε : ℝ := s.inf' hs_ne fun w ↦ r w / 2
  let η₀ : ℝ := s.inf' hs_ne fun w ↦ η w
  let C_kl : ℝ := ∑ w ∈ s, c w
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff hs_ne).2 fun w _ ↦ half_pos (hr_pos w)
  have hη₀_pos : 0 < η₀ := (Finset.lt_inf'_iff hs_ne).2 fun w _ ↦ hη_pos w
  have hCkl_pos : 0 < C_kl := Finset.sum_pos (fun w _ ↦ hc_pos w) hs_ne
  refine ⟨ε, hε_pos, η₀, hη₀_pos, C_kl, hCkl_pos,
    TauCeti.isDesingularizingOn_lojasiewiczProfile hη₀_pos hCkl_pos hσL,
    fun z hz hbot htop hval ξ hξ ↦ ?_⟩
  obtain ⟨w₀, hw₀Ω, hzw₀⟩ := (Metric.infDist_lt_iff hΩ_ne).1 hz
  obtain ⟨w, hws, hw₀w⟩ := Set.mem_iUnion₂.1 (hs_cover hw₀Ω)
  have hzw : z ∈ Metric.ball w.1 (r w) := by
    rw [Metric.mem_ball] at hw₀w ⊢
    have hε_le : ε ≤ r w / 2 := Finset.inf'_le (f := fun u ↦ r u / 2) hws
    linarith [dist_triangle z w₀ w.1]
  have hη_le : η₀ ≤ η w := Finset.inf'_le (f := fun u ↦ η u) hws
  have h1 := (hsat w).2 z hzw hbot htop ⟨hval.1, by linarith [hval.2]⟩ ξ hξ
  set t : ℝ := (Φ z).toReal - c_star
  have ht_pos : 0 < t := sub_pos.2 hval.1
  rw [TauCeti.deriv_lojasiewiczProfile hσL.2 ht_pos] at h1 ⊢
  have hcw_le : c w ≤ C_kl := Finset.single_le_sum (fun u _ ↦ (hc_pos u).le) hws
  have hnonneg : 0 ≤ t ^ (-σL) * ‖ξ‖ := mul_nonneg (Real.rpow_nonneg ht_pos.le _) (norm_nonneg ξ)
  calc (1 : ℝ) ≤ c w * t ^ (-σL) * ‖ξ‖ := h1
    _ = c w * (t ^ (-σL) * ‖ξ‖) := by ring
    _ ≤ C_kl * (t ^ (-σL) * ‖ξ‖) := mul_le_mul_of_nonneg_right hcw_le hnonneg
    _ = C_kl * t ^ (-σL) * ‖ξ‖ := by ring

/-- Lower boundedness of `{L̃_β(x^{k+1}, y^{k+1}, ω^{k+1}, y^k)}_{k ≥ 0}` along a bounded-
difference trajectory (`mADMM.tex:1076-1081`). -/
theorem lyapunovFunc_seq_bddBelow
    (hA : StandingAssumptions P L_h σ_B ν) (T : MADMMTrajectory P β L_h u x y ω)
    (hParam : ParamCondition P β L_h σ_B μ_B δTilde u η D underlineEta x y ω)
    (hanti : ∀ k ≥ 1,
      (lyapunovFunc P β L_h σ_B (x (k + 1), y (k + 1), ω (k + 1), y k)).toReal ≤
        (lyapunovFunc P β L_h σ_B (x k, y k, ω k, y (k - 1))).toReal) :
    BddBelow (Set.range fun k : ℕ ↦
      (lyapunovFunc P β L_h σ_B (x (k + 1), y (k + 1), ω (k + 1), y k)).toReal) := by
  have hβ := T.β_pos; have hσ := hA.σ_B_pos; have hL := hA.L_h_pos
  have hδ1 : 0 < δTilde - 1 := sub_pos.2 hParam.δTilde_gt_one
  obtain ⟨_, _, hnu_rec, _, _, _, hy_diff, _⟩ := prop_delta_converge hA T hParam
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hy_diff 1 zero_lt_one
  let cy : ℝ := 3 * (δTilde - 1) * (2 * L_h) ^ 2 / (β * σ_B)
  have hcy_pos : 0 < cy := by positivity
  refine ⟨min (ν - cy)
    ((lyapunovFunc P β L_h σ_B (x (N₁ + 1), y (N₁ + 1), ω (N₁ + 1), y N₁)).toReal - 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N₁ ≤ k
  · have hnu := hnu_rec (k + 1) (by omega)
    rw [lyapunovAugLag_def, augLag_eq_coe_of_one_le hA T (by omega),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hnu
    have hL_eq := lyapunovFunc_eq_coe_of_one_le hA T (Nat.le_add_left 1 k)
    simp only [Nat.add_sub_cancel] at hL_eq hnu
    dsimp only; rw [hL_eq, EReal.toReal_coe]
    have hd := hN₁ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    have hmul : cy * ‖y (k + 1) - y k‖ ^ 2 ≤ cy := by
      have hsq1 : ‖y (k + 1) - y k‖ ^ 2 ≤ 1 := by
        nlinarith [norm_nonneg (y (k + 1) - y k)]
      exact mul_le_of_le_one_right hcy_pos.le hsq1
    have hring : 3 * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (k + 1) - y k‖ ^ 2 +
        cy * ‖y (k + 1) - y k‖ ^ 2 =
        3 * δTilde * (2 * L_h) ^ 2 / (β * σ_B) * ‖y (k + 1) - y k‖ ^ 2 := by dsimp only [cy]; ring
    exact (min_le_left _ _).trans (by linarith)
  · push Not at hk
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show k + 1 ≤ N₁ + 1 by omega)
    have hd' : N₁ = k + d := by omega
    have hmono : ∀ j : ℕ,
        (lyapunovFunc P β L_h σ_B (x (k + j + 1), y (k + j + 1), ω (k + j + 1), y (k + j))).toReal ≤
          (lyapunovFunc P β L_h σ_B (x (k + 1), y (k + 1), ω (k + 1), y k)).toReal := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := hanti (k + j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hstep
        exact hstep.trans ih
    have hle :
        (lyapunovFunc P β L_h σ_B (x (N₁ + 1), y (N₁ + 1), ω (N₁ + 1), y N₁)).toReal ≤
          (lyapunovFunc P β L_h σ_B (x (k + 1), y (k + 1), ω (k + 1), y k)).toReal := by
      rw [hd']; exact hmono d
    exact (min_le_right _ _).trans (by linarith)


end

end Papers.arxiv_2201_07657

end
