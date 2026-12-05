module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Yuguang Fang, Haixia Zhang,
   Shuaishuai Guo, Dongfeng Yuan, "Cooperative Beamforming Design for Multiple RIS-Assisted
   Communication Systems", arXiv:2209.15156 (v1), https://arxiv.org/abs/2209.15156. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_15156.FractionalBeamforming
public import Papers.arxiv_2209_15156.PassiveBeamforming
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cooperative Beamforming Algorithm 1, Convergence Analysis, and Discrete Phase Shifts

Formalizes the alternating optimization algorithm (Algorithm 1), single-step feasibility and
monotonic objective improvement across Step 1 (Proposition 1), Step 2 (Proposition 2), and Step 3
(Proposition 3), uniform upper boundedness of the Lagrangian dual objective `f₂(α, W, φ)` via
`γ_k^{max}`, convergence and finite-step stopping of Algorithm 1 (Proposition 4 and Appendix D),
and the discrete RIS phase-shift quantization set (Section IV.B) from `arXiv:2209.15156v1`.

## Main declarations

- `AlgoState`, `AlgoState.IsFeasible`: Joint optimization state `(α, W, φ)` and feasibility
  predicate `α_k ≥ 0`, `∑_k ‖w_k‖² ≤ P_T`, and `|φ_{l,n}| = 1`.
- `algoStep1`, `algoStep1_isFeasible`, `algoStep1_increases_lagrangianDualObj`,
  `lagrangianDualObj_algoStep1_eq_sumRateObj`: Step 1 closed-form `α` update (Proposition 1).
- `algoStep2ClosedForm`, `IsOptimalActiveBeamformerUpdate`,
  `algoStep2ClosedForm_isOptimalActiveBeamformerUpdate`, `exists_optimalActiveBeamformerUpdate`,
  `step2_update_increases_lagrangianDualObj_of_optimal`: Step 2 active beamforming update
  (Proposition 2), global optimality in `(P2.1b)`, and unconditional existence.
- `algoStep3RIS`, `algoStep3`, `algoStep3RIS_isUnitModulus`,
  `algoStep3RIS_increases_lagrangianDualObj`, `algoStep3_isFeasible`,
  `algoStep3_increases_lagrangianDualObj`: Step 3 coordinate-descent phase sweep across all
  elements and RISs (Proposition 3).
- `algoStep`, `algoIter`, `algoStep_isFeasible`, `algoIter_isFeasible`,
  `algoStep_increases_lagrangianDualObj`, `algoIter_monotone_lagrangianDualObj`,
  `algoIter_monotone_sumRateObj`, `lagrangianDualObj_le_uniform_bound`,
  `prop4_algorithm1_converges`, `prop4_algorithm1_stopping_guaranteed`: Full outer iteration,
  monotone bounded convergence of `f₂(α^i, W^i, φ^i)`, and guaranteed stopping (Proposition 4).
- `discretePhaseAngles`, `norm_exp_I_mul_mem_discretePhaseAngles`: Uniform `b`-bit discrete RIS
  phase-shift angle set `ℱ = {0, Δθ, ..., (2^b - 1) Δθ}` (Section IV.B).

## Source correspondence

- `arXiv:2209.15156v1`, Section III.3 (Algorithm 1, Proposition 4), Section IV.B (discrete phase
  shift quantization), and Appendix D (convergence analysis).
-/

public section

namespace Papers.arxiv_2209_15156

open scoped BigOperators Matrix Topology

/-! ### Algorithm 1 State and Joint Feasibility -/

/-- Optimization state `(α, W, φ)` of Algorithm 1. -/
@[ext]
structure AlgoState (sys : MultiRISSystem) where
  /-- Auxiliary SINR dual vector `α ∈ ℝ^K`. -/
  alpha : Fin sys.numUsers → ℝ
  /-- Active transmit beamforming vectors `W = [w_1, ..., w_K]`. -/
  beam : BeamformingConfig sys
  /-- Passive RIS reflection vectors `φ_1, ..., φ_L`. -/
  phase : PhaseConfig sys

/-- Joint feasibility of an Algorithm 1 state: `α_k ≥ 0`, `∑_k ‖w_k‖² ≤ P_T`, and
`|φ_{l,n}| = 1`. -/
def AlgoState.IsFeasible {sys : MultiRISSystem} (s : AlgoState sys) : Prop :=
  (∀ k, 0 ≤ s.alpha k) ∧ IsPowerFeasible sys s.beam ∧ IsUnitModulusPhase sys s.phase

theorem AlgoState.isFeasible_def {sys : MultiRISSystem} (s : AlgoState sys) :
    s.IsFeasible =
      ((∀ k, 0 ≤ s.alpha k) ∧ IsPowerFeasible sys s.beam ∧ IsUnitModulusPhase sys s.phase) := by
  unfold AlgoState.IsFeasible
  rfl

/-! ### Step 1: Auxiliary Vector `α` Update (Proposition 1) -/

/-- Step 1 of Algorithm 1 (Proposition 1): closed-form auxiliary variable update `α_k^{op} =
γ_k`. -/
noncomputable def algoStep1 (sys : MultiRISSystem) (s : AlgoState sys) : AlgoState sys :=
  { s with alpha := optimalAlpha sys s.phase s.beam }

theorem algoStep1_def (sys : MultiRISSystem) (s : AlgoState sys) :
    algoStep1 sys s = { s with alpha := optimalAlpha sys s.phase s.beam } := by
  unfold algoStep1
  rfl

@[simp]
theorem algoStep1_alpha (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep1 sys s).alpha = optimalAlpha sys s.phase s.beam := by
  unfold algoStep1
  rfl

@[simp]
theorem algoStep1_beam (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep1 sys s).beam = s.beam := by
  unfold algoStep1
  rfl

@[simp]
theorem algoStep1_phase (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep1 sys s).phase = s.phase := by
  unfold algoStep1
  rfl

/-- Step 1 preserves joint state feasibility. -/
theorem algoStep1_isFeasible (sys : MultiRISSystem) {s : AlgoState sys} (hs : s.IsFeasible) :
    (algoStep1 sys s).IsFeasible := by
  rw [AlgoState.isFeasible_def] at hs ⊢
  exact ⟨fun k ↦ optimalAlpha_nonneg sys s.phase s.beam k, hs.2.1, hs.2.2⟩

/-- Step 1 monotonically increases the Lagrangian dual objective `f₂` (Proposition 1). -/
theorem algoStep1_increases_lagrangianDualObj (sys : MultiRISSystem) {s : AlgoState sys}
    (hs : s.IsFeasible) :
    lagrangianDualObj sys s.alpha s.phase s.beam ≤
      lagrangianDualObj sys (algoStep1 sys s).alpha (algoStep1 sys s).phase
        (algoStep1 sys s).beam := by
  rw [algoStep1_alpha, algoStep1_phase, algoStep1_beam]
  rw [AlgoState.isFeasible_def] at hs
  exact prop1_optimalAlpha_maximizes sys s.alpha s.phase s.beam hs.1

/-- Evaluating `f₂` after Step 1 recovers the original sum-rate objective `f(W, φ)`. -/
theorem lagrangianDualObj_algoStep1_eq_sumRateObj (sys : MultiRISSystem) (s : AlgoState sys) :
    lagrangianDualObj sys (algoStep1 sys s).alpha (algoStep1 sys s).phase
        (algoStep1 sys s).beam =
      sumRateObj sys s.phase s.beam := by
  rw [algoStep1_alpha, algoStep1_phase, algoStep1_beam]
  exact lagrangianDualObj_optimalAlpha_eq_sumRateObj sys s.phase s.beam

/-! ### Step 2: Active Beamforming Update (Proposition 2) -/

/-- Closed-form Step 2 update of Algorithm 1 (Proposition 2), updating `W` via
`w_k^{op}(λ^{op})` at `ξ = optimalXi`. -/
noncomputable def algoStep2ClosedForm (sys : MultiRISSystem) (s : AlgoState sys) :
    AlgoState sys :=
  let ξ := optimalXi sys s.alpha s.phase s.beam
  { s with
    beam := optimalBeamformer sys s.alpha s.phase ξ (optimalMultiplier sys s.alpha s.phase ξ) }

theorem algoStep2ClosedForm_def (sys : MultiRISSystem) (s : AlgoState sys) :
    algoStep2ClosedForm sys s =
      let ξ := optimalXi sys s.alpha s.phase s.beam
      { s with
        beam :=
          optimalBeamformer sys s.alpha s.phase ξ (optimalMultiplier sys s.alpha s.phase ξ) } := by
  unfold algoStep2ClosedForm
  rfl

@[simp]
theorem algoStep2ClosedForm_alpha (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep2ClosedForm sys s).alpha = s.alpha := by
  unfold algoStep2ClosedForm
  rfl

@[simp]
theorem algoStep2ClosedForm_beam (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep2ClosedForm sys s).beam =
      optimalBeamformer sys s.alpha s.phase (optimalXi sys s.alpha s.phase s.beam)
        (optimalMultiplier sys s.alpha s.phase (optimalXi sys s.alpha s.phase s.beam)) := by
  unfold algoStep2ClosedForm
  rfl

@[simp]
theorem algoStep2ClosedForm_phase (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep2ClosedForm sys s).phase = s.phase := by
  unfold algoStep2ClosedForm
  rfl

/-- Global optimality specification for a Step 2 active beamforming update `W'` at state `s`:
`W'` is power-feasible and maximizes `f_{2.1b}(·, ξ^{op})` over all power-feasible `W₀`. -/
def IsOptimalActiveBeamformerUpdate (sys : MultiRISSystem) (s : AlgoState sys)
    (W' : BeamformingConfig sys) : Prop :=
  IsPowerFeasible sys W' ∧
    ∀ W₀ : BeamformingConfig sys, IsPowerFeasible sys W₀ →
      quadTransformActiveObj sys s.alpha s.phase W₀ (optimalXi sys s.alpha s.phase s.beam) ≤
        quadTransformActiveObj sys s.alpha s.phase W' (optimalXi sys s.alpha s.phase s.beam)

theorem isOptimalActiveBeamformerUpdate_def (sys : MultiRISSystem) (s : AlgoState sys)
    (W' : BeamformingConfig sys) :
    IsOptimalActiveBeamformerUpdate sys s W' =
      (IsPowerFeasible sys W' ∧
        ∀ W₀ : BeamformingConfig sys, IsPowerFeasible sys W₀ →
          quadTransformActiveObj sys s.alpha s.phase W₀ (optimalXi sys s.alpha s.phase s.beam) ≤
            quadTransformActiveObj sys s.alpha s.phase W'
              (optimalXi sys s.alpha s.phase s.beam)) := by
  unfold IsOptimalActiveBeamformerUpdate
  rfl

/-- Under `P_T > 0` and invertibility of the zero-multiplier regularized Gram matrix
`∑_i |ξ_i|² h_i h_i^H`, the closed-form Step 2 update `algoStep2ClosedForm` achieves global
optimality in `(P2.1b)`. -/
theorem algoStep2ClosedForm_isOptimalActiveBeamformerUpdate (sys : MultiRISSystem)
    (s : AlgoState sys) (hPT : 0 < sys.maxPower)
    (hunit₀ : IsUnit
      (beamformingGramMatrix sys s.phase (optimalXi sys s.alpha s.phase s.beam) 0)) :
    IsOptimalActiveBeamformerUpdate sys s (algoStep2ClosedForm sys s).beam := by
  rw [isOptimalActiveBeamformerUpdate_def, algoStep2ClosedForm_beam]
  exact prop2_optimalBeamformer_globally_optimal sys s.alpha s.phase
    (optimalXi sys s.alpha s.phase s.beam) hPT hunit₀

private lemma continuous_finset_sum_fn {ι X M : Type*} [AddCommMonoid M]
    [TopologicalSpace X] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → X → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Unconditional existence of a globally optimal power-feasible Step 2 active beamformer `W'`
for any system and state (by compactness of the power ball `{W₀ | ∑_k ‖W₀ k‖² ≤ P_T}`). -/
theorem exists_optimalActiveBeamformerUpdate (sys : MultiRISSystem) (s : AlgoState sys) :
    ∃ W' : BeamformingConfig sys, IsOptimalActiveBeamformerUpdate sys s W' := by
  let S : Set (BeamformingConfig sys) := {W | IsPowerFeasible sys W}
  have h0_mem : (0 : BeamformingConfig sys) ∈ S := by
    simp [S, isPowerFeasible_def, sys.maxPower_nonneg]
  have hS_closed : IsClosed S := by
    have hcont_pow :
        Continuous (fun W : BeamformingConfig sys ↦ ∑ k : Fin sys.numUsers, ‖W k‖ ^ 2) :=
      continuous_finset_sum_fn _ _ fun k _ ↦ (continuous_norm.comp (continuous_apply k)).pow 2
    have hS_eq :
        S = (fun W : BeamformingConfig sys ↦ ∑ k : Fin sys.numUsers, ‖W k‖ ^ 2) ⁻¹'
          Set.Iic sys.maxPower := by
      ext W
      simp [S, isPowerFeasible_def]
    rw [hS_eq]
    exact isClosed_Iic.preimage hcont_pow
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : BeamformingConfig sys))
      (r := Real.sqrt sys.maxPower)).subset fun W hW ↦ ?_
    have hW_pow : ∑ k : Fin sys.numUsers, ‖W k‖ ^ 2 ≤ sys.maxPower := by
      simpa [S, isPowerFeasible_def] using hW
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    refine Real.le_sqrt_of_sq_le ?_
    exact le_trans (Finset.single_le_sum (f := fun i : Fin sys.numUsers ↦ ‖W i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)) hW_pow
  have hS_compact : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  let ξ := optimalXi sys s.alpha s.phase s.beam
  have hcont_obj : Continuous (fun W : BeamformingConfig sys ↦
      quadTransformActiveObj sys s.alpha s.phase W ξ) := by
    simp only [quadTransformActiveObj_def]
    refine continuous_finset_sum_fn _ _ fun k _ ↦ Continuous.sub ?_ ?_
    · refine continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul ?_))
      refine continuous_finset_sum_fn _ _ fun m _ ↦ continuous_const.mul ?_
      exact (PiLp.continuous_apply 2 _ m).comp (continuous_apply k)
    · refine continuous_const.mul ?_
      simp only [totalReceivedPowerPlusNoise_def, signalPower_def]
      refine (continuous_finset_sum_fn _ _ fun i _ ↦ ?_).add continuous_const
      refine (Continuous.norm ?_).pow 2
      refine continuous_finset_sum_fn _ _ fun m _ ↦ continuous_const.mul ?_
      exact (PiLp.continuous_apply 2 _ m).comp (continuous_apply i)
  obtain ⟨W', hW'_mem, hW'_max⟩ :=
    hS_compact.exists_isMaxOn ⟨0, h0_mem⟩ hcont_obj.continuousOn
  exact ⟨W', hW'_mem, fun W₀ hW₀ ↦ hW'_max hW₀⟩

/-- Any feasible Step 2 update `W'` satisfying `IsOptimalActiveBeamformerUpdate` monotonically
increases the Lagrangian dual objective `f₂(α, ·, φ)`. -/
theorem step2_update_increases_lagrangianDualObj_of_optimal (sys : MultiRISSystem)
    {s : AlgoState sys} (hs : s.IsFeasible) {W' : BeamformingConfig sys}
    (hopt : IsOptimalActiveBeamformerUpdate sys s W') :
    lagrangianDualObj sys s.alpha s.phase s.beam ≤
      lagrangianDualObj sys s.alpha s.phase W' := by
  rw [AlgoState.isFeasible_def] at hs
  rw [isOptimalActiveBeamformerUpdate_def] at hopt
  exact step2_update_increases_lagrangianDualObj sys s.alpha s.phase s.beam W'
    (optimalXi sys s.alpha s.phase s.beam)
    (fun k ↦ by linarith [hs.1 k]) hs.2.1 rfl hopt.1 hopt.2

/-! ### Step 3: Coordinate-Descent Passive Beamforming Sweep (Proposition 3) -/

/-- Coordinate-descent passive beamforming sweep across all elements `n = 0, ..., N_l - 1` of
RIS `l` (Proposition 3), refreshing `optimalEpsilon` before each element update. -/
noncomputable def algoStep3RIS (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (W : BeamformingConfig sys) (φ : PhaseConfig sys) (l : Fin sys.numRIS) : PhaseConfig sys :=
  Fin.foldl (sys.numElements l)
    (fun φCur n ↦ coordPhaseUpdate sys α φCur W (optimalEpsilon sys α φCur W) l n) φ

theorem algoStep3RIS_def (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (W : BeamformingConfig sys) (φ : PhaseConfig sys) (l : Fin sys.numRIS) :
    algoStep3RIS sys α W φ l =
      Fin.foldl (sys.numElements l)
        (fun φCur n ↦ coordPhaseUpdate sys α φCur W (optimalEpsilon sys α φCur W) l n) φ := by
  unfold algoStep3RIS
  rfl

/-- Step 3 of Algorithm 1: sequential passive beamforming sweep over all RISs `l = 0, ..., L - 1`.
-/
noncomputable def algoStep3 (sys : MultiRISSystem) (s : AlgoState sys) : AlgoState sys :=
  { s with
    phase := Fin.foldl sys.numRIS
      (fun φCur l ↦ algoStep3RIS sys s.alpha s.beam φCur l) s.phase }

theorem algoStep3_def (sys : MultiRISSystem) (s : AlgoState sys) :
    algoStep3 sys s =
      { s with
        phase := Fin.foldl sys.numRIS
          (fun φCur l ↦ algoStep3RIS sys s.alpha s.beam φCur l) s.phase } := by
  unfold algoStep3
  rfl

@[simp]
theorem algoStep3_alpha (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep3 sys s).alpha = s.alpha := by
  unfold algoStep3
  rfl

@[simp]
theorem algoStep3_beam (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep3 sys s).beam = s.beam := by
  unfold algoStep3
  rfl

@[simp]
theorem algoStep3_phase (sys : MultiRISSystem) (s : AlgoState sys) :
    (algoStep3 sys s).phase =
      Fin.foldl sys.numRIS (fun φCur l ↦ algoStep3RIS sys s.alpha s.beam φCur l) s.phase := by
  unfold algoStep3
  rfl

private lemma fin_foldl_preserves_and_rel {α : Type*} {P : α → Prop} {R : α → α → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (m : ℕ) (f : α → Fin m → α)
    (hfP : ∀ a i, P a → P (f a i))
    (hfR : ∀ a i, P a → R a (f a i))
    (a₀ : α) (ha₀ : P a₀) :
    P (Fin.foldl m f a₀) ∧ R a₀ (Fin.foldl m f a₀) := by
  induction m generalizing a₀ with
  | zero =>
    rw [Fin.foldl_zero]
    exact ⟨ha₀, hrefl a₀⟩
  | succ m ih =>
    rw [Fin.foldl_succ]
    obtain ⟨hP1, hR1⟩ := ih (fun x i ↦ f x i.succ) (fun a i ha ↦ hfP a i.succ ha)
      (fun a i ha ↦ hfR a i.succ ha) (f a₀ 0) (hfP a₀ 0 ha₀)
    exact ⟨hP1, htrans (hfR a₀ 0 ha₀) hR1⟩

/-- Sweeping across all elements of RIS `l` preserves the unit-modulus constraint `|φ_{l',n'}| = 1`.
-/
theorem algoStep3RIS_isUnitModulus (sys : MultiRISSystem) (α : Fin sys.numUsers → ℝ)
    (W : BeamformingConfig sys) (φ : PhaseConfig sys) (hφ : IsUnitModulusPhase sys φ)
    (l : Fin sys.numRIS) :
    IsUnitModulusPhase sys (algoStep3RIS sys α W φ l) := by
  rw [algoStep3RIS_def]
  exact (fin_foldl_preserves_and_rel (P := IsUnitModulusPhase sys) (R := fun _ _ ↦ True)
    (fun _ ↦ trivial) (fun _ _ ↦ trivial) (sys.numElements l)
    (fun φCur n ↦ coordPhaseUpdate sys α φCur W (optimalEpsilon sys α φCur W) l n)
    (fun φCur n hCur ↦ coordPhaseUpdate_isUnitModulus sys α φCur hCur W _ l n)
    (fun _ _ _ ↦ trivial) φ hφ).1

/-- Sweeping across all elements of RIS `l` monotonically increases `f₂(α, W, ·)`. -/
theorem algoStep3RIS_increases_lagrangianDualObj (sys : MultiRISSystem)
    (α : Fin sys.numUsers → ℝ) (hα : ∀ k, -1 ≤ α k) (W : BeamformingConfig sys)
    (φ : PhaseConfig sys) (hφ : IsUnitModulusPhase sys φ) (l : Fin sys.numRIS) :
    lagrangianDualObj sys α φ W ≤ lagrangianDualObj sys α (algoStep3RIS sys α W φ l) W := by
  rw [algoStep3RIS_def]
  exact (fin_foldl_preserves_and_rel (P := IsUnitModulusPhase sys)
    (R := fun φ₁ φ₂ ↦ lagrangianDualObj sys α φ₁ W ≤ lagrangianDualObj sys α φ₂ W)
    (fun _ ↦ le_rfl) (fun h1 h2 ↦ le_trans h1 h2) (sys.numElements l)
    (fun φCur n ↦ coordPhaseUpdate sys α φCur W (optimalEpsilon sys α φCur W) l n)
    (fun φCur n hCur ↦ coordPhaseUpdate_isUnitModulus sys α φCur hCur W _ l n)
    (fun φCur n hCur ↦ prop3_coordPhaseUpdate_increases_lagrangianDualObj sys α hα φCur hCur W l n)
    φ hφ).2

/-- Step 3 preserves joint state feasibility. -/
theorem algoStep3_isFeasible (sys : MultiRISSystem) {s : AlgoState sys} (hs : s.IsFeasible) :
    (algoStep3 sys s).IsFeasible := by
  rw [AlgoState.isFeasible_def] at hs ⊢
  rw [algoStep3_alpha, algoStep3_beam, algoStep3_phase]
  refine ⟨hs.1, hs.2.1, ?_⟩
  exact (fin_foldl_preserves_and_rel (P := IsUnitModulusPhase sys) (R := fun _ _ ↦ True)
    (fun _ ↦ trivial) (fun _ _ ↦ trivial) sys.numRIS
    (fun φCur l ↦ algoStep3RIS sys s.alpha s.beam φCur l)
    (fun φCur l hCur ↦ algoStep3RIS_isUnitModulus sys s.alpha s.beam φCur hCur l)
    (fun _ _ _ ↦ trivial) s.phase hs.2.2).1

/-- Step 3 monotonically increases the Lagrangian dual objective `f₂` (Proposition 3). -/
theorem algoStep3_increases_lagrangianDualObj (sys : MultiRISSystem) {s : AlgoState sys}
    (hs : s.IsFeasible) :
    lagrangianDualObj sys s.alpha s.phase s.beam ≤
      lagrangianDualObj sys (algoStep3 sys s).alpha (algoStep3 sys s).phase
        (algoStep3 sys s).beam := by
  rw [AlgoState.isFeasible_def] at hs
  rw [algoStep3_alpha, algoStep3_phase, algoStep3_beam]
  exact (fin_foldl_preserves_and_rel (P := IsUnitModulusPhase sys)
    (R := fun φ₁ φ₂ ↦ lagrangianDualObj sys s.alpha φ₁ s.beam ≤
      lagrangianDualObj sys s.alpha φ₂ s.beam)
    (fun _ ↦ le_rfl) (fun h1 h2 ↦ le_trans h1 h2) sys.numRIS
    (fun φCur l ↦ algoStep3RIS sys s.alpha s.beam φCur l)
    (fun φCur l hCur ↦ algoStep3RIS_isUnitModulus sys s.alpha s.beam φCur hCur l)
    (fun φCur l hCur ↦ algoStep3RIS_increases_lagrangianDualObj sys s.alpha
      (fun k ↦ by linarith [hs.1 k]) s.beam φCur hCur l)
    s.phase hs.2.2).2

/-! ### Full Outer Iteration, Uniform Upper Bound, and Proposition 4 (Appendix D) -/

/-- One full outer iteration of Algorithm 1, sequentially performing Step 1
(`α` update), Step 2 (`W` update via `step2`), and Step 3 (`φ` sweep across all RISs). -/
noncomputable def algoStep (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (s : AlgoState sys) : AlgoState sys :=
  let s₁ := algoStep1 sys s
  algoStep3 sys { s₁ with beam := step2 s₁ }

theorem algoStep_def (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (s : AlgoState sys) :
    algoStep sys step2 s =
      let s₁ := algoStep1 sys s
      algoStep3 sys { s₁ with beam := step2 s₁ } := by
  unfold algoStep
  rfl

/-- State trajectory `(α^i, W^i, φ^i)` generated by `i` outer iterations of Algorithm 1 starting
from initial state `s₀`. -/
noncomputable def algoIter (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys) :
    ℕ → AlgoState sys → AlgoState sys
  | 0, s₀ => s₀
  | i + 1, s₀ => algoStep sys step2 (algoIter sys step2 i s₀)

@[simp]
theorem algoIter_zero (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (s₀ : AlgoState sys) :
    algoIter sys step2 0 s₀ = s₀ := by
  unfold algoIter
  rfl

@[simp]
theorem algoIter_succ (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (i : ℕ) (s₀ : AlgoState sys) :
    algoIter sys step2 (i + 1) s₀ = algoStep sys step2 (algoIter sys step2 i s₀) := by
  conv_lhs => unfold algoIter

/-- One outer iteration of Algorithm 1 preserves joint state feasibility whenever `step2`
produces a power-feasible beamformer. -/
theorem algoStep_isFeasible (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsPowerFeasible sys (step2 s))
    {s : AlgoState sys} (hs : s.IsFeasible) :
    (algoStep sys step2 s).IsFeasible := by
  rw [algoStep_def]
  dsimp only
  have hs₁ : (algoStep1 sys s).IsFeasible := algoStep1_isFeasible sys hs
  have hs₂ :
      ({ algoStep1 sys s with beam := step2 (algoStep1 sys s) } : AlgoState sys).IsFeasible := by
    rw [AlgoState.isFeasible_def] at hs₁ ⊢
    exact ⟨hs₁.1, hstep2 _ (by rw [AlgoState.isFeasible_def]; exact hs₁), hs₁.2.2⟩
  exact algoStep3_isFeasible sys hs₂

/-- Every iterate `algoIter sys step2 i s₀` remains jointly feasible for all `i : ℕ`. -/
theorem algoIter_isFeasible (sys : MultiRISSystem) (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsPowerFeasible sys (step2 s))
    {s₀ : AlgoState sys} (hs₀ : s₀.IsFeasible) (i : ℕ) :
    (algoIter sys step2 i s₀).IsFeasible := by
  induction i with
  | zero => exact hs₀
  | succ i ih => exact algoStep_isFeasible sys step2 hstep2 ih

/-- Monotonicity of `f₂` across one full outer iteration of Algorithm 1 (`Appendix_D`):
`f₂(α^{i-1}, W^{i-1}, φ^{i-1}) ≤ f₂(α^i, W^i, φ^i)`. -/
theorem algoStep_increases_lagrangianDualObj (sys : MultiRISSystem)
    (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsOptimalActiveBeamformerUpdate sys s (step2 s))
    {s : AlgoState sys} (hs : s.IsFeasible) :
    lagrangianDualObj sys s.alpha s.phase s.beam ≤
      lagrangianDualObj sys (algoStep sys step2 s).alpha (algoStep sys step2 s).phase
        (algoStep sys step2 s).beam := by
  rw [algoStep_def]
  dsimp only
  let s₁ := algoStep1 sys s
  let s₂ : AlgoState sys := { s₁ with beam := step2 s₁ }
  have hs₁ : s₁.IsFeasible := algoStep1_isFeasible sys hs
  have hopt₂ : IsOptimalActiveBeamformerUpdate sys s₁ (step2 s₁) := hstep2 s₁ hs₁
  have hs₂ : s₂.IsFeasible := by
    rw [AlgoState.isFeasible_def] at hs₁ ⊢
    rw [isOptimalActiveBeamformerUpdate_def] at hopt₂
    exact ⟨hs₁.1, hopt₂.1, hs₁.2.2⟩
  calc
    lagrangianDualObj sys s.alpha s.phase s.beam
      ≤ lagrangianDualObj sys s₁.alpha s₁.phase s₁.beam :=
          algoStep1_increases_lagrangianDualObj sys hs
    _ ≤ lagrangianDualObj sys s₂.alpha s₂.phase s₂.beam :=
          step2_update_increases_lagrangianDualObj_of_optimal sys hs₁ hopt₂
    _ ≤ lagrangianDualObj sys (algoStep3 sys s₂).alpha (algoStep3 sys s₂).phase
          (algoStep3 sys s₂).beam :=
          algoStep3_increases_lagrangianDualObj sys hs₂

/-- The sequence `i ↦ f₂(α^i, W^i, φ^i)` generated by Algorithm 1 is monotonically non-decreasing.
-/
theorem algoIter_monotone_lagrangianDualObj (sys : MultiRISSystem)
    (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsOptimalActiveBeamformerUpdate sys s (step2 s))
    {s₀ : AlgoState sys} (hs₀ : s₀.IsFeasible) :
    Monotone (fun i ↦
      lagrangianDualObj sys (algoIter sys step2 i s₀).alpha (algoIter sys step2 i s₀).phase
        (algoIter sys step2 i s₀).beam) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [algoIter_succ]
  exact algoStep_increases_lagrangianDualObj sys step2 hstep2
    (algoIter_isFeasible sys step2 (fun s hs ↦ (hstep2 s hs).1) hs₀ i)

/-- The sum-rate objective sequence `i ↦ f(W^i, φ^i)` generated by Algorithm 1 is monotonically
non-decreasing (`f(W^i, φ^i) ≤ f(W^{i+1}, φ^{i+1})`). -/
theorem algoIter_monotone_sumRateObj (sys : MultiRISSystem)
    (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsOptimalActiveBeamformerUpdate sys s (step2 s))
    {s₀ : AlgoState sys} (hs₀ : s₀.IsFeasible) :
    Monotone (fun i ↦
      sumRateObj sys (algoIter sys step2 i s₀).phase (algoIter sys step2 i s₀).beam) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  let sCur := algoIter sys step2 i s₀
  let s₁ := algoStep1 sys sCur
  let s₂ : AlgoState sys := { s₁ with beam := step2 s₁ }
  have hsCur : sCur.IsFeasible :=
    algoIter_isFeasible sys step2 (fun s hs ↦ (hstep2 s hs).1) hs₀ i
  have hs₁ : s₁.IsFeasible := algoStep1_isFeasible sys hsCur
  have hopt₂ : IsOptimalActiveBeamformerUpdate sys s₁ (step2 s₁) := hstep2 s₁ hs₁
  have hs₂ : s₂.IsFeasible := by
    rw [AlgoState.isFeasible_def] at hs₁ ⊢
    rw [isOptimalActiveBeamformerUpdate_def] at hopt₂
    exact ⟨hs₁.1, hopt₂.1, hs₁.2.2⟩
  have hsNext : (algoIter sys step2 (i + 1) s₀).IsFeasible :=
    algoIter_isFeasible sys step2 (fun s hs ↦ (hstep2 s hs).1) hs₀ (i + 1)
  have hnext_eq : algoIter sys step2 (i + 1) s₀ = algoStep3 sys s₂ := by
    rw [algoIter_succ, algoStep_def]
  calc
    sumRateObj sys sCur.phase sCur.beam
      = lagrangianDualObj sys s₁.alpha s₁.phase s₁.beam :=
          (lagrangianDualObj_algoStep1_eq_sumRateObj sys sCur).symm
    _ ≤ lagrangianDualObj sys s₂.alpha s₂.phase s₂.beam :=
          step2_update_increases_lagrangianDualObj_of_optimal sys hs₁ hopt₂
    _ ≤ lagrangianDualObj sys (algoIter sys step2 (i + 1) s₀).alpha
          (algoIter sys step2 (i + 1) s₀).phase (algoIter sys step2 (i + 1) s₀).beam := by
          rw [hnext_eq]
          exact algoStep3_increases_lagrangianDualObj sys hs₂
    _ ≤ sumRateObj sys (algoIter sys step2 (i + 1) s₀).phase
          (algoIter sys step2 (i + 1) s₀).beam := by
          rw [AlgoState.isFeasible_def] at hsNext
          exact lagrangianDualObj_le_sumRateObj sys (algoIter sys step2 (i + 1) s₀).alpha
            (algoIter sys step2 (i + 1) s₀).phase (algoIter sys step2 (i + 1) s₀).beam
            fun k ↦ by linarith [hsNext.1 k]

/-- Uniform upper bound (`Appendix_D`): there exists `M_ub : ℝ` independent of `(α, φ, W)` such
that `f₂(α, W, φ) ≤ f(W, φ) ≤ ∑_k log(1 + γ_k^{max}) ≤ M_ub` for all feasible `(α, φ, W)`. -/
theorem lagrangianDualObj_le_uniform_bound (sys : MultiRISSystem) :
    ∃ M_ub : ℝ,
      ∀ (α : Fin sys.numUsers → ℝ), (∀ k, 0 ≤ α k) →
        ∀ (φ : PhaseConfig sys), IsUnitModulusPhase sys φ →
          ∀ (W : BeamformingConfig sys), IsPowerFeasible sys W →
            lagrangianDualObj sys α φ W ≤ M_ub := by
  obtain ⟨B, _hB_nonneg, hB⟩ := exists_equivChannelRow_norm_bound sys
  let γ_ub : Fin sys.numUsers → ℝ := fun k ↦ sys.maxPower * B k / sys.noisePower
  refine ⟨∑ k : Fin sys.numUsers, Real.log (1 + γ_ub k), fun α hα φ hφ W hW ↦ ?_⟩
  refine le_trans (lagrangianDualObj_le_sumRateObj sys α φ W fun k ↦ by linarith [hα k]) ?_
  rw [sumRateObj_def]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hsinr_nonneg : 0 ≤ userSinr sys φ W k := userSinr_nonneg sys φ W k
  have hsinr_le : userSinr sys φ W k ≤ γ_ub k := by
    refine le_trans (userSinr_le_maxUserSinr sys φ W hW k) ?_
    rw [maxUserSinr_def]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hB φ hφ k) sys.maxPower_nonneg)
      (le_of_lt sys.noisePower_pos)
  exact Real.log_le_log (by linarith) (by linarith)

/-- Proposition 4 (Appendix D): starting from any feasible initialization `s₀`, the
Lagrangian dual objective sequence `i ↦ f₂(α^i, W^i, φ^i)` generated by Algorithm 1 is monotone
and bounded above, and hence converges to a finite limit `L_lim : ℝ`. -/
theorem prop4_algorithm1_converges (sys : MultiRISSystem)
    (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsOptimalActiveBeamformerUpdate sys s (step2 s))
    {s₀ : AlgoState sys} (hs₀ : s₀.IsFeasible) :
    ∃ L_lim : ℝ,
      Filter.Tendsto
        (fun i ↦
          lagrangianDualObj sys (algoIter sys step2 i s₀).alpha (algoIter sys step2 i s₀).phase
            (algoIter sys step2 i s₀).beam)
        Filter.atTop (nhds L_lim) := by
  let f : ℕ → ℝ := fun i ↦
    lagrangianDualObj sys (algoIter sys step2 i s₀).alpha (algoIter sys step2 i s₀).phase
      (algoIter sys step2 i s₀).beam
  have hmono : Monotone f := algoIter_monotone_lagrangianDualObj sys step2 hstep2 hs₀
  obtain ⟨M_ub, hM_ub⟩ := lagrangianDualObj_le_uniform_bound sys
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨M_ub, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hsi := algoIter_isFeasible sys step2 (fun s hs ↦ (hstep2 s hs).1) hs₀ i
    rw [AlgoState.isFeasible_def] at hsi
    exact hM_ub _ hsi.1 _ hsi.2.2 _ hsi.2.1
  exact ⟨sSup (Set.range f),
    tendsto_atTop_isLUB hmono (isLUB_csSup (Set.range_nonempty f) hbdd)⟩

/-- Finite-step termination of Algorithm 1's stopping criterion: for any
threshold `ℓ > 0`, there exists an iteration `i : ℕ` at which the objective increment satisfies
`f₂(α^{i+1}, W^{i+1}, φ^{i+1}) - f₂(α^i, W^i, φ^i) ≤ ℓ`. -/
theorem prop4_algorithm1_stopping_guaranteed (sys : MultiRISSystem)
    (step2 : AlgoState sys → BeamformingConfig sys)
    (hstep2 : ∀ s, s.IsFeasible → IsOptimalActiveBeamformerUpdate sys s (step2 s))
    {s₀ : AlgoState sys} (hs₀ : s₀.IsFeasible) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let s := fun i ↦ algoIter sys step2 i s₀
    ∃ i : ℕ,
      lagrangianDualObj sys (s (i + 1)).alpha (s (i + 1)).phase (s (i + 1)).beam -
        lagrangianDualObj sys (s i).alpha (s i).phase (s i).beam ≤ ℓ := by
  dsimp only
  let f : ℕ → ℝ := fun i ↦
    lagrangianDualObj sys (algoIter sys step2 i s₀).alpha (algoIter sys step2 i s₀).phase
      (algoIter sys step2 i s₀).beam
  obtain ⟨L_lim, hconv⟩ := prop4_algorithm1_converges sys step2 hstep2 hs₀
  have hconv_succ : Filter.Tendsto (fun i ↦ f (i + 1)) Filter.atTop (nhds L_lim) :=
    hconv.comp (Filter.tendsto_add_atTop_nat 1)
  have hconv_diff : Filter.Tendsto (fun i ↦ f (i + 1) - f i) Filter.atTop (nhds (L_lim - L_lim)) :=
    hconv_succ.sub hconv
  have hlim_lt : L_lim - L_lim < ℓ := by linarith
  obtain ⟨i, hi⟩ := (hconv_diff.eventually (eventually_lt_nhds hlim_lt)).exists
  exact ⟨i, le_of_lt hi⟩

/-! ### Discrete Phase-Shift Set (`Section IV.B`) -/

/-- Discrete RIS phase-shift angle set `ℱ = {0, Δθ, ..., (2^b - 1) Δθ}` with `Δθ = 2π / 2^b`
for `b` quantization bits (`Section IV.B`). -/
noncomputable def discretePhaseAngles (b : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ b)).image fun m : ℕ ↦ (m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ))

theorem discretePhaseAngles_def (b : ℕ) :
    discretePhaseAngles b =
      (Finset.range (2 ^ b)).image fun m : ℕ ↦ (m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ)) := by
  unfold discretePhaseAngles
  rfl

@[simp]
theorem mem_discretePhaseAngles_iff (b : ℕ) (θ : ℝ) :
    θ ∈ discretePhaseAngles b ↔
      ∃ m : ℕ, m < 2 ^ b ∧ (m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ)) = θ := by
  rw [discretePhaseAngles_def, Finset.mem_image]
  simp only [Finset.mem_range]

/-- Every discrete phase-shift angle `θ ∈ discretePhaseAngles b` induces a unit-modulus
reflection coefficient `‖e^{j θ}‖ = 1`. -/
theorem norm_exp_I_mul_mem_discretePhaseAngles {b : ℕ} {θ : ℝ} (hθ : θ ∈ discretePhaseAngles b) :
    ‖Complex.exp (Complex.I * θ)‖ = 1 := by
  obtain ⟨m, _, rfl⟩ := (mem_discretePhaseAngles_iff b θ).mp hθ
  have harg : Complex.I * (((m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ)) : ℝ) : ℂ) =
      (((m : ℝ) * (2 * Real.pi / (2 ^ b : ℝ)) : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [harg, Complex.norm_exp_ofReal_mul_I]

end Papers.arxiv_2209_15156
