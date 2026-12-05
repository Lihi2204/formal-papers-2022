module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SphericalSmoothing
public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.ConcaveGame
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Concave Game Model, Lossy-Bandit OGD Algorithm, and Nash Variational Characterization

Game model (`ActionSpace`, `ProfileSpace`, `partialGrad`, `pseudoGrad`, `IsConcaveLipschitzGame`),
constants (`actionDiam`, `utilityBound`, `gradInnerBound`, `pivotLipFactor`), regret (`cumRegret`,
`pseudoRegret`, `IsNoRegret`, `IsExpectedNoRegret`), `OGD-lb` (`projActionSet`, `perturbDir`,
`shrunkAction`, `appliedAction`, `spsaGradEst`, `ogdLbStep`, `ogdLbTrajectory`, `ogdLbApplied`),
filtration/noise (`ogdLbFiltration`, `IsLossyBanditNoise`), and Nash VI (`IsStrictlyMonotoneGame`,
`IsStronglyMonotoneGame`, `IsConvergentStepSchedule`) for `arXiv:2205.06968v1` under standard Lean
axioms (`pivotLipFactor` `κ_{A, r} ≥ √N`, `Papers/arxiv_2205_06968/README.md`).
-/
public section
namespace Papers.arxiv_2205_06968
open Filter MeasureTheory GameTheory Optimization
open ProbabilityTheory (HasLaw IdentDistrib Indep iIndepFun indep_of_indep_of_le
  indep_iSup_of_disjoint)
open TauCeti.Probability (uniformSphereMeasure uniformBallMeasure)
open scoped Topology InnerProductSpace

/-! ### 1. Ambient Euclidean Action, Profile Spaces, and Game Constants -/
/-- Euclidean action space `ℝ^{d_i}` of player `i`. -/
abbrev ActionSpace {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : Type := EuclideanSpace ℝ (Fin (d i))
/-- Unit sphere in player `i`'s Euclidean action space `ActionSpace d i`. -/
abbrev UnitSphere {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : Type :=
  Metric.sphere (0 : ActionSpace d i) 1
/-- Joint strategy profile space `∏_{i=1}^N ℝ^{d_i}` with the `ℓ^2` direct-sum norm. -/
abbrev ProfileSpace {N : ℕ} (d : Fin N → ℕ) : Type := PiLp 2 (ActionSpace d)
/-- Family of player action sets `A_i ⊆ ℝ^{d_i}`. -/
abbrev ActionSets {N : ℕ} (d : Fin N → ℕ) : Type := ∀ i, Set (ActionSpace d i)
/-- Family of player utility functions `u_i : (∏_j ℝ^{d_j}) → ℝ`. -/
abbrev UtilityFn {N : ℕ} (d : Fin N → ℕ) : Type := Fin N → (∀ j, ActionSpace d j) → ℝ
section AmbientAndConstants
variable {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d) (u : UtilityFn d)
/-- Partial Riesz gradient `g_i(a) = ∇_{a_i} u_i(a_i, a_{-i})` with respect to `a i`. -/
noncomputable def partialGrad (i : Fin N) (a : ProfileSpace d) : ActionSpace d i :=
  gradient (fun y ↦ u i (Function.update (WithLp.ofLp a) i y)) (a i)
theorem partialGrad_def (i) : partialGrad u i =
    fun a ↦ gradient (fun y ↦ u i (Function.update (WithLp.ofLp a) i y)) (a i) := by rfl
@[simp, grind =] theorem partialGrad_apply (i) (a) : partialGrad u i a =
    gradient (fun y ↦ u i (Function.update (WithLp.ofLp a) i y)) (a i) := by rfl
/-- Joint pseudogradient mapping `g(a) = (g_1(a), …, g_N(a))` in `ProfileSpace d`. -/
noncomputable def pseudoGrad (a : ProfileSpace d) : ProfileSpace d :=
  WithLp.toLp 2 (partialGrad u · a)
theorem pseudoGrad_def : pseudoGrad u = fun a ↦ WithLp.toLp 2 (partialGrad u · a) := by rfl
@[simp, grind =] theorem pseudoGrad_apply (a) (i) : pseudoGrad u a i = partialGrad u i a := by rfl
theorem inner_pseudoGrad_left (a z : ProfileSpace d) :
    ⟪pseudoGrad u a, z⟫_ℝ = ∑ i, ⟪partialGrad u i a, z i⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pseudoGrad_apply]
theorem pseudoGrad_eq_neg_weightedNegPseudogradient (a : ProfileSpace d) :
    pseudoGrad u a = -weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u a := by
  ext i j; simp [partialGrad_apply]
/-- Euclidean diameter `B_i = diam(A_i)` of player `i`'s action set. -/
noncomputable def actionDiam (i : Fin N) : ℝ := Metric.diam (A i)
theorem actionDiam_def : actionDiam A = fun i ↦ Metric.diam (A i) := by rfl
@[simp, grind =] theorem actionDiam_apply (i) : actionDiam A i = Metric.diam (A i) := by rfl
theorem actionDiam_nonneg (i : Fin N) : 0 ≤ actionDiam A i := by exact Metric.diam_nonneg
/-- Dimension-scaled utility bound `G_i = d_i * sup_{a ∈ ∏_j A_j} |u_i(a)|`. -/
noncomputable def utilityBound (i : Fin N) : ℝ :=
  (d i : ℝ) * sSup ((|u i ·|) '' Set.pi Set.univ A)
theorem utilityBound_def :
    utilityBound A u = fun i ↦ (d i : ℝ) * sSup ((|u i ·|) '' Set.pi Set.univ A) := by rfl
@[simp, grind =] theorem utilityBound_apply (i) :
    utilityBound A u i = (d i : ℝ) * sSup ((|u i ·|) '' Set.pi Set.univ A) := by rfl
theorem utilityBound_nonneg (i : Fin N) : 0 ≤ utilityBound A u i := by
  exact mul_nonneg (Nat.cast_nonneg _) (Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _)
/-- Supremum `C_i = sup_{a ∈ A, a'_i ∈ A_i} |⟪g_i(a), a_i - a'_i⟫_ℝ|` on `A ×ˢ A_i`. -/
noncomputable def gradInnerBound (i : Fin N) : ℝ := sSup ((fun p : ProfileSpace d ×
  ActionSpace d i ↦ |⟪partialGrad u i p.1, p.1 i - p.2⟫_ℝ|) '' (piLpStrategySet A ×ˢ A i))
theorem gradInnerBound_def : gradInnerBound A u = fun i ↦ sSup
    ((fun p : ProfileSpace d × ActionSpace d i ↦ |⟪partialGrad u i p.1, p.1 i - p.2⟫_ℝ|) ''
      (piLpStrategySet A ×ˢ A i)) := by rfl
@[simp, grind =] theorem gradInnerBound_apply (i) : gradInnerBound A u i = sSup
    ((fun p : ProfileSpace d × ActionSpace d i ↦ |⟪partialGrad u i p.1, p.1 i - p.2⟫_ℝ|) ''
      (piLpStrategySet A ×ˢ A i)) := by rfl
theorem gradInnerBound_nonneg (i : Fin N) : 0 ≤ gradInnerBound A u i := by
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
/-- Safety-ball shrinkage Lipschitz factor `κ_{A, r} = √(∑_j (1 + B_j / r_j)^2)`. -/
noncomputable def pivotLipFactor (r : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ j, (1 + actionDiam A j / r j) ^ 2)
theorem pivotLipFactor_def :
    pivotLipFactor A = fun r ↦ Real.sqrt (∑ j, (1 + actionDiam A j / r j) ^ 2) := by rfl
@[simp, grind =] theorem pivotLipFactor_apply (r) :
    pivotLipFactor A r = Real.sqrt (∑ j, (1 + actionDiam A j / r j) ^ 2) := by rfl
theorem pivotLipFactor_nonneg (r) : 0 ≤ pivotLipFactor A r := by exact Real.sqrt_nonneg _
theorem sqrt_card_le_pivotLipFactor {r : Fin N → ℝ} (hr : ∀ j, 0 ≤ r j) :
    Real.sqrt (N : ℝ) ≤ pivotLipFactor A r := by
  rw [pivotLipFactor_apply, show (N : ℝ) = ∑ _ : Fin N, (1 : ℝ) by simp]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ by
    nlinarith [div_nonneg (actionDiam_nonneg A j) (hr j)])
end AmbientAndConstants

/-! ### 2. Regret Metrics and OGD-lb Algorithm Operators -/
section RegretMetrics
variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d)
  (u : UtilityFn d)
/-- Cumulative hindsight regret `Reg^{(i)}(K)` of player `i` over stages `1, …, K`. -/
noncomputable def cumRegret (a_seq : ℕ → ProfileSpace d) (i : Fin N) (K : ℕ) : ℝ := sSup
  ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K, (u i (Function.update (WithLp.ofLp (a_seq k)) i a') -
    u i (WithLp.ofLp (a_seq k)))) '' A i)
theorem cumRegret_def (a_seq) (i) : cumRegret A u a_seq i = fun K ↦ sSup
    ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K, (u i (Function.update (WithLp.ofLp (a_seq k)) i a') -
      u i (WithLp.ofLp (a_seq k)))) '' A i) := by rfl
@[simp, grind =] theorem cumRegret_apply (a_seq) (i) (K) : cumRegret A u a_seq i K = sSup
    ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K, (u i (Function.update (WithLp.ofLp (a_seq k)) i a') -
      u i (WithLp.ofLp (a_seq k)))) '' A i) := by rfl
/-- Expected fixed-comparator pseudo-regret of player `i` over stages `1, …, K`. -/
noncomputable def pseudoRegret (ℙ : Measure Ω) (a_seq : ℕ → Ω → ProfileSpace d) (i : Fin N)
    (K : ℕ) : ℝ := sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K, ∫ ω, (u i (Function.update
      (WithLp.ofLp (a_seq k ω)) i a') - u i (WithLp.ofLp (a_seq k ω))) ∂ℙ) '' A i)
theorem pseudoRegret_def (ℙ : Measure Ω) (a_seq) (i) : pseudoRegret A u ℙ a_seq i = fun K ↦
    sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K, ∫ ω, (u i (Function.update
      (WithLp.ofLp (a_seq k ω)) i a') - u i (WithLp.ofLp (a_seq k ω))) ∂ℙ) '' A i) := by rfl
@[simp, grind =] theorem pseudoRegret_apply (ℙ : Measure Ω) (a_seq) (i) (K) :
    pseudoRegret A u ℙ a_seq i K = sSup ((fun a' ↦ ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, (u i (Function.update (WithLp.ofLp (a_seq k ω)) i a') -
        u i (WithLp.ofLp (a_seq k ω))) ∂ℙ) '' A i) := by rfl
/-- Deterministic no-regret property `lim_{K → ∞} Reg^{(i)}(K) / K = 0` for all `i`. -/
def IsNoRegret (a_seq : ℕ → ProfileSpace d) : Prop :=
  ∀ i, Tendsto (fun K : ℕ ↦ cumRegret A u a_seq i K / (K : ℝ)) atTop (𝓝 0)
theorem isNoRegret_def (a_seq) : IsNoRegret A u a_seq =
    ∀ i, Tendsto (fun K : ℕ ↦ cumRegret A u a_seq i K / (K : ℝ)) atTop (𝓝 0) := by rfl
@[simp, grind =] theorem isNoRegret_iff {A : ActionSets d} {u : UtilityFn d} {a_seq} :
    IsNoRegret A u a_seq ↔
      ∀ i, Tendsto (fun K : ℕ ↦ cumRegret A u a_seq i K / (K : ℝ)) atTop (𝓝 0) := by rfl
/-- Expected no-regret property `lim_{K → ∞} 𝔼[Reg^{(i)}(K)] / K = 0` for all `i`. -/
def IsExpectedNoRegret (ℙ : Measure Ω) (a_seq : ℕ → Ω → ProfileSpace d) : Prop :=
  ∀ i, Tendsto (fun K : ℕ ↦ (∫ ω, cumRegret A u (a_seq · ω) i K ∂ℙ) / (K : ℝ)) atTop (𝓝 0)
theorem isExpectedNoRegret_def (ℙ : Measure Ω) (a_seq) : IsExpectedNoRegret A u ℙ a_seq = ∀ i,
    Tendsto (fun K : ℕ ↦ (∫ ω, cumRegret A u (a_seq · ω) i K ∂ℙ) / (K : ℝ)) atTop (𝓝 0) := by rfl
@[simp, grind =] theorem isExpectedNoRegret_iff {A : ActionSets d} {u : UtilityFn d}
    {ℙ : Measure Ω} {a_seq} : IsExpectedNoRegret A u ℙ a_seq ↔ ∀ i,
      Tendsto (fun K : ℕ ↦ (∫ ω, cumRegret A u (a_seq · ω) i K ∂ℙ) / (K : ℝ)) atTop (𝓝 0) := by rfl
end RegretMetrics
section ProjectionWrapper
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Totalized Euclidean projection onto `S : Set E`. -/
noncomputable def projActionSet (S : Set E) (z : E) : E :=
  @dite _ (S.Nonempty ∧ IsComplete S ∧ Convex ℝ S) (Classical.propDecidable _)
    (fun h ↦ hilbertProjection S h.1 h.2.1 h.2.2 z) (fun _ ↦ z)
theorem projActionSet_def (S : Set E) : projActionSet S = fun z ↦
    @dite _ (S.Nonempty ∧ IsComplete S ∧ Convex ℝ S) (Classical.propDecidable _)
      (fun h ↦ hilbertProjection S h.1 h.2.1 h.2.2 z) (fun _ ↦ z) := by rfl
@[simp, grind =] theorem projActionSet_eq_hilbertProjection {S : Set E} (hne : S.Nonempty)
    (hcomp : IsComplete S) (hconv : Convex ℝ S) (z : E) :
    projActionSet S z = hilbertProjection S hne hcomp hconv z := by
  simp [projActionSet, show S.Nonempty ∧ IsComplete S ∧ Convex ℝ S from ⟨hne, hcomp, hconv⟩]
theorem continuous_projActionSet (S : Set E) : Continuous (projActionSet S) := by
  by_cases h : S.Nonempty ∧ IsComplete S ∧ Convex ℝ S
  · exact (show projActionSet S = hilbertProjection S h.1 h.2.1 h.2.2 by ext z; simp [h]) ▸
      continuous_hilbertProjection S h.1 h.2.1 h.2.2
  · exact (show projActionSet S = id by ext z; simp [projActionSet, h]) ▸ continuous_id
end ProjectionWrapper
section OgdLbAlgorithm
variable {Ω : Type*} {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d) (c : ∀ i, ActionSpace d i)
  (r : Fin N → ℝ) (u : UtilityFn d)
/-- Safety-ball perturbation direction `θ_{i,k} = λ_{i,k} - r_i^{-1} (a_{i,k} - c_i)`. -/
noncomputable def perturbDir (a : ProfileSpace d) (lam : ∀ i, UnitSphere d i) (i : Fin N) :
    ActionSpace d i := (lam i : ActionSpace d i) - (r i)⁻¹ • (a i - c i)
theorem perturbDir_def (a) (lam) :
    perturbDir c r a lam = fun i ↦ (lam i : ActionSpace d i) - (r i)⁻¹ • (a i - c i) := by rfl
@[simp, grind =] theorem perturbDir_apply (a) (lam) (i) :
    perturbDir c r a lam i = (lam i : ActionSpace d i) - (r i)⁻¹ • (a i - c i) := by rfl
/-- Safety-shrunk pivot profile `a_k^δ` with coordinate `a_i - (r_i^{-1} δ) (a_i - c_i)`. -/
noncomputable def shrunkAction (δ : ℝ) (a : ProfileSpace d) : ProfileSpace d :=
  WithLp.toLp 2 (fun i ↦ a i - ((r i)⁻¹ * δ) • (a i - c i))
theorem shrunkAction_def (δ) : shrunkAction c r δ =
    fun a ↦ WithLp.toLp 2 (fun i ↦ a i - ((r i)⁻¹ * δ) • (a i - c i)) := by rfl
@[simp, grind =] theorem shrunkAction_apply (δ) (a) (i) :
    shrunkAction c r δ a i = a i - ((r i)⁻¹ * δ) • (a i - c i) := by rfl
/-- Realized (applied) action profile `â_k` with coordinate `a_i + δ θ_{i,k}`. -/
noncomputable def appliedAction (δ : ℝ) (a : ProfileSpace d) (lam : ∀ i, UnitSphere d i) :
    ProfileSpace d := WithLp.toLp 2 (fun i ↦ a i + δ • perturbDir c r a lam i)
theorem appliedAction_def (δ) (a) : appliedAction c r δ a =
    fun lam ↦ WithLp.toLp 2 (fun i ↦ a i + δ • perturbDir c r a lam i) := by rfl
@[simp, grind =] theorem appliedAction_apply (δ) (a) (lam) (i) :
    appliedAction c r δ a lam i = a i + δ • perturbDir c r a lam i := by rfl
theorem appliedAction_eq_shrunkAction_add (δ : ℝ) (a) (lam : ∀ i, UnitSphere d i) (i : Fin N) :
    appliedAction c r δ a lam i = shrunkAction c r δ a i + δ • (lam i : ActionSpace d i) := by
  rw [appliedAction_apply, perturbDir_apply, shrunkAction_apply, smul_sub, smul_smul,
    mul_comm δ (r i)⁻¹]; abel
/-- One-point SPSA gradient estimator `ĝ_{i,k} = ((d_i / δ) u_i(â_k)) • λ_{i,k}`. -/
noncomputable def spsaGradEst (δ : ℝ) (a : ProfileSpace d) (lam : ∀ i, UnitSphere d i)
    (i : Fin N) : ActionSpace d i :=
  (((d i : ℝ) / δ) * u i (WithLp.ofLp (appliedAction c r δ a lam))) • (lam i : ActionSpace d i)
theorem spsaGradEst_def (δ) (a) (lam) : spsaGradEst c r u δ a lam = fun i ↦ (((d i : ℝ) / δ) *
    u i (WithLp.ofLp (appliedAction c r δ a lam))) • (lam i : ActionSpace d i) := by rfl
@[simp, grind =] theorem spsaGradEst_apply (δ) (a) (lam) (i) : spsaGradEst c r u δ a lam i =
    (((d i : ℝ) / δ) * u i (WithLp.ofLp (appliedAction c r δ a lam))) •
      (lam i : ActionSpace d i) := by rfl
/-- Single-stage OGD-lb update operator projecting updated players onto `A_i`. -/
noncomputable def ogdLbStep (γ : Fin N → ℝ) (δ : ℝ) (a : ProfileSpace d)
    (lam : ∀ i, UnitSphere d i) (ind : Fin N → ℝ) : ProfileSpace d := WithLp.toLp 2 (fun i ↦
  if ind i = 1 then projActionSet (A i) (a i + γ i • spsaGradEst c r u δ a lam i) else a i)
theorem ogdLbStep_def (γ) (δ) (a) (lam) : ogdLbStep A c r u γ δ a lam = fun ind ↦ WithLp.toLp 2
    (fun i ↦ if ind i = 1 then projActionSet (A i) (a i + γ i • spsaGradEst c r u δ a lam i)
      else a i) := by rfl
@[simp, grind =] theorem ogdLbStep_apply (γ) (δ) (a) (lam) (ind) (i) :
    ogdLbStep A c r u γ δ a lam ind i = if ind i = 1 then
      projActionSet (A i) (a i + γ i • spsaGradEst c r u δ a lam i) else a i := by rfl
section TrajectoryApi
variable (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ) (a₁ : Ω → ProfileSpace d)
  (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ)
/-- Intended action trajectory `a_k` (`k ≥ 1`) generated by `OGD-lb`. -/
noncomputable def ogdLbTrajectory : ℕ → Ω → ProfileSpace d :=
  Nat.rec a₁ (fun k prev ω ↦ if k = 0 then a₁ ω else ogdLbStep A c r u (γ_seq · k ω) (δ_seq k)
    (prev ω) (lam_seq · k ω) (I_seq · k ω))
theorem ogdLbTrajectory_def : ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq =
    Nat.rec a₁ (fun k prev ω ↦ if k = 0 then a₁ ω else ogdLbStep A c r u (γ_seq · k ω) (δ_seq k)
      (prev ω) (lam_seq · k ω) (I_seq · k ω)) := by rfl
@[simp, grind =] theorem ogdLbTrajectory_zero (ω) :
    ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq 0 ω = a₁ ω := by rfl
@[simp, grind =] theorem ogdLbTrajectory_one (ω) :
    ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq 1 ω = a₁ ω := by rfl
theorem ogdLbTrajectory_succ_of_pos {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω = ogdLbStep A c r u
      (γ_seq · k ω) (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
      (lam_seq · k ω) (I_seq · k ω) := by
  change (if k = 0 then a₁ ω else _) = _; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
/-- Applied action trajectory `â_k` played in the market at stage `k`. -/
noncomputable def ogdLbApplied (k : ℕ) (ω : Ω) : ProfileSpace d := appliedAction c r (δ_seq k)
  (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω)
theorem ogdLbApplied_def : ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq = fun k ω ↦
    appliedAction c r (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
      (lam_seq · k ω) := by rfl
@[simp, grind =] theorem ogdLbApplied_apply (k) (ω) :
    ogdLbApplied A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω = appliedAction c r (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) := by rfl
end TrajectoryApi
end OgdLbAlgorithm

/-! ### 3. Standing Concave-Lipschitz Game Regularity and Bounds -/
/-- Standing regularity conditions on the repeated concave game. -/
structure IsConcaveLipschitzGame {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d)
    (c : ∀ i, ActionSpace d i) (r L : Fin N → ℝ) (u : UtilityFn d) : Prop where
  dim_pos (i : Fin N) : 0 < d i
  radius_pos (i : Fin N) : 0 < r i
  ball_subset (i : Fin N) : Metric.ball (c i) (r i) ⊆ A i
  isCompact (i : Fin N) : IsCompact (A i)
  convex (i : Fin N) : Convex ℝ (A i)
  continuousOn (i : Fin N) : ContinuousOn (u i) (Set.pi Set.univ A)
  concaveOn (i : Fin N) {x : ∀ j, ActionSpace d j} (hx : x ∈ Set.pi Set.univ A) :
    ConcaveOn ℝ (A i) (fun y ↦ u i (Function.update x i y))
  differentiableAt (i : Fin N) {x : ∀ j, ActionSpace d j} (hx : x ∈ Set.pi Set.univ A) :
    DifferentiableAt ℝ (fun y ↦ u i (Function.update x i y)) (x i)
  lipschitz_nonneg (i : Fin N) : 0 ≤ L i
  norm_partialGrad_sub_le (i : Fin N) {a a' : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    (ha' : a' ∈ piLpStrategySet A) : ‖partialGrad u i a - partialGrad u i a'‖ ≤ L i * ‖a - a'‖

@[simp, grind =] theorem isConcaveLipschitzGame_iff {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d} :
    IsConcaveLipschitzGame A c r L u ↔ (∀ i, 0 < d i) ∧ (∀ i, 0 < r i) ∧
      (∀ i, Metric.ball (c i) (r i) ⊆ A i) ∧ (∀ i, IsCompact (A i)) ∧ (∀ i, Convex ℝ (A i)) ∧
      (∀ i, ContinuousOn (u i) (Set.pi Set.univ A)) ∧
      (∀ i, ∀ x ∈ Set.pi Set.univ A, ConcaveOn ℝ (A i) (u i <| Function.update x i ·)) ∧
      (∀ i, ∀ x ∈ Set.pi Set.univ A, DifferentiableAt ℝ (u i <| Function.update x i ·) (x i)) ∧
      (∀ i, 0 ≤ L i) ∧ ∀ i, ∀ a ∈ piLpStrategySet A, ∀ a' ∈ piLpStrategySet A,
        ‖partialGrad u i a - partialGrad u i a'‖ ≤ L i * ‖a - a'‖ :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, fun i _ ↦ h7 i,
      fun i _ ↦ h8 i, h9, fun i _ ha _ ha' ↦ h10 i ha ha'⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, fun i _ ↦ h7 i _,
      fun i _ ↦ h8 i _, h9, fun i _ _ ha ha' ↦ h10 i _ ha _ ha'⟩⟩
theorem isConcaveLipschitzGame_def {N : ℕ} {d : Fin N → ℕ} (A : ActionSets d)
    (c : ∀ i, ActionSpace d i) (r L : Fin N → ℝ) (u : UtilityFn d) :
    IsConcaveLipschitzGame A c r L u = ((∀ i, 0 < d i) ∧ (∀ i, 0 < r i) ∧
      (∀ i, Metric.ball (c i) (r i) ⊆ A i) ∧ (∀ i, IsCompact (A i)) ∧ (∀ i, Convex ℝ (A i)) ∧
      (∀ i, ContinuousOn (u i) (Set.pi Set.univ A)) ∧
      (∀ i, ∀ x ∈ Set.pi Set.univ A, ConcaveOn ℝ (A i) (u i <| Function.update x i ·)) ∧
      (∀ i, ∀ x ∈ Set.pi Set.univ A, DifferentiableAt ℝ (u i <| Function.update x i ·) (x i)) ∧
      (∀ i, 0 ≤ L i) ∧ ∀ i, ∀ a ∈ piLpStrategySet A, ∀ a' ∈ piLpStrategySet A,
        ‖partialGrad u i a - partialGrad u i a'‖ ≤ L i * ‖a - a'‖) :=
  propext isConcaveLipschitzGame_iff

namespace IsConcaveLipschitzGame
variable {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d} {c : ∀ i, ActionSpace d i}
  {r L : Fin N → ℝ} {u : UtilityFn d} (h : IsConcaveLipschitzGame A c r L u)
include h
theorem isClosed (i : Fin N) : IsClosed (A i) := (h.isCompact i).isClosed
theorem isComplete (i : Fin N) : IsComplete (A i) := (h.isCompact i).isComplete
theorem center_mem (i : Fin N) : c i ∈ A i :=
  h.ball_subset i (Metric.mem_ball_self (h.radius_pos i))
theorem nonempty (i : Fin N) : (A i).Nonempty := ⟨c i, h.center_mem i⟩
theorem nonempty_interior (i : Fin N) : (interior (A i)).Nonempty :=
  ⟨c i, mem_interior.mpr ⟨_, h.ball_subset i, Metric.isOpen_ball,
    Metric.mem_ball_self (h.radius_pos i)⟩⟩
theorem nontrivial_actionSpace (i : Fin N) : Nontrivial (ActionSpace d i) := by
  let : Nonempty (Fin (d i)) := ⟨⟨0, h.dim_pos i⟩⟩; infer_instance
theorem isProbabilityMeasure_uniformSphere (i : Fin N) :
    IsProbabilityMeasure (uniformSphereMeasure (ActionSpace d i)) := by
  let := h.nontrivial_actionSpace i; infer_instance
theorem closedBall_subset (i : Fin N) : Metric.closedBall (c i) (r i) ⊆ A i := by
  have := h.nontrivial_actionSpace i; rw [← closure_ball (c i) (h.radius_pos i).ne']
  exact (h.isClosed i).closure_subset_iff.mpr (h.ball_subset i)
theorem continuousOn_partialGrad (i : Fin N) :
    ContinuousOn (partialGrad u i) (piLpStrategySet A) :=
  (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal (L i)) fun a ha a' ha' ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal _ (h.lipschitz_nonneg i)] using
      h.norm_partialGrad_sub_le i ha ha').continuousOn
theorem continuousOn_weightedNegPseudogradient :
    ContinuousOn (weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u) (piLpStrategySet A) :=
  (show weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u =
      fun a ↦ WithLp.toLp 2 (-partialGrad u · a) by ext a i j; simp [partialGrad_apply]) ▸
    (PiLp.continuous_toLp 2 (ActionSpace d)).comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ (h.continuousOn_partialGrad i).neg)
theorem utility_sub_le_inner_partialGrad {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    {i : Fin N} {a' : ActionSpace d i} (ha' : a' ∈ A i) :
    u i (Function.update (WithLp.ofLp a) i a') - u i (WithLp.ofLp a) ≤
      ⟪partialGrad u i a, a' - a i⟫_ℝ := by
  have ha_pi : WithLp.ofLp a ∈ Set.pi Set.univ A := fun j _ ↦ (mem_piLpStrategySet_iff.mp ha) j
  let f (y : ActionSpace d i) : ℝ := u i (Function.update (WithLp.ofLp a) i y)
  have hd : HasDerivAt (fun t : ℝ ↦ f (a i + t • (a' - a i)))
      ⟪gradient f (a i), a' - a i⟫_ℝ 0 := by
    simpa only [Function.comp_def, inner_gradient_left] using HasFDerivAt.comp_hasDerivAt 0
      (by simpa using (h.differentiableAt i ha_pi).hasFDerivAt)
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (a' - a i)).const_add (a i))
  rw [← show f (a i) = u i (WithLp.ofLp a) by simp [f], partialGrad_apply]
  refine ge_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hd.hasDerivWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  have hc := (h.concaveOn i ha_pi).2 (ha_pi i ⟨⟩) ha' (sub_nonneg.mpr ht.2.le) ht.1.le
    (sub_add_cancel 1 t)
  rw [show (1 - t) • a i + t • a' = a i + t • (a' - a i) by
    rw [sub_smul, one_smul, smul_sub]; abel] at hc
  rw [slope_def_field, zero_smul, add_zero, sub_zero, le_div_iff₀ ht.1]
  dsimp only [smul_eq_mul] at hc; linarith
theorem norm_sub_le_actionDiam {i : Fin N} {x y : ActionSpace d i} (hx : x ∈ A i)
    (hy : y ∈ A i) : ‖x - y‖ ≤ actionDiam A i := by
  rw [actionDiam_apply, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem (h.isCompact i).isBounded hx hy
theorem two_mul_radius_le_actionDiam (i : Fin N) : 2 * r i ≤ actionDiam A i := by
  have := h.nontrivial_actionSpace i
  rw [actionDiam_apply, ← Metric.diam_closedBall_eq (c i) (h.radius_pos i).le]
  exact Metric.diam_mono (h.closedBall_subset i) (h.isCompact i).isBounded
theorem abs_dim_mul_utility_le_utilityBound (i : Fin N) {x : ∀ j, ActionSpace d j}
    (hx : x ∈ Set.pi Set.univ A) : |(d i : ℝ) * u i x| ≤ utilityBound A u i := by
  rw [utilityBound_apply, abs_mul, Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (le_csSup ((isCompact_univ_pi h.isCompact).image_of_continuousOn
    (continuous_abs.comp_continuousOn (h.continuousOn i))).bddAbove ⟨x, hx, rfl⟩)
    (Nat.cast_nonneg _)
theorem sq_dim_mul_utility_le_utilityBound_sq (i : Fin N) {x : ∀ j, ActionSpace d j}
    (hx : x ∈ Set.pi Set.univ A) : ((d i : ℝ) * u i x) ^ 2 ≤ (utilityBound A u i) ^ 2 :=
  sq_le_sq.mpr ((h.abs_dim_mul_utility_le_utilityBound i hx).trans_eq
    (abs_of_nonneg (utilityBound_nonneg A u i)).symm)
theorem abs_inner_partialGrad_le_gradInnerBound {i : Fin N} {a : ProfileSpace d}
    (ha : a ∈ piLpStrategySet A) {a' : ActionSpace d i} (ha' : a' ∈ A i) :
    |⟪partialGrad u i a, a i - a'⟫_ℝ| ≤ gradInnerBound A u i := by
  rw [gradInnerBound_apply]
  have hcg : ContinuousOn (fun p : ProfileSpace d × ActionSpace d i ↦ partialGrad u i p.1)
      (piLpStrategySet A ×ˢ A i) :=
    (h.continuousOn_partialGrad i).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hcs : Continuous fun p : ProfileSpace d × ActionSpace d i ↦ p.1 i - p.2 :=
    ((PiLp.continuous_apply 2 (ActionSpace d) i).comp continuous_fst).sub continuous_snd
  exact le_csSup (((isCompact_piLpStrategySet h.isCompact).prod (h.isCompact i)
    ).image_of_continuousOn (continuous_abs.comp_continuousOn
      (hcg.inner hcs.continuousOn))).bddAbove ⟨(a, a'), ⟨ha, ha'⟩, rfl⟩
theorem closedBall_shrunkAction_subset {a : ProfileSpace d} {i : Fin N} (ha : a i ∈ A i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : δ < r i) :
    Metric.closedBall (shrunkAction c r δ a i) δ ⊆ A i := by
  intro z hz; rw [Metric.mem_closedBall, dist_eq_norm] at hz; have hr := h.radius_pos i
  let t : ℝ := (r i)⁻¹ * δ; let w := c i + (r i / δ) • (z - shrunkAction c r δ a i)
  have hw : w ∈ A i := h.closedBall_subset i <| by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (div_nonneg hr.le hδ0.le)]
    exact (mul_le_mul_of_nonneg_left hz (div_nonneg hr.le hδ0.le)).trans_eq
      (div_mul_cancel₀ (r i) hδ0.ne')
  exact (show (1 - t) • a i + t • w = z by
    dsimp [w, t]; rw [shrunkAction_apply, smul_add, smul_smul,
      show (r i)⁻¹ * δ * (r i / δ) = 1 by field_simp [hr.ne', hδ0.ne'],
      one_smul, sub_smul, one_smul, smul_sub]; abel) ▸
    h.convex i ha hw (sub_nonneg.mpr ((inv_mul_le_iff₀ hr).mpr (by linarith)))
      (mul_nonneg (inv_nonneg.mpr hr.le) hδ0.le) (sub_add_cancel 1 t)
theorem appliedAction_mem_piLpStrategySet {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    {δ : ℝ} (hδ0 : 0 < δ) (hδr : ∀ i, δ < r i) (lam : ∀ i, UnitSphere d i) :
    appliedAction c r δ a lam ∈ piLpStrategySet A := by
  rw [mem_piLpStrategySet_iff] at ha ⊢; intro i
  refine h.closedBall_shrunkAction_subset (ha i) hδ0 (hδr i) ?_
  rw [appliedAction_eq_shrunkAction_add, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hδ0.le]; simp
theorem norm_appliedAction_sub_le {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (lam : ∀ i, UnitSphere d i) :
    ‖appliedAction c r δ a lam - a‖ ≤ pivotLipFactor A r * δ := by
  rw [mem_piLpStrategySet_iff] at ha
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (pivotLipFactor_nonneg A r) hδ0)]
  refine Real.sqrt_le_sqrt ?_; rw [PiLp.norm_sq_eq_of_L2, mul_pow, pivotLipFactor_apply,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_; have hr := h.radius_pos j
  have hle : ‖(appliedAction c r δ a lam - a) j‖ ≤ (1 + actionDiam A j / r j) * δ := by
    rw [show (appliedAction c r δ a lam - a) j =
      δ • (lam j : ActionSpace d j) - ((r j)⁻¹ * δ) • (a j - c j) by
      rw [PiLp.sub_apply, appliedAction_eq_shrunkAction_add, shrunkAction_apply]; abel]
    refine (norm_sub_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hδ0,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) hδ0), div_eq_inv_mul]
    have hlj : ‖(lam j : ActionSpace d j)‖ = 1 := by simp
    linarith [h.norm_sub_le_actionDiam (ha j) (h.center_mem j), mul_le_mul_of_nonneg_left
      (h.norm_sub_le_actionDiam (ha j) (h.center_mem j)) (mul_nonneg (inv_nonneg.mpr hr.le) hδ0),
      mul_one δ, congrArg (δ * ·) hlj]
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
end IsConcaveLipschitzGame

/-! ### 4. Canonical Filtration and Lossy Bandit Noise Assumptions -/
section FiltrationAndNoise
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} {d : Fin N → ℕ}
/-- Index type `Unit ⊕ (Fin N × ℕ) ⊕ (Fin N × ℕ)` indexing `a₁`, `{λ_{i, n+1}}`, `{I_i^{n+1}}`. -/
abbrev NoiseIndex (N : ℕ) : Type := Unit ⊕ (Fin N × ℕ) ⊕ (Fin N × ℕ)
/-- Codomain type family over `NoiseIndex N` for all random inputs of `OGD-lb`. -/
@[expose] def NoiseValue (d : Fin N → ℕ) (idx : NoiseIndex N) : Type :=
  Sum.rec (fun _ ↦ ProfileSpace d) (fun s ↦ Sum.rec (fun p ↦ UnitSphere d p.1) (fun _ ↦ ℝ) s) idx
/-- Canonical measurable space instance on each component of `NoiseValue d`. -/
instance instMeasurableSpaceNoiseValue (d : Fin N → ℕ) (idx : NoiseIndex N) :
    MeasurableSpace (NoiseValue d idx) :=
  Sum.rec (motive := fun j ↦ MeasurableSpace (NoiseValue d j))
    (fun _ ↦ (inferInstance : MeasurableSpace (ProfileSpace d)))
    (fun s ↦ Sum.rec (motive := fun s ↦ MeasurableSpace (NoiseValue d (.inr s)))
      (fun p ↦ (inferInstance : MeasurableSpace (UnitSphere d p.1)))
      (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) s) idx
/-- Combined random-variable family `(a₁, {λ_{i, n+1}}, {I_i^{n+1}})` over `NoiseIndex N`. -/
@[expose] def noiseFamily {Ω : Type*} (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ) (idx : NoiseIndex N) :
    Ω → NoiseValue d idx :=
  Sum.rec (motive := fun j ↦ Ω → NoiseValue d j) (fun _ ↦ a₁)
    (fun s ↦ Sum.rec (motive := fun s ↦ Ω → NoiseValue d (.inr s))
      (fun p ↦ lam_seq p.1 (p.2 + 1)) (fun p ↦ I_seq p.1 (p.2 + 1)) s) idx
/-- Codomain type family over `Fin N ⊕ Fin N` for stage-`k` variables `((λ_{i,k}), I_i^k)`. -/
@[expose] def StageNoiseValue (d : Fin N → ℕ) (s : Fin N ⊕ Fin N) : Type :=
  Sum.rec (ActionSpace d) (fun _ ↦ ℝ) s
/-- Canonical measurable space instance on each component of `StageNoiseValue d`. -/
instance instMeasurableSpaceStageNoiseValue (d : Fin N → ℕ) (s : Fin N ⊕ Fin N) :
    MeasurableSpace (StageNoiseValue d s) :=
  Sum.rec (motive := fun j ↦ MeasurableSpace (StageNoiseValue d j))
    (fun i ↦ (inferInstance : MeasurableSpace (ActionSpace d i)))
    (fun _ ↦ (inferInstance : MeasurableSpace ℝ)) s
/-- Stage-`k` random family `Sum.inl i ↦ (lam_seq i k : ActionSpace d i)`, `Sum.inr i ↦ I_i^k`. -/
@[expose] def stageNoise {Ω : Type*} (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) (k : ℕ) (s : Fin N ⊕ Fin N) : Ω → StageNoiseValue d s :=
  Sum.rec (motive := fun j ↦ Ω → StageNoiseValue d j)
    (fun i ω ↦ (lam_seq i k ω : ActionSpace d i)) (fun i ↦ I_seq i k) s
/-- Indices of random inputs realized strictly before stage `k` (`a₁` and stages `1 ≤ s < k`). -/
def preStageIndices (N k : ℕ) : Set (NoiseIndex N) := {.inl ()} ∪
  {idx | ∃ i n, n + 1 < k ∧ (idx = .inr (.inl (i, n)) ∨ idx = .inr (.inr (i, n)))}
@[simp, grind =] theorem mem_preStageIndices_iff {N k : ℕ} {idx : NoiseIndex N} :
    idx ∈ preStageIndices N k ↔ idx = .inl () ∨ ∃ i n, n + 1 < k ∧
      (idx = .inr (.inl (i, n)) ∨ idx = .inr (.inr (i, n))) := by rfl
private lemma biSup_inf_mono {α ι : Type*} [CompleteLattice α] (f : ι → α) (m : α) {s t : Set ι}
    (hst : s ⊆ t) : (⨆ x ∈ s, f x) ⊓ m ≤ (⨆ x ∈ t, f x) ⊓ m := inf_le_inf_right m (biSup_mono hst)
private lemma le_biSup_aux {α ι : Type*} [CompleteLattice α] (f : ι → α) (s : Set ι) (x : ι)
    (hx : x ∈ s) : f x ≤ ⨆ y ∈ s, f y := le_iSup₂_of_le x hx le_rfl
/-- Canonical pre-stage filtration `ℱ_k = σ(a₁, λ_{i,s}, I_i^s : i ∈ 𝒩, 1 ≤ s < k) ⊓ mΩ`. -/
def ogdLbFiltration (a₁ : Ω → ProfileSpace d) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) : Filtration ℕ mΩ where
  seq k := (⨆ idx ∈ preStageIndices N k,
    MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance) ⊓ mΩ
  mono' _ _ hjk := biSup_inf_mono _ mΩ fun _ h ↦ h.imp id fun ⟨i, n, hn, h'⟩ ↦
    ⟨i, n, lt_of_lt_of_le hn hjk, h'⟩
  le' _ := inf_le_right
@[simp, grind =] theorem ogdLbFiltration_apply (a₁) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq) (k) : ogdLbFiltration a₁ lam_seq I_seq k = (⨆ idx ∈ preStageIndices N k,
      MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance) ⊓ mΩ := by rfl
private lemma measurable_noiseFamily_filtr {a₁ : Ω → ProfileSpace d}
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ} {idx : NoiseIndex N}
    {k : ℕ} (hidx : idx ∈ preStageIndices N k)
    (hm : Measurable (noiseFamily a₁ lam_seq I_seq idx)) :
    Measurable[ogdLbFiltration a₁ lam_seq I_seq k] (noiseFamily a₁ lam_seq I_seq idx) := by
  rw [ogdLbFiltration_apply]; exact (comap_measurable _).mono (le_inf (le_biSup_aux (fun j ↦
    MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq j) inferInstance)
    (preStageIndices N k) idx hidx) hm.comap_le) le_rfl
theorem measurable_a₁_ogdLbFiltration {a₁ : Ω → ProfileSpace d}
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) (I_seq : Fin N → ℕ → Ω → ℝ) (ha₁ : Measurable a₁)
    (k : ℕ) : Measurable[ogdLbFiltration a₁ lam_seq I_seq k] a₁ :=
  measurable_noiseFamily_filtr (idx := .inl ()) (mem_preStageIndices_iff.mpr (.inl rfl)) ha₁
theorem measurable_lam_seq_ogdLbFiltration (a₁ : Ω → ProfileSpace d)
    {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} (I_seq : Fin N → ℕ → Ω → ℝ) {i : Fin N} {s k : ℕ}
    (hlam : Measurable (lam_seq i s)) (hs1 : 1 ≤ s) (hsk : s < k) :
    Measurable[ogdLbFiltration a₁ lam_seq I_seq k] (lam_seq i s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact measurable_noiseFamily_filtr (idx := .inr (.inl (i, n)))
    (mem_preStageIndices_iff.mpr (.inr ⟨i, n, hsk, .inl rfl⟩)) hlam
theorem measurable_I_seq_ogdLbFiltration (a₁ : Ω → ProfileSpace d)
    (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i) {I_seq : Fin N → ℕ → Ω → ℝ} {i : Fin N} {s k : ℕ}
    (hI : Measurable (I_seq i s)) (hs1 : 1 ≤ s) (hsk : s < k) :
    Measurable[ogdLbFiltration a₁ lam_seq I_seq k] (I_seq i s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact measurable_noiseFamily_filtr (idx := .inr (.inr (i, n)))
    (mem_preStageIndices_iff.mpr (.inr ⟨i, n, hsk, .inr rfl⟩)) hI

/-- Stochastic lossy-bandit noise model. -/
structure IsLossyBanditNoise (ℙ : Measure Ω) (A : ActionSets d) (p : Fin N → ℝ)
    (a₁ : Ω → ProfileSpace d) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) : Prop where
  p_pos (i : Fin N) : 0 < p i
  measurable_a₁ : Measurable a₁
  a₁_mem (ω : Ω) : a₁ ω ∈ piLpStrategySet A
  measurable_lam (i : Fin N) {k : ℕ} (hk : 1 ≤ k) : Measurable (lam_seq i k)
  hasLaw_lam (i : Fin N) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (lam_seq i k) (uniformSphereMeasure (ActionSpace d i)) ℙ
  measurable_I (i : Fin N) {k : ℕ} (hk : 1 ≤ k) : Measurable (I_seq i k)
  I_eq_zero_or_one (i : Fin N) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) : I_seq i k ω = 0 ∨ I_seq i k ω = 1
  integral_I (i : Fin N) {k : ℕ} (hk : 1 ≤ k) : ∫ ω, I_seq i k ω ∂ℙ = p i
  indep_noiseFamily : iIndepFun (noiseFamily a₁ lam_seq I_seq) ℙ

private lemma map_eq_of_zero_or_one_eq_integral {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hX01 : ∀ ω, X ω = 0 ∨ X ω = 1)
    (hY01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) (hint : ∫ ω, X ω ∂ℙ = ∫ ω, Y ω ∂ℙ) :
    ℙ.map X = ℙ.map Y := by
  classical
  have hp (Z : Ω → ℝ) (hZ : Measurable Z) (h01 : ∀ ω, Z ω = 0 ∨ Z ω = 1) (S : Set ℝ) :
      ℙ (Z ⁻¹' S) = let q := ENNReal.ofReal (∫ ω, Z ω ∂ℙ)
        if (0 : ℝ) ∈ S then (if (1 : ℝ) ∈ S then 1 else 1 - q)
        else if (1 : ℝ) ∈ S then q else 0 := by
    have h1 : ℙ (Z ⁻¹' {1}) = ENNReal.ofReal (∫ ω, Z ω ∂ℙ) := by
      rw [congrArg (∫ ω, · ω ∂ℙ) (funext fun ω ↦ by rcases h01 ω with h | h <;> simp [h] :
          Z = (Z ⁻¹' {1}).indicator 1), integral_indicator_one (hZ (measurableSet_singleton 1)),
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top ℙ _)]
    have e (T : Set Ω) (hT : ∀ ω, Z ω ∈ S ↔ ω ∈ T) : Z ⁻¹' S = T := Set.ext hT
    dsimp only; rw [← h1]; by_cases h0 : (0 : ℝ) ∈ S <;> by_cases h1S : (1 : ℝ) ∈ S <;>
      simp only [h0, h1S, ↓reduceIte]
    · rw [e Set.univ fun ω ↦ by rcases h01 ω with h | h <;> simp [h, h0, h1S], measure_univ]
    · rw [e (Z ⁻¹' {1})ᶜ fun ω ↦ by rcases h01 ω with h | h <;> simp [h, h0, h1S],
        prob_compl_eq_one_sub (hZ (measurableSet_singleton 1))]
    · rw [e (Z ⁻¹' {1}) fun ω ↦ by rcases h01 ω with h | h <;> simp [h, h0, h1S]]
    · rw [e ∅ fun ω ↦ by rcases h01 ω with h | h <;> simp [h, h0, h1S], measure_empty]
  ext S hS; rw [Measure.map_apply hX hS, Measure.map_apply hY hS, hp X hX hX01 S, hp Y hY hY01 S,
    hint]
end FiltrationAndNoise
namespace IsLossyBanditNoise
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {N : ℕ} {d : Fin N → ℕ} {ℙ : Measure Ω}
  {A : ActionSets d} {p : Fin N → ℝ} {a₁ : Ω → ProfileSpace d}
  {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}
theorem isProbabilityMeasure (h : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) :
    IsProbabilityMeasure ℙ := h.indep_noiseFamily.isProbabilityMeasure
private lemma comap_pi_le {Ω' ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    {m' : MeasurableSpace Ω'} {f : ∀ i, Ω' → β i}
    (hf : ∀ i, MeasurableSpace.comap (f i) inferInstance ≤ m') :
    MeasurableSpace.comap (fun ω i ↦ f i ω) inferInstance ≤ m' := by
  let _ : MeasurableSpace Ω' := m'
  exact (Measurable.of_eval fun i ↦ (comap_measurable (f i)).mono (hf i) le_rfl).comap_le
private lemma comap_prodMk_le {Ω' α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m' : MeasurableSpace Ω'} {f : Ω' → α} {g : Ω' → β}
    (hf : MeasurableSpace.comap f inferInstance ≤ m')
    (hg : MeasurableSpace.comap g inferInstance ≤ m') :
    MeasurableSpace.comap (fun ω ↦ (f ω, g ω)) inferInstance ≤ m' := by
  let _ : MeasurableSpace Ω' := m'
  exact (((comap_measurable f).mono hf le_rfl).prodMk
    ((comap_measurable g).mono hg le_rfl)).comap_le
private lemma filtr_le_stage_compl {n : ℕ} {S : Set (NoiseIndex N)}
    (hS : ∀ idx ∈ S, ∃ i, idx = .inr (.inl (i, n)) ∨ idx = .inr (.inr (i, n))) :
    ogdLbFiltration a₁ lam_seq I_seq (n + 1) ≤
      ⨆ idx ∈ Sᶜ, MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance := by
  rw [ogdLbFiltration_apply]; refine inf_le_left.trans (biSup_mono fun idx hidx hmem ↦ ?_)
  rw [mem_preStageIndices_iff] at hidx; obtain ⟨j, hj | hj⟩ := hS idx hmem <;>
    rcases hidx with rfl | ⟨i, s, hs, rfl | rfl⟩ <;> simp at hj <;> omega
section WithNoise
variable (h : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
include h
theorem p_le_one (i : Fin N) : p i ≤ 1 := by
  have := h.isProbabilityMeasure; rw [← h.integral_I i le_rfl]
  have hint : Integrable (I_seq i 1) ℙ := Integrable.of_bound
    (h.measurable_I i le_rfl).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
      rcases h.I_eq_zero_or_one i le_rfl ω with h01 | h01 <;> simp [h01])
  exact (integral_mono hint (integrable_const 1) fun ω ↦ by
    rcases h.I_eq_zero_or_one i le_rfl ω with h01 | h01 <;> linarith).trans_eq (by simp)
theorem stage_indep {k : ℕ} (hk : 1 ≤ k) : iIndepFun (stageNoise lam_seq I_seq k) ℙ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let g : Fin N ⊕ Fin N → NoiseIndex N := Sum.rec (fun i ↦ .inr (.inl (i, n)))
    (fun i ↦ .inr (.inr (i, n)))
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) heq <;> dsimp only [g] at heq <;> cases heq <;> rfl
  let φ : ∀ s, NoiseValue d (g s) → StageNoiseValue d s :=
    Sum.rec (motive := fun s ↦ NoiseValue d (g s) → StageNoiseValue d s)
      (fun _ ↦ Subtype.val) (fun _ ↦ id)
  have hφ : ∀ s, @Measurable _ _ (instMeasurableSpaceNoiseValue d (g s))
      (instMeasurableSpaceStageNoiseValue d s) (φ s)
    | .inl _ => measurable_subtype_coe | .inr _ => measurable_id
  exact (show (fun s ↦ φ s ∘ noiseFamily a₁ lam_seq I_seq (g s)) =
      stageNoise lam_seq I_seq (n + 1) by ext (i | i) ω <;> rfl) ▸
    (h.indep_noiseFamily.precomp hg).comp φ hφ
theorem hasLaw_lam_stage {k : ℕ} (hk : 1 ≤ k) : HasLaw (fun ω i ↦ lam_seq i k ω)
    (Measure.pi fun i ↦ uniformSphereMeasure (ActionSpace d i)) ℙ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let g : Fin N → NoiseIndex N := fun i ↦ .inr (.inl (i, n))
  have hg : Function.Injective g := fun _ _ heq ↦ by dsimp only [g] at heq; cases heq; rfl
  let φ (i : Fin N) : NoiseValue d (g i) → UnitSphere d i := id
  have hφ : ∀ i, @Measurable _ _ (instMeasurableSpaceNoiseValue d (g i)) inferInstance (φ i) :=
    fun _ ↦ measurable_id
  have hind : iIndepFun (fun i ↦ lam_seq i (n + 1)) ℙ :=
    (h.indep_noiseFamily.precomp hg).comp φ hφ
  refine ⟨AEMeasurable.of_eval fun i ↦ (h.measurable_lam i hk).aemeasurable, ?_⟩
  rw [hind.map_fun_eq_pi_map fun i ↦ (h.measurable_lam i hk).aemeasurable]
  exact congrArg Measure.pi (funext fun i ↦ (h.hasLaw_lam i hk).map_eq)
theorem indep_channel_time (i : Fin N) : iIndepFun (fun n : ℕ ↦ I_seq i (n + 1)) ℙ := by
  let g : ℕ → NoiseIndex N := fun n ↦ .inr (.inr (i, n))
  have hg : Function.Injective g := fun _ _ heq ↦ by dsimp only [g] at heq; cases heq; rfl
  exact h.indep_noiseFamily.precomp hg
theorem identDistrib_channel (i : Fin N) {k : ℕ} (hk : 1 ≤ k) :
    IdentDistrib (I_seq i k) (I_seq i 1) ℙ ℙ := by
  have := h.isProbabilityMeasure
  exact ⟨(h.measurable_I i hk).aemeasurable, (h.measurable_I i le_rfl).aemeasurable,
    map_eq_of_zero_or_one_eq_integral (h.measurable_I i hk) (h.measurable_I i le_rfl)
      (h.I_eq_zero_or_one i hk) (h.I_eq_zero_or_one i le_rfl)
      ((h.integral_I i hk).trans (h.integral_I i le_rfl).symm)⟩
private lemma measurable_noiseFamily : ∀ idx, Measurable (noiseFamily a₁ lam_seq I_seq idx)
  | .inl () => h.measurable_a₁
  | .inr (.inl (i, n)) => h.measurable_lam i (Nat.le_add_left 1 n)
  | .inr (.inr (i, n)) => h.measurable_I i (Nat.le_add_left 1 n)
private lemma indep_disjoint (S : Set (NoiseIndex N)) :
    Indep (⨆ idx ∈ S, MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance)
      (⨆ idx ∈ Sᶜ, MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance) ℙ :=
  indep_iSup_of_disjoint (fun idx ↦ (h.measurable_noiseFamily idx).comap_le)
    h.indep_noiseFamily.iIndep (disjoint_compl_right : Disjoint S Sᶜ)
theorem indep_stage_filtration {k : ℕ} (hk : 1 ≤ k) :
    Indep (MeasurableSpace.comap (fun ω ↦ (fun i ↦ lam_seq i k ω, fun i ↦ I_seq i k ω))
      inferInstance) (ogdLbFiltration a₁ lam_seq I_seq k) ℙ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let m := fun idx ↦ MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance
  let S : Set (NoiseIndex N) := {idx | ∃ i, idx = .inr (.inl (i, n)) ∨ idx = .inr (.inr (i, n))}
  exact indep_of_indep_of_le (h.indep_disjoint S)
    (comap_prodMk_le (comap_pi_le fun i ↦ le_biSup_aux m S (.inr (.inl (i, n))) ⟨i, .inl rfl⟩)
      (comap_pi_le fun i ↦ le_biSup_aux m S (.inr (.inr (i, n))) ⟨i, .inr rfl⟩))
    (filtr_le_stage_compl fun _ hx ↦ hx)
theorem indep_lam_filtration_sup_I {k : ℕ} (hk : 1 ≤ k) :
    Indep (MeasurableSpace.comap (fun ω i ↦ lam_seq i k ω) inferInstance)
      (ogdLbFiltration a₁ lam_seq I_seq k ⊔
        MeasurableSpace.comap (fun ω i ↦ I_seq i k ω) inferInstance) ℙ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let m := fun idx ↦ MeasurableSpace.comap (noiseFamily a₁ lam_seq I_seq idx) inferInstance
  let S : Set (NoiseIndex N) := {idx | ∃ i, idx = .inr (.inl (i, n))}
  exact indep_of_indep_of_le (h.indep_disjoint S)
    (comap_pi_le fun i ↦ le_biSup_aux m S (.inr (.inl (i, n))) ⟨i, rfl⟩)
    (sup_le (filtr_le_stage_compl fun _ ⟨i, hi⟩ ↦ ⟨i, .inl hi⟩)
      (comap_pi_le fun i ↦ le_biSup_aux m Sᶜ (.inr (.inr (i, n))) (by simp [S])))
end WithNoise
end IsLossyBanditNoise

/-! ### 5. Monotone Games, Nash Variational Characterization, and Step-Size Schedules -/
section MonotoneGamesAndVI
variable {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d} {c : ∀ i, ActionSpace d i}
  {r L : Fin N → ℝ} {u : UtilityFn d}
/-- Strict monotonicity of the game on `A`, defined via unit-weight diagonal strict concavity. -/
def IsStrictlyMonotoneGame (A : ActionSets d) (u : UtilityFn d) : Prop :=
  IsDiagonallyStrictlyConcaveOn A (fun _ ↦ (1 : ℝ)) u
theorem isStrictlyMonotoneGame_def (A : ActionSets d) (u : UtilityFn d) :
    IsStrictlyMonotoneGame A u = IsDiagonallyStrictlyConcaveOn A (fun _ ↦ (1 : ℝ)) u := by rfl
@[simp, grind =] theorem isStrictlyMonotoneGame_iff :
    IsStrictlyMonotoneGame A u ↔ IsDiagonallyStrictlyConcaveOn A (fun _ ↦ (1 : ℝ)) u := by rfl
private lemma weightedNegPseudogradient_sub_eq (a a' : ProfileSpace d) :
    weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u a -
      weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u a' = -(pseudoGrad u a - pseudoGrad u a') := by
  simp only [pseudoGrad_eq_neg_weightedNegPseudogradient]; abel
theorem isStrictlyMonotoneGame_iff_inner_lt_zero :
    IsStrictlyMonotoneGame A u ↔ ∀ a ∈ piLpStrategySet A, ∀ a' ∈ piLpStrategySet A,
      a ≠ a' → ⟪pseudoGrad u a - pseudoGrad u a', a - a'⟫_ℝ < 0 := by
  rw [isStrictlyMonotoneGame_iff, isDiagonallyStrictlyConcaveOn_iff,
    isStrictlyMonotoneOperatorOn_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun a' _ ↦ imp_congr_right fun _ ↦ ?_
  rw [weightedNegPseudogradient_sub_eq, inner_neg_left, neg_pos]
theorem IsStrictlyMonotoneGame.inner_pseudoGrad_sub_le_zero (h : IsStrictlyMonotoneGame A u)
    {a a' : ProfileSpace d} (ha : a ∈ piLpStrategySet A) (ha' : a' ∈ piLpStrategySet A) :
    ⟪pseudoGrad u a - pseudoGrad u a', a - a'⟫_ℝ ≤ 0 := by
  rcases eq_or_ne a a' with rfl | hne; · simp
  · exact (isStrictlyMonotoneGame_iff_inner_lt_zero.mp h a ha a' ha' hne).le
/-- `β`-strong monotonicity of the game on `A`, via unit-weight diagonal `β`-strong concavity. -/
def IsStronglyMonotoneGame (A : ActionSets d) (β : ℝ) (u : UtilityFn d) : Prop :=
  IsDiagonallyStronglyConcaveOn A (fun _ ↦ (1 : ℝ)) β u
theorem isStronglyMonotoneGame_def (A : ActionSets d) (β : ℝ) (u : UtilityFn d) :
    IsStronglyMonotoneGame A β u = IsDiagonallyStronglyConcaveOn A (fun _ ↦ (1 : ℝ)) β u := by rfl
@[simp, grind =] theorem isStronglyMonotoneGame_iff {β : ℝ} :
    IsStronglyMonotoneGame A β u ↔ IsDiagonallyStronglyConcaveOn A (fun _ ↦ (1 : ℝ)) β u := by rfl
theorem isStronglyMonotoneGame_iff_inner_le {β : ℝ} :
    IsStronglyMonotoneGame A β u ↔ ∀ a ∈ piLpStrategySet A, ∀ a' ∈ piLpStrategySet A,
      ⟪pseudoGrad u a - pseudoGrad u a', a - a'⟫_ℝ ≤ -β * ‖a - a'‖ ^ 2 := by
  rw [isStronglyMonotoneGame_iff, isDiagonallyStronglyConcaveOn_iff,
    isStronglyMonotoneOperatorOn_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun a' _ ↦ ?_
  rw [weightedNegPseudogradient_sub_eq, inner_neg_left]; constructor <;> intro h <;> linarith
theorem IsStronglyMonotoneGame.isStrictlyMonotoneGame {β : ℝ} (h : IsStronglyMonotoneGame A β u)
    (hβ : 0 < β) : IsStrictlyMonotoneGame A u :=
  isStrictlyMonotoneGame_iff.mpr <| (isStronglyMonotoneGame_iff.mp h).isDiagonallyStrictlyConcaveOn
    hβ
theorem isNashEquilibriumOn_iff_isVariationalInequalitySol
    (h : IsConcaveLipschitzGame A c r L u) {aStar : ProfileSpace d} :
    IsNashEquilibriumOn A u (WithLp.ofLp aStar) ↔ IsVariationalInequalitySol (piLpStrategySet A)
      (weightedNegPseudogradient (fun _ ↦ (1 : ℝ)) u) aStar :=
  isNashEquilibriumOn_iff_isVariationalInequalitySol_pseudogradient
    (fun _ ↦ zero_lt_one) (fun i _ hx ↦ h.concaveOn i hx) (fun i _ hx ↦ h.differentiableAt i hx)
theorem isNashEquilibriumOn_iff_variationalInequality (h : IsConcaveLipschitzGame A c r L u)
    {aStar : ProfileSpace d} :
    IsNashEquilibriumOn A u (WithLp.ofLp aStar) ↔ aStar ∈ piLpStrategySet A ∧
      ∀ a ∈ piLpStrategySet A, ∑ i, ⟪partialGrad u i aStar, a i - aStar i⟫_ℝ ≤ 0 := by
  rw [isNashEquilibriumOn_iff_isVariationalInequalitySol h, isVariationalInequalitySol_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun a _ ↦ ?_
  rw [inner_weightedNegPseudogradient_left, show (∑ i, (-1 : ℝ) *
      ⟪gradient (fun y ↦ u i (Function.update (WithLp.ofLp aStar) i y)) (aStar i),
        (a - aStar) i⟫_ℝ) = -∑ i, ⟪partialGrad u i aStar, a i - aStar i⟫_ℝ by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [partialGrad_apply], neg_nonneg]
theorem existsUnique_nashEquilibrium_of_strictlyMonotone (h : IsConcaveLipschitzGame A c r L u)
    (hmono : IsStrictlyMonotoneGame A u) :
    ∃! aStar : ProfileSpace d, IsNashEquilibriumOn A u (WithLp.ofLp aStar) := by
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_isNashEquilibriumOn_of_isDiagonallyStrictlyConcaveOn
    h.nonempty h.isCompact (fun _ ↦ zero_lt_one) (fun i _ hx ↦ h.concaveOn i hx)
    (fun i _ hx ↦ h.differentiableAt i hx) h.continuousOn_weightedNegPseudogradient
    (isStrictlyMonotoneGame_iff.mp hmono)
  exact ⟨WithLp.toLp 2 x, by simpa using hx, fun y hy ↦ by
    simpa using congrArg (WithLp.toLp 2) (hx_uniq (WithLp.ofLp y) hy)⟩
end MonotoneGamesAndVI
/-- Diminishing step-size and perturbation-radius schedule conditions. -/
structure IsConvergentStepSchedule {N : ℕ} (r : Fin N → ℝ) (γ_seq δ_seq : ℕ → ℝ) : Prop where
  γ_pos {k : ℕ} (hk : 1 ≤ k) : 0 < γ_seq k
  δ_pos {k : ℕ} (hk : 1 ≤ k) : 0 < δ_seq k
  antitoneOn_δ : AntitoneOn δ_seq (Set.Ici 1)
  δ_one_lt_radius (i : Fin N) : δ_seq 1 < r i
  tendsto_γ : Tendsto γ_seq atTop (𝓝 0)
  tendsto_δ : Tendsto δ_seq atTop (𝓝 0)
  not_summable_γ : ¬ Summable (fun n : ℕ ↦ γ_seq (n + 1))
  summable_γ_mul_δ : Summable (fun n : ℕ ↦ γ_seq (n + 1) * δ_seq (n + 1))
  summable_γ_sq_div_δ_sq : Summable (fun n : ℕ ↦ (γ_seq (n + 1)) ^ 2 / (δ_seq (n + 1)) ^ 2)
theorem IsConvergentStepSchedule.δ_lt_radius {N : ℕ} {r : Fin N → ℝ} {γ_seq δ_seq : ℕ → ℝ}
    (h : IsConvergentStepSchedule r γ_seq δ_seq) {k : ℕ} (hk : 1 ≤ k) (i : Fin N) :
    δ_seq k < r i :=
  lt_of_le_of_lt (h.antitoneOn_δ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk) hk)
    (h.δ_one_lt_radius i)
end Papers.arxiv_2205_06968
