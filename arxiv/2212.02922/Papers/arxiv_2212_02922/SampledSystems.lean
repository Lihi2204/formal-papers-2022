module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ufuk Sevim and Leyla Goren-Sumer, "Consensus of Double Integrator Multiagent Systems under
Nonuniform Sampling and Changing Topology", arXiv:2212.02922 (2022-12-06),
https://arxiv.org/abs/2212.02922. Original paper copyright © 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_02922.DiscreteStability
public import PaperLib.Optimization.Control.Riccati.ContinuousExistence
public import PaperLib.Optimization.Control.ZeroOrderHold
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability of Nonuniformly Sampled Linear Systems

This module formalizes Subsection 2.3 ("Stability of Nonuniformly Sampled Systems") of Ufuk Sevim
and Leyla Goren-Sumer, *Consensus of Double Integrator Multiagent Systems under Nonuniform Sampling
and Changing Topology* (`arXiv:2212.02922v1`), proved under standard Lean axioms.

## Main declarations

- **Sampling sequences and step sizes**:
  `IsSamplingSequence`, `isSamplingSequence_def`, `isSamplingSequence_iff`,
  `hbar_pos_of_isSamplingSequence`, `samplingStep`, `samplingStep_def`, `samplingStep_apply`,
  `samplingStep_pos`, `samplingStep_lt`, `samplingStep_mem_Ioo`, `sum_samplingStep`,
  `tendsto_sum_samplingStep`, `strictMono_of_isSamplingSequence`, `le_of_isSamplingSequence`,
  `nonneg_of_isSamplingSequence`, `exists_mem_Icc_of_isSamplingSequence`,
  `tendsto_index_atTop_of_isSamplingSequence`.
- **Discretized system matrices**:
  `discretizedStateMatrix`, `discretizedStateMatrix_def`, `discretizedStateMatrix_zero`,
  `continuous_discretizedStateMatrix`, `discretizedInputMatrix`, `discretizedInputMatrix_def`,
  `discretizedInputMatrix_zero`, `continuous_discretizedInputMatrix`, `sampledClosedLoopMatrix`,
  `sampledClosedLoopMatrix_def`, `sampledClosedLoopMatrix_zero`,
  `continuous_sampledClosedLoopMatrix`, `exists_opNorm_sampledClosedLoopMatrix_le`.
- **Sampled-and-hold closed-loop trajectories and exact discretization**:
  `IsSampledHoldSolution`, `isSampledHoldSolution_def`, `isSampledHoldSolution_iff`,
  `sampledHoldSolution`, `sampledHoldSolution_def`, `sampledHoldSolution_apply_of_mem_Icc`,
  `sampledHoldSolution_at_zero`, `isSampledHoldSolution_eq_step`,
  `isSampledHoldSolution_at_sample`, `isSampledHoldSolution_sampledHoldSolution`,
  `isSampledHoldSolution_eq_sampledHoldSolution`.
- **Nonuniform sampled-data stability, counterexample, and orthogonal invariance**:
  `not_exists_uniform_l2_opNorm_conj_le`, `cor_stability_nonuniform_counterexample`,
  `isSampledHoldSolution_tendsto_zero_of_linear_l2_opNorm_conj_le`,
  `l2_opNorm_conj_mul_orthogonal`.

## Source correspondence

- `preliminaries.tex` (`arXiv:2212.02922v1`), Subsection 2.3:
  - Sampling sequence `{t_k}_{k ∈ ℕ}` and step bounds `h_k ∈ (0, \bar{h})` (lines 105–107):
    `IsSamplingSequence`, `samplingStep`, `strictMono_of_isSamplingSequence`,
    `exists_mem_Icc_of_isSamplingSequence`, `tendsto_index_atTop_of_isSamplingSequence`.
  - Closed-loop sampled-data differential equation (lines 109–113):
    `IsSampledHoldSolution`, `sampledHoldSolution`.
  - Discretized matrices and exact discretization lemma (lines 125–146):
    `discretizedStateMatrix`, `discretizedInputMatrix`, `sampledClosedLoopMatrix`,
    `isSampledHoldSolution_eq_step`, `isSampledHoldSolution_at_sample`,
    `isSampledHoldSolution_sampledHoldSolution`, `isSampledHoldSolution_eq_sampledHoldSolution`.
  - Nonuniform sampled-data stability Corollary 2 (lines 149–154):
    `not_exists_uniform_l2_opNorm_conj_le`, `cor_stability_nonuniform_counterexample`, and
    `isSampledHoldSolution_tendsto_zero_of_linear_l2_opNorm_conj_le` (repaired linear contraction
    bound `1 - c h_k`).
  - Orthogonal right-multiplication invariance remark (line 156):
    `l2_opNorm_conj_mul_orthogonal`.

## Formalization Notes

- In `preliminaries.tex` (`arXiv:2212.02922v1`), Corollary 2 (lines 149–154) states that the
  sampled-data closed-loop system is globally asymptotically stable whenever there exists an
  invertible matrix `T` with `\bar{\sigma}(T⁻¹ (F(h) + G(h) K) T) < 1` for all `h ∈ (0, \bar{h})`.
  Because `F(0) + G(0) K = I_n`, a uniform bound `≤ ρ < 1` on `(0, \bar{h})` cannot hold for any
  `n ≥ 1` (`not_exists_uniform_l2_opNorm_conj_le`), and pointwise `< 1` on `(0, \bar{h})` does not
  imply convergence to `0`: for `A = 10 J`, `B = I₂` (rank `2`, stabilizable), `K = -9 J`,
  `T = I₂`, `\bar{h} = 1 / 5`, and `h_k = 1 / (10 (k + 1))`, `‖F(h) + G(h) K‖ < 1` for every
  `h ∈ (0, 1 / 5)`, yet the trajectory from `x(0) = (1, 0)` satisfies `‖x(t_k)‖² ≥ 41 / 50` for
  all `k` (`cor_stability_nonuniform_counterexample`). Requiring linear contraction `≤ 1 - c h`
  with `c > 0` restores global asymptotic stability
  (`isSampledHoldSolution_tendsto_zero_of_linear_l2_opNorm_conj_le`).
-/

@[expose] public section

open Filter Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2212_02922

/-! ### Sampling time sequences and step sizes -/

section SamplingSequence

/-- A sequence of sampling times `t : ℕ → ℝ` with upper step-size bound `hbar : ℝ`: `t 0 = 0`,
every sampling interval `t (k + 1) - t k` lies in `(0, hbar)`, and `t k → +∞` as `k → ∞`. -/
def IsSamplingSequence (t : ℕ → ℝ) (hbar : ℝ) : Prop :=
  t 0 = 0 ∧ (∀ k : ℕ, 0 < t (k + 1) - t k ∧ t (k + 1) - t k < hbar) ∧ Tendsto t atTop atTop

/-- Definitional expansion of `IsSamplingSequence`. -/
theorem isSamplingSequence_def (t : ℕ → ℝ) (hbar : ℝ) :
    IsSamplingSequence t hbar =
      (t 0 = 0 ∧ (∀ k : ℕ, 0 < t (k + 1) - t k ∧ t (k + 1) - t k < hbar) ∧
        Tendsto t atTop atTop) := rfl

@[simp, grind =]
theorem isSamplingSequence_iff (t : ℕ → ℝ) (hbar : ℝ) :
    IsSamplingSequence t hbar ↔
      t 0 = 0 ∧ (∀ k : ℕ, 0 < t (k + 1) - t k ∧ t (k + 1) - t k < hbar) ∧
        Tendsto t atTop atTop := Iff.rfl

/-- Any upper bound `hbar` of a sampling sequence is strictly positive. -/
theorem hbar_pos_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) :
    0 < hbar :=
  (ht.2.1 0).1.trans (ht.2.1 0).2

/-- The `k`-th sampling step size `h_k := t (k + 1) - t k`. -/
def samplingStep (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  t (k + 1) - t k

/-- Definitional expansion of `samplingStep`. -/
theorem samplingStep_def (t : ℕ → ℝ) (k : ℕ) : samplingStep t k = t (k + 1) - t k := rfl

@[simp, grind =]
theorem samplingStep_apply (t : ℕ → ℝ) (k : ℕ) : samplingStep t k = t (k + 1) - t k := rfl

/-- Every sampling step of a sampling sequence is strictly positive. -/
theorem samplingStep_pos {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (k : ℕ) :
    0 < samplingStep t k :=
  (ht.2.1 k).1

/-- Every sampling step of a sampling sequence is strictly bounded by `hbar`. -/
theorem samplingStep_lt {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (k : ℕ) :
    samplingStep t k < hbar :=
  (ht.2.1 k).2

/-- Every sampling step of a sampling sequence lies in the open interval `(0, hbar)`. -/
theorem samplingStep_mem_Ioo {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (k : ℕ) :
    samplingStep t k ∈ Set.Ioo 0 hbar :=
  ht.2.1 k

/-- Telescoping sum of the first `k` sampling steps. -/
theorem sum_samplingStep (t : ℕ → ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range k, samplingStep t j = t k - t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, samplingStep_apply]
    ring

/-- The cumulative sum of sampling steps diverges to `+∞`. -/
theorem tendsto_sum_samplingStep {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range k, samplingStep t j) atTop atTop := by
  have heq : (fun k ↦ ∑ j ∈ Finset.range k, samplingStep t j) = t := by
    ext k
    rw [sum_samplingStep, ht.1, sub_zero]
  rw [heq]
  exact ht.2.2

/-- A sampling sequence is strictly increasing. -/
theorem strictMono_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) :
    StrictMono t :=
  strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp (samplingStep_pos ht k)

/-- Monotonicity of a sampling sequence. -/
theorem le_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {j k : ℕ} (hjk : j ≤ k) : t j ≤ t k :=
  (strictMono_of_isSamplingSequence ht).monotone hjk

/-- Every sampling time in a sampling sequence is nonnegative. -/
theorem nonneg_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    (k : ℕ) : 0 ≤ t k :=
  ht.1 ▸ le_of_isSamplingSequence ht (Nat.zero_le k)

/-- Every `s ≥ 0` belongs to at least one closed sampling interval `[t k, t (k + 1)]`. -/
theorem exists_mem_Icc_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {s : ℝ} (hs : 0 ≤ s) : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) := by
  classical
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp ht.2.2 (s + 1)).exists
  have hex : ∃ m : ℕ, s < t m := ⟨N, by linarith⟩
  let m := Nat.find hex
  have hm : s < t m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, ht.1] at hm
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  rw [hk] at hm
  refine ⟨k, ?_, hm.le⟩
  by_contra hlt
  push Not at hlt
  have hkm : k < m := by omega
  exact Nat.find_min hex hkm hlt

/-- Any index assignment `idx : ℝ → ℕ` placing every `s ≥ 0` in `[t (idx s), t (idx s + 1)]`
tends to `+∞` as `s → +∞`. -/
theorem tendsto_index_atTop_of_isSamplingSequence {t : ℕ → ℝ} {hbar : ℝ}
    (ht : IsSamplingSequence t hbar) {idx : ℝ → ℕ}
    (hidx : ∀ s ≥ 0, s ∈ Set.Icc (t (idx s)) (t (idx s + 1))) :
    Tendsto idx atTop atTop := by
  rw [tendsto_atTop]
  intro N
  filter_upwards [eventually_ge_atTop (max 0 (t (N + 1)))] with s hs
  have hs0 : 0 ≤ s := (le_max_left 0 (t (N + 1))).trans hs
  have hts : t (N + 1) ≤ t (idx s + 1) :=
    ((le_max_right 0 (t (N + 1))).trans hs).trans (hidx s hs0).2
  have hle : N + 1 ≤ idx s + 1 := (strictMono_of_isSamplingSequence ht).le_iff_le.mp hts
  exact Nat.succ_le_succ_iff.mp hle

end SamplingSequence

/-! ### Discretized system matrices -/

section DiscretizedMatrices

private noncomputable def mulVecRightCLM {n : ℕ} (w : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M *ᵥ w
      map_add' := fun M₁ M₂ ↦ add_mulVec M₁ M₂ w
      map_smul' := fun c M ↦ smul_mulVec c M w }

private noncomputable def mulRightMatrixCLM {n m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) :
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin n) (Fin k) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X * M
      map_add' := fun X₁ X₂ ↦ Matrix.add_mul X₁ X₂ M
      map_smul' := fun c X ↦ Matrix.smul_mul c X M }

/-- State transition matrix `F(h) := exp(h A)` over step `h : ℝ`. -/
noncomputable abbrev discretizedStateMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Dynamics.zohStateMat A h

/-- Definitional expansion of `discretizedStateMatrix`. -/
theorem discretizedStateMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    discretizedStateMatrix A h = NormedSpace.exp (h • A) :=
  Dynamics.zohStateMat_def A h

/-- At step size `h = 0`, `discretizedStateMatrix` is the identity matrix. -/
theorem discretizedStateMatrix_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    discretizedStateMatrix A 0 = 1 :=
  Dynamics.zohStateMat_zero A

/-- `h ↦ discretizedStateMatrix A h` is continuous on `ℝ`. -/
theorem continuous_discretizedStateMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (discretizedStateMatrix A) :=
  Dynamics.continuous_zohStateMat A

/-- Zero-order-hold input matrix `G(h) := (∫_0^h exp(τ A) dτ) B` over step `h : ℝ`. -/
noncomputable abbrev discretizedInputMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  Dynamics.zohInputMat A B h

/-- Definitional expansion of `discretizedInputMatrix`. -/
theorem discretizedInputMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (h : ℝ) :
    discretizedInputMatrix A B h = (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) * B :=
  Dynamics.zohInputMat_eq_integral_exp_mul A B h

/-- At step size `h = 0`, `discretizedInputMatrix` vanishes. -/
theorem discretizedInputMatrix_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    discretizedInputMatrix A B 0 = 0 :=
  Dynamics.zohInputMat_zero A B

/-- `h ↦ discretizedInputMatrix A B h` is continuous on `ℝ`. -/
theorem continuous_discretizedInputMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    Continuous (discretizedInputMatrix A B) :=
  continuous_iff_continuousAt.mpr fun h ↦ (Dynamics.hasDerivAt_zohInputMat A B h).continuousAt

/-- Closed-loop discretized transition matrix `F(h) + G(h) K` over step `h : ℝ`. -/
noncomputable def sampledClosedLoopMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (h : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  discretizedStateMatrix A h + discretizedInputMatrix A B h * K

/-- Definitional expansion of `sampledClosedLoopMatrix`. -/
theorem sampledClosedLoopMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (h : ℝ) :
    sampledClosedLoopMatrix A B K h =
      discretizedStateMatrix A h + discretizedInputMatrix A B h * K := rfl

@[simp, grind =]
theorem sampledClosedLoopMatrix_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    sampledClosedLoopMatrix A B K 0 = 1 := by
  simp [sampledClosedLoopMatrix_def]

/-- `h ↦ sampledClosedLoopMatrix A B K h` is continuous on `ℝ`. -/
theorem continuous_sampledClosedLoopMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (sampledClosedLoopMatrix A B K) :=
  (continuous_discretizedStateMatrix A).add
    ((mulRightMatrixCLM K).continuous.comp (continuous_discretizedInputMatrix A B))

/-- Uniform operator-norm bound for `sampledClosedLoopMatrix A B K h` over `h ∈ [0, hbar]`. -/
theorem exists_opNorm_sampledClosedLoopMatrix_le {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (hbar : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Set.Icc 0 hbar, ‖sampledClosedLoopMatrix A B K h‖ ≤ M := by
  have hcont : Continuous (fun h : ℝ ↦ ‖sampledClosedLoopMatrix A B K h‖) :=
    (continuous_sampledClosedLoopMatrix A B K).norm
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun h hh ↦ ?_⟩
  exact (hM₀ ⟨h, hh, rfl⟩).trans (le_max_left M₀ 0)

/-! ### Sampled-and-hold closed-loop ODE and exact discretization -/

private theorem hasDerivAt_mulVec_const {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {M' : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hM : HasDerivAt M M' s) (w : Fin n → ℝ) :
    HasDerivAt (fun u ↦ M u *ᵥ w) (M' *ᵥ w) s :=
  (mulVecRightCLM w).hasFDerivAt.comp_hasDerivAt s hM

private theorem hasDerivAt_sampledClosedLoopMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (u : ℝ) :
    HasDerivAt (sampledClosedLoopMatrix A B K)
      (A * sampledClosedLoopMatrix A B K u + B * K) u := by
  have hF : HasDerivAt (discretizedStateMatrix A) (A * discretizedStateMatrix A u) u :=
    Dynamics.hasDerivAt_zohStateMat A u
  have hG : HasDerivAt (discretizedInputMatrix A B) (discretizedStateMatrix A u * B) u :=
    Dynamics.hasDerivAt_zohInputMat A B u
  have hGK :
      HasDerivAt (fun v : ℝ ↦ discretizedInputMatrix A B v * K)
        (discretizedStateMatrix A u * B * K) u :=
    (mulRightMatrixCLM K).hasFDerivAt.comp_hasDerivAt u hG
  have hsum :
      HasDerivAt (sampledClosedLoopMatrix A B K)
        (A * discretizedStateMatrix A u + discretizedStateMatrix A u * B * K) u :=
    hF.add hGK
  have hderiv_eq :
      A * discretizedStateMatrix A u + discretizedStateMatrix A u * B * K =
        A * sampledClosedLoopMatrix A B K u + B * K := by
    rw [← Dynamics.mul_zohInputMat_add A B u, Matrix.add_mul, ← add_assoc, Matrix.mul_assoc,
      ← Matrix.mul_add]
    rfl
  rwa [hderiv_eq] at hsum

/-- A trajectory `x : ℝ → Fin n → ℝ` is a sampled-and-hold closed-loop solution on `[t 0, ∞)` if it
is continuous on `Set.Ici (t 0)` and satisfies `x'(s) = A *ᵥ x s + (B * K) *ᵥ x (t k)` within each
half-open sampling interval `Set.Ico (t k) (t (k + 1))`. -/
def IsSampledHoldSolution {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (t 0)) ∧
    ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
      HasDerivWithinAt x (A *ᵥ x s + (B * K) *ᵥ x (t k)) (Set.Ico (t k) (t (k + 1))) s

/-- Definitional expansion of `IsSampledHoldSolution`. -/
theorem isSampledHoldSolution_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ → ℝ) (x : ℝ → Fin n → ℝ) :
    IsSampledHoldSolution A B K t x =
      (ContinuousOn x (Set.Ici (t 0)) ∧
        ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
          HasDerivWithinAt x (A *ᵥ x s + (B * K) *ᵥ x (t k)) (Set.Ico (t k) (t (k + 1))) s) :=
  rfl

@[simp, grind =]
theorem isSampledHoldSolution_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ → ℝ) (x : ℝ → Fin n → ℝ) :
    IsSampledHoldSolution A B K t x ↔
      ContinuousOn x (Set.Ici (t 0)) ∧
        ∀ k : ℕ, ∀ s ∈ Set.Ico (t k) (t (k + 1)),
          HasDerivWithinAt x (A *ᵥ x s + (B * K) *ᵥ x (t k)) (Set.Ico (t k) (t (k + 1))) s :=
  Iff.rfl

/-- Exact inter-sample evolution formula: on any sampling interval `[t k, t (k + 1)]`, a
sampled-and-hold solution satisfies `x s = (F(s - t k) + G(s - t k) K) *ᵥ x (t k)`. -/
theorem isSampledHoldSolution_eq_step {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {t : ℕ → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsSampledHoldSolution A B K t x)
    {k : ℕ} (ht0 : t 0 ≤ t k) (hk : t k ≤ t (k + 1)) {s : ℝ}
    (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    x s = sampledClosedLoopMatrix A B K (s - t k) *ᵥ x (t k) := by
  have hcont : ContinuousOn x (Set.Icc (t k) (t (k + 1))) :=
    hx.1.mono fun _ hu ↦ ht0.trans hu.1
  have hderiv :
      ∀ u ∈ Set.Ioo (t k) (t (k + 1)), HasDerivAt x (A *ᵥ x u + B *ᵥ (K *ᵥ x (t k))) u := by
    intro u hu
    have hd := (hx.2 k u ⟨hu.1.le, hu.2⟩).hasDerivAt (Ico_mem_nhds_iff.mpr hu)
    rwa [← mulVec_mulVec] at hd
  have hstep := Dynamics.eq_zohStateMat_mulVec_add_zohInputMat_on_Icc_of_hasDerivAt
    hk hcont hderiv s hs
  rw [sampledClosedLoopMatrix_def, add_mulVec, ← mulVec_mulVec]
  exact hstep

/-- Exact discrete-time recurrence at the sampling instants (Lemma 2 of `preliminaries.tex`). -/
theorem isSampledHoldSolution_at_sample {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {t : ℕ → ℝ} {x : ℝ → Fin n → ℝ} (hx : IsSampledHoldSolution A B K t x)
    (ht : ∀ j : ℕ, t j ≤ t (j + 1)) (k : ℕ) :
    x (t k) =
      discreteTrajectory (fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j))
        (x (t 0)) k := by
  have ht0 : ∀ j : ℕ, t 0 ≤ t j := fun j ↦ by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (ht j)
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [isSampledHoldSolution_eq_step hx (ht0 k) (ht k) (Set.right_mem_Icc.mpr (ht k)),
      discreteTrajectory_succ, samplingStep_apply, ih]

/-- Explicit constructive sampled-and-hold trajectory on `[t 0, ∞)` starting from `x₀` at `t 0`. -/
noncomputable def sampledHoldSolution {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ → ℝ) (x₀ : Fin n → ℝ) (s : ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then
    sampledClosedLoopMatrix A B K (s - t (Classical.choose h)) *ᵥ
      discreteTrajectory (fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j)) x₀
        (Classical.choose h)
  else x₀

/-- Definitional expansion of `sampledHoldSolution`. -/
theorem sampledHoldSolution_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (t : ℕ → ℝ) (x₀ : Fin n → ℝ) :
    sampledHoldSolution A B K t x₀ = fun s ↦ by
      classical
      exact if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then
        sampledClosedLoopMatrix A B K (s - t (Classical.choose h)) *ᵥ
          discreteTrajectory (fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j)) x₀
            (Classical.choose h)
      else x₀ := rfl

/-- Evaluation of `sampledHoldSolution` on any sampling interval `[t k, t (k + 1)]`. -/
theorem sampledHoldSolution_apply_of_mem_Icc {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (x₀ : Fin n → ℝ)
    {k : ℕ} {s : ℝ} (hs : s ∈ Set.Icc (t k) (t (k + 1))) :
    sampledHoldSolution A B K t x₀ s =
      sampledClosedLoopMatrix A B K (s - t k) *ᵥ
        discreteTrajectory (fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j)) x₀ k := by
  classical
  have hex : ∃ j : ℕ, s ∈ Set.Icc (t j) (t (j + 1)) := ⟨k, hs⟩
  simp only [sampledHoldSolution, dite_eq_left_of_eq_true (eq_true hex)]
  set k' := Classical.choose hex
  have hk' : s ∈ Set.Icc (t k') (t (k' + 1)) := Classical.choose_spec hex
  have hmono : StrictMono t := strictMono_of_isSamplingSequence ht
  rcases Nat.lt_trichotomy k' k with hlt | rfl | hgt
  · have hle1 : k' + 1 ≤ k := Nat.succ_le_of_lt hlt
    have htk : t (k' + 1) ≤ t k := hmono.monotone hle1
    have hseq1 : s = t k := le_antisymm (hk'.2.trans htk) hs.1
    have hseq2 : s = t (k' + 1) := le_antisymm hk'.2 (htk.trans hs.1)
    have hkeq : k = k' + 1 := hmono.injective (hseq1.symm.trans hseq2)
    subst hkeq
    rw [hseq2]
    simp [samplingStep_apply]
  · rfl
  · have hle1 : k + 1 ≤ k' := Nat.succ_le_of_lt hgt
    have htk : t (k + 1) ≤ t k' := hmono.monotone hle1
    have hseq1 : s = t k' := le_antisymm (hs.2.trans htk) hk'.1
    have hseq2 : s = t (k + 1) := le_antisymm hs.2 (htk.trans hk'.1)
    have hkeq : k' = k + 1 := hmono.injective (hseq1.symm.trans hseq2)
    rw [hkeq, hseq2]
    simp [samplingStep_apply]

/-- Initial value of `sampledHoldSolution` at `t 0`. -/
theorem sampledHoldSolution_at_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (x₀ : Fin n → ℝ) :
    sampledHoldSolution A B K t x₀ (t 0) = x₀ := by
  have h0 : t 0 ∈ Set.Icc (t 0) (t 1) :=
    ⟨le_rfl, le_of_isSamplingSequence ht (Nat.zero_le 1)⟩
  rw [sampledHoldSolution_apply_of_mem_Icc A B K ht x₀ h0]
  simp

/-- Existence of a sampled-and-hold closed-loop solution for every initial state `x₀`. -/
theorem isSampledHoldSolution_sampledHoldSolution {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar) (x₀ : Fin n → ℝ) :
    IsSampledHoldSolution A B K t (sampledHoldSolution A B K t x₀) := by
  let F : ℕ → Matrix (Fin n) (Fin n) ℝ := fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j)
  let φ : ℕ → ℝ → Fin n → ℝ :=
    fun k s ↦ sampledClosedLoopMatrix A B K (s - t k) *ᵥ discreteTrajectory F x₀ k
  have hφ_cont : ∀ k, Continuous (φ k) := fun k ↦
    (mulVecRightCLM (discreteTrajectory F x₀ k)).continuous.comp
      ((continuous_sampledClosedLoopMatrix A B K).comp (continuous_id.sub continuous_const))
  have hφ_eq : ∀ k, ∀ s ∈ Set.Icc (t k) (t (k + 1)), sampledHoldSolution A B K t x₀ s = φ k s :=
    fun k s hs ↦ sampledHoldSolution_apply_of_mem_Icc A B K ht x₀ hs
  have hcont_Icc : ∀ k, ContinuousOn (sampledHoldSolution A B K t x₀) (Set.Icc (t k) (t (k + 1))) :=
    fun k ↦ (hφ_cont k).continuousOn.congr (hφ_eq k)
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs0 : 0 ≤ s := by simpa [ht.1] using hs
    obtain ⟨k, hsk⟩ := exists_mem_Icc_of_isSamplingSequence ht hs0
    rcases eq_or_lt_of_le hsk.1 with rfl | hlt1
    · cases k with
      | zero =>
        have hnhds : Set.Icc (t 0) (t 1) ∈ 𝓝[Set.Ici (t 0)] (t 0) := by
          have ht01 : t 0 < t 1 := (strictMono_of_isSamplingSequence ht) Nat.zero_lt_one
          refine Filter.mem_of_superset
            (inter_mem_nhdsWithin (Set.Ici (t 0)) (Iio_mem_nhds ht01)) ?_
          intro u hu
          exact ⟨hu.1, hu.2.le⟩
        exact (hcont_Icc 0 (t 0) hsk).mono_of_mem_nhdsWithin hnhds
      | succ k =>
        have hunion :
            ContinuousWithinAt (sampledHoldSolution A B K t x₀)
              (Set.Icc (t k) (t (k + 1)) ∪ Set.Icc (t (k + 1)) (t (k + 2))) (t (k + 1)) :=
          (hcont_Icc k (t (k + 1))
            (Set.right_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ k)))).union
            (hcont_Icc (k + 1) (t (k + 1)) hsk)
        have hnhds :
            Set.Icc (t k) (t (k + 1)) ∪ Set.Icc (t (k + 1)) (t (k + 2)) ∈ 𝓝 (t (k + 1)) := by
          have hk1 : t k < t (k + 1) := (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self k)
          have hk2 : t (k + 1) < t (k + 2) :=
            (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self (k + 1))
          refine Filter.mem_of_superset (Icc_mem_nhds hk1 hk2) fun u hu ↦ ?_
          rcases le_total u (t (k + 1)) with hle | hge
          · exact Or.inl ⟨hu.1, hle⟩
          · exact Or.inr ⟨hge, hu.2⟩
        exact (hunion.continuousAt hnhds).continuousWithinAt
    · rcases eq_or_lt_of_le hsk.2 with rfl | hlt2
      · have hunion :
            ContinuousWithinAt (sampledHoldSolution A B K t x₀)
              (Set.Icc (t k) (t (k + 1)) ∪ Set.Icc (t (k + 1)) (t (k + 2))) (t (k + 1)) :=
          (hcont_Icc k (t (k + 1)) hsk).union
            (hcont_Icc (k + 1) (t (k + 1))
              (Set.left_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ (k + 1)))))
        have hnhds :
            Set.Icc (t k) (t (k + 1)) ∪ Set.Icc (t (k + 1)) (t (k + 2)) ∈ 𝓝 (t (k + 1)) := by
          have hk1 : t k < t (k + 1) := (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self k)
          have hk2 : t (k + 1) < t (k + 2) :=
            (strictMono_of_isSamplingSequence ht) (Nat.lt_succ_self (k + 1))
          refine Filter.mem_of_superset (Icc_mem_nhds hk1 hk2) fun u hu ↦ ?_
          rcases le_total u (t (k + 1)) with hle | hge
          · exact Or.inl ⟨hu.1, hle⟩
          · exact Or.inr ⟨hge, hu.2⟩
        exact (hunion.continuousAt hnhds).continuousWithinAt
      · exact ((hcont_Icc k s hsk).continuousAt (Icc_mem_nhds hlt1 hlt2)).continuousWithinAt
  · intro k s hs
    have hderivφ :
        HasDerivAt (φ k) (A *ᵥ φ k s + (B * K) *ᵥ φ k (t k)) s := by
      have hcomp := (hasDerivAt_sampledClosedLoopMatrix A B K (id s - t k)).scomp s
        ((hasDerivAt_id s).sub_const (t k))
      have h1 :
          HasDerivAt (fun u : ℝ ↦ sampledClosedLoopMatrix A B K (u - t k))
            (A * sampledClosedLoopMatrix A B K (s - t k) + B * K) s := by
        simpa [Function.comp_def] using hcomp
      have h2 := hasDerivAt_mulVec_const h1 (discreteTrajectory F x₀ k)
      have hval :
          (A * sampledClosedLoopMatrix A B K (s - t k) + B * K) *ᵥ discreteTrajectory F x₀ k =
            A *ᵥ φ k s + (B * K) *ᵥ φ k (t k) := by
        simp [φ, add_mulVec, mulVec_mulVec]
      rwa [hval] at h2
    have htk_mem : t k ∈ Set.Icc (t k) (t (k + 1)) :=
      Set.left_mem_Icc.mpr (le_of_isSamplingSequence ht (Nat.le_succ k))
    have hs_Icc : s ∈ Set.Icc (t k) (t (k + 1)) := Set.Ico_subset_Icc_self hs
    have hderiv_sol :
        HasDerivWithinAt (sampledHoldSolution A B K t x₀) (A *ᵥ φ k s + (B * K) *ᵥ φ k (t k))
          (Set.Ico (t k) (t (k + 1))) s :=
      hderivφ.hasDerivWithinAt.congr
        (fun u hu ↦ hφ_eq k u (Set.Ico_subset_Icc_self hu)) (hφ_eq k s hs_Icc)
    rwa [← hφ_eq k s hs_Icc, ← hφ_eq k (t k) htk_mem] at hderiv_sol

/-- Uniqueness of sampled-and-hold closed-loop solutions on `[t 0, ∞)`. -/
theorem isSampledHoldSolution_eq_sampledHoldSolution {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {x : ℝ → Fin n → ℝ} (hx : IsSampledHoldSolution A B K t x)
    {s : ℝ} (hs : s ∈ Set.Ici (t 0)) :
    x s = sampledHoldSolution A B K t (x (t 0)) s := by
  have hs0 : 0 ≤ s := by simpa [ht.1] using hs
  obtain ⟨k, hsk⟩ := exists_mem_Icc_of_isSamplingSequence ht hs0
  rw [sampledHoldSolution_apply_of_mem_Icc A B K ht (x (t 0)) hsk,
    isSampledHoldSolution_eq_step hx (le_of_isSamplingSequence ht (Nat.zero_le k))
      (le_of_isSamplingSequence ht (Nat.le_succ k)) hsk,
    isSampledHoldSolution_at_sample hx (fun j ↦ le_of_isSamplingSequence ht (Nat.le_succ j)) k]

end DiscretizedMatrices

/-! ### Nonuniform sampled-data stability and orthogonal invariance -/

section NonuniformStability

private theorem tendsto_zero_of_isSampledHoldSolution_of_tendsto_samples {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {x : ℝ → Fin n → ℝ} (hx : IsSampledHoldSolution A B K t x)
    (htend : Tendsto (fun k ↦ x (t k)) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  classical
  obtain ⟨M, hM0, hM⟩ := exists_opNorm_sampledClosedLoopMatrix_le A B K hbar
  let idx : ℝ → ℕ := fun s ↦
    if h : ∃ k : ℕ, s ∈ Set.Icc (t k) (t (k + 1)) then Classical.choose h else 0
  have hidx : ∀ s ≥ 0, s ∈ Set.Icc (t (idx s)) (t (idx s + 1)) := by
    intro s hs
    have hex := exists_mem_Icc_of_isSamplingSequence ht hs
    have hid : idx s = Classical.choose hex := by
      simp only [idx, dite_eq_left_of_eq_true (eq_true hex)]
    rw [hid]
    exact Classical.choose_spec hex
  have hidx_tendsto : Tendsto idx atTop atTop :=
    tendsto_index_atTop_of_isSamplingSequence ht hidx
  let ν : (Fin n → ℝ) → ℝ := fun v ↦ ‖WithLp.toLp 2 v‖
  have hν : Matrix.IsVectorNorm ℝ ν := Matrix.isVectorNorm_lp ℝ 2
  rw [tendsto_zero_iff_vectorNorm_tendsto_zero hν]
  have hsamples_norm : Tendsto (fun k ↦ ν (x (t k))) atTop (𝓝 0) :=
    (tendsto_zero_iff_vectorNorm_tendsto_zero hν).mp htend
  have hbound_tendsto : Tendsto (fun s ↦ M * ν (x (t (idx s)))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hsamples_norm.comp hidx_tendsto)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
    (Eventually.of_forall fun _ ↦ hν.nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs0
  have hsk := hidx s hs0
  have ht0_le : t 0 ≤ t (idx s) := le_of_isSamplingSequence ht (Nat.zero_le (idx s))
  have hk_le : t (idx s) ≤ t (idx s + 1) :=
    le_of_isSamplingSequence ht (Nat.le_succ (idx s))
  have hh_mem : s - t (idx s) ∈ Set.Icc 0 hbar := by
    refine ⟨sub_nonneg.mpr hsk.1, ?_⟩
    have hlt : t (idx s + 1) - t (idx s) < hbar := samplingStep_lt ht (idx s)
    linarith [hsk.2]
  rw [isSampledHoldSolution_eq_step hx ht0_le hk_le hsk]
  calc
    ν (sampledClosedLoopMatrix A B K (s - t (idx s)) *ᵥ x (t (idx s)))
        ≤ ‖sampledClosedLoopMatrix A B K (s - t (idx s))‖ * ν (x (t (idx s))) := by
          simpa [ν] using (sampledClosedLoopMatrix A B K (s - t (idx s))).l2_opNorm_mulVec
            (WithLp.toLp 2 (x (t (idx s))))
    _ ≤ M * ν (x (t (idx s))) :=
          mul_le_mul_of_nonneg_right (hM _ hh_mem) (hν.nonneg _)

/-- Non-existence of a uniform contraction margin `ρ < 1` over `(0, hbar)` in continuous time:
for every `n ≥ 1`, `0 < hbar`, and invertible `T`, `‖T⁻¹ (F(h) + G(h) K) T‖ → 1` as `h → 0⁺`,
so no `ρ < 1` can bound `‖T⁻¹ (F(h) + G(h) K) T‖` across `(0, hbar)`. -/
theorem not_exists_uniform_l2_opNorm_conj_le {n m : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    {hbar : ℝ} (hhbar : 0 < hbar) {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det) :
    ¬ ∃ ρ < 1, ∀ h ∈ Set.Ioo 0 hbar, ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ ≤ ρ := by
  rintro ⟨ρ, hρ, hbound⟩
  let f : ℝ → ℝ := fun h ↦ ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖
  have hf_cont : Continuous f := by
    refine continuous_norm.comp ?_
    exact (continuous_const.mul (continuous_sampledClosedLoopMatrix A B K)).mul continuous_const
  have hf0 : f 0 = 1 := by
    dsimp [f]
    rw [sampledClosedLoopMatrix_zero, Matrix.mul_one, Matrix.nonsing_inv_mul T hT, norm_one]
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), ρ < f h := by
    have hlt : ρ < f 0 := by rwa [hf0]
    exact hf_cont.continuousAt.eventually (lt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hδ_lt⟩ := hev
  let h₀ : ℝ := min (hbar / 2) (δ / 2)
  have hh₀_pos : 0 < h₀ := lt_min (half_pos hhbar) (half_pos hδ)
  have hh₀_mem : h₀ ∈ Set.Ioo 0 hbar :=
    ⟨hh₀_pos, (min_le_left _ _).trans_lt (half_lt_self hhbar)⟩
  have hh₀_dist : dist h₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh₀_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  linarith [hδ_lt hh₀_dist, hbound h₀ hh₀_mem]

private def skewJ2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

private lemma exp_smul_skewJ2 (θ : ℝ) :
    NormedSpace.exp (θ • skewJ2) = Real.cos θ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      Real.sin θ • skewJ2 := by
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Dynamics.zohStateMat skewJ2 (-t)
  let C : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin t • skewJ2
  have hE_deriv : ∀ t : ℝ, HasDerivAt E (E t * (-skewJ2)) t := fun t ↦ by
    have h1 := (Dynamics.hasDerivAt_zohStateMat_right skewJ2 (-id t)).scomp t
      (hasDerivAt_id t).neg
    simpa [E, Function.comp_def] using h1
  have hC_deriv : ∀ t : ℝ, HasDerivAt C
      ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • skewJ2) t := fun t ↦
    ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)
  have hprod_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ E s * C s) 0 t := fun t ↦ by
    have h := (hE_deriv t).mul (hC_deriv t)
    convert h using 1
    have hmat :
        (-skewJ2) * C t + ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          Real.cos t • skewJ2) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, skewJ2, Matrix.mul_apply]
    calc (0 : Matrix (Fin 2) (Fin 2) ℝ)
        = E t * ((-skewJ2) * C t +
            ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • skewJ2)) := by
          rw [hmat, Matrix.mul_zero]
      _ = E t * (-skewJ2) * C t +
            E t * ((-Real.sin t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.cos t • skewJ2) := by
          rw [Matrix.mul_add, Matrix.mul_assoc]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := θ)
    (fun t _ ↦ hprod_deriv t) (continuous_const.intervalIntegrable 0 θ)
  rw [intervalIntegral.integral_zero] at hint
  have h0 : E 0 * C 0 = 1 := by simp [E, C]
  have hconst : E θ * C θ = 1 := by
    have hsub := sub_eq_zero.mp hint.symm
    rwa [h0] at hsub
  calc NormedSpace.exp (θ • skewJ2)
      = Dynamics.zohStateMat skewJ2 θ := (Dynamics.zohStateMat_def skewJ2 θ).symm
    _ = Dynamics.zohStateMat skewJ2 θ * (E θ * C θ) := by rw [hconst, Matrix.mul_one]
    _ = (Dynamics.zohStateMat skewJ2 θ * Dynamics.zohStateMat skewJ2 (-θ)) * C θ := by
        dsimp [E]; rw [Matrix.mul_assoc]
    _ = C θ := by rw [Dynamics.zohStateMat_mul_neg, Matrix.one_mul]

private lemma integral_exp_smul_mul_self (A : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) :
    (∫ τ in (0 : ℝ)..h, NormedSpace.exp (τ • A)) * A = NormedSpace.exp (h • A) - 1 := by
  have hcont : Continuous fun τ : ℝ ↦ Dynamics.zohStateMat A τ :=
    Dynamics.continuous_zohStateMat A
  have hcomm :
      (∫ τ in (0 : ℝ)..h, Dynamics.zohStateMat A τ) * A =
        ∫ τ in (0 : ℝ)..h, Dynamics.zohStateMat A τ * A :=
    ((mulRightMatrixCLM A).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 h)).symm
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) h,
      HasDerivAt (fun s : ℝ ↦ Dynamics.zohStateMat A s) (Dynamics.zohStateMat A τ * A) τ :=
    fun τ _ ↦ Dynamics.hasDerivAt_zohStateMat_right A τ
  have hint := hcomm.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont.mul continuous_const).intervalIntegrable 0 h))
  rw [Dynamics.zohStateMat_zero] at hint
  exact hint

private lemma skewComb_l2_opNorm (α β : ℝ) :
    ‖α • (1 : Matrix (Fin 2) (Fin 2) ℝ) + β • skewJ2‖ = Real.sqrt (α ^ 2 + β ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := α • 1 + β • skewJ2
  have hvec_sq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) u‖ ^ 2 =
        (α ^ 2 + β ^ 2) * ‖u‖ ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change ((M *ᵥ u.ofLp) 0) ^ 2 + ((M *ᵥ u.ofLp) 1) ^ 2 =
      (α ^ 2 + β ^ 2) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, skewJ2, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
    ring
  have hvec : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) u‖ =
        Real.sqrt (α ^ 2 + β ^ 2) * ‖u‖ := fun u ↦ by
    have h1 := congrArg Real.sqrt (hvec_sq u)
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
      Real.sqrt_sq (norm_nonneg _)] at h1
    exact h1
  have hnorm_eq : ‖M‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  have hle : ‖M‖ ≤ Real.sqrt (α ^ 2 + β ^ 2) := by
    rw [hnorm_eq]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
    exact (hvec u).le
  have hge : Real.sqrt (α ^ 2 + β ^ 2) ≤ ‖M‖ := by
    let e0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    have he0 : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e0]
      nlinarith [norm_nonneg e0]
    have h1 := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) e0
    rw [← hnorm_eq, hvec e0, he0, mul_one, mul_one] at h1
    exact h1
  exact le_antisymm hle hge

private lemma cos_lt_one_of_pos_of_lt_two {θ : ℝ} (h0 : 0 < θ) (h2 : θ < 2) :
    Real.cos θ < 1 := by
  have hpi : θ < Real.pi := h2.trans_le Real.two_le_pi
  have hanti := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
  simpa using hanti

private lemma one_sub_cos_le_half_sq {θ : ℝ} (h0 : 0 ≤ θ) :
    1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have hsin_le : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ t := fun t ht ↦ by
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun s _ ↦ Real.hasDerivAt_sin s) (Real.continuous_cos.intervalIntegrable 0 t)
    have hint2 : (∫ s in (0 : ℝ)..t, (1 : ℝ)) = t := by simp
    have hmono := intervalIntegral.integral_mono_on ht
      (Real.continuous_cos.intervalIntegrable (μ := volume) 0 t)
      (continuous_const.intervalIntegrable (μ := volume) 0 t)
      fun s _ ↦ Real.cos_le_one s
    rw [hint1, Real.sin_zero, sub_zero, hint2] at hmono
    exact hmono
  have hint_sin : (∫ s in (0 : ℝ)..θ, (-Real.sin s)) = -(1 - Real.cos θ) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt Real.cos (-Real.sin s) s :=
      fun s _ ↦ Real.hasDerivAt_cos s
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Real.continuous_sin.neg.intervalIntegrable 0 θ)
    rw [Real.cos_zero] at h1
    linarith
  have hint_lin : (∫ s in (0 : ℝ)..θ, -s) = -(θ ^ 2 / 2) := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-s) s := by
      intro s _
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * s) s := by
        convert (hasDerivAt_id s).mul (hasDerivAt_id s) using 1
        · ext u; simp [sq]
        · simp only [id_eq]; ring
      convert (hsq.div_const 2).neg using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.neg.intervalIntegrable 0 θ)]
    ring
  have hmono2 := intervalIntegral.integral_mono_on h0
    (continuous_id.neg.intervalIntegrable (μ := volume) 0 θ)
    (Real.continuous_sin.neg.intervalIntegrable (μ := volume) 0 θ)
    fun s hs ↦ neg_le_neg (hsin_le s hs.1)
  change (∫ s in (0 : ℝ)..θ, -s) ≤ ∫ s in (0 : ℝ)..θ, (-Real.sin s) at hmono2
  rw [hint_lin, hint_sin] at hmono2
  linarith

/-- **Counterexample to Corollary 2 (`preliminaries.tex`, lines 149–154)**: pointwise strict
contraction `‖T⁻¹ (F(h) + G(h) K) T‖ < 1` for all `h ∈ (0, \bar{h})` does not imply global
asymptotic stability of the sampled-data closed-loop system. There exist `2 × 2` matrices
`A, B, K, T` with `B = I₂` (of full rank `2`), `(A, B)` continuously stabilizable,
`IsUnit T.det`, and a sampling sequence `t` with upper bound `hbar = 1 / 5` such that
`‖T⁻¹ (F(h) + G(h) K) T‖ < 1` for every `h ∈ (0, 1 / 5)`, yet some sampled-hold solution `x`
does not converge to `0`. -/
theorem cor_stability_nonuniform_counterexample :
    ∃ (A B K T : Matrix (Fin 2) (Fin 2) ℝ) (hbar : ℝ) (t : ℕ → ℝ),
      B = 1 ∧
      B.rank = 2 ∧
      Matrix.IsContinuousStabilizable A B ∧
      (∃ L : Matrix (Fin 2) (Fin 2) ℝ, A + B * L = -1) ∧
      IsSamplingSequence t hbar ∧
      IsUnit T.det ∧
      (∀ h ∈ Set.Ioo 0 hbar, ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ < 1) ∧
      ∃ x : ℝ → Fin 2 → ℝ, IsSampledHoldSolution A B K t x ∧ ¬ Tendsto x atTop (𝓝 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := (10 : ℝ) • skewJ2
  let B : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := (-9 : ℝ) • skewJ2
  let T : Matrix (Fin 2) (Fin 2) ℝ := 1
  let hbar : ℝ := 1 / 5
  let t : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (1 / (10 * ((j : ℝ) + 1)))
  have hstep_eq : ∀ k : ℕ, t (k + 1) - t k = 1 / (10 * ((k : ℝ) + 1)) := fun k ↦ by
    dsimp [t]
    rw [Finset.sum_range_succ, add_sub_cancel_left]
  have ht_dyadic : ∀ m : ℕ, (m : ℝ) / 20 ≤ t (2 ^ m) := fun m ↦ by
    induction m with
    | zero => simp [t]
    | succ m ih =>
      have hpow_le : (2 ^ m : ℕ) ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      have hsplit : t (2 ^ (m + 1)) =
          t (2 ^ m) + ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            (1 / (10 * ((j : ℝ) + 1))) := by
        dsimp [t]
        rw [← Finset.sum_range_add_sum_Ico _ hpow_le]
      have hblock : (1 / 20 : ℝ) ≤
          ∑ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (1 / (10 * ((j : ℝ) + 1))) := by
        have hterm : ∀ j ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
            (1 / (10 * ((2 ^ (m + 1) : ℕ) : ℝ))) ≤ 1 / (10 * ((j : ℝ) + 1)) := fun j hj ↦ by
          have hj_lt : j < 2 ^ (m + 1) := (Finset.mem_Ico.mp hj).2
          have hj_le : ((j : ℝ) + 1) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by exact_mod_cast hj_lt
          have hden_pos : (0 : ℝ) < 10 * ((j : ℝ) + 1) := by positivity
          exact one_div_le_one_div_of_le hden_pos (by linarith)
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, Nat.card_Ico,
          show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by omega, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_pow, Nat.cast_ofNat, pow_succ] at hsum
        have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
        have heq : (2 : ℝ) ^ m * (1 / (10 * ((2 : ℝ) ^ m * 2))) = 1 / 20 := by
          field_simp [h2m]; ring
        linarith
      rw [hsplit, Nat.cast_succ]
      linarith
  have ht_seq : IsSamplingSequence t hbar := by
    refine ⟨by simp [t], fun k ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hstep_eq]; positivity
    · rw [hstep_eq]
      have hden : (10 : ℝ) ≤ 10 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have h1 : 1 / (10 * ((k : ℝ) + 1)) ≤ 1 / 10 :=
        one_div_le_one_div_of_le (by norm_num) hden
      linarith
    · rw [tendsto_atTop_atTop]
      intro C
      obtain ⟨m, hm⟩ := exists_nat_gt (max C 0 * 20)
      refine ⟨2 ^ m, fun k hk ↦ ?_⟩
      have hmono : t (2 ^ m) ≤ t k := by
        dsimp [t]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          fun _ _ _ ↦ by positivity
      have hmC : C ≤ (m : ℝ) / 20 := by linarith [le_max_left C 0]
      exact hmC.trans ((ht_dyadic m).trans hmono)
  have hcl_form : ∀ h : ℝ,
      sampledClosedLoopMatrix A B K h =
        ((9 + Real.cos (10 * h)) / 10) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.sin (10 * h) / 10) • skewJ2 := fun h ↦ by
    have hK : K = (-(9 / 10 : ℝ)) • A := by
      dsimp [K, A]; rw [smul_smul]; norm_num
    rw [sampledClosedLoopMatrix_def, discretizedStateMatrix_def, discretizedInputMatrix_def,
      Matrix.mul_one, hK, Matrix.mul_smul, integral_exp_smul_mul_self A h]
    have hexp : NormedSpace.exp (h • A) =
        Real.cos (10 * h) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sin (10 * h) • skewJ2 := by
      have ha : h • A = (10 * h) • skewJ2 := by dsimp [A]; rw [smul_smul]; ring_nf
      rw [ha, exp_smul_skewJ2]
    rw [hexp]
    module
  have hnorm_sq : ∀ h : ℝ,
      ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ ^ 2 =
        1 - (9 / 50 : ℝ) * (1 - Real.cos (10 * h)) := fun h ↦ by
    dsimp [T]
    rw [inv_one, Matrix.one_mul, Matrix.mul_one, hcl_form h, skewComb_l2_opNorm,
      Real.sq_sqrt (by positivity)]
    have htrig := Real.cos_sq_add_sin_sq (10 * h)
    calc ((9 + Real.cos (10 * h)) / 10) ^ 2 + (Real.sin (10 * h) / 10) ^ 2
        = (81 + 18 * Real.cos (10 * h) +
            (Real.cos (10 * h) ^ 2 + Real.sin (10 * h) ^ 2)) / 100 := by
          ring
      _ = (81 + 18 * Real.cos (10 * h) + 1) / 100 := by rw [htrig]
      _ = 1 - (9 / 50 : ℝ) * (1 - Real.cos (10 * h)) := by ring
  have hlt1 : ∀ h ∈ Set.Ioo 0 hbar, ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ < 1 := by
    intro h hh
    have h2 : 10 * h < 2 := by dsimp [hbar] at hh; linarith [hh.2]
    have hcos : Real.cos (10 * h) < 1 :=
      cos_lt_one_of_pos_of_lt_two (by linarith [hh.1]) h2
    have hsq : ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ ^ 2 < 1 := by
      rw [hnorm_sq h]; linarith
    nlinarith [norm_nonneg (T⁻¹ * sampledClosedLoopMatrix A B K h * T)]
  let x₀ : Fin 2 → ℝ := ![1, 0]
  let x : ℝ → Fin 2 → ℝ := sampledHoldSolution A B K t x₀
  have hx_sol : IsSampledHoldSolution A B K t x :=
    isSampledHoldSolution_sampledHoldSolution A B K ht_seq x₀
  have hvec_step : ∀ (h : ℝ) (v : Fin 2 → ℝ),
      (sampledClosedLoopMatrix A B K h *ᵥ v) 0 ^ 2 +
        (sampledClosedLoopMatrix A B K h *ᵥ v) 1 ^ 2 =
        (1 - (9 / 50 : ℝ) * (1 - Real.cos (10 * h))) * (v 0 ^ 2 + v 1 ^ 2) := fun h v ↦ by
    rw [hcl_form h]
    have htrig := Real.cos_sq_add_sin_sq (10 * h)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, skewJ2, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    norm_num
    linear_combination ((v 0 ^ 2 + v 1 ^ 2) / 100) * htrig
  have hlower : ∀ k : ℕ,
      41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1) ≤ (x (t k) 0) ^ 2 + (x (t k) 1) ^ 2 := by
    intro k
    induction k with
    | zero =>
      have hx0 : x (t 0) = x₀ := sampledHoldSolution_at_zero A B K ht_seq x₀
      rw [hx0]
      simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero, zero_add, div_one]
      norm_num
    | succ k ih =>
      have hrec := (isSampledHoldSolution_at_sample hx_sol
        (fun j ↦ le_of_isSamplingSequence ht_seq (Nat.le_succ j)) (k + 1)).trans
        (discreteTrajectory_succ _ _ k)
      rw [← isSampledHoldSolution_at_sample hx_sol
        (fun j ↦ le_of_isSamplingSequence ht_seq (Nat.le_succ j)) k] at hrec
      rw [hrec, hvec_step, samplingStep_apply, hstep_eq k]
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      have h10 : 10 * (1 / (10 * ((k : ℝ) + 1))) = 1 / ((k : ℝ) + 1) := by
        field_simp [hk]
      rw [h10]
      have hcos_b : 1 - Real.cos (1 / ((k : ℝ) + 1)) ≤ (1 / ((k : ℝ) + 1)) ^ 2 / 2 :=
        one_sub_cos_le_half_sq (by positivity)
      have hfac : 1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤
          1 - (9 / 50 : ℝ) * (1 - Real.cos (1 / ((k : ℝ) + 1))) := by
        have hhalf : (9 / 50 : ℝ) * ((1 / ((k : ℝ) + 1)) ^ 2 / 2) =
            9 / 100 / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hk]
          ring
        linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hp_le_one : 41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        have : (9 / 50 : ℝ) / ((k : ℝ) + 1) ≤ 9 / 50 := by
          rw [div_le_iff₀ hk1]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      have hfac_nonneg : 0 ≤ 1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
        have : (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 9 / 100 := by
          rw [div_le_iff₀ (sq_pos_of_pos hk1)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      have hstep_alg :
          41 / 50 + (9 / 50 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ≤
            (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) *
              (1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
        have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
        rw [hcast, ← sub_nonneg]
        have hdiff :
            (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) *
              (1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2) -
              (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 2)) =
              (9 / 100 : ℝ) * (2 * ((k : ℝ) + 1) -
                (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 2)) /
                (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by
          have hk1' : (k : ℝ) + 1 ≠ 0 := hk1.ne'
          have hk2' : (k : ℝ) + 2 ≠ 0 := hk2.ne'
          field_simp [hk1', hk2']
          ring
        rw [hdiff]
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hnum : 0 ≤ 2 * ((k : ℝ) + 1) -
            (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 2) := by
          nlinarith
        exact div_nonneg (mul_nonneg (by norm_num) hnum) (by positivity)
      have hmid :
          (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) *
              (1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤
            (1 - (9 / 50 : ℝ) * (1 - Real.cos (1 / ((k : ℝ) + 1)))) *
              ((x (t k) 0) ^ 2 + (x (t k) 1) ^ 2) := by
        calc (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) *
                (1 - (9 / 100 : ℝ) / ((k : ℝ) + 1) ^ 2)
            ≤ (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) *
                (1 - (9 / 50 : ℝ) * (1 - Real.cos (1 / ((k : ℝ) + 1)))) :=
              mul_le_mul_of_nonneg_left hfac (by positivity)
          _ = (1 - (9 / 50 : ℝ) * (1 - Real.cos (1 / ((k : ℝ) + 1)))) *
                (41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)) := mul_comm _ _
          _ ≤ (1 - (9 / 50 : ℝ) * (1 - Real.cos (1 / ((k : ℝ) + 1)))) *
                ((x (t k) 0) ^ 2 + (x (t k) 1) ^ 2) :=
              mul_le_mul_of_nonneg_left ih (hfac_nonneg.trans hfac)
      exact hstep_alg.trans hmid
  have hnot_tendsto : ¬ Tendsto x atTop (𝓝 0) := by
    intro htend
    have hcomp : Tendsto (fun k ↦ (x (t k) 0) ^ 2 + (x (t k) 1) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ x (t k) 0) atTop (𝓝 0) :=
        ((continuous_apply (0 : Fin 2)).tendsto 0).comp (htend.comp ht_seq.2.2)
      have h1 : Tendsto (fun k ↦ x (t k) 1) atTop (𝓝 0) :=
        ((continuous_apply (1 : Fin 2)).tendsto 0).comp (htend.comp ht_seq.2.2)
      simpa using (h0.pow 2).add (h1.pow 2)
    have hlim := le_of_tendsto_of_tendsto tendsto_const_nhds hcomp
      (Eventually.of_forall fun k ↦
        (by linarith [show (0 : ℝ) < (9 / 50 : ℝ) / ((k : ℝ) + 1) by positivity] :
          (41 / 50 : ℝ) ≤ 41 / 50 + (9 / 50 : ℝ) / ((k : ℝ) + 1)).trans (hlower k))
    norm_num at hlim
  have hB_rank : B.rank = 2 := by
    dsimp [B]
    rw [Matrix.rank_one, Fintype.card_fin]
  have hA_stab : Matrix.IsContinuousStabilizable A B := by
    refine ⟨-1 - A, ?_⟩
    have hcl : A + B * (-1 - A) = -1 := by
      dsimp [B]; rw [Matrix.one_mul]; abel
    rw [hcl]
    exact Matrix.isHurwitzStable_neg_one
  exact ⟨A, B, K, T, hbar, t, rfl, hB_rank, hA_stab,
    ⟨-1 - A, by dsimp [B]; rw [Matrix.one_mul]; abel⟩,
    ht_seq, by simp [T], hlt1, ⟨x, hx_sol, hnot_tendsto⟩⟩

/-- Nonuniform sampled-data global asymptotic stability under a linear step-dependent contraction
bound `‖T⁻¹ (F(h) + G(h) K) T‖ ≤ 1 - c h` with `c > 0` over `h ∈ (0, hbar)`. -/
theorem isSampledHoldSolution_tendsto_zero_of_linear_l2_opNorm_conj_le {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {K : Matrix (Fin m) (Fin n) ℝ}
    {t : ℕ → ℝ} {hbar : ℝ} (ht : IsSamplingSequence t hbar)
    {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {c : ℝ} (hc : 0 < c)
    (hstab : ∀ h ∈ Set.Ioo 0 hbar, ‖T⁻¹ * sampledClosedLoopMatrix A B K h * T‖ ≤ 1 - c * h)
    {x : ℝ → Fin n → ℝ} (hx : IsSampledHoldSolution A B K t x) :
    Tendsto x atTop (𝓝 0) := by
  let F : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun j ↦ sampledClosedLoopMatrix A B K (samplingStep t j)
  have hdisc : IsGloballyAsymptoticallyStableDiscrete F :=
    isGloballyAsymptoticallyStableDiscrete_of_linear_l2_opNorm_conj_le hT hc
      (fun j ↦ (samplingStep_pos ht j).le)
      (fun j ↦ hstab (samplingStep t j) (samplingStep_mem_Ioo ht j))
      (tendsto_sum_samplingStep ht)
  have hsamples : Tendsto (fun k ↦ x (t k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ x (t k)) = discreteTrajectory F (x (t 0)) :=
      funext fun k ↦ isSampledHoldSolution_at_sample hx
        (fun j ↦ le_of_isSamplingSequence ht (Nat.le_succ j)) k
    rw [heq]
    exact hdisc (x (t 0))
  exact tendsto_zero_of_isSampledHoldSolution_of_tendsto_samples ht hx hsamples

/-- Right-multiplying an invertible similarity matrix `T` by an orthogonal matrix `V` preserves
invertibility and leaves the spectral norm `‖T⁻¹ * M * T‖` invariant (`preliminaries.tex`,
Subsection 2.3 remark). -/
theorem l2_opNorm_conj_mul_orthogonal {n : ℕ} {T : Matrix (Fin n) (Fin n) ℝ} (hT : IsUnit T.det)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    IsUnit (T * V).det ∧ ‖(T * V)⁻¹ * M * (T * V)‖ = ‖T⁻¹ * M * T‖ := by
  have hV_det : IsUnit V.det := Matrix.UnitaryGroup.det_isUnit ⟨V, hV⟩
  have hTV_det : IsUnit (T * V).det := by
    rw [Matrix.det_mul]
    exact hT.mul hV_det
  have hVVt : V * Vᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hV
  have hTV_inv : (T * V)⁻¹ = Vᵀ * T⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      (T * V) * (Vᵀ * T⁻¹) = T * (V * Vᵀ) * T⁻¹ := by simp [Matrix.mul_assoc]
      _ = T * T⁻¹ := by rw [hVVt, Matrix.mul_one]
      _ = 1 := Matrix.mul_nonsing_inv T hT
  let X : Matrix (Fin n) (Fin n) ℝ := T⁻¹ * M * T
  have hXV : ‖X * V‖ = ‖X‖ := by
    have hsq : ‖X * V‖ * ‖X * V‖ = ‖X‖ * ‖X‖ := by
      calc
        ‖X * V‖ * ‖X * V‖ = ‖(X * V)ᴴ‖ * ‖(X * V)ᴴ‖ := by rw [Matrix.l2_opNorm_conjTranspose]
        _ = ‖((X * V)ᴴ)ᴴ * (X * V)ᴴ‖ := (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
        _ = ‖(X * V) * (X * V)ᵀ‖ := by simp [Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ‖X * (V * Vᵀ) * Xᵀ‖ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ‖X * Xᴴ‖ := by
              rw [hVVt, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ‖Xᴴᴴ * Xᴴ‖ := by rw [conjTranspose_conjTranspose]
        _ = ‖Xᴴ‖ * ‖Xᴴ‖ := Matrix.l2_opNorm_conjTranspose_mul_self Xᴴ
        _ = ‖X‖ * ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    nlinarith [norm_nonneg (X * V), norm_nonneg X]
  have hVtXV : ‖Vᵀ * (X * V)‖ = ‖X * V‖ := by
    have hsq : ‖Vᵀ * (X * V)‖ * ‖Vᵀ * (X * V)‖ = ‖X * V‖ * ‖X * V‖ := by
      calc
        ‖Vᵀ * (X * V)‖ * ‖Vᵀ * (X * V)‖
            = ‖(Vᵀ * (X * V))ᴴ * (Vᵀ * (X * V))‖ :=
              (Matrix.l2_opNorm_conjTranspose_mul_self _).symm
        _ = ‖(X * V)ᵀ * (V * Vᵀ) * (X * V)‖ := by
              simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
                Matrix.mul_assoc]
        _ = ‖(X * V)ᴴ * (X * V)‖ := by
              rw [hVVt, Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ‖X * V‖ * ‖X * V‖ := Matrix.l2_opNorm_conjTranspose_mul_self (X * V)
    nlinarith [norm_nonneg (Vᵀ * (X * V)), norm_nonneg (X * V)]
  refine ⟨hTV_det, ?_⟩
  have hconj : (T * V)⁻¹ * M * (T * V) = Vᵀ * (X * V) := by
    rw [hTV_inv]
    simp [X, Matrix.mul_assoc]
  rw [hconj, hVtXV, hXV]

end NonuniformStability

end Papers.arxiv_2212_02922
