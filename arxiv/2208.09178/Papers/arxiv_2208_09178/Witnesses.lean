module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.Defs
public import Papers.arxiv_2208_09178.QuantumTools
public import Papers.arxiv_2208_09178.KatsubeAndContinuity
public import Papers.arxiv_2208_09178.DepolarizingContraction
public import Papers.arxiv_2208_09178.SamplingBounds
public import Papers.arxiv_2208_09178.LayeredCircuits

/-!
# Boundary Counterexamples and Non-Vacuity Witnesses

This module provides:

1. Two compiling 1-qubit Case-1 boundary/side-condition counterexamples documented in
   `## Formalization Notes` of `Papers/arxiv_2208_09178/README.md`:
   * `counterexample_thm3_at_equality`: boundary equality `D_𝕆(ρ, σ) = 2 b_max` in Theorems 3, 5, 6.
   * `counterexample_thm6_reversed_xi`: reversed inequality `ξ_{𝒩_{n,l}} ≥ ξ` at `main.tex:954`.
2. Non-degenerate intended-domain joint-hypothesis non-vacuity witnesses on concrete qubit systems
   certifying that all hypotheses of Theorems 1, 3, 4, 5, 6, Proposition 2, and Appendix D
   alternative bounds are jointly satisfiable:
   * `nonvacuity_theorem1_and_theorem3`
   * `nonvacuity_proposition2`
   * `nonvacuity_theorems4_5_6_and_appendixD`
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix ComplexOrder MatrixOrder
open Matrix Cslib.Quantum

/-! ### Part 1: 1-Qubit Boundary Counterexamples -/

/-- Helper: single-qubit completely depolarizing channel on `Bool`. -/
private def wBoolCompleteDepol : QuantumChannel Bool Bool :=
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  { numKraus := 4
    kraus := fun j =>
      match j with
      | ⟨0, _⟩ => ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ)
      | ⟨1, _⟩ => ((2 : ℂ)⁻¹) • Matrix.of (fun a b => if a != b then 1 else 0)
      | ⟨2, _⟩ => ((2 : ℂ)⁻¹) • Z
      | ⟨3, _⟩ => ((2 : ℂ)⁻¹) • Matrix.of (fun a b => if a != b then (if b then -1 else 1) else 0)
    trace_preserving := by
      rw [Fin.sum_univ_four]
      ext a b
      cases a <;> cases b <;>
        simp [Z, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num }

private theorem wBoolCompleteDepol_apply {τ : Matrix Bool Bool ℂ} (hτ : IsDensityMatrix τ) :
    wBoolCompleteDepol.apply τ = ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
  have htr : τ false false + τ true true = 1 := by
    simpa [Matrix.trace, Matrix.diag, add_comm] using hτ.trace_eq_one
  ext a b
  rw [QuantumChannel.apply_eq_sum]
  unfold wBoolCompleteDepol
  rw [Fin.sum_univ_four]
  cases a <;> cases b <;> simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat]
  · linear_combination (2 : ℂ)⁻¹ * htr
  · linear_combination (2 : ℂ)⁻¹ * htr

/-- **Counterexample at boundary equality `D_𝕆(ρ, σ) = 2 b_max` for Theorems 3, 5, and 6**
(`main.tex:432, 436, 476, 963`): with `O = {Z}`, `ρ = |0⟩⟨0|`, `σ = |1⟩⟨1|`, completely
depolarizing noise, and constant midpoint estimator `0`, one attains `b_max = 1`, `σ_max = 0`,
and `D_𝕆(ρ, σ) = 2 = 2 b_max` with `N = 1` and `D_F(ℰ(ρ), ℰ(σ)) = 0` — refuting the assertion
at `main.tex:436` that the sampling cost diverges as `σ_max → 0` whenever `D_𝕆(ρ, σ) ≥ 2 b_max`.
-/
theorem counterexample_thm3_at_equality :
    ∃ (S : QEMStrategy Bool 1) (states observables : Set (Matrix Bool Bool ℂ))
      (ρ σ : Matrix Bool Bool ℂ),
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ∈ states ∧ σ ∈ states ∧
      S.HasBoundedBiasStdDev states observables 1 0 ∧
      obsDistinguishability observables ρ σ = 2 * 1 ∧
      purifiedDistance (S.distortedState ρ) (S.distortedState σ) = 0 := by
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  let ρ : Matrix Bool Bool ℂ := diagonal fun b => if b then 0 else 1
  let σ : Matrix Bool Bool ℂ := diagonal fun b => if b then 1 else 0
  have hρ : IsDensityMatrix ρ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [ρ, trace_diagonal]⟩
  have hσ : IsDensityMatrix σ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [σ, trace_diagonal]⟩
  let constZero : TrailingProcess Bool 1 :=
    { numOutcomes := 1
      povm := { effect := fun _ => 1, posSemidef := fun _ => Matrix.PosSemidef.one,
                sum_effect := by simp }
      readout := fun _ => 0 }
  let S : QEMStrategy Bool 1 :=
    { noise := fun _ => wBoolCompleteDepol, process := fun _ => constZero }
  have hZρ : expVal Z ρ = 1 := by
    simp [expVal_eq_trace_re, Z, ρ, diagonal_mul_diagonal, trace_diagonal]
  have hZσ : expVal Z σ = -1 := by
    simp [expVal_eq_trace_re, Z, σ, diagonal_mul_diagonal, trace_diagonal]
  refine ⟨S, {ρ, σ}, {Z}, ρ, σ, hρ, hσ, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
  · constructor
    · intro τ hτ A hA
      have hAZ : A = Z := hA; subst hAZ
      have hmean : constZero.mean (S.distortedState τ) = 0 := by
        simp [TrailingProcess.mean_eq_sum, constZero]
      simp only [QEMStrategy.bias_eq_mean_sub, S, hmean, zero_sub, abs_neg]
      rcases hτ with rfl | rfl <;> simp [hZρ, hZσ]
    · intro τ _ A _
      simp [QEMStrategy.stdDev_eq_process_stdDev, S, TrailingProcess.stdDev_eq_sqrt_variance,
        TrailingProcess.variance_eq_sum, TrailingProcess.mean_eq_sum, constZero]
  · rw [obsDistinguishability_eq_sSup]
    have hset : { r : ℝ | ∃ A ∈ ({Z} : Set _), r = |expVal A ρ - expVal A σ| } = {2} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨A, rfl, rfl⟩; rw [hZρ, hZσ]; norm_num
      · rintro rfl; refine ⟨Z, rfl, ?_⟩; rw [hZρ, hZσ]; norm_num
    rw [hset, csSup_singleton]; norm_num
  · have heq : S.distortedState ρ = S.distortedState σ := by
      simp [QEMStrategy.distortedState_eq_tensorProd, S, wBoolCompleteDepol_apply hρ,
        wBoolCompleteDepol_apply hσ]
    rw [heq, purifiedDistance_eq_sqrt, fidelity_eq_sq_rootFidelity,
      (rootFidelity_eq_one_iff_eq (S.isDensityMatrix_distortedState hσ)
        (S.isDensityMatrix_distortedState hσ)).mpr rfl]
    norm_num

/-! ### Shared 1-Qubit Helpers (`Fin 1 → Bool`) -/

private def q0 : Fin 1 → Bool := ![false]
private def q1 : Fin 1 → Bool := ![true]

private theorem q0_zero : q0 0 = false := rfl
private theorem q1_zero : q1 0 = true := rfl

private theorem q0_ne_q1 : q0 ≠ q1 := fun h => by
  have := congrFun h 0; simp [q0, q1] at this

private theorem univ_oneBool : Finset.univ = ({q0, q1} : Finset (Fin 1 → Bool)) := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hx : x 0
  · left; funext i; fin_cases i; exact hx
  · right; funext i; fin_cases i; exact hx

private def qZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then (-1 : ℂ) else 1

private def qKet0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then 0 else 1

private def qKet1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  diagonal fun x => if x 0 then 1 else 0

private theorem isDensityMatrix_qKet0 : IsDensityMatrix qKet0 := by
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun x => by cases x 0 <;> norm_num, ?_⟩
  simp only [qKet0, trace_diagonal]
  rw [univ_oneBool, Finset.sum_pair q0_ne_q1]; simp [q0, q1]

private theorem isDensityMatrix_qKet1 : IsDensityMatrix qKet1 := by
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun x => by cases x 0 <;> norm_num, ?_⟩
  simp only [qKet1, trace_diagonal]
  rw [univ_oneBool, Finset.sum_pair q0_ne_q1]; simp [q0, q1]

private theorem expVal_qZ_qKet0 : expVal qZ qKet0 = 1 := by
  simp only [expVal_eq_trace_re, qZ, qKet0, diagonal_mul_diagonal, trace_diagonal]
  rw [univ_oneBool, Finset.sum_pair q0_ne_q1]; simp [q0, q1]

private theorem expVal_qZ_qKet1 : expVal qZ qKet1 = -1 := by
  simp only [expVal_eq_trace_re, qZ, qKet1, diagonal_mul_diagonal, trace_diagonal]
  rw [univ_oneBool, Finset.sum_pair q0_ne_q1]; simp [q0, q1]

private theorem obsDist_qZ_qKet0_qKet1 : obsDistinguishability {qZ} qKet0 qKet1 = 2 := by
  rw [obsDistinguishability_eq_sSup]
  have hset : { r : ℝ | ∃ A ∈ ({qZ} : Set _), r = |expVal A qKet0 - expVal A qKet1| } = {2} := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨A, rfl, rfl⟩; rw [expVal_qZ_qKet0, expVal_qZ_qKet1]; norm_num
    · rintro rfl; refine ⟨qZ, rfl, ?_⟩; rw [expVal_qZ_qKet0, expVal_qZ_qKet1]; norm_num
  rw [hset, csSup_singleton]

/-- Computational-basis 1-copy measurement process on `Fin 1 → Bool` with readouts `(+1, -1)`. -/
private def qZMeasProcess : TrailingProcess (Fin 1 → Bool) 1 :=
  { numOutcomes := 2
    povm :=
      { effect := fun k => diagonal fun f =>
          if (k.1 = 0 ∧ f 0 0 = false) ∨ (k.1 = 1 ∧ f 0 0 = true) then 1 else 0
        posSemidef := fun k => Matrix.posSemidef_diagonal_iff.mpr fun f => by
          split_ifs <;> norm_num
        sum_effect := by
          rw [Fin.sum_univ_two]
          ext f g
          by_cases hfg : f = g
          · subst hfg; cases h : f 0 0 <;> simp [h]
          · simp [Matrix.diagonal_apply_ne _ hfg, Matrix.one_apply_ne hfg] }
    readout := fun k => if k.1 = 0 then 1 else -1 }

private def qZIdx0 : Fin qZMeasProcess.numOutcomes := ⟨0, by simp [qZMeasProcess]⟩
private def qZIdx1 : Fin qZMeasProcess.numOutcomes := ⟨1, by simp [qZMeasProcess]⟩

private theorem qZMeasProcess_prob0 (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => M) qZIdx0 = (M q0 q0).re := by
  rw [TrailingProcess.prob_eq_densityProb]
  unfold POVM.densityProb
  simp only [qZMeasProcess, qZIdx0, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    tensorProdMatrix_apply, Fin.prod_univ_one]
  let e1 : (Fin 1 → Fin 1 → Bool) ≃ (Fin 1 → Bool) := Equiv.funUnique (Fin 1) (Fin 1 → Bool)
  rw [← e1.symm.sum_comp, Complex.re_sum, univ_oneBool, Finset.sum_pair q0_ne_q1]
  simp [e1, q0, q1]

private theorem qZMeasProcess_prob1 (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => M) qZIdx1 = (M q1 q1).re := by
  rw [TrailingProcess.prob_eq_densityProb]
  unfold POVM.densityProb
  simp only [qZMeasProcess, qZIdx1, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    tensorProdMatrix_apply, Fin.prod_univ_one]
  let e1 : (Fin 1 → Fin 1 → Bool) ≃ (Fin 1 → Bool) := Equiv.funUnique (Fin 1) (Fin 1 → Bool)
  rw [← e1.symm.sum_comp, Complex.re_sum, univ_oneBool, Finset.sum_pair q0_ne_q1]
  simp [e1, q0, q1]

private theorem qZMeasProcess_sum {α : Type*} [AddCommMonoid α]
    (f : Fin qZMeasProcess.numOutcomes → α) :
    ∑ k : Fin qZMeasProcess.numOutcomes, f k = f qZIdx0 + f qZIdx1 := by
  have hcard : (Finset.univ : Finset (Fin qZMeasProcess.numOutcomes)) = {qZIdx0, qZIdx1} := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff,
      qZIdx0, qZIdx1]
    have hk : k.1 < 2 := k.2
    omega
  have hne : qZIdx0 ≠ qZIdx1 := fun h => by
    have := congrArg Fin.val h; simp [qZIdx0, qZIdx1] at this
  rw [hcard, Finset.sum_pair hne]

/-- **Counterexample for the reversed inequality `ξ_{𝒩_{n,l}} ≥ ξ` in Theorem 6 (`main.tex:954`)**:
for a noiseless 1-qubit `L = 10` layered circuit (`𝒩_l = id`, whose exact contraction constant is
`ξ_id = 1 ≥ 1/2`), `N = 1` sample achieves exact `δ = 0, ε = 0` accuracy on `{|0⟩⟨0|, |1⟩⟨1|}`
and `{Z}` (`D_𝕆 = 2 > 0`), whereas `(1 - 2·0)² / (2 ln 2 · 1 · (1/2)^10) > 1 = N`. -/
theorem counterexample_thm6_reversed_xi :
    ∃ (S : QEMStrategy (Fin 1 → Bool) 1)
      (circuits : Fin 1 → LayeredCircuitCopy (Fin 1 → Bool) 10)
      (states observables : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      (∀ n, S.noise n = (circuits n).effectiveNoise) ∧
      (∀ n l, ((circuits n).preChannel l).IsUnital ∧ ((circuits n).postChannel l).IsUnital) ∧
      (∀ n l, HasRelEntropyContraction ((circuits n).noiseLayer l)
        (maximallyMixed (Fin 1 → Bool)) 1) ∧
      (1 : ℝ) ≥ 1 / 2 ∧
      IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ ρ ∈ states ∧ σ ∈ states ∧
      S.AchievesAccuracy states observables 0 0 ∧
      2 * (0 : ℝ) < obsDistinguishability observables ρ σ ∧
      (1 : ℝ) < (1 - 2 * (0 : ℝ)) ^ 2 / (2 * Real.log 2 * (1 : ℝ) * (1 / 2 : ℝ) ^ (10 : ℕ)) := by
  let C : LayeredCircuitCopy (Fin 1 → Bool) 10 :=
    { unitary := fun _ => 1, preChannel := fun _ => QuantumChannel.id,
      postChannel := fun _ => QuantumChannel.id, noiseLayer := fun _ => QuantumChannel.id }
  have hC_eff : ∀ τ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ, C.effectiveNoise.apply τ = τ := by
    intro τ
    have hchain_id : ∀ {k : ℕ} (g : Fin k → QuantumChannel (Fin 1 → Bool) (Fin 1 → Bool)),
        (∀ j, ∀ x, (g j).apply x = x) → ∀ x, (QuantumChannel.compChain g).apply x = x := by
      intro k g hg
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [QuantumChannel.apply_compChain_succ, ih (fun j => g j.castSucc) (fun j => hg _) x, hg]
    have h1 : ∀ x, C.idealUnitaryInv.apply x = x := hchain_id _ fun _ x => by
      simp [C, QuantumChannel.apply_ofUnitary]
    have h2 : ∀ x, C.noisyCircuit.apply x = x := hchain_id _ fun _ x => by
      simp [LayeredCircuitCopy.singleLayer_eq_comp, C, QuantumChannel.apply_ofUnitary]
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, QuantumChannel.apply_comp, h1, h2]
  let S : QEMStrategy (Fin 1 → Bool) 1 :=
    { noise := fun _ => C.effectiveNoise, process := fun _ => qZMeasProcess }
  refine ⟨S, fun _ => C, {qKet0, qKet1}, {qZ}, qKet0, qKet1, fun _ => rfl,
    fun _ _ => ⟨QuantumChannel.isUnital_id, QuantumChannel.isUnital_id⟩,
    fun _ _ => ⟨QuantumChannel.apply_id _, fun τ _ => by simp [C]⟩,
    by norm_num, isDensityMatrix_qKet0, isDensityMatrix_qKet1, Or.inl rfl, Or.inr rfl,
    ?_, by rw [obsDist_qZ_qKet0_qKet1]; norm_num, ?_⟩
  · intro τ hτ A hA
    have hAZ : A = qZ := hA; subst hAZ
    have hdist : S.distortedState τ = tensorProdMatrix (fun _ : Fin 1 => τ) := by
      simp [QEMStrategy.distortedState_eq_tensorProd, S, hC_eff]
    rcases hτ with rfl | rfl
    · rw [expVal_qZ_qKet0, hdist]
      change 1 - 0 ≤ qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => qKet0) 1 0
      rw [TrailingProcess.probWithin_eq_sum]
      have h0mem : qZIdx0 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |1 - qZMeasProcess.readout k| ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx0]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ => isDensityMatrix_qKet0).posSemidef k) h0mem
      have hval : qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => qKet0) qZIdx0 = 1 := by
        rw [qZMeasProcess_prob0]; simp [qKet0, q0]
      linarith
    · rw [expVal_qZ_qKet1, hdist]
      change 1 - 0 ≤ qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => qKet1) (-1) 0
      rw [TrailingProcess.probWithin_eq_sum]
      have h1mem : qZIdx1 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |-1 - qZMeasProcess.readout k| ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx1]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ => isDensityMatrix_qKet1).posSemidef k) h1mem
      have hval : qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => qKet1) qZIdx1 = 1 := by
        rw [qZMeasProcess_prob1]; simp [qKet1, q1]
      linarith
  · have hlog_lt : Real.log 2 < 1 := log_two_lt_one
    have hlog_pos : 0 < Real.log 2 := log_two_pos
    rw [lt_div_iff₀ (by positivity)]
    norm_num; linarith

/-! ### Part 2: Non-Degenerate Intended-Domain Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Action of 1-qubit `uniformLocalDepolarizing 1 γ` on a diagonal density matrix `diag(p, 1-p)`. -/
private theorem apply_uniformLocalDepolarizing_one_diag {γ p : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (uniformLocalDepolarizing 1 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
    diagonal fun x : Fin 1 → Bool =>
      if x 0 then (((1 - γ) * (1 - p) + γ / 2 : ℝ) : ℂ)
      else (((1 - γ) * p + γ / 2 : ℝ) : ℂ) := by
  have heq : (uniformLocalDepolarizing 1 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      (singleQubitDepolarizing 1 0 γ hγ0 hγ1).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) := by
    rw [uniformLocalDepolarizing_eq_localDepolarizing, localDepolarizing_eq_compChain,
      QuantumChannel.apply_compChain_succ, QuantumChannel.compChain_zero, QuantumChannel.apply_id]
    rfl
  rw [heq, apply_singleQubitDepolarizing]
  have hcomp : (singleQubitCompleteDepolarizing 1 0).apply
      (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      ((2 : ℂ)⁻¹) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    have hdot : ∀ (b : Bool) (z : Fin 1 → Bool),
        (Pi.single (0 : Fin 1) b : Fin 1 → Bool) ⬝ᵥ z = (b && z 0) := fun b z => by
      simp only [dotProduct, Fin.sum_univ_one, Pi.single_eq_same]
      cases b <;> cases z 0 <;> rfl
    have hadd : ∀ (a : Bool) (u v : Fin 1 → Bool),
        v = u + Pi.single (0 : Fin 1) a ↔ v 0 = (u 0 != a) := fun a u v => by
      constructor
      · intro h; subst h; simp only [Pi.add_apply, Pi.single_eq_same]
        cases u 0 <;> cases a <;> rfl
      · intro h; funext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simp only [Pi.add_apply, Pi.single_eq_same, h]
        cases u 0 <;> cases a <;> rfl
    rw [apply_singleQubitCompleteDepolarizing_eq_sum, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    ext a b
    have ha : a = q0 ∨ a = q1 := by
      cases h : a 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    have hb : b = q0 ∨ b = q1 := by
      cases h : b 0
      · left; funext i; fin_cases i; exact h
      · right; funext i; fin_cases i; exact h
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, pauliString_apply, hdot, hadd,
        univ_oneBool, Finset.sum_pair q0_ne_q1, q0_zero, q1_zero, q0_ne_q1, q0_ne_q1.symm,
        Cslib.BitString.signVal] <;>
      ring
  rw [hcomp]
  ext a b
  by_cases hab : a = b
  · subst hab
    cases h : a 0 <;> simp [h, Matrix.diagonal_apply_eq, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_sub, Complex.ofReal_div] <;> ring
  · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-- **Joint non-vacuity witness for Theorems 1 & 3 (`sampling_bound_fidelity`,
`sampling_bound_relEntropy`, `sampling_bound_stdDev`)**:
concrete 1-qubit system under `γ = 1/4` local depolarizing noise with `states = {|0⟩⟨0|, |1⟩⟨1|}`,
`observables = {Z}`, `δ = 1/4`, `ε = 1/8`, `bMax = 1/4`, `σMax = 1`, `N = 1`, jointly satisfying
all hypotheses (with `0 < F < 1`, `0 < S_bits`, `0 < ε ≤ 1/2`, `2 δ < D_𝕆`, `0 < D_𝕆 - 2 bMax`,
`0 < σMax`). -/
theorem nonvacuity_theorem1_and_theorem3 :
    ∃ (S : QEMStrategy (Fin 1 → Bool) 1)
      (states observables : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (δ ε bMax σMax : ℝ),
      ρ ∈ states ∧ σ ∈ states ∧ IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      observables.Nonempty ∧
      S.AchievesAccuracy states observables δ ε ∧
      2 * δ < obsDistinguishability observables ρ σ ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧
      S.HasBoundedBiasStdDev states observables bMax σMax ∧
      0 < obsDistinguishability observables ρ σ - 2 * bMax ∧
      0 < σMax ∧
      (∀ n : Fin 1, SupportLE ((S.noise n).apply ρ) ((S.noise n).apply σ)) ∧
      0 < fidelity ((S.noise 0).apply ρ) ((S.noise 0).apply σ) ∧
      fidelity ((S.noise 0).apply ρ) ((S.noise 0).apply σ) < 1 ∧
      0 < relativeEntropyBitsReal ((S.noise 0).apply ρ) ((S.noise 0).apply σ) := by
  let Φ := uniformLocalDepolarizing 1 (1 / 4) (by norm_num) (by norm_num)
  let S : QEMStrategy (Fin 1 → Bool) 1 := { noise := fun _ => Φ, process := fun _ => qZMeasProcess }
  have hΦ0 : Φ.apply qKet0 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((1 / 8 : ℝ) : ℂ) else ((7 / 8 : ℝ) : ℂ) := by
    have hq : qKet0 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (1 : ℝ) : ℝ) : ℂ)
        else ((1 : ℝ) : ℂ) := by
      unfold qKet0; congr 1; funext x; cases x 0 <;> simp
    rw [hq]
    have h := apply_uniformLocalDepolarizing_one_diag
      (γ := 1 / 4) (p := 1) (by norm_num) (by norm_num)
    convert h using 2; funext x; cases x 0 <;> norm_num
  have hΦ1 : Φ.apply qKet1 =
      diagonal fun x : Fin 1 → Bool => if x 0 then ((7 / 8 : ℝ) : ℂ) else ((1 / 8 : ℝ) : ℂ) := by
    have hq : qKet1 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (0 : ℝ) : ℝ) : ℂ)
        else ((0 : ℝ) : ℂ) := by
      unfold qKet1; congr 1; funext x; cases x 0 <;> simp
    rw [hq]
    have h := apply_uniformLocalDepolarizing_one_diag
      (γ := 1 / 4) (p := 0) (by norm_num) (by norm_num)
    convert h using 2; funext x; cases x 0 <;> norm_num
  have hΦ1_pos : (Φ.apply qKet1).PosDef := by
    rw [hΦ1]
    refine Matrix.posDef_diagonal_iff.mpr fun x => ?_
    cases x 0 <;> norm_num
  have hΦ0_ne_Φ1 : Φ.apply qKet0 ≠ Φ.apply qKet1 := by
    intro h
    have := congrFun (congrFun h q0) q0
    rw [hΦ0, hΦ1] at this
    simp only [Matrix.diagonal_apply_eq, q0_zero, Bool.false_eq_true, ↓reduceIte] at this
    have hre := congrArg Complex.re this
    norm_num at hre
  have hF_pos : 0 < fidelity (Φ.apply qKet0) (Φ.apply qKet1) := by
    have hexp := exp_neg_half_relativeEntropyReal_le_rootFidelity
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet0)
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet1)
      (supportLE_of_posDef hΦ1_pos)
    rw [fidelity_eq_sq_rootFidelity]
    exact sq_pos_of_pos (lt_of_lt_of_le (Real.exp_pos _) hexp)
  have hF_lt1 : fidelity (Φ.apply qKet0) (Φ.apply qKet1) < 1 := by
    have hle := fidelity_le_one (Φ.apply_isDensityMatrix isDensityMatrix_qKet0)
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet1)
    refine lt_of_le_of_ne hle fun heq => hΦ0_ne_Φ1 ?_
    have hrf1 : rootFidelity (Φ.apply qKet0) (Φ.apply qKet1) = 1 := by
      have h0 := rootFidelity_nonneg (Φ.apply qKet0) (Φ.apply qKet1)
      have h1 := rootFidelity_le_one (Φ.apply_isDensityMatrix isDensityMatrix_qKet0)
        (Φ.apply_isDensityMatrix isDensityMatrix_qKet1)
      rw [fidelity_eq_sq_rootFidelity] at heq; nlinarith
    exact (rootFidelity_eq_one_iff_eq (Φ.apply_isDensityMatrix isDensityMatrix_qKet0)
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet1)).mp hrf1
  have hS_pos : 0 < relativeEntropyBitsReal (Φ.apply qKet0) (Φ.apply qKet1) := by
    have hlog := logb_inv_fidelity_le_relativeEntropyBitsReal
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet0)
      (Φ.apply_isDensityMatrix isDensityMatrix_qKet1)
      (supportLE_of_posDef hΦ1_pos)
    have hpos : 0 < Real.logb 2 (1 / fidelity (Φ.apply qKet0) (Φ.apply qKet1)) :=
      Real.logb_pos (by norm_num) ((one_lt_div hF_pos).mpr hF_lt1)
    linarith
  refine ⟨S, {qKet0, qKet1}, {qZ}, qKet0, qKet1, 1 / 4, 1 / 8, 1 / 4, 1,
    Or.inl rfl, Or.inr rfl, isDensityMatrix_qKet0, isDensityMatrix_qKet1, ⟨qZ, rfl⟩,
    ?_, by rw [obsDist_qZ_qKet0_qKet1]; norm_num, by norm_num, by norm_num,
    ?_, by rw [obsDist_qZ_qKet0_qKet1]; norm_num, by norm_num,
    fun _ => supportLE_of_posDef hΦ1_pos, hF_pos, hF_lt1, hS_pos⟩
  · -- AchievesAccuracy
    intro τ hτ A hA
    have hAZ : A = qZ := hA; subst hAZ
    rcases hτ with rfl | rfl
    · rw [expVal_qZ_qKet0]
      change 1 - 1 / 8 ≤ qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0)
        1 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h0mem : qZIdx0 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |1 - qZMeasProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx0]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ =>
          Φ.apply_isDensityMatrix isDensityMatrix_qKet0).posSemidef k) h0mem
      have hval : qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0) qZIdx0 =
          7 / 8 := by rw [qZMeasProcess_prob0, hΦ0]; simp [q0]
      linarith
    · rw [expVal_qZ_qKet1]
      change 1 - 1 / 8 ≤ qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1)
        (-1) (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h1mem : qZIdx1 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |-1 - qZMeasProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx1]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ =>
          Φ.apply_isDensityMatrix isDensityMatrix_qKet1).posSemidef k) h1mem
      have hval : qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1) qZIdx1 =
          7 / 8 := by rw [qZMeasProcess_prob1, hΦ1]; simp [q1]
      linarith
  · -- HasBoundedBiasStdDev
    have hmean0 : qZMeasProcess.mean (S.distortedState qKet0) = 3 / 4 := by
      rw [TrailingProcess.mean_eq_sum, qZMeasProcess_sum]
      change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0) qZIdx0 *
          qZMeasProcess.readout qZIdx0 +
        qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0) qZIdx1 *
          qZMeasProcess.readout qZIdx1 = 3 / 4
      rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ0]
      simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; norm_num
    have hmean1 : qZMeasProcess.mean (S.distortedState qKet1) = -3 / 4 := by
      rw [TrailingProcess.mean_eq_sum, qZMeasProcess_sum]
      change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1) qZIdx0 *
          qZMeasProcess.readout qZIdx0 +
        qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1) qZIdx1 *
          qZMeasProcess.readout qZIdx1 = -3 / 4
      rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ1]
      simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; norm_num
    constructor
    · intro τ hτ A hA
      have hAZ : A = qZ := hA; subst hAZ
      rcases hτ with rfl | rfl
      · simp only [QEMStrategy.bias_eq_mean_sub, S, hmean0, expVal_qZ_qKet0]; norm_num
      · simp only [QEMStrategy.bias_eq_mean_sub, S, hmean1, expVal_qZ_qKet1]; norm_num
    · intro τ hτ A hA
      have hAZ : A = qZ := hA; subst hAZ
      have hvar_le : qZMeasProcess.variance (S.distortedState τ) ≤ 1 := by
        rw [TrailingProcess.variance_eq_sum, qZMeasProcess_sum]
        rcases hτ with rfl | rfl
        · rw [hmean0]
          change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0) qZIdx0 *
              (qZMeasProcess.readout qZIdx0 - 3 / 4) ^ 2 +
            qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet0) qZIdx1 *
              (qZMeasProcess.readout qZIdx1 - 3 / 4) ^ 2 ≤ 1
          rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ0]
          simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; norm_num
        · rw [hmean1]
          change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1) qZIdx0 *
              (qZMeasProcess.readout qZIdx0 - (-3 / 4)) ^ 2 +
            qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => Φ.apply qKet1) qZIdx1 *
              (qZMeasProcess.readout qZIdx1 - (-3 / 4)) ^ 2 ≤ 1
          rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ1]
          simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; norm_num
      change Real.sqrt (qZMeasProcess.variance (S.distortedState τ)) ≤ 1
      calc
        Real.sqrt (qZMeasProcess.variance (S.distortedState τ)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hvar_le
        _ = 1 := Real.sqrt_one

/-- Dephasing-plus-depolarizing channel on `Bool`:
`ℰ(τ) = ((15/16) τ_{00} + 1/32) |0⟩⟨0| + ((15/16) τ_{11} + 1/32) |1⟩⟨1|`, whose exact generalized
contraction coefficient with respect to `{Z}` is `η = 15/32`. -/
private def wDephaseDepol : QuantumChannel Bool Bool :=
  { numKraus := 4
    kraus := fun j =>
      match j with
      | ⟨0, _⟩ => (Real.sqrt (31 / 32 : ℝ) : ℂ) • Matrix.single false false 1
      | ⟨1, _⟩ => (Real.sqrt (1 / 32 : ℝ) : ℂ) • Matrix.single true false 1
      | ⟨2, _⟩ => (Real.sqrt (1 / 32 : ℝ) : ℂ) • Matrix.single false true 1
      | ⟨3, _⟩ => (Real.sqrt (31 / 32 : ℝ) : ℂ) • Matrix.single true true 1
    trace_preserving := by
      have hs1 : (Real.sqrt (31 / 32 : ℝ) : ℂ) * (Real.sqrt (31 / 32 : ℝ) : ℂ) =
          (31 : ℂ) / 32 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
      have hs2 : (Real.sqrt (1 / 32 : ℝ) : ℂ) * (Real.sqrt (1 / 32 : ℝ) : ℂ) =
          (1 : ℂ) / 32 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
      rw [Fin.sum_univ_four]
      ext a b
      cases a <;> cases b <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.one_apply, Fintype.sum_bool,
          Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_false, and_true,
          mul_zero, zero_mul, add_zero, zero_add, mul_one,
          Complex.star_def, Complex.conj_ofReal, map_zero, map_one, map_mul]
      · linear_combination hs1 + hs2
      · linear_combination hs2 + hs1 }

private theorem wDephaseDepol_apply {τ : Matrix Bool Bool ℂ} (hτ : IsDensityMatrix τ) :
    wDephaseDepol.apply τ = diagonal fun b : Bool =>
      if b then (((15 / 16 : ℝ) : ℂ) * τ true true + ((1 / 32 : ℝ) : ℂ))
      else (((15 / 16 : ℝ) : ℂ) * τ false false + ((1 / 32 : ℝ) : ℂ)) := by
  have htr : τ false false + τ true true = 1 := by
    simpa [Matrix.trace, Matrix.diag, add_comm] using hτ.trace_eq_one
  ext a b
  rw [QuantumChannel.apply_eq_sum]
  unfold wDephaseDepol
  rw [Fin.sum_univ_four]
  have hs1 : (Real.sqrt (31 / 32 : ℝ) : ℂ) * (Real.sqrt (31 / 32 : ℝ) : ℂ) =
      (31 : ℂ) / 32 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  have hs2 : (Real.sqrt (1 / 32 : ℝ) : ℂ) * (Real.sqrt (1 / 32 : ℝ) : ℂ) =
      (1 : ℂ) / 32 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  cases a <;> cases b <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Matrix.diagonal_apply, Fintype.sum_bool,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, false_and, true_and,
      mul_zero, zero_mul, add_zero, zero_add, mul_one,
      Complex.star_def, Complex.conj_ofReal, map_zero, map_one, map_mul]
  · push_cast; linear_combination τ false false * hs1 + τ true true * hs2 + (1 / 32 : ℂ) * htr
  · push_cast; linear_combination τ false false * hs2 + τ true true * hs1 + (1 / 32 : ℂ) * htr

/-- **Joint non-vacuity witness for Proposition 2 (`sampling_bound_contraction`)**:
concrete 1-qubit system on ALL density matrices `states = { τ | IsDensityMatrix τ }` with
`observables = {Z}`, `δ = 7/8`, `ε = 1/4`, `N = 1`, and dephasing-plus-depolarizing noise
`wDephaseDepol`, attaining exact generalized contraction coefficient `η = 15/32`,
`2 η δ = 105/128 < 1`, `AchievesAccuracy`, and `∃ ρ₀ σ₀, D_𝕆(ρ₀, σ₀) = 2 > 7/4 = 2 δ`. -/
theorem nonvacuity_proposition2 :
    ∃ (S : QEMStrategy Bool 1) (states observables : Set (Matrix Bool Bool ℂ)) (δ ε : ℝ)
      (ρ₀ σ₀ : Matrix Bool Bool ℂ),
      (∀ τ, IsDensityMatrix τ ↔ τ ∈ states) ∧
      observables.Nonempty ∧
      (∃ B : ℝ, ∀ A ∈ observables, ∑ i, ∑ j, ‖A i j‖ ≤ B) ∧
      0 ≤ δ ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
      S.AchievesAccuracy states observables δ ε ∧
      ρ₀ ∈ states ∧ σ₀ ∈ states ∧
      2 * δ < obsDistinguishability observables ρ₀ σ₀ ∧
      0 < generalizedContraction S.noise states observables ∧
      2 * generalizedContraction S.noise states observables * δ < 1 := by
  let Z : Matrix Bool Bool ℂ := diagonal fun b => if b then (-1 : ℂ) else 1
  let ρ₀ : Matrix Bool Bool ℂ := diagonal fun b => if b then 0 else 1
  let σ₀ : Matrix Bool Bool ℂ := diagonal fun b => if b then 1 else 0
  have hρ₀ : IsDensityMatrix ρ₀ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [ρ₀, trace_diagonal]⟩
  have hσ₀ : IsDensityMatrix σ₀ :=
    ⟨Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> norm_num,
      by simp [σ₀, trace_diagonal]⟩
  let P : TrailingProcess Bool 1 :=
    { numOutcomes := 2
      povm :=
        { effect := fun k => diagonal fun f =>
            if (k.1 = 0 ∧ f 0 = false) ∨ (k.1 = 1 ∧ f 0 = true) then 1 else 0
          posSemidef := fun k => Matrix.posSemidef_diagonal_iff.mpr fun f => by
            split_ifs <;> norm_num
          sum_effect := by
            rw [Fin.sum_univ_two]
            ext f g
            by_cases hfg : f = g
            · subst hfg; cases h : f 0 <;> simp [h]
            · simp [Matrix.diagonal_apply_ne _ hfg, Matrix.one_apply_ne hfg] }
      readout := fun k => if k.1 = 0 then 1 / 4 else -1 / 4 }
  let S : QEMStrategy Bool 1 := { noise := fun _ => wDephaseDepol, process := fun _ => P }
  have hexpZ : ∀ τ : Matrix Bool Bool ℂ, IsDensityMatrix τ →
      expVal Z τ = 2 * (τ false false).re - 1 := fun τ hτ => by
    have htr : (τ false false).re + (τ true true).re = 1 := by
      have := congrArg Complex.re hτ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have h1 : expVal Z τ = (τ false false).re - (τ true true).re := by
      simp [expVal_eq_trace_re, Z, Matrix.trace, Matrix.diag, Matrix.mul_apply]; ring
    linarith
  have hdistZ : ∀ ρ σ : Matrix Bool Bool ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      obsDistinguishability {Z} ρ σ = |expVal Z ρ - expVal Z σ| := fun ρ σ _ _ => by
    rw [obsDistinguishability_eq_sSup]
    have hset : { r : ℝ | ∃ A ∈ ({Z} : Set _), r = |expVal A ρ - expVal A σ| } =
        {|expVal Z ρ - expVal Z σ|} := by ext r; simp
    rw [hset, csSup_singleton]
  have htd_eq : ∀ ρ σ : Matrix Bool Bool ℂ, IsDensityMatrix ρ → IsDensityMatrix σ →
      traceDistance (wDephaseDepol.apply ρ) (wDephaseDepol.apply σ) =
        (15 / 32 : ℝ) * obsDistinguishability {Z} ρ σ := by
    intro ρ σ hρ hσ
    rw [wDephaseDepol_apply hρ, wDephaseDepol_apply hσ, hdistZ ρ σ hρ hσ,
      hexpZ ρ hρ, hexpZ σ hσ]
    have htrρ : (ρ false false).re + (ρ true true).re = 1 := by
      have := congrArg Complex.re hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have htrσ : (σ false false).re + (σ true true).re = 1 := by
      have := congrArg Complex.re hσ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have hρ0_im : (ρ false false).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := false))).2.symm
    have hρ1_im : (ρ true true).im = 0 :=
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := true))).2.symm
    have hσ0_im : (σ false false).im = 0 :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.diag_nonneg (i := false))).2.symm
    have hσ1_im : (σ true true).im = 0 :=
      (Complex.nonneg_iff.mp (hσ.posSemidef.diag_nonneg (i := true))).2.symm
    set d : ℝ := (ρ false false).re - (σ false false).re
    have hdiff : (diagonal fun b : Bool =>
          if b then (((15 / 16 : ℝ) : ℂ) * ρ true true + ((1 / 32 : ℝ) : ℂ))
          else (((15 / 16 : ℝ) : ℂ) * ρ false false + ((1 / 32 : ℝ) : ℂ))) -
        (diagonal fun b : Bool =>
          if b then (((15 / 16 : ℝ) : ℂ) * σ true true + ((1 / 32 : ℝ) : ℂ))
          else (((15 / 16 : ℝ) : ℂ) * σ false false + ((1 / 32 : ℝ) : ℂ))) =
        diagonal fun b : Bool =>
          if b then ((-(15 / 16 * d) : ℝ) : ℂ) else (((15 / 16 * d) : ℝ) : ℂ) := by
      ext a b
      by_cases hab : a = b
      · subst hab
        cases a
        · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Bool.false_eq_true, ↓reduceIte]
          apply Complex.ext <;> simp [d, hρ0_im, hσ0_im]; ring
        · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, ↓reduceIte]
          apply Complex.ext <;> simp [d, hρ1_im, hσ1_im]; linarith
      · simp [hab]
    unfold traceDistance
    rw [hdiff]
    -- `traceNorm` of `diagonal ![c, -c] = c • Z` equals `2 * |c|`
    have htn : (diagonal fun b : Bool =>
        if b then ((-(15 / 16 * d) : ℝ) : ℂ) else (((15 / 16 * d) : ℝ) : ℂ)).traceNorm =
        2 * |(15 / 16 : ℝ) * d| := by
      have hD_eq : (diagonal fun b : Bool =>
          if b then ((-(15 / 16 * d) : ℝ) : ℂ) else (((15 / 16 * d) : ℝ) : ℂ)) =
          (((15 / 16 * d : ℝ) : ℂ)) • Z := by
        ext a b; by_cases hab : a = b
        · subst hab; cases a <;> simp [Z]
        · simp [Matrix.diagonal_apply_ne _ hab, Z]
      have hZZ : Zᴴ * Z = 1 := by
        ext a b; cases a <;> cases b <;> simp [Z, Matrix.mul_apply]
      have hZ_tn : Z.traceNorm = 2 := by
        unfold Matrix.traceNorm
        rw [hZZ, CFC.sqrt_one, Matrix.trace_one, Fintype.card_bool]
        norm_num
      rw [hD_eq, Matrix.traceNorm_smul, hZ_tn, Complex.norm_real, Real.norm_eq_abs]; ring
    rw [htn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15 / 16)]
    have h2d : |2 * (ρ false false).re - 1 - (2 * (σ false false).re - 1)| = 2 * |d| := by
      have : 2 * (ρ false false).re - 1 - (2 * (σ false false).re - 1) = 2 * d := by dsimp [d]; ring
      rw [this, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2d]; ring
  have hη_eq : generalizedContraction S.noise { τ | IsDensityMatrix τ } {Z} = 15 / 32 := by
    rw [generalizedContraction_eq_sSup]
    have hset : { r : ℝ | ∃ (n : Fin 1) (ρ : Matrix Bool Bool ℂ) (_ : ρ ∈ { τ | IsDensityMatrix τ })
        (σ : Matrix Bool Bool ℂ) (_ : σ ∈ { τ | IsDensityMatrix τ }),
        0 < obsDistinguishability {Z} ρ σ ∧
          r = traceDistance ((S.noise n).apply ρ) ((S.noise n).apply σ) /
            obsDistinguishability {Z} ρ σ } = {15 / 32} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, ρ, hρ, σ, hσ, hpos, rfl⟩
        simp only [S]
        rw [htd_eq ρ σ hρ hσ, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
      · rintro rfl
        refine ⟨0, ρ₀, hρ₀, σ₀, hσ₀, ?_, ?_⟩
        · rw [hdistZ ρ₀ σ₀ hρ₀ hσ₀, hexpZ ρ₀ hρ₀, hexpZ σ₀ hσ₀]; simp [ρ₀, σ₀]
        · simp only [S]
          have hpos : 0 < obsDistinguishability {Z} ρ₀ σ₀ := by
            rw [hdistZ ρ₀ σ₀ hρ₀ hσ₀, hexpZ ρ₀ hρ₀, hexpZ σ₀ hσ₀]; simp [ρ₀, σ₀]
          rw [htd_eq ρ₀ σ₀ hρ₀ hσ₀, mul_div_cancel_right₀ _ (ne_of_gt hpos)]
    rw [hset, csSup_singleton]
  have hsep : 2 * (7 / 8 : ℝ) < obsDistinguishability {Z} ρ₀ σ₀ := by
    rw [hdistZ ρ₀ σ₀ hρ₀ hσ₀, hexpZ ρ₀ hρ₀, hexpZ σ₀ hσ₀]; simp [ρ₀, σ₀]; norm_num
  refine ⟨S, { τ | IsDensityMatrix τ }, {Z}, 7 / 8, 1 / 4, ρ₀, σ₀,
    fun _ => Iff.rfl, ⟨Z, rfl⟩, ⟨2, fun A hA => by
      have : A = Z := hA; subst this
      simp [Z]; norm_num⟩,
    by norm_num, by norm_num, by norm_num, ?_, hρ₀, hσ₀, hsep,
    by rw [hη_eq]; norm_num, by rw [hη_eq]; norm_num⟩
  · -- AchievesAccuracy on ALL density matrices with `δ = 7/8`, `ε = 1/4`
    intro τ hτ A hA
    have hAZ : A = Z := hA; subst hAZ
    have htr : (τ false false).re + (τ true true).re = 1 := by
      have := congrArg Complex.re hτ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, add_comm] using this
    have hp0 : 0 ≤ (τ false false).re :=
      (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := false))).1
    have hp1 : 0 ≤ (τ true true).re :=
      (Complex.nonneg_iff.mp (hτ.posSemidef.diag_nonneg (i := true))).1
    set p : ℝ := (τ false false).re
    have hexp : expVal Z τ = 2 * p - 1 := hexpZ τ hτ
    let PIdx0 : Fin P.numOutcomes := ⟨0, by simp [P]⟩
    let PIdx1 : Fin P.numOutcomes := ⟨1, by simp [P]⟩
    have hprob0 : P.prob (S.distortedState τ) PIdx0 = (15 / 16 : ℝ) * p + 1 / 32 := by
      rw [TrailingProcess.prob_eq_densityProb]
      unfold POVM.densityProb
      simp only [QEMStrategy.distortedState_eq_tensorProd, S, P, PIdx0, Matrix.trace, Matrix.diag,
        Matrix.diagonal_mul, tensorProdMatrix_apply, Fin.prod_univ_one]
      let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← e1.symm.sum_comp, Complex.re_sum, Fintype.sum_bool, wDephaseDepol_apply hτ]
      simp [e1, p, Complex.mul_re]
    have hprob1 : P.prob (S.distortedState τ) PIdx1 = (15 / 16 : ℝ) * (1 - p) + 1 / 32 := by
      rw [TrailingProcess.prob_eq_densityProb]
      unfold POVM.densityProb
      simp only [QEMStrategy.distortedState_eq_tensorProd, S, P, PIdx1, Matrix.trace, Matrix.diag,
        Matrix.diagonal_mul, tensorProdMatrix_apply, Fin.prod_univ_one]
      let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
      rw [← e1.symm.sum_comp, Complex.re_sum, Fintype.sum_bool, wDephaseDepol_apply hτ]
      simp [e1, Complex.mul_re]
      linarith
    have hdm := S.isDensityMatrix_distortedState hτ
    rw [hexp]
    change 1 - 1 / 4 ≤ P.probWithin (S.distortedState τ) (2 * p - 1) (7 / 8)
    rw [TrailingProcess.probWithin_eq_sum]
    by_cases hhi : 13 / 16 ≤ p
    · have h0mem : PIdx0 ∈ Finset.univ.filter
          (fun k : Fin P.numOutcomes => |2 * p - 1 - P.readout k| ≤ 7 / 8) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [P, PIdx0, ↓reduceIte]; rw [abs_le]; constructor <;> linarith⟩
      have hge := Finset.single_le_sum (fun k _ => P.prob_nonneg hdm.posSemidef k) h0mem
      linarith
    · by_cases hlo : p ≤ 3 / 16
      · have h1mem : PIdx1 ∈ Finset.univ.filter
            (fun k : Fin P.numOutcomes => |2 * p - 1 - P.readout k| ≤ 7 / 8) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [P, PIdx1, Nat.one_ne_zero, ↓reduceIte]
            rw [abs_le]; constructor <;> linarith⟩
        have hge := Finset.single_le_sum (fun k _ => P.prob_nonneg hdm.posSemidef k) h1mem
        linarith
      · have hall : Finset.univ.filter
            (fun k : Fin P.numOutcomes => |2 * p - 1 - P.readout k| ≤ 7 / 8) = Finset.univ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          have hk : k = PIdx0 ∨ k = PIdx1 := by
            have hk2 : k.1 < 2 := k.2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with h0 | h1
            · left; exact Fin.ext (Nat.lt_one_iff.mp h0)
            · right; exact Fin.ext h1
          rcases hk with rfl | rfl
          · simp only [P, PIdx0, ↓reduceIte]; rw [abs_le]; constructor <;> linarith
          · simp only [P, PIdx1, Nat.one_ne_zero, ↓reduceIte]
            rw [abs_le]; constructor <;> linarith
        rw [hall, P.sum_prob hdm]; norm_num

/-- **Joint non-vacuity witness for Theorems 4, 5, 6 and ALL Appendix D alternative bounds
(eqs. (900), (916), (924), (931))**:
concrete 1-qubit `L = 6`-layer local depolarizing circuit with `γ = 1/4`, `N = 1`,
`states = {|0⟩⟨0|, |1⟩⟨1|}`, `observables = {Z}`, `δ = 1/4`, `ε = (1 - (3/4)^6)/2 ∈ (0, 1/2)`,
`bMax = 1 - (3/4)^6`, `σMax = 1`, satisfying `√(2 ln 2) · √1 · (3/4)^6 ≤ 1/2` and every joint
hypothesis simultaneously. -/
theorem nonvacuity_theorems4_5_6_and_appendixD :
    ∃ (S : QEMStrategy (Fin 1 → Bool) 1)
      (circuits : Fin 1 → LayeredCircuitCopy (Fin 1 → Bool) 6)
      (γvec : Fin 1 → Fin 6 → Fin 1 → ℝ)
      (states observables : Set (Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))
      (ρ σ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (δ ε bMax σMax : ℝ),
      (∀ n, S.noise n = (circuits n).effectiveNoise) ∧
      (∀ n l m, (1 / 4 : ℝ) ≤ γvec n l m ∧ γvec n l m ≤ 1) ∧
      (∀ n l, ((circuits n).preChannel l).IsUnital ∧ ((circuits n).postChannel l).IsUnital) ∧
      (∃ (hγ0 : ∀ n l m, 0 ≤ γvec n l m) (hγ1 : ∀ n l m, γvec n l m ≤ 1),
        ∀ n l, (circuits n).noiseLayer l = localDepolarizing 1 (γvec n l) (hγ0 n l) (hγ1 n l)) ∧
      Real.sqrt (2 * Real.log 2) * Real.sqrt (1 : ℝ) * (1 - 1 / 4 : ℝ) ^ (6 : ℕ) ≤ 1 / 2 ∧
      ρ ∈ states ∧ σ ∈ states ∧ IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧
      observables.Nonempty ∧
      S.AchievesAccuracy states observables δ ε ∧
      2 * δ < obsDistinguishability observables ρ σ ∧
      0 < ε ∧ ε ≤ 1 / 2 ∧
      S.HasBoundedBiasStdDev states observables bMax σMax ∧
      0 < obsDistinguishability observables ρ σ - 2 * bMax ∧
      0 < σMax := by
  let Φ := uniformLocalDepolarizing 1 (1 / 4) (by norm_num) (by norm_num)
  let C : LayeredCircuitCopy (Fin 1 → Bool) 6 :=
    { unitary := fun _ => 1, preChannel := fun _ => QuantumChannel.id,
      postChannel := fun _ => QuantumChannel.id, noiseLayer := fun _ => Φ }
  have hiter : ∀ (k : ℕ) (p : ℝ),
      (QuantumChannel.compChain fun _ : Fin k => Φ).apply
        (diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - p : ℝ) : ℂ) else (p : ℂ)) =
      diagonal fun x : Fin 1 → Bool =>
        if x 0 then ((1 / 2 - (3 / 4 : ℝ) ^ k * (p - 1 / 2) : ℝ) : ℂ)
        else ((1 / 2 + (3 / 4 : ℝ) ^ k * (p - 1 / 2) : ℝ) : ℂ) := by
    intro k p
    induction k with
    | zero =>
      rw [QuantumChannel.compChain_zero, QuantumChannel.apply_id]
      congr 1; funext x; cases x 0 <;> simp; ring
    | succ k ih =>
      rw [QuantumChannel.apply_compChain_succ, ih]
      set q : ℝ := 1 / 2 + (3 / 4 : ℝ) ^ k * (p - 1 / 2)
      have hdiag : (diagonal fun x : Fin 1 → Bool =>
            if x 0 then ((1 / 2 - (3 / 4 : ℝ) ^ k * (p - 1 / 2) : ℝ) : ℂ)
            else ((1 / 2 + (3 / 4 : ℝ) ^ k * (p - 1 / 2) : ℝ) : ℂ)) =
          diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - q : ℝ) : ℂ) else (q : ℂ) := by
        congr 1; funext x; cases x 0
        · simp [q]
        · simp only [↓reduceIte]; congr 1; dsimp [q]; ring
      rw [hdiag, apply_uniformLocalDepolarizing_one_diag (γ := 1 / 4) (p := q)]
      congr 1; funext x
      cases x 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 1; dsimp only [q]; rw [pow_succ]; ring
      · simp only [↓reduceIte]
        congr 1; dsimp only [q]; rw [pow_succ]; ring
  have hC_eff : ∀ τ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
      C.effectiveNoise.apply τ = (QuantumChannel.compChain fun _ : Fin 6 => Φ).apply τ := by
    intro τ
    have hinv : ∀ ω, C.idealUnitaryInv.apply ω = ω := by
      have hchain : ∀ {k : ℕ} (g : Fin k → QuantumChannel (Fin 1 → Bool) (Fin 1 → Bool)),
          (∀ j x, (g j).apply x = x) → ∀ x, (QuantumChannel.compChain g).apply x = x := by
        intro k g hg
        induction k with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [QuantumChannel.apply_compChain_succ, ih (fun j => g j.castSucc) (fun j => hg _) x, hg]
      exact hchain _ fun _ x => by simp [C, QuantumChannel.apply_ofUnitary]
    have hsingle : ∀ l : Fin 6, ∀ ω, (C.singleLayer l).apply ω = Φ.apply ω := fun _ ω => by
      simp [LayeredCircuitCopy.singleLayer_eq_comp, C, QuantumChannel.apply_ofUnitary]
    rw [LayeredCircuitCopy.effectiveNoise_eq_comp, QuantumChannel.apply_comp, hinv]
    have heq_chain : ∀ (k : ℕ) (hk : k ≤ 6) (ω : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
        (QuantumChannel.compChain fun j : Fin k =>
          C.singleLayer ⟨j.1, lt_of_lt_of_le j.2 hk⟩).apply ω =
          (QuantumChannel.compChain fun _ : Fin k => Φ).apply ω := by
      intro k hk
      induction k with
      | zero => intro ω; simp
      | succ k ih =>
        intro ω
        rw [QuantumChannel.apply_compChain_succ, QuantumChannel.apply_compChain_succ]
        simp only [Fin.val_last, Fin.val_castSucc]
        rw [ih (Nat.le_of_succ_le hk) ω, hsingle]
    exact heq_chain 6 le_rfl τ
  set r : ℝ := (3 / 4 : ℝ) ^ (6 : ℕ)
  have hΦ0 : C.effectiveNoise.apply qKet0 =
      diagonal fun x : Fin 1 → Bool =>
        if x 0 then (((1 - r) / 2 : ℝ) : ℂ) else (((1 + r) / 2 : ℝ) : ℂ) := by
    rw [hC_eff]
    have hq : qKet0 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (1 : ℝ) : ℝ) : ℂ)
        else ((1 : ℝ) : ℂ) := by unfold qKet0; congr 1; funext x; cases x 0 <;> simp
    rw [hq, hiter 6 1]
    congr 1; funext x; cases x 0 <;> simp [r] <;> ring
  have hΦ1 : C.effectiveNoise.apply qKet1 =
      diagonal fun x : Fin 1 → Bool =>
        if x 0 then (((1 + r) / 2 : ℝ) : ℂ) else (((1 - r) / 2 : ℝ) : ℂ) := by
    rw [hC_eff]
    have hq : qKet1 = diagonal fun x : Fin 1 → Bool => if x 0 then ((1 - (0 : ℝ) : ℝ) : ℂ)
        else ((0 : ℝ) : ℂ) := by unfold qKet1; congr 1; funext x; cases x 0 <;> simp
    rw [hq, hiter 6 0]
    congr 1; funext x; cases x 0 <;> simp [r] <;> ring
  let S : QEMStrategy (Fin 1 → Bool) 1 :=
    { noise := fun _ => C.effectiveNoise, process := fun _ => qZMeasProcess }
  have hsmall : Real.sqrt (2 * Real.log 2) * Real.sqrt (1 : ℝ) * (1 - 1 / 4 : ℝ) ^ (6 : ℕ) ≤
      1 / 2 := by
    have hlog2 : Real.log 2 < 1 := log_two_lt_one
    have hsq2 : Real.sqrt (2 * Real.log 2) ≤ 2 := by
      calc
        Real.sqrt (2 * Real.log 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hpow : (1 - 1 / 4 : ℝ) ^ (6 : ℕ) ≤ 1 / 4 := by norm_num
    rw [Real.sqrt_one, mul_one]
    nlinarith [Real.sqrt_nonneg (2 * Real.log 2)]
  refine ⟨S, fun _ => C, fun _ _ _ => 1 / 4, {qKet0, qKet1}, {qZ}, qKet0, qKet1,
    1 / 4, (1 - r) / 2, 1 - r, 1,
    fun _ => rfl, fun _ _ _ => ⟨le_rfl, by norm_num⟩,
    fun _ _ => ⟨QuantumChannel.isUnital_id, QuantumChannel.isUnital_id⟩,
    ⟨fun _ _ _ => by norm_num, fun _ _ _ => by norm_num, fun _ _ => rfl⟩, hsmall,
    Or.inl rfl, Or.inr rfl, isDensityMatrix_qKet0, isDensityMatrix_qKet1, ⟨qZ, rfl⟩,
    ?_, by rw [obsDist_qZ_qKet0_qKet1]; norm_num,
    by dsimp [r]; norm_num, by dsimp [r]; norm_num,
    ?_, by rw [obsDist_qZ_qKet0_qKet1]; dsimp [r]; norm_num, by norm_num⟩
  · -- AchievesAccuracy
    intro τ hτ A hA
    have hAZ : A = qZ := hA; subst hAZ
    rcases hτ with rfl | rfl
    · rw [expVal_qZ_qKet0]
      change 1 - (1 - r) / 2 ≤
        qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0)
          1 (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h0mem : qZIdx0 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |1 - qZMeasProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx0]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ =>
          C.effectiveNoise.apply_isDensityMatrix isDensityMatrix_qKet0).posSemidef k) h0mem
      have hval : qZMeasProcess.prob
          (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0) qZIdx0 =
          (1 + r) / 2 := by rw [qZMeasProcess_prob0, hΦ0]; simp [q0]
      linarith
    · rw [expVal_qZ_qKet1]
      change 1 - (1 - r) / 2 ≤
        qZMeasProcess.probWithin (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1)
          (-1) (1 / 4)
      rw [TrailingProcess.probWithin_eq_sum]
      have h1mem : qZIdx1 ∈ Finset.univ.filter
          (fun k : Fin qZMeasProcess.numOutcomes => |-1 - qZMeasProcess.readout k| ≤ 1 / 4) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [qZMeasProcess, qZIdx1]⟩
      have hge := Finset.single_le_sum (fun k _ => qZMeasProcess.prob_nonneg
        (isDensityMatrix_tensorProdMatrix fun _ =>
          C.effectiveNoise.apply_isDensityMatrix isDensityMatrix_qKet1).posSemidef k) h1mem
      have hval : qZMeasProcess.prob
          (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1) qZIdx1 =
          (1 + r) / 2 := by rw [qZMeasProcess_prob1, hΦ1]; simp [q1]
      linarith
  · -- HasBoundedBiasStdDev
    have hmean0 : qZMeasProcess.mean (S.distortedState qKet0) = r := by
      rw [TrailingProcess.mean_eq_sum, qZMeasProcess_sum]
      change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0)
          qZIdx0 * qZMeasProcess.readout qZIdx0 +
        qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0)
          qZIdx1 * qZMeasProcess.readout qZIdx1 = r
      rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ0]
      simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; ring
    have hmean1 : qZMeasProcess.mean (S.distortedState qKet1) = -r := by
      rw [TrailingProcess.mean_eq_sum, qZMeasProcess_sum]
      change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1)
          qZIdx0 * qZMeasProcess.readout qZIdx0 +
        qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1)
          qZIdx1 * qZMeasProcess.readout qZIdx1 = -r
      rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ1]
      simp [qZMeasProcess, qZIdx0, qZIdx1, q0, q1]; ring
    have hr0 : 0 ≤ r := by dsimp [r]; positivity
    have hr1 : r ≤ 1 := by dsimp [r]; norm_num
    constructor
    · intro τ hτ A hA
      have hAZ : A = qZ := hA; subst hAZ
      rcases hτ with rfl | rfl
      · simp only [QEMStrategy.bias_eq_mean_sub, S, hmean0, expVal_qZ_qKet0]
        rw [abs_le]; constructor <;> linarith
      · simp only [QEMStrategy.bias_eq_mean_sub, S, hmean1, expVal_qZ_qKet1]
        rw [abs_le]; constructor <;> linarith
    · intro τ hτ A hA
      have hAZ : A = qZ := hA; subst hAZ
      have hvar_le : qZMeasProcess.variance (S.distortedState τ) ≤ 1 := by
        rw [TrailingProcess.variance_eq_sum, qZMeasProcess_sum]
        rcases hτ with rfl | rfl
        · rw [hmean0]
          change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0)
              qZIdx0 * (qZMeasProcess.readout qZIdx0 - r) ^ 2 +
            qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet0)
              qZIdx1 * (qZMeasProcess.readout qZIdx1 - r) ^ 2 ≤ 1
          rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ0]
          simp only [Matrix.diagonal_apply_eq, qZMeasProcess, qZIdx0, qZIdx1, q0_zero, q1_zero,
            Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, Complex.ofReal_re]
          nlinarith
        · rw [hmean1]
          change qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1)
              qZIdx0 * (qZMeasProcess.readout qZIdx0 - -r) ^ 2 +
            qZMeasProcess.prob (tensorProdMatrix fun _ : Fin 1 => C.effectiveNoise.apply qKet1)
              qZIdx1 * (qZMeasProcess.readout qZIdx1 - -r) ^ 2 ≤ 1
          rw [qZMeasProcess_prob0, qZMeasProcess_prob1, hΦ1]
          simp only [Matrix.diagonal_apply_eq, qZMeasProcess, qZIdx0, qZIdx1, q0_zero, q1_zero,
            Bool.false_eq_true, ↓reduceIte, Nat.one_ne_zero, Complex.ofReal_re]
          nlinarith
      change Real.sqrt (qZMeasProcess.variance (S.distortedState τ)) ≤ 1
      calc
        Real.sqrt (qZMeasProcess.variance (S.distortedState τ)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt hvar_le
        _ = 1 := Real.sqrt_one

end Papers.arxiv_2208_09178

end
