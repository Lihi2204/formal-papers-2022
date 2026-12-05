module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gereon Koßmann, Lennart Binkowski, Lauritz
   van Luijk, Timo Ziegler, René Schwonnek, "Deep-Circuit QAOA", arXiv:2210.12406 (v3),
   https://arxiv.org/abs/2210.12406, DOI: https://doi.org/10.22331/q-2025-10-13-1882. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12406.Landscape

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Deep-Circuit QAOA: Troughs, Trap Sizes, Performance Indicators, and Local Search

Deep-circuit landscape geometry, valley radius estimates, $\mu$-$f$ performance indicators, local
search descent and step-size bounds, and phase-separator normalization counterexample for
*Deep-Circuit QAOA* (`arXiv:2210.12406v3`, `main.tex`, Sections IV–V.2), proved under standard Lean
axioms.

## Main declarations

- **Derivative operators & troughs**: `firstDerivOpB`, `secondDerivOpB`,
  `secondDerivOpB_eq_phaseSep`, `dirDeriv_one_neg_I_mixerHam`, `dirDeriv_two_neg_I_mixerHam`,
  `dirDeriv_phaseSep_eq_zero`, `troughSet`, `isEigenstate_mem_troughSet_iff`,
  `localMin_mixerFlow_deriv_eq_zero_and_secondDeriv_nonneg`,
  `schattenNorm_one_phaseSepGate_conj_sub_of_isEigenstate`.
- **Curvature & valley radii**: `neighborDiffAvg`, `dirDeriv_two_compBasisState`,
  `dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu`, `compBasisState_mem_troughSet_iff`,
  `sum_neighborDiffAvg_eq_zero`, `l2OpNorm_secondDerivOpB_le`, `isLeast_dirDeriv_two_on_traceBall`,
  `dirDeriv_two_pos_of_schattenNorm_one_lt_exact`, `normNeighborDiffAvg`,
  `dirDeriv_two_pos_of_schattenNorm_one_lt_normMu`, `normNeighborDiffAvg_affine`.
- **Examples, local search & counterexample**: `muFSet`, `quboObj`, `quboObj_bitFlip_sub`,
  `markedObj`, `neighborDiffAvg_markedObj_pos_iff`, `localSearchStep`,
  `objectiveFun_localSearchStep_le_self`, `schattenNorm_one_stateAction_sub_le`,
  `trace_objectiveHam_sub_trace_smul_one`, `erratum_unnormalized_phaseSep_not_mem_su`.

## Source correspondence

`arXiv:2210.12406v3` (`main.tex`): Section IV.1 (Eqs. (21)–(26), troughs and $\mu$),
Section IV.2 (Eqs. (27)–(32), trap sizes), Section IV.3 (Eq. (33), $\Xi_f$), Section V.1 (QUBO
and marked-item examples), and Section V.2 (basic local search algorithm).
-/

public section
noncomputable section

namespace Papers.arxiv_2210_12406

open Filter Topology
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Direction-$B$ Derivative Operators and Phase-Separator Invariance -/

section DerivOps
variable {N : ℕ}

/-- The first-order mixer-direction derivative operator $F_1^B = i[B, H]$. -/
def firstDerivOpB (f : BitString N → ℝ) : Matrix (BitString N) (BitString N) ℂ :=
  Complex.I • (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N)
theorem firstDerivOpB_def (f : BitString N → ℝ) : firstDerivOpB f =
    Complex.I • (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N) := by rfl
private lemma mixerHam_comm_phaseSep_eq (f : BitString N → ℝ) :
    mixerHam N * phaseSep f - phaseSep f * mixerHam N =
      mixerHam N * objectiveHam f - objectiveHam f * mixerHam N := by
  rw [phaseSep_eq_sub_mean, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]; abel
/-- Replacing $H$ by the traceless phase separator $C$ leaves $F_1^B$ unchanged. -/
theorem firstDerivOpB_eq_phaseSep (f : BitString N → ℝ) :
    firstDerivOpB f = Complex.I • (mixerHam N * phaseSep f - phaseSep f * mixerHam N) := by
  rw [firstDerivOpB_def, mixerHam_comm_phaseSep_eq]
/-- The operator $F_1^B = i[B, H]$ is Hermitian. -/
theorem firstDerivOpB_isHermitian (f : BitString N → ℝ) : (firstDerivOpB f).IsHermitian := by
  rw [Matrix.IsHermitian, firstDerivOpB_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (mixerHam_isHermitian N).eq,
    (objectiveHam_isHermitian f).eq]
  simp only [Complex.star_def, Complex.conj_I, neg_smul]; rw [← smul_neg, neg_sub]
/-- The second-order mixer-direction derivative operator $F_2^B = -[B, [B, H]]$. -/
def secondDerivOpB (f : BitString N → ℝ) : Matrix (BitString N) (BitString N) ℂ :=
  -(mixerHam N * (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N) -
    (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N) * mixerHam N)
theorem secondDerivOpB_def (f : BitString N → ℝ) : secondDerivOpB f =
    -(mixerHam N * (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N) -
      (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N) * mixerHam N) := by rfl
/-- Replacing $H$ by $C$ leaves $F_2^B$ unchanged: $F_2^B = -[B, [B, C]]$. -/
theorem secondDerivOpB_eq_phaseSep (f : BitString N → ℝ) : secondDerivOpB f =
    -(mixerHam N * (mixerHam N * phaseSep f - phaseSep f * mixerHam N) -
      (mixerHam N * phaseSep f - phaseSep f * mixerHam N) * mixerHam N) := by
  rw [secondDerivOpB_def, mixerHam_comm_phaseSep_eq]
/-- The operator $F_2^B = -[B, [B, H]]$ is Hermitian. -/
theorem secondDerivOpB_isHermitian (f : BitString N → ℝ) : (secondDerivOpB f).IsHermitian := by
  rw [Matrix.IsHermitian, secondDerivOpB_def, Matrix.conjTranspose_neg, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, (mixerHam_isHermitian N).eq,
    (objectiveHam_isHermitian f).eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
/-- First directional derivative along $-i B$: $\mathrm{Re}\,\mathrm{tr}(\rho F_1^B)$. -/
theorem dirDeriv_one_neg_I_mixerHam (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 1 ((-Complex.I) • mixerHam N) ρ = ((ρ * firstDerivOpB f).trace).re := by
  have h : ((-Complex.I) • mixerHam N) * objectiveHam f -
      objectiveHam f * ((-Complex.I) • mixerHam N) = -firstDerivOpB f := by
    rw [firstDerivOpB_def, smul_sub, neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul,
      Matrix.mul_smul]; abel
  rw [dirDeriv_one_eq_neg_re_trace_omega_comm, h, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re, neg_neg]
/-- First directional derivative along $i B$: $-\mathrm{Re}\,\mathrm{tr}(\rho F_1^B)$. -/
theorem dirDeriv_one_I_mixerHam (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 1 (Complex.I • mixerHam N) ρ = -((ρ * firstDerivOpB f).trace).re := by
  have h : (Complex.I • mixerHam N) * objectiveHam f -
      objectiveHam f * (Complex.I • mixerHam N) = firstDerivOpB f := by
    rw [firstDerivOpB_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  rw [dirDeriv_one_eq_neg_re_trace_omega_comm, h]
/-- Second directional derivative along $-i B$: $\mathrm{Re}\,\mathrm{tr}(\rho F_2^B)$. -/
theorem dirDeriv_two_neg_I_mixerHam (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 2 ((-Complex.I) • mixerHam N) ρ = ((ρ * secondDerivOpB f).trace).re := by
  rw [dirDeriv_two_eq_re_trace_double_comm, secondDerivOpB_def]; congr 3
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul, neg_mul_neg,
    Complex.I_mul_I, neg_one_smul]; abel
/-- Second directional derivative along $i B$: $\mathrm{Re}\,\mathrm{tr}(\rho F_2^B)$. -/
theorem dirDeriv_two_I_mixerHam (f : BitString N → ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f 2 (Complex.I • mixerHam N) ρ = ((ρ * secondDerivOpB f).trace).re := by
  rw [dirDeriv_two_eq_re_trace_double_comm, secondDerivOpB_def]; congr 3
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_smul, Complex.I_mul_I,
    neg_one_smul]; abel
/-- Every positive-order directional derivative of $F$ along $\mp i C$ vanishes identically. -/
theorem dirDeriv_phaseSep_eq_zero (f : BitString N → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    dirDeriv f n ((-Complex.I) • phaseSep f) ρ = 0 ∧
      dirDeriv f n (Complex.I • phaseSep f) ρ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hneg (t : ℝ) : objectiveFun f (NormedSpace.exp (t • ((-Complex.I) • phaseSep f)) * ρ *
      NormedSpace.exp ((-t) • ((-Complex.I) • phaseSep f))) = objectiveFun f ρ := by
    rw [← objectiveFun_phaseSepGate_conj f t ρ, phaseSepGate_def, stateAction_expSU_eq_exp_conj]
    change _ = objectiveFun f (NormedSpace.exp (t • ((-Complex.I) • phaseSep f)) * ρ *
      NormedSpace.exp (-(t • ((-Complex.I) • phaseSep f)))); rw [← neg_smul]
  have hpos (t : ℝ) : objectiveFun f (NormedSpace.exp (t • (Complex.I • phaseSep f)) * ρ *
      NormedSpace.exp ((-t) • (Complex.I • phaseSep f))) = objectiveFun f ρ := by
    have h1 : t • (Complex.I • phaseSep f) = (-t) • ((-Complex.I) • phaseSep f) := by
      rw [neg_smul, neg_smul, smul_neg, neg_neg]
    have h2 : (-t) • (Complex.I • phaseSep f) = (- -t) • ((-Complex.I) • phaseSep f) := by
      rw [neg_neg, neg_smul, neg_smul, smul_neg]
    rw [h1, h2]; exact hneg (-t)
  refine ⟨?_, ?_⟩ <;> rw [dirDeriv_def]
  · rw [funext hneg, iteratedDeriv_succ', deriv_const']; simp
  · rw [funext hpos, iteratedDeriv_succ', deriv_const']; simp

/-! ### Trough Set $\mathcal{T}_B$ and Constant Trace Distance -/

/-- The trough set $\mathcal{T}_B = \{\rho \in \Omega : \mathrm{Re}\,\mathrm{tr}(\rho F_1^B) = 0
\land \mathrm{Re}\,\mathrm{tr}(\rho F_2^B) > 0\}$. -/
def troughSet (f : BitString N → ℝ) (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    Set (Matrix (BitString N) (BitString N) ℂ) :=
  {ρ ∈ accessibleStates f Ψ₀ |
    ((ρ * firstDerivOpB f).trace).re = 0 ∧ 0 < ((ρ * secondDerivOpB f).trace).re}
theorem troughSet_def (f : BitString N → ℝ) (Ψ₀ : Matrix (BitString N) (BitString N) ℂ) :
    troughSet f Ψ₀ = {ρ ∈ accessibleStates f Ψ₀ |
      ((ρ * firstDerivOpB f).trace).re = 0 ∧ 0 < ((ρ * secondDerivOpB f).trace).re} := by rfl
@[simp] theorem mem_troughSet_iff {f : BitString N → ℝ}
    {Ψ₀ ρ : Matrix (BitString N) (BitString N) ℂ} :
    ρ ∈ troughSet f Ψ₀ ↔ ρ ∈ accessibleStates f Ψ₀ ∧
      ((ρ * firstDerivOpB f).trace).re = 0 ∧ 0 < ((ρ * secondDerivOpB f).trace).re := by rfl
/-- Every eigenstate of $H$ has vanishing first derivative in the mixer direction. -/
theorem re_trace_mul_firstDerivOpB_eq_zero_of_isEigenstate {f : BitString N → ℝ}
    {ω : Matrix (BitString N) (BitString N) ℂ} (hω : IsEigenstate f ω) :
    ((ω * firstDerivOpB f).trace).re = 0 := by
  have hcomm := ((isEigenstate_iff f).mp hω).2
  have htr : (ω * (mixerHam N * objectiveHam f - objectiveHam f * mixerHam N)).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (ω * mixerHam N) (objectiveHam f), ← Matrix.mul_assoc, ← hcomm,
      Matrix.mul_assoc, sub_self]
  rw [firstDerivOpB_def, Matrix.mul_smul, Matrix.trace_smul, htr, smul_zero, Complex.zero_re]
/-- An accessible eigenstate of $H$ lies in $\mathcal{T}_B$ iff its second mixer derivative is
strictly positive. -/
theorem isEigenstate_mem_troughSet_iff {f : BitString N → ℝ}
    {Ψ₀ ω : Matrix (BitString N) (BitString N) ℂ}
    (hacc : ω ∈ accessibleStates f Ψ₀) (hω : IsEigenstate f ω) :
    ω ∈ troughSet f Ψ₀ ↔ 0 < ((ω * secondDerivOpB f).trace).re := by
  simp [mem_troughSet_iff, hacc, re_trace_mul_firstDerivOpB_eq_zero_of_isEigenstate hω]
private lemma second_deriv_nonneg_at_zero_of_isLocalMin {g : ℝ → ℝ}
    (hg_min : IsLocalMin g 0) (hg1 : Differentiable ℝ g)
    (hg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0) : 0 ≤ deriv (deriv g) 0 := by
  have hd0 : deriv g 0 = 0 := hg_min.deriv_eq_zero
  by_contra hneg; push Not at hneg
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv g t - deriv g 0)) (𝓝[>] 0)
      (𝓝 (deriv (deriv g) 0)) := by
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using hg2.tendsto_slope_zero_right
  have hneg_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv g t < 0 := by
    filter_upwards [hslope.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht htpos
    rw [hd0, sub_zero] at ht
    have hmul := mul_neg_of_pos_of_neg (Set.mem_Ioi.mp htpos) ht
    rwa [← mul_assoc, mul_inv_cancel₀ (Set.mem_Ioi.mp htpos).ne', one_mul] at hmul
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hg_min
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  obtain ⟨c, hcIoo, hcmvt⟩ := exists_deriv_eq_slope g (half_pos hδ)
    hg1.continuous.continuousOn (fun x _ ↦ (hg1 x).differentiableWithinAt)
  have hc_neg : deriv g c < 0 := hsub₁ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcIoo.1]
    exact hcIoo.2.trans_le (by linarith [min_le_left δ₁ δ₂]), hcIoo.1⟩
  rw [hcmvt, sub_zero, div_lt_iff₀ (half_pos hδ), zero_mul] at hc_neg
  have hmin_ge : g 0 ≤ g (min δ₁ δ₂ / 2) := hsub₂ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith [min_le_right δ₁ δ₂])
  linarith
/-- Minimizing $F$ along $\beta \mapsto \pi_\rho(U_B(\beta))$ from $\rho \in \Omega$ reaches an
accessible state with zero first mixer derivative and nonnegative second mixer derivative. -/
theorem localMin_mixerFlow_deriv_eq_zero_and_secondDeriv_nonneg {f : BitString N → ℝ}
    {Ψ₀ ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ ∈ accessibleStates f Ψ₀) {β₀ : ℝ}
    (hmin : IsLocalMin (fun β : ℝ ↦ objectiveFun f (stateAction (mixerGate N β) ρ)) β₀) :
    stateAction (mixerGate N β₀) ρ ∈ accessibleStates f Ψ₀ ∧
      ((stateAction (mixerGate N β₀) ρ * firstDerivOpB f).trace).re = 0 ∧
      0 ≤ ((stateAction (mixerGate N β₀) ρ * secondDerivOpB f).trace).re := by
  let σ := stateAction (mixerGate N β₀) ρ; let A := (-Complex.I) • mixerHam N
  have hG : mixerGate N β₀ ∈ asymptoticGroup f := by
    rw [asymptoticGroup_def]
    exact Subgroup.le_topologicalClosure _ (mixerGate_mem_finiteDepthGroup f β₀)
  let g : ℝ → ℝ := fun t ↦
    objectiveFun f (NormedSpace.exp (t • A) * σ * NormedSpace.exp ((-t) • A))
  have hg_eq (t : ℝ) : g t = objectiveFun f (stateAction (mixerGate N (β₀ + t)) ρ) := by
    rw [add_comm β₀ t, mixerGate_add, ← stateAction_mul]
    change g t = objectiveFun f (stateAction (mixerGate N t) σ)
    rw [mixerGate_def, stateAction_expSU_eq_exp_conj]
    change g t = objectiveFun f (NormedSpace.exp (t • A) * σ * NormedSpace.exp (-(t • A)))
    rw [← neg_smul]
  have hg_min : IsLocalMin g 0 := by
    have hcont : Continuous (fun t : ℝ ↦ β₀ + t) := by fun_prop
    have hshift : Tendsto (fun t : ℝ ↦ β₀ + t) (𝓝 0) (𝓝 β₀) := by
      simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
    have hg0 : g 0 = objectiveFun f (stateAction (mixerGate N β₀) ρ) := by rw [hg_eq, add_zero]
    exact (hshift.eventually hmin).mono fun t ht ↦ by dsimp at ht ⊢; rwa [hg0, hg_eq]
  have hd1 : ((σ * firstDerivOpB f).trace).re = 0 := by
    rw [← dirDeriv_one_neg_I_mixerHam, dirDeriv_def, iteratedDeriv_one]
    exact hg_min.deriv_eq_zero
  have hd2 : 0 ≤ ((σ * secondDerivOpB f).trace).re := by
    rw [← dirDeriv_two_neg_I_mixerHam, dirDeriv_def, iteratedDeriv_succ, iteratedDeriv_one]
    have hd_eq : deriv g = fun t : ℝ ↦
        objectiveFun f (NormedSpace.exp (t • A) * (A * σ - σ * A) * NormedSpace.exp ((-t) • A)) :=
      funext fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A σ t).deriv
    have h := hasDerivAt_objectiveFun_exp_conj f A (A * σ - σ * A) 0
    exact second_deriv_nonneg_at_zero_of_isLocalMin hg_min
      (fun t ↦ (hasDerivAt_objectiveFun_exp_conj f A σ t).differentiableAt)
      (by rw [hd_eq]; exact h.deriv ▸ h)
  exact ⟨stateAction_mem_accessibleStates hG hρ, hd1, hd2⟩
/-- When a local minimizer along $\beta \mapsto \pi_\rho(U_B(\beta))$ has strictly positive second
mixer derivative, the attained state belongs to $\mathcal{T}_B$. -/
theorem localMin_mixerFlow_mem_troughSet_of_secondDeriv_pos {f : BitString N → ℝ}
    {Ψ₀ ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ ∈ accessibleStates f Ψ₀) {β₀ : ℝ}
    (hmin : IsLocalMin (fun β : ℝ ↦ objectiveFun f (stateAction (mixerGate N β) ρ)) β₀)
    (hpos : 0 < ((stateAction (mixerGate N β₀) ρ * secondDerivOpB f).trace).re) :
    stateAction (mixerGate N β₀) ρ ∈ troughSet f Ψ₀ :=
  let ⟨hacc, hd1, _⟩ := localMin_mixerFlow_deriv_eq_zero_and_secondDeriv_nonneg hρ hmin
  ⟨hacc, hd1, hpos⟩
/-- Every eigenstate of $H$ is fixed by the phase-separator gate $U_C(\gamma)$. -/
theorem stateAction_phaseSepGate_eq_self_of_isEigenstate {f : BitString N → ℝ} (γ : ℝ)
    {ω : Matrix (BitString N) (BitString N) ℂ} (hω : IsEigenstate f ω) :
    stateAction (phaseSepGate f γ) ω = ω := by
  have hH := ((isEigenstate_iff f).mp hω).2
  have hcomm : ω * ((-Complex.I) • phaseSep f) = ((-Complex.I) • phaseSep f) * ω := by
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    rw [phaseSep_eq_sub_mean, Matrix.mul_sub, Matrix.sub_mul, hH, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  rw [phaseSepGate_def]
  exact stateAction_expSU_eq_self_of_commute
    ⟨(-Complex.I) • phaseSep f, neg_I_smul_phaseSep_mem_su f⟩ hcomm γ
private lemma schattenNorm_stateAction (p : ℝ) (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    (X : Matrix (BitString N) (BitString N) ℂ) :
    Matrix.schattenNorm p (stateAction U X) = Matrix.schattenNorm p X := by
  let W : Matrix.unitaryGroup (BitString N) ℂ :=
    ⟨(U : Matrix (BitString N) (BitString N) ℂ), Matrix.specialUnitaryGroup_le_unitaryGroup U.2⟩
  rw [stateAction_def]
  exact (Matrix.schattenNorm_mul_unitary p _ (star W)).trans
    (Matrix.schattenNorm_unitary_mul p W X)
/-- The Schatten-$1$ distance to any eigenstate $\omega$ of $H$ is constant along every
phase-separator trajectory $\gamma \mapsto \pi_\rho(U_C(\gamma))$. -/
theorem schattenNorm_one_phaseSepGate_conj_sub_of_isEigenstate {f : BitString N → ℝ} (γ : ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) {ω : Matrix (BitString N) (BitString N) ℂ}
    (hω : IsEigenstate f ω) :
    Matrix.schattenNorm 1 (stateAction (phaseSepGate f γ) ρ - ω) =
      Matrix.schattenNorm 1 (ρ - ω) := by
  have hsub : stateAction (phaseSepGate f γ) ρ - ω =
      stateAction (phaseSepGate f γ) (ρ - ω) := by
    conv_lhs => rw [← stateAction_phaseSepGate_eq_self_of_isEigenstate γ hω]
    simp only [stateAction_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, schattenNorm_stateAction]
/-- Constant trace distance from $|z_0\rangle\langle z_0|$ along phase-separator gates. -/
theorem schattenNorm_one_phaseSepGate_conj_sub_compBasisState (f : BitString N → ℝ) (γ : ℝ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) (z₀ : BitString N) :
    Matrix.schattenNorm 1 (stateAction (phaseSepGate f γ) ρ - compBasisState z₀) =
      Matrix.schattenNorm 1 (ρ - compBasisState z₀) :=
  schattenNorm_one_phaseSepGate_conj_sub_of_isEigenstate γ ρ (isEigenstate_compBasisState f z₀)

/-! ### Neighbor-Difference Average $\mu(z_0)$ and Exact Curvature at $|z_0\rangle\langle z_0|$ -/

/-- The average neighbor objective difference
$\mu(z_0) = \sum_{\mathrm{Ham}(z_0, z) = 1} \frac{f(z) - f(z_0)}{N}$. -/
def neighborDiffAvg (f : BitString N → ℝ) (z₀ : BitString N) : ℝ :=
  ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1), (f z - f z₀) / (N : ℝ)
theorem neighborDiffAvg_def (f : BitString N → ℝ) (z₀ : BitString N) : neighborDiffAvg f z₀ =
    ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1),
      (f z - f z₀) / (N : ℝ) := by rfl
private lemma trace_compBasisState_mul (z₀ : BitString N)
    (M : Matrix (BitString N) (BitString N) ℂ) : (compBasisState z₀ * M).trace = M z₀ z₀ := by
  rw [Matrix.trace, Finset.sum_eq_single z₀]
  · simp [Matrix.diag_apply, Matrix.mul_apply, compBasisState_apply]
  · intro x _ hx; simp [Matrix.diag_apply, Matrix.mul_apply, compBasisState_apply, hx]
  · intro h; exact (h (Finset.mem_univ z₀)).elim
/-- Hypercube nearest-neighbor sum as $\langle z_0 | B H B | z_0 \rangle$. -/
theorem sum_hammingDist_one_eq_re_trace_mixer_obj_mixer (f : BitString N → ℝ) (z₀ : BitString N) :
    ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1), f z =
      ((compBasisState z₀ * (mixerHam N * objectiveHam f * mixerHam N)).trace).re := by
  rw [trace_compBasisState_mul, Matrix.mul_apply, Finset.sum_filter, Complex.re_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [objectiveHam_def, Matrix.mul_diagonal, mixerHam_apply, mixerHam_apply,
    hammingDist_comm z z₀]; split_ifs <;> simp
/-- Exact second directional derivative of $F$ along $-iB$ at $|z_0\rangle\langle z_0|$:
$2\bigl(\sum_{\mathrm{Ham}(z_0, z) = 1} f(z) - N f(z_0)\bigr)$. -/
theorem dirDeriv_two_compBasisState (f : BitString N → ℝ) (z₀ : BitString N) :
    dirDeriv f 2 ((-Complex.I) • mixerHam N) (compBasisState z₀) =
      2 * ((∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1), f z) -
        (N : ℝ) * f z₀) := by
  have hA := LieAlgebra.Unitary.su_le_u (BitString N) (neg_I_smul_mixerHam_mem_su N)
  rw [compBasisState_def,
    dirDeriv_two_pureState_of_eigenvector f hA (objectiveHam_mulVec_ket f z₀)]
  let v := Matrix.toEuclideanLin ((-Complex.I) • mixerHam N) (QuantumInformation.ket z₀)
  have hv (z : BitString N) : ‖v.ofLp z‖ ^ 2 = if hammingDist z₀ z = 1 then 1 else 0 := by
    have hvz : v.ofLp z = if hammingDist z₀ z = 1 then Complex.I else 0 := by
      simp only [v, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        QuantumInformation.ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, Matrix.smul_apply, mixerHam_apply, smul_eq_mul,
        hammingDist_comm z z₀]
      split_ifs <;> simp
    rw [hvz]; split_ifs <;> simp
  have hobj : objectiveFun f (pureStateMatrix v) =
      ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1), f z := by
    rw [objectiveFun_pureStateMatrix, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [hv z]; split_ifs <;> simp
  have hnorm : ‖v‖ ^ 2 = (N : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_congr rfl fun z _ ↦ hv z, Finset.sum_boole,
      card_hammingDist_one]
  rw [hobj, hnorm, mul_comm (f z₀) (N : ℝ)]
/-- Proportionality $\nabla_{-iB}^{(2)} F(|z_0\rangle\langle z_0|) = 2 N \mu(z_0)$ for all $N$. -/
theorem dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu (f : BitString N → ℝ) (z₀ : BitString N) :
    dirDeriv f 2 ((-Complex.I) • mixerHam N) (compBasisState z₀) =
      2 * (N : ℝ) * neighborDiffAvg f z₀ := by
  rw [dirDeriv_two_compBasisState, neighborDiffAvg_def]
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.sum_eq_zero fun z hz ↦ by simp [hammingDist] at hz]; simp
  · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, card_hammingDist_one,
      nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hN]
/-- An accessible computational basis state $|z_0\rangle\langle z_0|$ lies in $\mathcal{T}_B$ iff
$N \mu(z_0) > 0$. -/
theorem compBasisState_mem_troughSet_iff {f : BitString N → ℝ}
    {Ψ₀ : Matrix (BitString N) (BitString N) ℂ} {z₀ : BitString N}
    (hacc : compBasisState z₀ ∈ accessibleStates f Ψ₀) :
    compBasisState z₀ ∈ troughSet f Ψ₀ ↔ 0 < (N : ℝ) * neighborDiffAvg f z₀ := by
  rw [isEigenstate_mem_troughSet_iff hacc (isEigenstate_compBasisState f z₀),
    ← dirDeriv_two_neg_I_mixerHam, dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu]
  constructor <;> intro h <;> linarith
/-- The sum of $\mu(z_0)$ over all bit strings $z_0 \in \{0,1\}^N$ equals zero. -/
theorem sum_neighborDiffAvg_eq_zero (f : BitString N → ℝ) :
    ∑ z₀ : BitString N, neighborDiffAvg f z₀ = 0 := by
  simp_rw [neighborDiffAvg_def, sum_hammingDist_one_eq_sum_bitFlip]; rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  have hbij : ∑ x : BitString N, f (QuantumInformation.bitFlip n x) = ∑ x : BitString N, f x :=
    Fintype.sum_bijective (QuantumInformation.bitFlip n)
      (Function.Involutive.bijective fun z ↦ QuantumInformation.bitFlip_bitFlip n z) _ _
      fun _ ↦ rfl
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hbij, sub_self, zero_div]

/-! ### Trap Sizes, Operator-Norm Bound, Valley Radii, and Affine Scale Invariance -/

/-- Submultiplicative operator-norm estimate $\|F_2^B\|_\infty \le 4 N^2 \|C\|_\infty$. -/
theorem l2OpNorm_secondDerivOpB_le (f : BitString N → ℝ) :
    ‖secondDerivOpB f‖ ≤ 4 * (N : ℝ) ^ 2 * ‖phaseSep f‖ := by
  have hcomm_le (X Y : Matrix (BitString N) (BitString N) ℂ) :
      ‖X * Y - Y * X‖ ≤ 2 * ‖X‖ * ‖Y‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X Y) (norm_mul_le Y X)).trans_eq (by ring))
  rw [secondDerivOpB_eq_phaseSep, norm_neg]
  calc ‖mixerHam N * (mixerHam N * phaseSep f - phaseSep f * mixerHam N) -
          (mixerHam N * phaseSep f - phaseSep f * mixerHam N) * mixerHam N‖
      ≤ 2 * ‖mixerHam N‖ * ‖mixerHam N * phaseSep f - phaseSep f * mixerHam N‖ := hcomm_le _ _
    _ ≤ 2 * ‖mixerHam N‖ * (2 * ‖mixerHam N‖ * ‖phaseSep f‖) :=
        mul_le_mul_of_nonneg_left (hcomm_le _ _) (by positivity)
    _ = 4 * (N : ℝ) ^ 2 * ‖phaseSep f‖ := by rw [l2OpNorm_mixerHam]; ring
/-- Trace–operator Hölder lower bound on $\nabla_{-iB}^{(2)} F(\rho)$ around
$|z_0\rangle\langle z_0|$. -/
theorem dirDeriv_two_ge_two_mul_N_mul_mu_sub (f : BitString N → ℝ) (z₀ : BitString N)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    2 * (N : ℝ) * neighborDiffAvg f z₀ -
        Matrix.schattenNorm 1 (ρ - compBasisState z₀) * ‖secondDerivOpB f‖ ≤
      dirDeriv f 2 ((-Complex.I) • mixerHam N) ρ := by
  have h0 : 2 * (N : ℝ) * neighborDiffAvg f z₀ =
      ((compBasisState z₀ * secondDerivOpB f).trace).re := by
    rw [← dirDeriv_two_neg_I_mixerHam, dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu]
  rw [h0, dirDeriv_two_neg_I_mixerHam]
  have hdiff : ((compBasisState z₀ * secondDerivOpB f).trace).re -
      ((ρ * secondDerivOpB f).trace).re =
      -(((ρ - compBasisState z₀) * secondDerivOpB f).trace).re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]; ring
  have hle : -(((ρ - compBasisState z₀) * secondDerivOpB f).trace).re ≤
      Matrix.schattenNorm 1 (ρ - compBasisState z₀) * ‖secondDerivOpB f‖ :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
      (norm_trace_mul_le_schattenNorm_one_mul_l2OpNorm _ _))
  linarith
/-- Exact infimum of $\nabla_{-iB}^{(2)} F(|z_0\rangle\langle z_0| + \varepsilon K)$ over the
Hermitian Schatten-$1$ unit ball $\|K\|_1 \le 1$ for $\varepsilon \ge 0$. -/
theorem isLeast_dirDeriv_two_on_traceBall (f : BitString N → ℝ) (z₀ : BitString N)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsLeast
      {t : ℝ | ∃ K : Matrix (BitString N) (BitString N) ℂ,
        K.IsHermitian ∧ Matrix.schattenNorm 1 K ≤ 1 ∧
        t = dirDeriv f 2 ((-Complex.I) • mixerHam N) (compBasisState z₀ + (ε : ℂ) • K)}
      (2 * (N : ℝ) * neighborDiffAvg f z₀ - ε * ‖secondDerivOpB f‖) := by
  have hL := isLeast_re_trace_mul_hermitian_unitBall (secondDerivOpB_isHermitian f)
  have hexpand (K : Matrix (BitString N) (BitString N) ℂ) :
      dirDeriv f 2 ((-Complex.I) • mixerHam N) (compBasisState z₀ + (ε : ℂ) • K) =
        2 * (N : ℝ) * neighborDiffAvg f z₀ + ε * ((K * secondDerivOpB f).trace).re := by
    rw [dirDeriv_two_neg_I_mixerHam, Matrix.add_mul, Matrix.trace_add, Complex.add_re,
      ← dirDeriv_two_neg_I_mixerHam, dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨let ⟨K₀, hK₀H, hK₀1, hK₀eq⟩ := hL.1; ⟨K₀, hK₀H, hK₀1, by rw [hexpand, ← hK₀eq]; ring⟩,
    ?_⟩
  rintro _ ⟨K, hKH, hK1, rfl⟩
  linarith [mul_le_mul_of_nonneg_left (hL.2 ⟨K, hKH, hK1, rfl⟩) hε, hexpand K]
/-- Strict positivity of $\mu(z_0)$ forces $N > 0$, $\|F_2^B\|_\infty > 0$, and
$\|C\|_\infty > 0$. -/
theorem pos_of_neighborDiffAvg_pos {f : BitString N → ℝ} {z₀ : BitString N}
    (hμ : 0 < neighborDiffAvg f z₀) :
    0 < N ∧ 0 < ‖secondDerivOpB f‖ ∧ 0 < ‖phaseSep f‖ := by
  have hN : 0 < N := by
    by_contra h0; obtain rfl := Nat.eq_zero_of_not_pos h0; simp [neighborDiffAvg_def] at hμ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcurv : 0 < ((compBasisState z₀ * secondDerivOpB f).trace).re := by
    rw [← dirDeriv_two_neg_I_mixerHam, dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu]
    positivity
  have hF2 : 0 < ‖secondDerivOpB f‖ := by
    by_contra hle; simp [norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))] at hcurv
  have hC : 0 < ‖phaseSep f‖ := by
    have hbound := l2OpNorm_secondDerivOpB_le f
    by_contra hle; rw [le_antisymm (not_lt.mp hle) (norm_nonneg _), mul_zero] at hbound; linarith
  exact ⟨hN, hF2, hC⟩
/-- **Exact operator-norm valley radius bound**: if $\mu(z_0) > 0$ and
$\|\rho - |z_0\rangle\langle z_0|\|_1 < \frac{2 N \mu(z_0)}{\|F_2^B\|_\infty}$, then
$\nabla_{-iB}^{(2)} F(\rho) > 0$. -/
theorem dirDeriv_two_pos_of_schattenNorm_one_lt_exact {f : BitString N → ℝ} {z₀ : BitString N}
    (hμ : 0 < neighborDiffAvg f z₀) {ρ : Matrix (BitString N) (BitString N) ℂ}
    (hρ : Matrix.schattenNorm 1 (ρ - compBasisState z₀) <
      2 * (N : ℝ) * neighborDiffAvg f z₀ / ‖secondDerivOpB f‖) :
    0 < dirDeriv f 2 ((-Complex.I) • mixerHam N) ρ := by
  obtain ⟨_, hF2, _⟩ := pos_of_neighborDiffAvg_pos hμ
  linarith [(lt_div_iff₀ hF2).mp hρ, dirDeriv_two_ge_two_mul_N_mul_mu_sub f z₀ ρ]
/-- **Phase-separator norm valley radius bound**: if $\mu(z_0) > 0$ and
$\|\rho - |z_0\rangle\langle z_0|\|_1 < \frac{\mu(z_0)}{2 N \|C\|_\infty}$, then
$\nabla_{-iB}^{(2)} F(\rho) > 0$. -/
theorem dirDeriv_two_pos_of_schattenNorm_one_lt_normC {f : BitString N → ℝ} {z₀ : BitString N}
    (hμ : 0 < neighborDiffAvg f z₀) {ρ : Matrix (BitString N) (BitString N) ℂ}
    (hρ : Matrix.schattenNorm 1 (ρ - compBasisState z₀) <
      neighborDiffAvg f z₀ / (2 * (N : ℝ) * ‖phaseSep f‖)) :
    0 < dirDeriv f 2 ((-Complex.I) • mixerHam N) ρ := by
  obtain ⟨hN, hF2, hC⟩ := pos_of_neighborDiffAvg_pos hμ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine dirDeriv_two_pos_of_schattenNorm_one_lt_exact hμ (hρ.trans_le ?_)
  rw [div_le_div_iff₀ (by positivity) hF2]
  calc neighborDiffAvg f z₀ * ‖secondDerivOpB f‖
      ≤ neighborDiffAvg f z₀ * (4 * (N : ℝ) ^ 2 * ‖phaseSep f‖) :=
        mul_le_mul_of_nonneg_left (l2OpNorm_secondDerivOpB_le f) hμ.le
    _ = 2 * (N : ℝ) * neighborDiffAvg f z₀ * (2 * (N : ℝ) * ‖phaseSep f‖) := by ring
/-- The normalized neighbor-difference average $\tilde{\mu}(z_0) = \mu(z_0) / \|C\|_\infty$. -/
def normNeighborDiffAvg (f : BitString N → ℝ) (z₀ : BitString N) : ℝ :=
  neighborDiffAvg f z₀ / ‖phaseSep f‖
theorem normNeighborDiffAvg_def (f : BitString N → ℝ) (z₀ : BitString N) :
    normNeighborDiffAvg f z₀ = neighborDiffAvg f z₀ / ‖phaseSep f‖ := by rfl
/-- Explicit nearest-neighbor sum formula for $\tilde{\mu}(z_0)$. -/
theorem normNeighborDiffAvg_eq_sum (f : BitString N → ℝ) (z₀ : BitString N) :
    normNeighborDiffAvg f z₀ =
      ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist z₀ z = 1),
        (f z - f z₀) / ((N : ℝ) * ‖phaseSep f‖) := by
  rw [normNeighborDiffAvg_def, neighborDiffAvg_def, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ div_div _ _ _
/-- **Normalized valley radius bound**: if $\mu(z_0) > 0$ and
$\|\rho - |z_0\rangle\langle z_0|\|_1 < \frac{\tilde{\mu}(z_0)}{2 N}$, then
$\nabla_{-iB}^{(2)} F(\rho) > 0$. -/
theorem dirDeriv_two_pos_of_schattenNorm_one_lt_normMu {f : BitString N → ℝ} {z₀ : BitString N}
    (hμ : 0 < neighborDiffAvg f z₀) {ρ : Matrix (BitString N) (BitString N) ℂ}
    (hρ : Matrix.schattenNorm 1 (ρ - compBasisState z₀) <
      normNeighborDiffAvg f z₀ / (2 * (N : ℝ))) :
    0 < dirDeriv f 2 ((-Complex.I) • mixerHam N) ρ := by
  refine dirDeriv_two_pos_of_schattenNorm_one_lt_normC hμ ?_
  rwa [normNeighborDiffAvg_def, div_div, mul_comm ‖phaseSep f‖ (2 * (N : ℝ))] at hρ
/-- Under $f \mapsto a f + b$, the traceless phase separator $C$ scales by $a$. -/
theorem phaseSep_affine (f : BitString N → ℝ) (a b : ℝ) :
    phaseSep (fun z ↦ a * f z + b) = a • phaseSep f := by
  rw [phaseSep_eq_sub_mean, phaseSep_eq_sub_mean]
  have hsum : (∑ z : BitString N, (a * f z + b)) / (2 ^ N : ℝ) =
      a * ((∑ z : BitString N, f z) / (2 ^ N : ℝ)) + b := by
    have h2N : (2 ^ N : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      card_bitString, nsmul_eq_mul]; push_cast; field_simp [h2N]
  rw [hsum]; ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, objectiveHam_apply,
    Complex.real_smul, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs <;> push_cast <;> ring
/-- Under $f \mapsto a f + b$, $\mu(z_0)$ scales linearly by $a$. -/
theorem neighborDiffAvg_affine (f : BitString N → ℝ) (a b : ℝ) (z₀ : BitString N) :
    neighborDiffAvg (fun z ↦ a * f z + b) z₀ = a * neighborDiffAvg f z₀ := by
  rw [neighborDiffAvg_def, neighborDiffAvg_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Positive affine invariance: for $a > 0$, $\tilde{\mu}_{a f + b}(z_0) = \tilde{\mu}_f(z_0)$. -/
theorem normNeighborDiffAvg_affine (f : BitString N → ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ)
    (z₀ : BitString N) :
    normNeighborDiffAvg (fun z ↦ a * f z + b) z₀ = normNeighborDiffAvg f z₀ := by
  rw [normNeighborDiffAvg_def, normNeighborDiffAvg_def, neighborDiffAvg_affine, phaseSep_affine,
    norm_smul, Real.norm_of_nonneg ha.le, mul_div_mul_left _ _ ha.ne']

/-! ### $\mu$-$f$ Diagram, QUBO and Marked-State Examples, and Local Search -/

/-- The $\mu$-$f$ performance-indicator set $\Xi_f = \{(f(z), \mu(z)) : z \in \{0,1\}^N\}$. -/
def muFSet (f : BitString N → ℝ) : Set (ℝ × ℝ) := {(f z, neighborDiffAvg f z) | z : BitString N}
theorem muFSet_def (f : BitString N → ℝ) :
    muFSet f = {(f z, neighborDiffAvg f z) | z : BitString N} := by rfl
@[simp] theorem mem_muFSet_iff {f : BitString N → ℝ} {p : ℝ × ℝ} :
    p ∈ muFSet f ↔ ∃ z : BitString N, (f z, neighborDiffAvg f z) = p := by rfl
/-- The $\mu$-$f$ set $\Xi_f$ is finite and nonempty. -/
theorem muFSet_finite_and_nonempty (f : BitString N → ℝ) :
    (muFSet f).Finite ∧ (muFSet f).Nonempty :=
  ⟨Set.finite_range fun z : BitString N ↦ (f z, neighborDiffAvg f z),
    ⟨(f (fun _ ↦ false), neighborDiffAvg f (fun _ ↦ false)), fun _ ↦ false, rfl⟩⟩
/-- QUBO objective $f_M(z) = \sum_{i, j} z(i) M_{ij} z(j)$ with $z(i) \in \{0, 1\}$. -/
def quboObj (M : Matrix (Fin N) (Fin N) ℝ) (z : BitString N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, (if z i then (1 : ℝ) else 0) * M i j * (if z j then (1 : ℝ) else 0)
theorem quboObj_def (M : Matrix (Fin N) (Fin N) ℝ) (z : BitString N) : quboObj M z =
    ∑ i : Fin N, ∑ j : Fin N,
      (if z i then (1 : ℝ) else 0) * M i j * (if z j then (1 : ℝ) else 0) := by rfl
/-- Exact single-bit-flip increment of `quboObj M` at coordinate $k$. -/
theorem quboObj_bitFlip_sub (M : Matrix (Fin N) (Fin N) ℝ) (z : BitString N) (k : Fin N) :
    quboObj M (QuantumInformation.bitFlip k z) - quboObj M z =
      (if z k then (-1 : ℝ) else 1) *
        (M k k + ∑ j ∈ Finset.univ.erase k, (M k j + M j k) * (if z j then 1 else 0)) := by
  let b (w : BitString N) (i : Fin N) : ℝ := if w i then 1 else 0
  let z' := QuantumInformation.bitFlip k z
  have hb {j : Fin N} (hj : j ∈ Finset.univ.erase k) : b z' j = b z j := by
    dsimp [b, z']; rw [QuantumInformation.bitFlip_ne z (Finset.ne_of_mem_erase hj)]
  rw [quboObj_def, quboObj_def, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk : (∑ j : Fin N, b z' k * M k j * b z' j) - ∑ j : Fin N, b z k * M k j * b z j =
      (b z' k * M k k * b z' k - b z k * M k k * b z k) +
        ∑ j ∈ Finset.univ.erase k, (b z' k - b z k) * M k j * b z j := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [hb hj]; ring
  have hrest : ∑ i ∈ Finset.univ.erase k,
        ((∑ j : Fin N, b z' i * M i j * b z' j) - ∑ j : Fin N, b z i * M i j * b z j) =
      ∑ j ∈ Finset.univ.erase k, b z j * M j k * (b z' k - b z k) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hb hi]
    have h0 : ∑ j ∈ Finset.univ.erase k, (b z i * M i j * b z' j - b z i * M i j * b z j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hb hj, sub_self]
    rw [h0, add_zero]; ring
  change ((∑ j : Fin N, b z' k * M k j * b z' j) - ∑ j : Fin N, b z k * M k j * b z j) +
    ∑ i ∈ Finset.univ.erase k,
      ((∑ j : Fin N, b z' i * M i j * b z' j) - ∑ j : Fin N, b z i * M i j * b z j) = _
  rw [hk, hrest, add_assoc, ← Finset.sum_add_distrib]
  have hcomb : ∑ j ∈ Finset.univ.erase k,
        ((b z' k - b z k) * M k j * b z j + b z j * M j k * (b z' k - b z k)) =
      (b z' k - b z k) * ∑ j ∈ Finset.univ.erase k, (M k j + M j k) * b z j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomb]; dsimp only [b, z']; rw [QuantumInformation.bitFlip_same]
  cases z k <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.not_false] <;> ring
/-- Neighbor-difference average $\mu(z)$ for a QUBO objective `quboObj M`. -/
theorem neighborDiffAvg_quboObj (M : Matrix (Fin N) (Fin N) ℝ) (z : BitString N) :
    neighborDiffAvg (quboObj M) z =
      ∑ k : Fin N,
        ((if z k then (-1 : ℝ) else 1) *
          (M k k + ∑ j ∈ Finset.univ.erase k, (M k j + M j k) * (if z j then 1 else 0))) /
        (N : ℝ) := by
  rw [neighborDiffAvg_def, sum_hammingDist_one_eq_sum_bitFlip]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [quboObj_bitFlip_sub]
/-- Marked-item (Grover-type) objective taking value $-c$ at $z^*$ and $0$ elsewhere. -/
def markedObj (zStar : BitString N) (c : ℝ) (z : BitString N) : ℝ := if z = zStar then -c else 0
theorem markedObj_def (zStar : BitString N) (c : ℝ) (z : BitString N) :
    markedObj zStar c z = if z = zStar then -c else 0 := by rfl
@[simp, grind =] theorem markedObj_apply (zStar : BitString N) (c : ℝ) (z : BitString N) :
    markedObj zStar c z = if z = zStar then -c else 0 := by rfl
/-- At the marked string $z^*$ (for $N > 0$), $\mu(z^*) = c$. -/
theorem neighborDiffAvg_markedObj_self {N : ℕ} (hN : 0 < N) (zStar : BitString N) (c : ℝ) :
    neighborDiffAvg (markedObj zStar c) zStar = c := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [neighborDiffAvg_def]
  have hcongr : ∑ z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist zStar z = 1),
        (markedObj zStar c z - markedObj zStar c zStar) / (N : ℝ) =
      ∑ _z ∈ Finset.univ.filter (fun z : BitString N ↦ hammingDist zStar z = 1), c / (N : ℝ) :=
    Finset.sum_congr rfl fun z hz ↦ by
      have hne : z ≠ zStar := fun hEq ↦ by simp [hEq] at hz
      simp [markedObj_apply, hne]
  rw [hcongr, Finset.sum_const, card_hammingDist_one, nsmul_eq_mul, mul_div_cancel₀ _ hNR]
/-- At any Hamming-distance-$1$ neighbor $z$ of $z^*$, $\mu(z) = -c / N$. -/
theorem neighborDiffAvg_markedObj_adj {zStar z : BitString N}
    (hadj : hammingDist z zStar = 1) (c : ℝ) :
    neighborDiffAvg (markedObj zStar c) z = -c / (N : ℝ) := by
  have hzne : z ≠ zStar := fun hEq ↦ by simp [hEq] at hadj
  rw [neighborDiffAvg_def, Finset.sum_eq_single zStar]
  · simp [markedObj_apply, hzne]
  · intro w _ hwne; simp [markedObj_apply, hzne, hwne]
  · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ zStar, hadj⟩)).elim
/-- At every bit string $z$ at Hamming distance at least $2$ from $z^*$, $\mu(z) = 0$. -/
theorem neighborDiffAvg_markedObj_far {zStar z : BitString N}
    (hfar : 2 ≤ hammingDist z zStar) (c : ℝ) :
    neighborDiffAvg (markedObj zStar c) z = 0 := by
  have hzne : z ≠ zStar := fun hEq ↦ by simp [hEq] at hfar
  rw [neighborDiffAvg_def]; refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hw1 : hammingDist z w = 1 := (Finset.mem_filter.mp hw).2
  have hwne : w ≠ zStar := by rintro rfl; omega
  simp [markedObj_apply, hzne, hwne]
/-- For the marked-item objective with $N > 0$ and $c > 0$, $\mu(z) > 0 \iff z = z^*$. -/
theorem neighborDiffAvg_markedObj_pos_iff {N : ℕ} (hN : 0 < N) (zStar : BitString N)
    {c : ℝ} (hc : 0 < c) (z : BitString N) :
    0 < neighborDiffAvg (markedObj zStar c) z ↔ z = zStar := by
  rcases eq_or_ne z zStar with rfl | hne
  · simp only [iff_true, neighborDiffAvg_markedObj_self hN z c]; exact hc
  · simp only [hne, iff_false, not_lt]
    have hd0 : hammingDist z zStar ≠ 0 := hammingDist_ne_zero.mpr hne
    rcases eq_or_ne (hammingDist z zStar) 1 with hadj | hnot1
    · rw [neighborDiffAvg_markedObj_adj hadj]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg N)
    · rw [neighborDiffAvg_markedObj_far (by omega : 2 ≤ hammingDist z zStar)]

end DerivOps

section LocalSearch
variable {N : ℕ}

/-- Active index $i^* \in \mathrm{argmin}_i F(U_i \rho U_i^*)$ selected by a local search step. -/
def localSearchIndex (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) : Fin (m + 1) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (m + 1) ↦ objectiveFun f (stateAction (U i) ρ))).choose
private lemma localSearchIndex_spec (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin (m + 1) ↦ objectiveFun f (stateAction (U i) ρ)) =
      objectiveFun f (stateAction (U (localSearchIndex f U ρ)) ρ) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin (m + 1) ↦ objectiveFun f (stateAction (U i) ρ))).choose_spec.2
/-- One step $\rho \mapsto U_{i^*} \rho U_{i^*}^*$ of the state-space local search routine. -/
def localSearchStep (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) : Matrix (BitString N) (BitString N) ℂ :=
  stateAction (U (localSearchIndex f U ρ)) ρ
theorem localSearchStep_def (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) :
    localSearchStep f U ρ = stateAction (U (localSearchIndex f U ρ)) ρ := by rfl
/-- One local search step preserves the density-matrix property. -/
theorem localSearchStep_isDensityMatrix (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    (localSearchStep f U ρ).IsDensityMatrix := stateAction_isDensityMatrix _ hρ
/-- When every candidate gate belongs to $G(B, C)$, `localSearchStep` preserves $\Omega$. -/
theorem localSearchStep_mem_accessibleStates {f : BitString N → ℝ} {m : ℕ}
    {U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ}
    (hU : ∀ i : Fin (m + 1), U i ∈ asymptoticGroup f)
    {Ψ₀ ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ ∈ accessibleStates f Ψ₀) :
    localSearchStep f U ρ ∈ accessibleStates f Ψ₀ := stateAction_mem_accessibleStates (hU _) hρ
/-- Optimality of `localSearchStep` among all candidate states $\tau_i = U_i \rho U_i^*$. -/
theorem objectiveFun_localSearchStep_le (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (ρ : Matrix (BitString N) (BitString N) ℂ) (i : Fin (m + 1)) :
    objectiveFun f (localSearchStep f U ρ) ≤ objectiveFun f (stateAction (U i) ρ) := by
  rw [localSearchStep_def, ← localSearchIndex_spec]
  exact Finset.inf'_le _ (Finset.mem_univ i)
/-- Monotone descent when $1$ belongs to the candidate unitary family. -/
theorem objectiveFun_localSearchStep_le_self (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (h1 : ∃ i : Fin (m + 1), U i = 1) (ρ : Matrix (BitString N) (BitString N) ℂ) :
    objectiveFun f (localSearchStep f U ρ) ≤ objectiveFun f ρ := by
  obtain ⟨i, hi⟩ := h1; simpa [hi] using objectiveFun_localSearchStep_le f U ρ i
/-- Iterating `localSearchStep` yields a nonincreasing objective sequence when $1$ is included. -/
theorem antitone_objectiveFun_iterate_localSearchStep (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    (h1 : ∃ i : Fin (m + 1), U i = 1) (ρ : Matrix (BitString N) (BitString N) ℂ) :
    Antitone (fun p : ℕ ↦ objectiveFun f ((localSearchStep f U)^[p] ρ)) :=
  antitone_nat_of_succ_le fun p ↦ by
    rw [Function.iterate_succ_apply']; exact objectiveFun_localSearchStep_le_self f U h1 _
private lemma schattenNorm_one_of_isDensityMatrix
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.schattenNorm 1 ρ = 1 := by
  rw [Matrix.schattenNorm_eq_re_trace_rpow, Matrix.abs_of_posSemidef hρ.posSemidef,
    CFC.rpow_one _ hρ.posSemidef.nonneg, hρ.re_trace, div_one, Real.one_rpow]
private lemma schattenNorm_one_mul_le_left (X Y : Matrix (BitString N) (BitString N) ℂ) :
    Matrix.schattenNorm 1 (X * Y) ≤ ‖X‖ * Matrix.schattenNorm 1 Y := by
  rw [Matrix.schattenNorm_one, Matrix.schattenNorm_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [show (X * Y).toEuclideanLin = X.toEuclideanLin ∘ₗ Y.toEuclideanLin from
    Matrix.toLpLin_mul_same (p := 2) X Y]
  exact LinearMap.singularValues_le_mul_of_norm_apply_le
    (fun v ↦ Matrix.l2_opNorm_mulVec X (Y.toEuclideanLin v)) i
private lemma schattenNorm_one_mul_le_right (X Y : Matrix (BitString N) (BitString N) ℂ) :
    Matrix.schattenNorm 1 (X * Y) ≤ Matrix.schattenNorm 1 X * ‖Y‖ := by
  rw [← Matrix.schattenNorm_conjTranspose zero_lt_one (X * Y), Matrix.conjTranspose_mul]
  refine (schattenNorm_one_mul_le_left Yᴴ Xᴴ).trans_eq ?_
  rw [Matrix.schattenNorm_conjTranspose zero_lt_one, ← Matrix.star_eq_conjTranspose, norm_star,
    mul_comm]
/-- **Trace-norm step-size bound**: $\|U \rho U^* - \rho\|_1 \le 2 \|U - \mathbf{1}\|_\infty$. -/
theorem schattenNorm_one_stateAction_sub_le (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.schattenNorm 1 (stateAction U ρ - ρ) ≤
      2 * ‖(U : Matrix (BitString N) (BitString N) ℂ) - 1‖ := by
  let W : Matrix (BitString N) (BitString N) ℂ := U
  let Wstar : Matrix.unitaryGroup (BitString N) ℂ :=
    star ⟨W, Matrix.specialUnitaryGroup_le_unitaryGroup U.2⟩
  have htel : stateAction U ρ - ρ =
      ((W - 1) * ρ) * (Wstar : Matrix (BitString N) (BitString N) ℂ) + ρ * (W - 1)ᴴ := by
    have hWstar : (Wstar : Matrix (BitString N) (BitString N) ℂ) = Wᴴ := rfl
    rw [stateAction_def, hWstar, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [htel]
  refine (Matrix.schattenNorm_add_le le_rfl _ _).trans ?_
  rw [Matrix.schattenNorm_mul_unitary]
  refine (add_le_add (schattenNorm_one_mul_le_left _ _)
    (schattenNorm_one_mul_le_right _ _)).trans_eq ?_
  rw [schattenNorm_one_of_isDensityMatrix hρ, ← Matrix.star_eq_conjTranspose, norm_star]; ring
/-- **Operator-norm step-size bound**: $\|U \rho U^* - \rho\|_\infty \le
2 \|U - \mathbf{1}\|_\infty$. -/
theorem l2OpNorm_stateAction_sub_le (U : Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖stateAction U ρ - ρ‖ ≤ 2 * ‖(U : Matrix (BitString N) (BitString N) ℂ) - 1‖ :=
  (Matrix.l2_opNorm_le_schattenNorm zero_lt_one _).trans
    (schattenNorm_one_stateAction_sub_le U hρ)
/-- Uniform Schatten-$1$ step-size bound for `localSearchStep`. -/
theorem schattenNorm_one_localSearchStep_sub_le (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    Matrix.schattenNorm 1 (localSearchStep f U ρ - ρ) ≤
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (m + 1) ↦ ‖(U i : Matrix (BitString N) (BitString N) ℂ) - 1‖) := by
  rw [localSearchStep_def]; refine (schattenNorm_one_stateAction_sub_le _ hρ).trans ?_
  exact mul_le_mul_of_nonneg_left (Finset.le_sup'
    (fun i : Fin (m + 1) ↦ ‖(U i : Matrix (BitString N) (BitString N) ℂ) - 1‖)
    (Finset.mem_univ _)) zero_le_two
/-- Uniform operator-norm step-size bound for `localSearchStep`. -/
theorem l2OpNorm_localSearchStep_sub_le (f : BitString N → ℝ) {m : ℕ}
    (U : Fin (m + 1) → Matrix.specialUnitaryGroup (BitString N) ℂ)
    {ρ : Matrix (BitString N) (BitString N) ℂ} (hρ : ρ.IsDensityMatrix) :
    ‖localSearchStep f U ρ - ρ‖ ≤
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (m + 1) ↦ ‖(U i : Matrix (BitString N) (BitString N) ℂ) - 1‖) :=
  (Matrix.l2_opNorm_le_schattenNorm zero_lt_one _).trans
    (schattenNorm_one_localSearchStep_sub_le f U hρ)

end LocalSearch

/-! ### Counterexamples for Compiled-Source Discrepancies -/

section ErrataCounterexamples

/-- Subtracting the unnormalized trace $\mathrm{tr}(H)\mathbf{1}$ leaves residual trace
$(1 - 2^N)\,\mathrm{tr}(H)$. -/
theorem trace_objectiveHam_sub_trace_smul_one {N : ℕ} (f : BitString N → ℝ) :
    (objectiveHam f -
        (objectiveHam f).trace • (1 : Matrix (BitString N) (BitString N) ℂ)).trace =
      (1 - (2 ^ N : ℂ)) * (objectiveHam f).trace := by
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, card_bitString, smul_eq_mul]
  push_cast; ring
/-- **Erratum 1 counterexample**: on $N = 1$ qubit with $f(z) = 1_{z(0) = \mathrm{true}}$, the
unnormalized $C_{\mathrm{raw}} = H - \mathrm{tr}(H)\mathbf{1}$ fails to lie in $-i\mathfrak{su}$
and $\exp(-i C_{\mathrm{raw}}) \notin \mathrm{SU}(2^1)$. -/
theorem erratum_unnormalized_phaseSep_not_mem_su :
    let f : BitString 1 → ℝ := fun z ↦ if z 0 then 1 else 0
    Complex.I • (objectiveHam f -
        (objectiveHam f).trace • (1 : Matrix (BitString 1) (BitString 1) ℂ)) ∉
      LieAlgebra.Unitary.su (BitString 1) ∧
    NormedSpace.exp ((-Complex.I) • (objectiveHam f -
        (objectiveHam f).trace • (1 : Matrix (BitString 1) (BitString 1) ℂ))) ∉
      Matrix.specialUnitaryGroup (BitString 1) ℂ := by
  intro f
  let C : Matrix (BitString 1) (BitString 1) ℂ :=
    objectiveHam f - (objectiveHam f).trace • (1 : Matrix (BitString 1) (BitString 1) ℂ)
  have htrH : (objectiveHam f).trace = 1 := by
    rw [objectiveHam_def, Matrix.trace_diagonal,
      ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp (fun z : BitString 1 ↦ (f z : ℂ))]
    simp [f]
  have htrC : C.trace = -1 := by
    dsimp only [C]; rw [trace_objectiveHam_sub_trace_smul_one, htrH]; norm_num
  refine ⟨fun hmem ↦ ?_, fun hSU ↦ ?_⟩
  · have h0 := (LieAlgebra.Unitary.mem_su.mp hmem).2
    rw [Matrix.trace_smul, htrC, smul_eq_mul] at h0
    exact Complex.I_ne_zero (by linear_combination -h0)
  · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp hSU).2
    rw [Matrix.det_exp, Matrix.trace_smul, htrC, smul_eq_mul, neg_mul_neg, mul_one,
      ← Complex.exp_eq_exp_ℂ] at hdet
    obtain ⟨n, hn⟩ := (Complex.exp_eq_one_iff_of_im_nonneg (by simp)).mp hdet
    have him : (1 : ℝ) = (n : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.im hn
    rcases eq_or_ne n 0 with rfl | hn0
    · norm_num at him
    · nlinarith [Real.pi_gt_three, Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hn0)]
/-- **Erratum 2 counterexample**: on $N = 1$ qubit with $f(z) = 1_{z(0) = \mathrm{true}}$ and
$z_0 = 0$, $\nabla_{-iB}^{(2)} F(|z_0\rangle\langle z_0|) = 2$ while
$-2\,\mathrm{Re}\,\mathrm{tr}(|z_0\rangle\langle z_0| [B, [B, H]]) = 4 \ne 2$. -/
theorem erratum_secondDeriv_factor_two_counterexample :
    let f : BitString 1 → ℝ := fun z ↦ if z 0 then 1 else 0
    let z₀ : BitString 1 := fun _ ↦ false
    let D : Matrix (BitString 1) (BitString 1) ℂ :=
      mixerHam 1 * (mixerHam 1 * objectiveHam f - objectiveHam f * mixerHam 1) -
        (mixerHam 1 * objectiveHam f - objectiveHam f * mixerHam 1) * mixerHam 1
    dirDeriv f 2 ((-Complex.I) • mixerHam 1) (compBasisState z₀) = 2 ∧
      ((-2 : ℂ) * (compBasisState z₀ * D).trace).re = 4 ∧
      dirDeriv f 2 ((-Complex.I) • mixerHam 1) (compBasisState z₀) ≠
        ((-2 : ℂ) * (compBasisState z₀ * D).trace).re := by
  intro f z₀ D
  have hcurv : dirDeriv f 2 ((-Complex.I) • mixerHam 1) (compBasisState z₀) = 2 := by
    rw [dirDeriv_two_compBasisState, sum_hammingDist_one_eq_sum_bitFlip, Fin.sum_univ_one]
    simp [f, z₀, QuantumInformation.bitFlip_same]
  have hraw : ((-2 : ℂ) * (compBasisState z₀ * D).trace).re = 4 := by
    have hD : D = -secondDerivOpB f := by rw [secondDerivOpB_def, neg_neg]
    have htr : (-2 : ℂ) * (compBasisState z₀ * D).trace =
        (2 : ℂ) * (compBasisState z₀ * secondDerivOpB f).trace := by
      rw [hD, Matrix.mul_neg, Matrix.trace_neg]; ring
    rw [htr, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
      ← dirDeriv_two_neg_I_mixerHam, hcurv]; norm_num
  exact ⟨hcurv, hraw, by rw [hcurv, hraw]; norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2210_12406

end
