module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Biesner, Thore Gerlach, Christian
   Bauckhage, Bernd Kliem, Rafet Sifa, "Solving Subset Sum Problems using Quantum Inspired
   Optimization Algorithms with Applications in Auditing and Financial Data Analysis",
   arXiv:2211.02653 (v1), https://arxiv.org/abs/2211.02653. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.HopfieldConvergence
public import Papers.arxiv_2211_02653.QuboReduction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hopfield Subset-Sum Encoding, Discrepancy Witnesses, and Steepest-Descent Solvers

Formalizes under standard Lean axioms the Hopfield-network reduction of Ising, QUBO, and subset
sum optimization problems, the non-hollowness and Algorithms 1–2 discrepancy counterexamples with
their sharp hollowed repair, and the batch and sequential steepest-descent subset-sum solvers from
Section 2.1 and Algorithms 1–2 of David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem,
and Rafet Sifa, *"Solving Subset Sum Problems using Quantum Inspired Optimization Algorithms with
Applications in Auditing and Financial Data Analysis"* (`arXiv:2211.02653v1`,
`paper_doceng.tex`).

## Main declarations

- **Ising, QUBO, and rank-one subset-sum Hopfield encodings**:
  `energy_isingHopfieldNet`, `isGlobalMin_isingHopfieldNet_iff`,
  `isSymmetric_isingHopfieldNet`, `isHollow_isingHopfieldNet`, `quboHopfieldNet_weights`,
  `quboHopfieldNet_threshold`, `isSymmetric_quboHopfieldNet`, `isGlobalMin_quboHopfieldNet_iff`,
  `rawSubsetSumHopfieldNet_weights_apply`, `rawSubsetSumHopfieldNet_threshold_eq`,
  `rawSubsetSumHopfieldNet_threshold_apply`, `isSymmetric_rawSubsetSumHopfieldNet`,
  `localField_rawSubsetSumHopfieldNet`, `energy_rawSubsetSumHopfieldNet_eq_isingObj`,
  `subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground`, `rawSubsetSumHopfieldNet_energy_ge_ground`,
  `rawSubsetSumHopfieldNet_energy_eq_ground_iff`, `isGlobalMin_rawSubsetSumHopfieldNet_iff`,
  `isGlobalMin_rawSubsetSumHopfieldNet_iff_bipolarSupport`.
- **Non-hollowness discrepancy witness and hollowed well-formed Hopfield subset-sum network**:
  `isHollow_rawSubsetSumHopfieldNet_iff`, `rawSubsetSumHopfieldNet_energy_increase_counterexample`,
  `subsetSumHopfieldNet_threshold_eq_raw`, `subsetSumHopfieldNet_weights_eq`,
  `subsetSumHopfieldNet_weights_apply`, `isWellFormed_subsetSumHopfieldNet`,
  `localField_subsetSumHopfieldNet`, `energy_subsetSumHopfieldNet_eq_raw_sub`,
  `subsetSumSqErr_eq_hopfieldEnergy_sub_ground`, `subsetSumHopfieldNet_energy_ge_ground`,
  `subsetSumHopfieldNet_energy_eq_ground_iff`, `isGlobalMin_subsetSumHopfieldNet_iff`,
  `subsetSumHopfieldNet_lyapunov_and_globalMin`.
- **Non-solution local minima of subset-sum Hopfield networks**:
  `subsetSumHopfieldNet_nonSolution_localMin_witness`.
- **Algorithmic discrepancy counterexamples and steepest-descent Hopfield solvers**:
  `subsetSumGroundEnergy_eq_zero_iff`, `algo1Line454Energy_rawSubsetSumHopfieldNet`,
  `algo1_zero_energy_false_positive_and_false_negative`, `algo1_argmin_grad_stalls_counterexample`,
  `hopfieldBatchSolve`, `hopfieldBatchSolve_def`, `hopfieldBatchSolve_sound`,
  `hopfieldBatchSolve_some_iff`, `hopfieldBatchSolve_complete_of_globalMin_init`,
  `hopfieldSeqSolve`, `hopfieldSeqSolve_def`, `hopfieldSeqSolve_sound`,
  `hopfieldSeqSolve_complete_of_globalMin_init`.

## Source correspondence

Corresponds to `paper_doceng.tex` (`arXiv:2211.02653v1`):

- Section 2.1 (eqs. (12)–(13), lines 542–556): Ising-to-Hopfield and QUBO-to-Hopfield parameter
  maps `W = -2 Q = -(1 / 2) P` and `θ = q = (1 / 2)(P 1 - p)`, equivalence between Hopfield
  global minima and subset-sum solutions on feasible instances, and existence of non-solution
  local minima under random initialization.
- Section 2.1 Algorithm 1 (, lines 562–590) and Algorithm 2
  (, lines 593–627): sequential and multi-batch multi-restart
  single-neuron gradient-descent Hopfield solvers returning active subset indices `{i | s_i = 1}`
  upon reaching minimal Hopfield energy.

## Formalization notes

Four compiled-source discrepancies in Section 2.1 and Algorithms 1–2 of `arXiv:2211.02653v1` are
documented with concrete integer
subset-sum counterexamples and repaired formulations:

1. **Feasibility hypothesis on global-minimum subset-sum equivalences (Section 2.1, lines
   546–553)**: Identifying exact subset-sum solutions with global Hopfield energy minima over
   `{-1, 1}^n` (`isGlobalMin_rawSubsetSumHopfieldNet_iff`, `isGlobalMin_subsetSumHopfieldNet_iff`)
   requires the instance `(x, T)` to be feasible (`hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀`),
   since `{-1, 1}^n` is finite and nonempty so global minima always exist even on infeasible
   instances (`infeasible_subsetSumSqErr_fin_two_witness` in `QuboReduction.lean`). By contrast,
   testing equality with `subsetSumGroundEnergy` or `hollowSubsetSumGroundEnergy` characterizes
   exact solutions unconditionally (`rawSubsetSumHopfieldNet_energy_eq_ground_iff`,
   `subsetSumHopfieldNet_energy_eq_ground_iff`).
2. **Non-hollow outer-product weight matrix (eqs. (12)–(13), lines 523–524, 548, 568, 599)**:
   Section 2.1 notes that single-neuron updates never increase Hopfield energy when `W` is
   symmetric and hollow, yet eqs. (12)–(13) and Algorithms 1–2 set `W = -(1 / 2) x xᵀ`, which is
   hollow iff `x = 0` (`isHollow_rawSubsetSumHopfieldNet_iff`). On `x = ![6, 4, 3]`, `T = 6`, a
   single-neuron update on `rawSubsetSumHopfieldNet` strictly increases `E(s)` and enters a
   2-cycle (`rawSubsetSumHopfieldNet_energy_increase_counterexample`). Zeroing the diagonal via
   `subsetSumHopfieldNet` preserves `θ` identically, shifts `E(s)` on `{-1, 1}^n` by
   `-(1 / 4) ∑_i x_i^2`, and restores both Lyapunov descent and global-minimum equivalence
   (`subsetSumHopfieldNet_lyapunov_and_globalMin`).
3. **Zero-energy stopping criterion under both eq. (10) and line 613 (Algorithms 1–2 lines 580,
   613, 616)**: Algorithms 1–2 check `E(s) = 0` (`E_j = 0`) for minimal Hopfield energy, while
   Algorithm 2 line 613 writes `-sᵀ W s + θᵀ s` (`algo1Line454Energy`), omitting the `1 / 2` factor
   of eq. (10). On `x = ![3, 2, 1]`, `T = 1` (unique solution `s* = ![-1, -1, 1]`,
   `subsetSumGroundEnergy = -4`), eq. (10)'s `net.energy` rejects `s*` (`E = -4 ≠ 0`) and accepts
   the non-solution `![1, -1, -1]` (`E = 0`), while `algo1Line454Energy` also accepts
   `![1, -1, -1]` (`0`) and attains `-2 < 0` on the non-solution `![-1, 1, -1]`
   (`algo1_zero_energy_false_positive_and_false_negative`). Testing
   `E(s) = hollowSubsetSumGroundEnergy` characterizes exact solutions unconditionally.
4. **Gradient coordinate selection `argmin_i ∇E_i` (Algorithm 1 line 576, Algorithm 2 line 609)**:
   On `x = ![10, 4, 3]`, `T = 10` at `s = ![1, 1, -1]` (sum `14 ≠ 10`), selecting the unique
   coordinate minimizer of `∇E` stalls with `updateNeuron s i = s` on **both**
   `rawSubsetSumHopfieldNet` (`∇E = ![40, 16, 12]`, unique minimizer `i = 2` with `s_2 = -1`
   already) and `subsetSumHopfieldNet` (`∇E = ![-10, 8, 33 / 2]`, unique minimizer `i = 0` with
   `s_0 = 1` already), whereas updating `i = 1` transitions in one flip to the global minimum
   `![1, -1, -1]` (`algo1_argmin_grad_stalls_counterexample`). Minimizing
   `HopfieldNet.neuronEnergyDrop` over state-changing neurons (`HopfieldNet.steepestStep`)
   guarantees finite-step convergence.
-/

public section

namespace Papers.arxiv_2211_02653

open scoped Matrix
open PaperLib NeuralNetwork Optimization.Qubo

/-! ### Ising, QUBO, and rank-one subset-sum Hopfield network encodings -/

section HopfieldEncodings

/-- The Hopfield energy of `isingHopfieldNet Q q` agrees identically with `isingObj Q q` on all
vectors `s : ι → ℝ`. -/
theorem energy_isingHopfieldNet {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (q s : ι → ℝ) :
    (isingHopfieldNet Q q).energy s = isingObj Q q s := by
  rw [HopfieldNet.energy_apply, isingObj_apply, isingHopfieldNet_weights,
    isingHopfieldNet_threshold, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- Global energy minima of `isingHopfieldNet Q q` coincide with global Ising minimizers
`IsIsingMinSol Q q`. -/
theorem isGlobalMin_isingHopfieldNet_iff {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ)
    (q s : ι → ℝ) :
    (isingHopfieldNet Q q).IsGlobalMin s ↔ IsIsingMinSol Q q s := by
  simp only [HopfieldNet.isGlobalMin_iff, isIsingMinSol_iff, energy_isingHopfieldNet]

/-- Symmetry of `isingHopfieldNet Q q` when `Q` is symmetric. -/
theorem isSymmetric_isingHopfieldNet {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (q : ι → ℝ) :
    (isingHopfieldNet Q q).IsSymmetric := by
  rw [HopfieldNet.isSymmetric_iff, isingHopfieldNet_weights]
  exact hQ.smul (-2 : ℝ)

/-- Hollowness of `isingHopfieldNet Q q` when `Q` is hollow. -/
theorem isHollow_isingHopfieldNet {ι : Type*} {Q : Matrix ι ι ℝ} (hQ : IsHollowMat Q)
    (q : ι → ℝ) : (isingHopfieldNet Q q).IsHollow := by
  rw [HopfieldNet.isHollow_iff]
  intro i
  simp [isingHopfieldNet_weights, (isHollowMat_iff Q).mp hQ i]

/-- Closed-form weight matrix `(quboHopfieldNet P p).weights = -(1 / 2) • P`. -/
@[simp, grind =] theorem quboHopfieldNet_weights {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (p : ι → ℝ) :
    (quboHopfieldNet P p).weights = (-(1 / 2 : ℝ)) • P := by
  ext i j
  simp only [quboHopfieldNet_def, isingHopfieldNet_weights, Matrix.smul_apply,
    quboToIsingMat_apply, smul_eq_mul]
  ring

/-- Closed-form threshold vector `(quboHopfieldNet P p).threshold = (1 / 2) • (P *ᵥ 1 - p)`. -/
@[simp, grind =] theorem quboHopfieldNet_threshold {ι : Type*} [Fintype ι]
    (P : Matrix ι ι ℝ) (p : ι → ℝ) :
    (quboHopfieldNet P p).threshold = (1 / 2 : ℝ) • (P *ᵥ 1 - p) := by
  rw [quboHopfieldNet_def, isingHopfieldNet_threshold, quboToIsingVec_def]

/-- `quboHopfieldNet P p` is symmetric whenever `P` is symmetric. -/
theorem isSymmetric_quboHopfieldNet {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (p : ι → ℝ) : (quboHopfieldNet P p).IsSymmetric := by
  rw [HopfieldNet.isSymmetric_iff, quboHopfieldNet_weights]
  exact hP.smul (-(1 / 2 : ℝ))

/-- For any symmetric QUBO matrix `P`, global minima of `quboHopfieldNet P p` over `{-1, 1}^ι`
coincide with global QUBO minimizers of `(P, -p, 0)` under `bipolarToBinary`. -/
theorem isGlobalMin_quboHopfieldNet_iff {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.IsSymm) (p s : ι → ℝ) :
    (quboHopfieldNet P p).IsGlobalMin s ↔
      Optimization.Qubo.IsQUBOMinSol P (-p) 0 (bipolarToBinary s) := by
  rw [quboHopfieldNet_def, isGlobalMin_isingHopfieldNet_iff, isIsingMinSol_quboToIsing_iff hP]

/-- Entrywise weight formula for `rawSubsetSumHopfieldNet`. -/
@[simp, grind =] theorem rawSubsetSumHopfieldNet_weights_apply {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) (i j : ι) :
    (rawSubsetSumHopfieldNet x T).weights i j = -(1 / 2 : ℝ) * (x i * x j) := by
  simp [rawSubsetSumHopfieldNet_def]

/-- Threshold vector identity for `rawSubsetSumHopfieldNet`. -/
@[simp, grind =] theorem rawSubsetSumHopfieldNet_threshold_eq {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (T : ℝ) :
    (rawSubsetSumHopfieldNet x T).threshold = subsetSumIsingVec x T := by
  rw [rawSubsetSumHopfieldNet_def, quboHopfieldNet_def, isingHopfieldNet_threshold,
    subsetSumIsingVec_def]

/-- Closed-form threshold coordinate `(rawSubsetSumHopfieldNet x T).threshold i =
((1 / 2) * (∑ j, x j) - T) * x i`. -/
theorem rawSubsetSumHopfieldNet_threshold_apply {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (i : ι) :
    (rawSubsetSumHopfieldNet x T).threshold i = ((1 / 2 : ℝ) * (∑ j, x j) - T) * x i := by
  rw [rawSubsetSumHopfieldNet_threshold_eq, subsetSumIsingVec_eq, Pi.smul_apply, smul_eq_mul]

/-- `rawSubsetSumHopfieldNet x T` always has a symmetric weight matrix. -/
theorem isSymmetric_rawSubsetSumHopfieldNet {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    (rawSubsetSumHopfieldNet x T).IsSymmetric :=
  isSymmetric_quboHopfieldNet (isSymm_subsetSumQuboMat x) (subsetSumQuboVec x T)

/-- Exact local-field formula for `rawSubsetSumHopfieldNet`: at neuron `i`, the synaptic local field
equals `-x i * (x ⬝ᵥ bipolarToBinary s - T)`. -/
theorem localField_rawSubsetSumHopfieldNet {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) (i : ι) :
    (rawSubsetSumHopfieldNet x T).localField s i = -x i * (x ⬝ᵥ bipolarToBinary s - T) := by
  rw [HopfieldNet.localField_eq_sum, rawSubsetSumHopfieldNet_threshold_apply]
  have hsum : ∑ j, (rawSubsetSumHopfieldNet x T).weights i j * s j =
      -(1 / 2 : ℝ) * x i * (x ⬝ᵥ s) := by
    simp only [rawSubsetSumHopfieldNet_weights_apply, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbin : x ⬝ᵥ bipolarToBinary s = (1 / 2 : ℝ) * (x ⬝ᵥ s + ∑ j, x j) := by
    simp only [dotProduct, bipolarToBinary_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hbin]
  ring

/-- The energy of `rawSubsetSumHopfieldNet x T` equals `isingObj (subsetSumIsingMat x)
(subsetSumIsingVec x T)`. -/
theorem energy_rawSubsetSumHopfieldNet_eq_isingObj {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) :
    (rawSubsetSumHopfieldNet x T).energy s =
      isingObj (subsetSumIsingMat x) (subsetSumIsingVec x T) s := by
  rw [rawSubsetSumHopfieldNet_def, quboHopfieldNet_def, energy_isingHopfieldNet,
    subsetSumIsingMat_def, subsetSumIsingVec_def]

/-- Exact squared-error identity: `(x ⬝ᵥ bipolarToBinary s - T)^2` equals the Hopfield energy of
`rawSubsetSumHopfieldNet x T` minus `subsetSumGroundEnergy x T`. -/
theorem subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (T : ℝ) (s : ι → ℝ) :
    subsetSumSqErr x T (bipolarToBinary s) =
      (rawSubsetSumHopfieldNet x T).energy s - subsetSumGroundEnergy x T := by
  rw [subsetSumSqErr_bipolarToBinary_eq_isingObj, energy_rawSubsetSumHopfieldNet_eq_isingObj,
    subsetSumGroundEnergy_def]
  ring

/-- Universal energy lower bound for `rawSubsetSumHopfieldNet x T` over all real vectors
`s : ι → ℝ`. -/
theorem rawSubsetSumHopfieldNet_energy_ge_ground {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) :
    subsetSumGroundEnergy x T ≤ (rawSubsetSumHopfieldNet x T).energy s := by
  linarith [subsetSumSqErr_nonneg x T (bipolarToBinary s),
    subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground x T s]

/-- `(rawSubsetSumHopfieldNet x T).energy s` attains `subsetSumGroundEnergy x T` if and only if
`x ⬝ᵥ bipolarToBinary s = T`. -/
theorem rawSubsetSumHopfieldNet_energy_eq_ground_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) :
    (rawSubsetSumHopfieldNet x T).energy s = subsetSumGroundEnergy x T ↔
      x ⬝ᵥ bipolarToBinary s = T := by
  rw [← subsetSumSqErr_eq_zero_iff, subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground]
  constructor <;> intro h <;> linarith

/-- **Global-Minimum Subset-Sum Encoding Theorem**: when the subset-sum instance `(x, T)` is
feasible, global energy minima of `rawSubsetSumHopfieldNet x T` over `{-1, 1}^ι` coincide with
bipolar spin vectors whose binary image `bipolarToBinary s` solves `IsBinarySubsetSumSol x T`. -/
theorem isGlobalMin_rawSubsetSumHopfieldNet_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ}
    (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (s : ι → ℝ) :
    (rawSubsetSumHopfieldNet x T).IsGlobalMin s ↔
      IsBinarySubsetSumSol x T (bipolarToBinary s) := by
  rw [rawSubsetSumHopfieldNet_def, isGlobalMin_quboHopfieldNet_iff (isSymm_subsetSumQuboMat x),
    isQUBOMinSol_subsetSum_iff_isBinarySubsetSumSol hfeas]

/-- Active-spin support formulation of `isGlobalMin_rawSubsetSumHopfieldNet_iff`: under feasibility,
`s` is a global minimum of `rawSubsetSumHopfieldNet x T` iff `s ∈ {-1, 1}^ι` and the entries of `x`
over `bipolarSupport s` sum to `T`. -/
theorem isGlobalMin_rawSubsetSumHopfieldNet_iff_bipolarSupport {ι : Type*} [Fintype ι]
    {x : ι → ℝ} {T : ℝ} (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (s : ι → ℝ) :
    (rawSubsetSumHopfieldNet x T).IsGlobalMin s ↔
      Optimization.Qubo.IsIsingSpinVec s ∧ ∑ i ∈ bipolarSupport s, x i = T := by
  rw [isGlobalMin_rawSubsetSumHopfieldNet_iff hfeas, isBinarySubsetSumSol_iff,
    isBinaryVec_bipolarToBinary_iff]
  exact and_congr_right fun hs ↦ by rw [dotProduct_bipolarToBinary_eq_sum_bipolarSupport x (s :=
    s) hs]

end HopfieldEncodings

/-! ### Non-hollowness discrepancy counterexample and sharp hollowed Hopfield repair -/

section HollowedHopfieldRepair

/-- Exact hollowness characterization: the rank-one network `rawSubsetSumHopfieldNet x T` is hollow
if and only if every entry of `x` is zero. -/
theorem isHollow_rawSubsetSumHopfieldNet_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    (rawSubsetSumHopfieldNet x T).IsHollow ↔ ∀ i, x i = 0 := by
  rw [HopfieldNet.isHollow_iff]
  refine forall_congr' fun i ↦ ?_
  rw [rawSubsetSumHopfieldNet_weights_apply]
  exact ⟨fun h ↦ sq_eq_zero_iff.mp (by linarith), fun h ↦ by rw [h]; ring⟩

/-- **Non-Hollow Rank-One Energy-Increase & 2-Cycle Counterexample**: on the feasible positive
integer subset-sum instance `x = ![6, 4, 3]`, `T = 6` (unique solution `z = ![1, 0, 0]`), the
unhollowed network `rawSubsetSumHopfieldNet` has strictly positive local field `+12` at neuron `0`
in state `s = ![-1, 1, -1]`, yet updating neuron `0` transitions `s ↦ s' = ![1, 1, -1]` while
**strictly increasing** Hopfield energy by `+12`, and updating neuron `0` again returns `s' ↦ s` in
a non-convergent 2-cycle. -/
theorem rawSubsetSumHopfieldNet_energy_increase_counterexample :
    let x : Fin 3 → ℤ := ![6, 4, 3]
    let xR : Fin 3 → ℝ := fun i ↦ (x i : ℝ)
    let net := rawSubsetSumHopfieldNet xR 6
    let s : Fin 3 → ℝ := ![-1, 1, -1]
    let s' : Fin 3 → ℝ := ![1, 1, -1]
    IsBinarySubsetSumSol xR 6 ![1, 0, 0] ∧
      Optimization.Qubo.IsIsingSpinVec s ∧
      ¬ net.IsHollow ∧
      net.localField s 0 = 12 ∧
      net.updateNeuron s 0 = s' ∧
      net.energy s' - net.energy s = 12 ∧
      net.energy s < net.energy s' ∧
      net.updateNeuron s' 0 = s := by
  dsimp only
  let xR : Fin 3 → ℝ := fun i ↦ ((![6, 4, 3] : Fin 3 → ℤ) i : ℝ)
  let net := rawSubsetSumHopfieldNet xR 6
  have hxR : xR = ![(6 : ℝ), 4, 3] := by ext i; fin_cases i <;> simp [xR]
  have hsol : IsBinarySubsetSumSol xR 6 ![1, 0, 0] := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(UnitCommitment.isBinaryVec_iff _).mpr fun i ↦ ?_,
      by simp [dotProduct, Fin.sum_univ_three]⟩
    fin_cases i <;> [exact Or.inr rfl; exact Or.inl rfl; exact Or.inl rfl]
  have hs : Optimization.Qubo.IsIsingSpinVec (![(-1 : ℝ), 1, -1] : Fin 3 → ℝ) := fun i ↦ by
    fin_cases i <;> simp
  have hnotH : ¬ net.IsHollow := by
    rw [isHollow_rawSubsetSumHopfieldNet_iff]
    intro hall
    have h0 := hall 0
    rw [hxR] at h0
    norm_num at h0
  have hlf : net.localField ![-1, 1, -1] 0 = 12 := by
    change (rawSubsetSumHopfieldNet xR 6).localField ![-1, 1, -1] 0 = 12
    rw [localField_rawSubsetSumHopfieldNet, hxR]
    simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hupd1 : net.updateNeuron ![-1, 1, -1] 0 = ![1, 1, -1] := by
    ext i
    rw [HopfieldNet.updateNeuron_apply_eq_ite, hlf]
    fin_cases i <;> simp [bipolarSign_apply]
  have hdiff : net.energy ![1, 1, -1] - net.energy ![-1, 1, -1] = 12 := by
    have heq1 := subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground xR 6 ![1, 1, -1]
    have heq2 := subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground xR 6 ![-1, 1, -1]
    have hsq1 : subsetSumSqErr xR 6 (bipolarToBinary ![1, 1, -1]) = 16 := by
      rw [hxR, subsetSumSqErr_apply]
      simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    have hsq2 : subsetSumSqErr xR 6 (bipolarToBinary ![-1, 1, -1]) = 4 := by
      rw [hxR, subsetSumSqErr_apply]
      simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    change (rawSubsetSumHopfieldNet xR 6).energy ![1, 1, -1] -
      (rawSubsetSumHopfieldNet xR 6).energy ![-1, 1, -1] = 12
    linarith
  have hlf' : net.localField ![1, 1, -1] 0 = -24 := by
    change (rawSubsetSumHopfieldNet xR 6).localField ![1, 1, -1] 0 = -24
    rw [localField_rawSubsetSumHopfieldNet, hxR]
    simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hupd2 : net.updateNeuron ![1, 1, -1] 0 = ![-1, 1, -1] := by
    ext i
    rw [HopfieldNet.updateNeuron_apply_eq_ite, hlf']
    fin_cases i <;> simp [bipolarSign_apply]
  exact ⟨hsol, hs, hnotH, hlf, hupd1, hdiff, by linarith, hupd2⟩

/-- Hollowing the subset-sum QUBO leaves the Hopfield threshold vector identically unchanged:
`(subsetSumHopfieldNet x T).threshold = (rawSubsetSumHopfieldNet x T).threshold`. -/
@[simp] theorem subsetSumHopfieldNet_threshold_eq_raw {ι : Type*} [Fintype ι] (x : ι → ℝ)
    (T : ℝ) :
    (subsetSumHopfieldNet x T).threshold = (rawSubsetSumHopfieldNet x T).threshold := by
  rw [subsetSumHopfieldNet_def, rawSubsetSumHopfieldNet_def, quboHopfieldNet_def,
    quboHopfieldNet_def, isingHopfieldNet_threshold, isingHopfieldNet_threshold,
    quboToIsingVec_hollowSymmMat (isSymm_subsetSumQuboMat x)]

/-- The weight matrix of `subsetSumHopfieldNet x T` is the symmetric hollow part of
`(rawSubsetSumHopfieldNet x T).weights`. -/
theorem subsetSumHopfieldNet_weights_eq {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    (subsetSumHopfieldNet x T).weights = hollowSymmMat (rawSubsetSumHopfieldNet x T).weights := by
  ext i j
  simp only [subsetSumHopfieldNet_def, quboHopfieldNet_weights, Matrix.smul_apply,
    hollowSymmMat_apply, rawSubsetSumHopfieldNet_weights_apply, subsetSumQuboMat_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- Entrywise formula for `(subsetSumHopfieldNet x T).weights` under `[DecidableEq ι]`. -/
theorem subsetSumHopfieldNet_weights_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (T : ℝ) (i j : ι) :
    (subsetSumHopfieldNet x T).weights i j =
      if i = j then 0 else -(1 / 2 : ℝ) * (x i * x j) := by
  rw [subsetSumHopfieldNet_weights_eq, hollowSymmMat_apply]
  split_ifs with hij
  · rfl
  · rw [rawSubsetSumHopfieldNet_weights_apply, rawSubsetSumHopfieldNet_weights_apply]
    ring

/-- `subsetSumHopfieldNet x T` is always well-formed (`IsSymmetric` and `IsHollow`). -/
theorem isWellFormed_subsetSumHopfieldNet {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    (subsetSumHopfieldNet x T).IsWellFormed := by
  rw [HopfieldNet.isWellFormed_iff]
  refine ⟨isSymmetric_quboHopfieldNet (isSymm_hollowSymmMat _) _, ?_⟩
  rw [HopfieldNet.isHollow_iff]
  intro i
  rw [subsetSumHopfieldNet_weights_eq, hollowSymmMat_apply]
  simp

/-- Exact local-field formula for `subsetSumHopfieldNet`: subtracting the self-coupling removes
`-(1 / 2) * (x i)^2 * s i` from the raw local field, yielding
`-x i * (x ⬝ᵥ bipolarToBinary s - T) + (1 / 2) * (x i)^2 * s i`. -/
theorem localField_subsetSumHopfieldNet {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) (s : ι → ℝ)
    (i : ι) :
    (subsetSumHopfieldNet x T).localField s i =
      -x i * (x ⬝ᵥ bipolarToBinary s - T) + (1 / 2 : ℝ) * x i ^ 2 * s i := by
  classical
  rw [← localField_rawSubsetSumHopfieldNet, HopfieldNet.localField_eq_sum,
    HopfieldNet.localField_eq_sum, subsetSumHopfieldNet_threshold_eq_raw]
  have hsum : ∑ j, (subsetSumHopfieldNet x T).weights i j * s j =
      (∑ j, (rawSubsetSumHopfieldNet x T).weights i j * s j) + (1 / 2 : ℝ) * x i ^ 2 * s i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (subsetSumHopfieldNet x T).weights i j * s j)
          (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ (rawSubsetSumHopfieldNet x T).weights i j * s j)
          (Finset.mem_univ i)]
    have hoff : ∑ j ∈ Finset.univ.erase i, (subsetSumHopfieldNet x T).weights i j * s j =
        ∑ j ∈ Finset.univ.erase i, (rawSubsetSumHopfieldNet x T).weights i j * s j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [subsetSumHopfieldNet_weights_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hij,
        rawSubsetSumHopfieldNet_weights_apply]
    have hdiag0 : (subsetSumHopfieldNet x T).weights i i = 0 :=
      (isWellFormed_subsetSumHopfieldNet x T).isHollow.diag_zero i
    rw [hdiag0, zero_mul, zero_add, hoff, rawSubsetSumHopfieldNet_weights_apply]
    ring
  linarith

/-- On every bipolar spin vector `s ∈ {-1, 1}^ι`, zeroing the diagonal shifts the Hopfield energy by
the state-independent constant `-(1 / 4) * ∑ i, x i ^ 2`. -/
theorem energy_subsetSumHopfieldNet_eq_raw_sub {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    (subsetSumHopfieldNet x T).energy s =
      (rawSubsetSumHopfieldNet x T).energy s - (1 / 4 : ℝ) * ∑ i, x i ^ 2 := by
  have heq : (subsetSumHopfieldNet x T).energy s =
      isingObj (hollowSymmMat (subsetSumIsingMat x)) (subsetSumIsingVec x T) s := by
    rw [subsetSumHopfieldNet_def, quboHopfieldNet_def, energy_isingHopfieldNet,
      quboToIsingMat_hollowSymmMat, quboToIsingVec_hollowSymmMat (isSymm_subsetSumQuboMat x),
      subsetSumIsingMat_def, subsetSumIsingVec_def]
  have htr : Matrix.trace (subsetSumIsingMat x) = (1 / 4 : ℝ) * ∑ i, x i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, subsetSumIsingMat_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hising := isingObj_eq_hollowSymmMat_add_trace (subsetSumIsingMat x)
    (subsetSumIsingVec x T) hs
  rw [heq, energy_rawSubsetSumHopfieldNet_eq_isingObj]
  rw [htr] at hising
  linarith

/-- On every bipolar spin vector `s ∈ {-1, 1}^ι`, `subsetSumSqErr x T (bipolarToBinary s)` equals
`(subsetSumHopfieldNet x T).energy s - hollowSubsetSumGroundEnergy x T`. -/
theorem subsetSumSqErr_eq_hopfieldEnergy_sub_ground {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    subsetSumSqErr x T (bipolarToBinary s) =
      (subsetSumHopfieldNet x T).energy s - hollowSubsetSumGroundEnergy x T := by
  rw [subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground, energy_subsetSumHopfieldNet_eq_raw_sub x T hs,
    hollowSubsetSumGroundEnergy_def]
  ring

/-- On every bipolar spin vector `s ∈ {-1, 1}^ι`, `(subsetSumHopfieldNet x T).energy s` is bounded
below by `hollowSubsetSumGroundEnergy x T`. -/
theorem subsetSumHopfieldNet_energy_ge_ground {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    hollowSubsetSumGroundEnergy x T ≤ (subsetSumHopfieldNet x T).energy s := by
  linarith [subsetSumSqErr_nonneg x T (bipolarToBinary s),
    subsetSumSqErr_eq_hopfieldEnergy_sub_ground x T hs]

/-- For a bipolar spin vector `s ∈ {-1, 1}^ι`, `(subsetSumHopfieldNet x T).energy s` attains
`hollowSubsetSumGroundEnergy x T` if and only if `bipolarToBinary s` solves binary subset sum
(without requiring prior feasibility!). -/
theorem subsetSumHopfieldNet_energy_eq_ground_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    (subsetSumHopfieldNet x T).energy s = hollowSubsetSumGroundEnergy x T ↔
      IsBinarySubsetSumSol x T (bipolarToBinary s) := by
  rw [isBinarySubsetSumSol_iff_sqErr_eq_zero,
    and_iff_right ((isBinaryVec_bipolarToBinary_iff s).mpr hs),
    subsetSumSqErr_eq_hopfieldEnergy_sub_ground x T hs]
  constructor <;> intro h <;> linarith

/-- Under feasibility, global minima of `subsetSumHopfieldNet x T` coincide with exact binary
subset-sum solutions under `bipolarToBinary`. -/
theorem isGlobalMin_subsetSumHopfieldNet_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} {T : ℝ}
    (hfeas : ∃ z₀, IsBinarySubsetSumSol x T z₀) (s : ι → ℝ) :
    (subsetSumHopfieldNet x T).IsGlobalMin s ↔
      IsBinarySubsetSumSol x T (bipolarToBinary s) := by
  rw [subsetSumHopfieldNet_def,
    isGlobalMin_quboHopfieldNet_iff (isSymm_hollowSymmMat _),
    isQUBOMinSol_hollowSubsetSum_iff_isBinarySubsetSumSol hfeas]

/-- **Simultaneous Lyapunov Descent and Subset-Sum Global-Minimum Theorem**: the hollowed network
`subsetSumHopfieldNet x T` is well-formed, never increases energy on single-neuron updates from
bipolar states, converges from every initial bipolar state `s₀` to a fixed point and 1-flip local
minimum in `< 2 ^ Fintype.card ι` state-changing steps, and (when `(x, T)` is feasible) has global
minima coinciding with exact subset-sum solutions. -/
theorem subsetSumHopfieldNet_lyapunov_and_globalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (T : ℝ) :
    let net := subsetSumHopfieldNet x T
    net.IsWellFormed ∧
      (∀ s, Optimization.Qubo.IsIsingSpinVec s → ∀ i,
        net.energy (net.updateNeuron s i) ≤ net.energy s) ∧
      (∀ s₀, Optimization.Qubo.IsIsingSpinVec s₀ →
        net.IsFixedPoint (net.convergeFrom s₀) ∧
          net.IsOneFlipLocalMin (net.convergeFrom s₀)) ∧
      ((∃ z₀, IsBinarySubsetSumSol x T z₀) →
        ∀ s, net.IsGlobalMin s ↔ IsBinarySubsetSumSol x T (bipolarToBinary s)) := by
  dsimp only
  have hW := isWellFormed_subsetSumHopfieldNet x T
  exact ⟨hW,
    fun s hs i ↦ HopfieldNet.energy_updateNeuron_le hW hs i,
    fun s₀ hs₀ ↦ ⟨HopfieldNet.isFixedPoint_convergeFrom hW hs₀,
      HopfieldNet.isOneFlipLocalMin_convergeFrom hW hs₀⟩,
    fun hfeas s ↦ isGlobalMin_subsetSumHopfieldNet_iff hfeas s⟩

end HollowedHopfieldRepair

/-! ### Non-solution local minima of subset-sum Hopfield networks -/

section NonSolutionLocalMinima

/-- **Non-Solution Local-Optimum Theorem for Subset-Sum Hopfield Networks**: on the feasible
integer subset-sum problem `x = ![6, 4, 3]`, `T = 6` (whose global minimum `![1, -1, -1]` encodes
the exact subset-sum solution `{0}` with sum `6`), the bipolar state `![-1, 1, 1]` (encoding subset
`{1, 2}` with sum `4 + 3 = 7 ≠ 6`) is an asynchronous fixed point and 1-flip local minimum of
`subsetSumHopfieldNet` (`convergeFrom ![-1, 1, 1] = ![-1, 1, 1]`), yet is neither a global minimum
nor a subset-sum solution. -/
theorem subsetSumHopfieldNet_nonSolution_localMin_witness :
    let x : Fin 3 → ℤ := ![6, 4, 3]
    let xR : Fin 3 → ℝ := fun i ↦ (x i : ℝ)
    let net := subsetSumHopfieldNet xR 6
    let sSol : Fin 3 → ℝ := ![1, -1, -1]
    let sLoc : Fin 3 → ℝ := ![-1, 1, 1]
    net.IsGlobalMin sSol ∧
      IsBinarySubsetSumSol xR 6 (bipolarToBinary sSol) ∧
      net.IsFixedPoint sLoc ∧
      net.IsOneFlipLocalMin sLoc ∧
      net.convergeFrom sLoc = sLoc ∧
      ¬ net.IsGlobalMin sLoc ∧
      ¬ IsBinarySubsetSumSol xR 6 (bipolarToBinary sLoc) := by
  dsimp only
  let xR : Fin 3 → ℝ := fun i ↦ ((![6, 4, 3] : Fin 3 → ℤ) i : ℝ)
  let net := subsetSumHopfieldNet xR 6
  have hxR : xR = ![(6 : ℝ), 4, 3] := by ext i; fin_cases i <;> simp [xR]
  have hsSol : IsBinarySubsetSumSol xR 6 (bipolarToBinary ![1, -1, -1]) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(isBinaryVec_bipolarToBinary_iff _).mpr fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hfeas : ∃ z₀, IsBinarySubsetSumSol xR 6 z₀ := ⟨_, hsSol⟩
  have hgSol : net.IsGlobalMin ![1, -1, -1] :=
    (isGlobalMin_subsetSumHopfieldNet_iff hfeas _).mpr hsSol
  have hfp : net.IsFixedPoint ![-1, 1, 1] := by
    rw [HopfieldNet.isFixedPoint_iff_bipolarSign]
    intro i
    change bipolarSign ((subsetSumHopfieldNet xR 6).localField ![-1, 1, 1] i) =
      (![(-1 : ℝ), 1, 1] : Fin 3 → ℝ) i
    rw [localField_subsetSumHopfieldNet, hxR]
    fin_cases i <;>
      simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, bipolarSign_apply] <;>
      norm_num
  have hloc : net.IsOneFlipLocalMin ![-1, 1, 1] :=
    hfp.isOneFlipLocalMin (isWellFormed_subsetSumHopfieldNet xR 6)
  have hconv : net.convergeFrom ![-1, 1, 1] = ![-1, 1, 1] := by
    rw [HopfieldNet.convergeFrom_def]
    exact Function.iterate_fixed
      (net.asyncStep_of_forall_eq ((net.isFixedPoint_iff _).mp hfp).2) _
  have hnotsol : ¬ IsBinarySubsetSumSol xR 6 (bipolarToBinary ![-1, 1, 1]) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    rintro ⟨_, hdot⟩
    simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hdot
    norm_num at hdot
  have hnotg : ¬ net.IsGlobalMin ![-1, 1, 1] :=
    mt (isGlobalMin_subsetSumHopfieldNet_iff hfeas _).mp hnotsol
  exact ⟨hgSol, hsSol, hfp, hloc, hconv, hnotg, hnotsol⟩

end NonSolutionLocalMinima

/-! ### Algorithmic discrepancy counterexamples and steepest-descent Hopfield solvers -/

section AlgorithmDiscrepanciesAndBatchSolver

/-- Exact zero-ground-energy characterization: `subsetSumGroundEnergy x T = 0` holds if and only if
the target `T` equals half the total sum `(1 / 2) * ∑ i, x i`. -/
theorem subsetSumGroundEnergy_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ) :
    subsetSumGroundEnergy x T = 0 ↔ T = (1 / 2 : ℝ) * ∑ i, x i := by
  rw [subsetSumGroundEnergy_def, neg_eq_zero, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- On `rawSubsetSumHopfieldNet x T`, the unweighted quadratic expression `algo1Line454Energy`
factors identically as `(x ⬝ᵥ s) * (x ⬝ᵥ bipolarToBinary s - T)`. -/
theorem algo1Line454Energy_rawSubsetSumHopfieldNet {ι : Type*} [Fintype ι] (x : ι → ℝ) (T : ℝ)
    (s : ι → ℝ) :
    algo1Line454Energy (rawSubsetSumHopfieldNet x T) s =
      (x ⬝ᵥ s) * (x ⬝ᵥ bipolarToBinary s - T) := by
  rw [algo1Line454Energy_def]
  have hquad : s ⬝ᵥ (rawSubsetSumHopfieldNet x T).weights *ᵥ s =
      -(1 / 2 : ℝ) * (x ⬝ᵥ s) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, rawSubsetSumHopfieldNet_weights_apply, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hlin : (rawSubsetSumHopfieldNet x T).threshold ⬝ᵥ s =
      ((1 / 2 : ℝ) * (∑ j, x j) - T) * (x ⬝ᵥ s) := by
    simp only [dotProduct, rawSubsetSumHopfieldNet_threshold_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hbin : x ⬝ᵥ bipolarToBinary s = (1 / 2 : ℝ) * (x ⬝ᵥ s + ∑ j, x j) := by
    simp only [dotProduct, bipolarToBinary_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad, hlin, hbin]
  ring

/-- **Zero-Energy Stopping Criterion Double-Failure Counterexample**: on the feasible distinct
positive-integer subset-sum instance `x = ![3, 2, 1]`, `T = 1` with unique bipolar solution
`sStar = ![-1, -1, 1]` (encoding `{2}` with sum `1`):
1. Under `net.energy` on `net = rawSubsetSumHopfieldNet xR 1`, `net.energy sStar = -4 ≠ 0` (false
   negative on the unique solution), while the non-solution `sFp = ![1, -1, -1]` (subset `{0}`, sum
   `3 ≠ 1`) has `net.energy sFp = 0` (false positive), and
2. Under the unweighted quadratic expression `algo1Line454Energy net`, the exact same non-solution
   `sFp = ![1, -1, -1]` also satisfies `algo1Line454Energy net sFp = 0` (false positive), while the
   non-solution `sNeg = ![-1, 1, -1]` (subset `{1}`, sum `2 ≠ 1`) has
   `algo1Line454Energy net sNeg = -2 < 0 = algo1Line454Energy net sStar` (so `0` is not even the
   minimum of `algo1Line454Energy net` over `{-1, 1}^3`). -/
theorem algo1_zero_energy_false_positive_and_false_negative :
    let x : Fin 3 → ℤ := ![3, 2, 1]
    let xR : Fin 3 → ℝ := fun i ↦ (x i : ℝ)
    let net := rawSubsetSumHopfieldNet xR 1
    let sStar : Fin 3 → ℝ := ![-1, -1, 1]
    let sFp : Fin 3 → ℝ := ![1, -1, -1]
    let sNeg : Fin 3 → ℝ := ![-1, 1, -1]
    Function.Injective x ∧
      (∀ i, 0 < x i) ∧
      IsBinarySubsetSumSol xR 1 (bipolarToBinary sStar) ∧
      (∀ s : Fin 3 → ℝ, IsBinarySubsetSumSol xR 1 (bipolarToBinary s) ↔ s = sStar) ∧
      net.IsGlobalMin sStar ∧
      net.energy sStar = -4 ∧
      net.energy sStar ≠ 0 ∧
      Optimization.Qubo.IsIsingSpinVec sFp ∧
      ¬ IsBinarySubsetSumSol xR 1 (bipolarToBinary sFp) ∧
      ¬ net.IsGlobalMin sFp ∧
      net.energy sFp = 0 ∧
      algo1Line454Energy net sFp = 0 ∧
      algo1Line454Energy net sStar = 0 ∧
      Optimization.Qubo.IsIsingSpinVec sNeg ∧
      ¬ IsBinarySubsetSumSol xR 1 (bipolarToBinary sNeg) ∧
      algo1Line454Energy net sNeg = -2 ∧
      algo1Line454Energy net sNeg < algo1Line454Energy net sStar := by
  dsimp only
  let x : Fin 3 → ℤ := ![3, 2, 1]
  let xR : Fin 3 → ℝ := fun i ↦ (x i : ℝ)
  let net := rawSubsetSumHopfieldNet xR 1
  let sStar : Fin 3 → ℝ := ![-1, -1, 1]
  let sFp : Fin 3 → ℝ := ![1, -1, -1]
  let sNeg : Fin 3 → ℝ := ![-1, 1, -1]
  have hxR : xR = ![(3 : ℝ), 2, 1] := by ext i; fin_cases i <;> simp [xR, x]
  have hsStar : IsBinarySubsetSumSol xR 1 (bipolarToBinary sStar) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(isBinaryVec_bipolarToBinary_iff _).mpr fun i ↦ by fin_cases i <;> simp [sStar], ?_⟩
    simp only [sStar, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have huniq : ∀ s : Fin 3 → ℝ, IsBinarySubsetSumSol xR 1 (bipolarToBinary s) ↔ s = sStar := by
    intro s
    refine ⟨fun hsol ↦ ?_, fun hEq ↦ hEq ▸ hsStar⟩
    rw [hxR, isBinarySubsetSumSol_iff, isBinaryVec_bipolarToBinary_iff] at hsol
    obtain ⟨hs, hdot⟩ := hsol
    have hlin : 3 * ((s 0 + 1) / 2) + 2 * ((s 1 + 1) / 2) + 1 * ((s 2 + 1) / 2) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply] using hdot
    rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
      try linarith
    ext i
    fin_cases i <;> simp [sStar, h0, h1, h2]
  have hfeas : ∃ z₀, IsBinarySubsetSumSol xR 1 z₀ := ⟨_, hsStar⟩
  have hgrnd : subsetSumGroundEnergy xR 1 = -4 := by
    rw [hxR, subsetSumGroundEnergy_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have heStar : net.energy sStar = -4 := by
    have hsq := subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground xR 1 sStar
    have h0 := ((isBinarySubsetSumSol_iff_sqErr_eq_zero _ _ _).mp hsStar).2
    change (rawSubsetSumHopfieldNet xR 1).energy sStar = -4
    linarith
  have hsFp_spin : Optimization.Qubo.IsIsingSpinVec sFp := fun i ↦ by fin_cases i <;> simp [sFp]
  have hnotSolFp : ¬ IsBinarySubsetSumSol xR 1 (bipolarToBinary sFp) := by
    rw [huniq]
    intro h
    have h0 := congrFun h 0
    norm_num [sFp, sStar] at h0
  have heFp : net.energy sFp = 0 := by
    have hsq := subsetSumSqErr_eq_rawHopfieldEnergy_sub_ground xR 1 sFp
    have h4 : subsetSumSqErr xR 1 (bipolarToBinary sFp) = 4 := by
      rw [hxR, subsetSumSqErr_apply]
      simp only [sFp, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    change (rawSubsetSumHopfieldNet xR 1).energy sFp = 0
    linarith
  have haFp : algo1Line454Energy net sFp = 0 := by
    change algo1Line454Energy (rawSubsetSumHopfieldNet xR 1) sFp = 0
    rw [algo1Line454Energy_rawSubsetSumHopfieldNet, hxR]
    simp only [sFp, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have haStar : algo1Line454Energy net sStar = 0 := by
    change algo1Line454Energy (rawSubsetSumHopfieldNet xR 1) sStar = 0
    rw [algo1Line454Energy_rawSubsetSumHopfieldNet, hxR]
    simp only [sStar, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hsNeg_spin : Optimization.Qubo.IsIsingSpinVec sNeg := fun i ↦ by fin_cases i <;> simp [sNeg]
  have hnotSolNeg : ¬ IsBinarySubsetSumSol xR 1 (bipolarToBinary sNeg) := by
    rw [huniq]
    intro h
    have h1 := congrFun h 1
    norm_num [sNeg, sStar] at h1
  have haNeg : algo1Line454Energy net sNeg = -2 := by
    change algo1Line454Energy (rawSubsetSumHopfieldNet xR 1) sNeg = -2
    rw [algo1Line454Energy_rawSubsetSumHopfieldNet, hxR]
    simp only [sNeg, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨by decide, by decide, hsStar, huniq,
    (isGlobalMin_rawSubsetSumHopfieldNet_iff hfeas _).mpr hsStar, heStar, by linarith, hsFp_spin,
    hnotSolFp, mt (isGlobalMin_rawSubsetSumHopfieldNet_iff hfeas _).mp hnotSolFp, heFp, haFp,
    haStar, hsNeg_spin, hnotSolNeg, haNeg, by linarith⟩

/-- **Gradient-Coordinate Selection Stalling Counterexample**: on the feasible positive integer
subset-sum instance `x = ![10, 4, 3]`, `T = 10` (unique global minimum `sSol = ![1, -1, -1]`) in
state `s = ![1, 1, -1]` (subset sum `14 ≠ 10`), selecting the strict unique minimizer of `(∇E)_i`
stalls with `updateNeuron s i = s` on **both** the unhollowed network `rawSubsetSumHopfieldNet`
(`∇E = ![40, 16, 12]`, unique minimizer `i = 2` where `localField = -12 < 0` and `s 2 = -1`
already) and the hollowed network `subsetSumHopfieldNet` (`∇E = ![-10, 8, 33 / 2]`, unique
minimizer `i = 0` where `s 0 = 1` already), whereas updating neuron `1` transitions in a single flip
directly to `sSol` on both networks and uniquely minimizes `neuronEnergyDrop` (`-16 < 0`) on
`subsetSumHopfieldNet`. -/
theorem algo1_argmin_grad_stalls_counterexample :
    let x : Fin 3 → ℤ := ![10, 4, 3]
    let xR : Fin 3 → ℝ := fun i ↦ (x i : ℝ)
    let rawNet := rawSubsetSumHopfieldNet xR 10
    let net := subsetSumHopfieldNet xR 10
    let s : Fin 3 → ℝ := ![1, 1, -1]
    let sSol : Fin 3 → ℝ := ![1, -1, -1]
    Optimization.Qubo.IsIsingSpinVec s ∧
      rawNet.energyGrad s = ![40, 16, 12] ∧
      (∀ i : Fin 3, i ≠ 2 → rawNet.energyGrad s 2 < rawNet.energyGrad s i) ∧
      rawNet.localField s 2 = -12 ∧
      rawNet.updateNeuron s 2 = s ∧
      ¬ rawNet.IsFixedPoint s ∧
      rawNet.updateNeuron s 1 = sSol ∧
      rawNet.IsGlobalMin sSol ∧
      net.energyGrad s = ![-10, 8, 33 / 2] ∧
      net.energyGrad s 0 = -10 ∧
      (∀ i : Fin 3, i ≠ 0 → net.energyGrad s 0 < net.energyGrad s i) ∧
      net.updateNeuron s 0 = s ∧
      net.neuronEnergyDrop s 0 = 0 ∧
      ¬ net.IsFixedPoint s ∧
      net.neuronEnergyDrop s 1 = -16 ∧
      (∀ i : Fin 3, i ≠ 1 → net.neuronEnergyDrop s 1 < net.neuronEnergyDrop s i) ∧
      net.updateNeuron s 1 = sSol ∧
      net.IsGlobalMin sSol ∧
      IsBinarySubsetSumSol xR 10 (bipolarToBinary sSol) := by
  dsimp only
  let xR : Fin 3 → ℝ := fun i ↦ ((![10, 4, 3] : Fin 3 → ℤ) i : ℝ)
  let rawNet := rawSubsetSumHopfieldNet xR 10
  let net := subsetSumHopfieldNet xR 10
  let s : Fin 3 → ℝ := ![1, 1, -1]
  have hxR : xR = ![(10 : ℝ), 4, 3] := by ext i; fin_cases i <;> simp [xR]
  have hW : net.IsWellFormed := isWellFormed_subsetSumHopfieldNet xR 10
  have hs : Optimization.Qubo.IsIsingSpinVec s := fun i ↦ by fin_cases i <;> simp [s]
  have hrawLf : ∀ i : Fin 3, rawNet.localField s i = ![-40, -16, -12] i := fun i ↦ by
    change (rawSubsetSumHopfieldNet xR 10).localField s i = _
    rw [localField_rawSubsetSumHopfieldNet, hxR]
    fin_cases i <;> simp only [s, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hrawGrad : rawNet.energyGrad s = ![40, 16, 12] := by
    ext i
    rw [rawNet.energyGrad_eq_neg_localField (isSymmetric_rawSubsetSumHopfieldNet xR 10)]
    simp only [Pi.neg_apply, hrawLf i]
    fin_cases i <;> norm_num
  have hrawMin : ∀ i : Fin 3, i ≠ 2 → rawNet.energyGrad s 2 < rawNet.energyGrad s i := by
    intro i hi
    rw [hrawGrad]
    fin_cases i <;> dsimp at hi ⊢ <;> [norm_num; norm_num; exact absurd rfl hi]
  have hrawUpd2 : rawNet.updateNeuron s 2 = s := by
    rw [rawNet.updateNeuron_eq_self_iff, hrawLf 2, bipolarSign_of_neg (by norm_num)]
    simp [s]
  have hrawUpd1 : rawNet.updateNeuron s 1 = ![1, -1, -1] := by
    ext i
    rw [HopfieldNet.updateNeuron_apply_eq_ite, hrawLf 1]
    fin_cases i <;> simp [s, bipolarSign_apply]
  have hrawNotFp : ¬ rawNet.IsFixedPoint s := by
    rw [HopfieldNet.isFixedPoint_iff]
    rintro ⟨_, hall⟩
    have h1 := congrFun (hall 1) 1
    rw [hrawUpd1] at h1
    norm_num [s] at h1
  have hlf : ∀ i : Fin 3, net.localField s i = ![10, -8, -(33 / 2 : ℝ)] i := fun i ↦ by
    change (subsetSumHopfieldNet xR 10).localField s i = _
    rw [localField_subsetSumHopfieldNet, hxR]
    fin_cases i <;> simp only [s, dotProduct, Fin.sum_univ_three, bipolarToBinary_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hgrad : net.energyGrad s = ![-10, 8, 33 / 2] := by
    ext i
    rw [net.energyGrad_eq_neg_localField hW.isSymmetric]
    simp only [Pi.neg_apply, hlf i]
    fin_cases i <;> norm_num
  have hgmin : ∀ i : Fin 3, i ≠ 0 → net.energyGrad s 0 < net.energyGrad s i := by
    intro i hi
    rw [hgrad]
    fin_cases i <;> dsimp at hi ⊢ <;> [exact absurd rfl hi; norm_num; norm_num]
  have hupd0 : net.updateNeuron s 0 = s := by
    rw [net.updateNeuron_eq_self_iff, hlf 0, bipolarSign_of_nonneg (by norm_num)]
    simp [s]
  have hdrop0 : net.neuronEnergyDrop s 0 = 0 := by
    rw [HopfieldNet.neuronEnergyDrop_def, hupd0, sub_self]
  have hupd1 : net.updateNeuron s 1 = ![1, -1, -1] := by
    ext i
    rw [HopfieldNet.updateNeuron_apply_eq_ite, hlf 1]
    fin_cases i <;> simp [s, bipolarSign_apply]
  have hupd2 : net.updateNeuron s 2 = s := by
    rw [net.updateNeuron_eq_self_iff, hlf 2, bipolarSign_of_neg (by norm_num)]
    simp [s]
  have hdrop1 : net.neuronEnergyDrop s 1 = -16 := by
    rw [net.neuronEnergyDrop_eq hW, hlf 1]
    simp only [bipolarSign_apply]
    norm_num [s]
  have hdrop2 : net.neuronEnergyDrop s 2 = 0 := by
    rw [HopfieldNet.neuronEnergyDrop_def, hupd2, sub_self]
  have hdrop_min : ∀ i : Fin 3, i ≠ 1 → net.neuronEnergyDrop s 1 < net.neuronEnergyDrop s i := by
    intro i hi
    have h0 : net.neuronEnergyDrop s 1 < net.neuronEnergyDrop s 0 := by linarith [hdrop1, hdrop0]
    have h2 : net.neuronEnergyDrop s 1 < net.neuronEnergyDrop s 2 := by linarith [hdrop1, hdrop2]
    fin_cases i
    · exact h0
    · exact absurd rfl hi
    · exact h2
  have hnotfp : ¬ net.IsFixedPoint s := by
    rw [HopfieldNet.isFixedPoint_iff]
    rintro ⟨_, hall⟩
    have h1 := congrFun (hall 1) 1
    rw [hupd1] at h1
    norm_num [s] at h1
  have hsSol : IsBinarySubsetSumSol xR 10 (bipolarToBinary ![1, -1, -1]) := by
    rw [hxR, isBinarySubsetSumSol_iff]
    refine ⟨(isBinaryVec_bipolarToBinary_iff _).mpr fun i ↦ by fin_cases i <;> simp, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three, bipolarToBinary_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  exact ⟨hs, hrawGrad, hrawMin, hrawLf 2, hrawUpd2, hrawNotFp, hrawUpd1,
    (isGlobalMin_rawSubsetSumHopfieldNet_iff ⟨_, hsSol⟩ _).mpr hsSol, hgrad,
    by rw [hgrad]; simp, hgmin, hupd0, hdrop0, hnotfp, hdrop1, hdrop_min, hupd1,
    (isGlobalMin_subsetSumHopfieldNet_iff ⟨_, hsSol⟩ _).mpr hsSol, hsSol⟩

private lemma bipolarSupport_eq_binarySupport_bipolarToBinary {ι : Type*} [Fintype ι]
    (s : ι → ℝ) : bipolarSupport s = binarySupport (bipolarToBinary s) := by
  ext i
  simp only [mem_bipolarSupport_iff, mem_binarySupport_iff, bipolarToBinary_apply]
  constructor <;> intro h <;> linarith

/-- Repaired multi-batch Hopfield subset-sum solver: given an integer vector `x : Fin n → ℤ`,
integer target `T`, and a list of batches of initial bipolar states in `{-1, 1}^n`, runs
`steepestConvergeFrom` on `subsetSumHopfieldNet` for each state in each batch, returning
`some (bipolarSupport s)` on the first converged state achieving `hollowSubsetSumGroundEnergy` and
`none` if no batch reaches ground energy. -/
@[expose] noncomputable def hopfieldBatchSolve {n : ℕ} (x : Fin n → ℤ) (T : ℤ)
    (batches : List (List (Fin n → ℝ))) : Option (Finset (Fin n)) :=
  let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
  let net := subsetSumHopfieldNet xR (T : ℝ)
  let ground := hollowSubsetSumGroundEnergy xR (T : ℝ)
  batches.findSome? fun batch ↦
    batch.findSome? fun s₀ ↦
      let s := net.steepestConvergeFrom s₀
      @ite (Option (Finset (Fin n))) (net.energy s = ground) (Classical.propDecidable _)
        (some (bipolarSupport s)) none

/-- Definitional unfolding for `hopfieldBatchSolve`. -/
theorem hopfieldBatchSolve_def {n : ℕ} (x : Fin n → ℤ) (T : ℤ)
    (batches : List (List (Fin n → ℝ))) :
    hopfieldBatchSolve x T batches =
      let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
      let net := subsetSumHopfieldNet xR (T : ℝ)
      let ground := hollowSubsetSumGroundEnergy xR (T : ℝ)
      batches.findSome? fun batch ↦
        batch.findSome? fun s₀ ↦
          let s := net.steepestConvergeFrom s₀
          @ite (Option (Finset (Fin n))) (net.energy s = ground) (Classical.propDecidable _)
            (some (bipolarSupport s)) none := rfl

/-- **Unconditional Soundness Theorem for `hopfieldBatchSolve`**: for every integer input
`x : Fin n → ℤ`, target `T : ℤ`, and batch schedule `batches` of bipolar initial states, whenever
`hopfieldBatchSolve x T batches = some Y`, `Y` is an exact subset-sum solution (`∑ i ∈ Y, x i = T`)
and `indicatorVec Y` solves the real binary subset-sum problem. -/
theorem hopfieldBatchSolve_sound {n : ℕ} {x : Fin n → ℤ} {T : ℤ}
    {batches : List (List (Fin n → ℝ))} {Y : Finset (Fin n)}
    (hspin : ∀ batch ∈ batches, ∀ s₀ ∈ batch, Optimization.Qubo.IsIsingSpinVec s₀)
    (hres : hopfieldBatchSolve x T batches = some Y) :
    IsSubsetSumIdxSol x T Y ∧
      IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) (indicatorVec Y) := by
  let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
  let net := subsetSumHopfieldNet xR (T : ℝ)
  have hW : net.IsWellFormed := isWellFormed_subsetSumHopfieldNet xR (T : ℝ)
  rw [hopfieldBatchSolve_def] at hres
  obtain ⟨b₁, batch, b₂, rfl, hres_batch, _⟩ := List.findSome?_eq_some_iff.mp hres
  have hbatch : batch ∈ b₁ ++ batch :: b₂ := List.mem_append_right _ List.mem_cons_self
  obtain ⟨s₁, s₀, s₂, rfl, hres_s₀, _⟩ := List.findSome?_eq_some_iff.mp hres_batch
  have hs₀_mem : s₀ ∈ s₁ ++ s₀ :: s₂ := List.mem_append_right _ List.mem_cons_self
  have hs₀ : Optimization.Qubo.IsIsingSpinVec s₀ := hspin _ hbatch s₀ hs₀_mem
  let s := net.steepestConvergeFrom s₀
  have hs : Optimization.Qubo.IsIsingSpinVec s :=
    ((net.isFixedPoint_iff s).mp (net.isFixedPoint_steepestConvergeFrom hW hs₀)).1
  change @ite (Option (Finset (Fin n))) (net.energy s = hollowSubsetSumGroundEnergy xR (T : ℝ))
      (Classical.propDecidable _) (some (bipolarSupport s)) none = some Y at hres_s₀
  by_cases he : net.energy s = hollowSubsetSumGroundEnergy xR (T : ℝ)
  · rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true he)] at hres_s₀
    injection hres_s₀ with hY
    subst hY
    have hbinSol : IsBinarySubsetSumSol xR (T : ℝ) (bipolarToBinary s) :=
      (subsetSumHopfieldNet_energy_eq_ground_iff xR (T : ℝ) hs).mp he
    have hind : indicatorVec (bipolarSupport s) = bipolarToBinary s := by
      rw [bipolarSupport_eq_binarySupport_bipolarToBinary,
        indicatorVec_binarySupport ((isBinaryVec_bipolarToBinary_iff s).mpr hs)]
    have hbinInd : IsBinarySubsetSumSol xR (T : ℝ) (indicatorVec (bipolarSupport s)) :=
      hind.symm ▸ hbinSol
    have hsumR : ∑ i ∈ bipolarSupport s, (x i : ℝ) = (T : ℝ) :=
      (isSubsetSumIdxSol_iff xR (T : ℝ) (bipolarSupport s)).mp
        ((isBinarySubsetSumSol_indicatorVec_iff xR (T : ℝ) (bipolarSupport s)).mp hbinInd)
    have hsumZ : ∑ i ∈ bipolarSupport s, x i = T := by exact_mod_cast hsumR
    exact ⟨(isSubsetSumIdxSol_iff x T _).mpr hsumZ, hbinInd⟩
  · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false he)] at hres_s₀
    cases hres_s₀

/-- Exact success characterization for `hopfieldBatchSolve`: on bipolar initial batches, the solver
returns `some Y` for some `Y` if and only if at least one sampled state `s₀` converges under
`steepestConvergeFrom` to a binary subset-sum solution. -/
theorem hopfieldBatchSolve_some_iff {n : ℕ} (x : Fin n → ℤ) (T : ℤ)
    {batches : List (List (Fin n → ℝ))}
    (hspin : ∀ batch ∈ batches, ∀ s₀ ∈ batch, Optimization.Qubo.IsIsingSpinVec s₀) :
    (∃ Y, hopfieldBatchSolve x T batches = some Y) ↔
      ∃ batch ∈ batches, ∃ s₀ ∈ batch,
        IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ)
          (bipolarToBinary
            ((subsetSumHopfieldNet (fun i ↦ (x i : ℝ)) (T : ℝ)).steepestConvergeFrom s₀)) := by
  let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
  let net := subsetSumHopfieldNet xR (T : ℝ)
  have hW : net.IsWellFormed := isWellFormed_subsetSumHopfieldNet xR (T : ℝ)
  constructor
  · rintro ⟨Y, hres⟩
    rw [hopfieldBatchSolve_def] at hres
    obtain ⟨b₁, batch, b₂, rfl, hres_batch, _⟩ := List.findSome?_eq_some_iff.mp hres
    have hbatch : batch ∈ b₁ ++ batch :: b₂ := List.mem_append_right _ List.mem_cons_self
    obtain ⟨s₁, s₀, s₂, rfl, hres_s₀, _⟩ := List.findSome?_eq_some_iff.mp hres_batch
    have hs₀_mem : s₀ ∈ s₁ ++ s₀ :: s₂ := List.mem_append_right _ List.mem_cons_self
    have hs : Optimization.Qubo.IsIsingSpinVec (net.steepestConvergeFrom s₀) :=
      ((net.isFixedPoint_iff _).mp
        (net.isFixedPoint_steepestConvergeFrom hW (hspin _ hbatch s₀ hs₀_mem))).1
    change @ite (Option (Finset (Fin n)))
        (net.energy (net.steepestConvergeFrom s₀) = hollowSubsetSumGroundEnergy xR (T : ℝ))
        (Classical.propDecidable _) (some (bipolarSupport (net.steepestConvergeFrom s₀))) none =
      some Y at hres_s₀
    by_cases he : net.energy (net.steepestConvergeFrom s₀) = hollowSubsetSumGroundEnergy xR (T : ℝ)
    · exact ⟨_, hbatch, s₀, hs₀_mem,
        (subsetSumHopfieldNet_energy_eq_ground_iff xR (T : ℝ) hs).mp he⟩
    · rw [@ite_eq_right_of_eq_false _ _ (Classical.propDecidable _) _ _ (eq_false he)] at hres_s₀
      cases hres_s₀
  · rintro ⟨batch, hbatch, s₀, hs₀_mem, hsol⟩
    by_contra hnone
    push Not at hnone
    have hall_none : hopfieldBatchSolve x T batches = none := by
      cases hopt : hopfieldBatchSolve x T batches with
      | none => rfl
      | some Y => exact absurd hopt (hnone Y)
    rw [hopfieldBatchSolve_def, List.findSome?_eq_none_iff] at hall_none
    have hbatch_none := List.findSome?_eq_none_iff.mp (hall_none batch hbatch) s₀ hs₀_mem
    have hs : Optimization.Qubo.IsIsingSpinVec (net.steepestConvergeFrom s₀) :=
      ((net.isFixedPoint_iff _).mp
        (net.isFixedPoint_steepestConvergeFrom hW (hspin batch hbatch s₀ hs₀_mem))).1
    have he : net.energy (net.steepestConvergeFrom s₀) = hollowSubsetSumGroundEnergy xR (T : ℝ) :=
      (subsetSumHopfieldNet_energy_eq_ground_iff xR (T : ℝ) hs).mpr hsol
    change @ite (Option (Finset (Fin n)))
        (net.energy (net.steepestConvergeFrom s₀) = hollowSubsetSumGroundEnergy xR (T : ℝ))
        (Classical.propDecidable _) (some (bipolarSupport (net.steepestConvergeFrom s₀))) none =
      none at hbatch_none
    rw [@ite_eq_left_of_eq_true _ _ (Classical.propDecidable _) _ _ (eq_true he)] at hbatch_none
    cases hbatch_none

/-- **Completeness of `hopfieldBatchSolve` on Sampled Global Optima**: if any batch in `batches`
contains a bipolar state `s₀` encoding a valid subset-sum solution (which occurs with probability at
least `2⁻ⁿ` per independent uniform sample on feasible instances), `hopfieldBatchSolve x T batches`
is guaranteed to return `some Y` with `IsSubsetSumIdxSol x T Y`. -/
theorem hopfieldBatchSolve_complete_of_globalMin_init {n : ℕ} {x : Fin n → ℤ} {T : ℤ}
    {batches : List (List (Fin n → ℝ))}
    (hspin : ∀ batch ∈ batches, ∀ s₀ ∈ batch, Optimization.Qubo.IsIsingSpinVec s₀)
    (hinit : ∃ batch ∈ batches, ∃ s₀ ∈ batch,
      IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) (bipolarToBinary s₀)) :
    ∃ Y, hopfieldBatchSolve x T batches = some Y ∧ IsSubsetSumIdxSol x T Y := by
  let xR : Fin n → ℝ := fun i ↦ (x i : ℝ)
  let net := subsetSumHopfieldNet xR (T : ℝ)
  have hW : net.IsWellFormed := isWellFormed_subsetSumHopfieldNet xR (T : ℝ)
  obtain ⟨batch, hbatch, s₀, hs₀_mem, hsol₀⟩ := hinit
  have hs₀ : Optimization.Qubo.IsIsingSpinVec s₀ := hspin batch hbatch s₀ hs₀_mem
  have hs : Optimization.Qubo.IsIsingSpinVec (net.steepestConvergeFrom s₀) :=
    ((net.isFixedPoint_iff _).mp (net.isFixedPoint_steepestConvergeFrom hW hs₀)).1
  have he₀ : net.energy s₀ = hollowSubsetSumGroundEnergy xR (T : ℝ) :=
    (subsetSumHopfieldNet_energy_eq_ground_iff xR (T : ℝ) hs₀).mpr hsol₀
  have hle : net.energy (net.steepestConvergeFrom s₀) ≤ hollowSubsetSumGroundEnergy xR (T : ℝ) :=
    he₀ ▸ net.energy_steepestConvergeFrom_le hW hs₀
  have hge : hollowSubsetSumGroundEnergy xR (T : ℝ) ≤ net.energy (net.steepestConvergeFrom s₀) :=
    subsetSumHopfieldNet_energy_ge_ground xR (T : ℝ) hs
  have hsol_conv :
      IsBinarySubsetSumSol xR (T : ℝ) (bipolarToBinary (net.steepestConvergeFrom s₀)) :=
    (subsetSumHopfieldNet_energy_eq_ground_iff xR (T : ℝ) hs).mp (le_antisymm hle hge)
  obtain ⟨Y, hY⟩ := (hopfieldBatchSolve_some_iff x T hspin).mpr ⟨batch, hbatch, s₀, hs₀_mem,
    hsol_conv⟩
  exact ⟨Y, hY, (hopfieldBatchSolve_sound hspin hY).1⟩

/-- Algorithm 1 sequential multi-restart specialization of `hopfieldBatchSolve`, wrapping each
initial bipolar state `s₀ ∈ starts` into a singleton batch `[s₀]`. -/
@[expose] noncomputable def hopfieldSeqSolve {n : ℕ} (x : Fin n → ℤ) (T : ℤ)
    (starts : List (Fin n → ℝ)) : Option (Finset (Fin n)) :=
  hopfieldBatchSolve x T (starts.map fun s₀ ↦ [s₀])

/-- Definitional unfolding for `hopfieldSeqSolve`. -/
theorem hopfieldSeqSolve_def {n : ℕ} (x : Fin n → ℤ) (T : ℤ) (starts : List (Fin n → ℝ)) :
    hopfieldSeqSolve x T starts = hopfieldBatchSolve x T (starts.map fun s₀ ↦ [s₀]) := rfl

/-- **Unconditional Soundness Theorem for `hopfieldSeqSolve`**: whenever `hopfieldSeqSolve x T
starts = some Y` on a list of bipolar initial states, `Y` is an exact integer subset-sum solution
and `indicatorVec Y` solves the real binary subset-sum problem. -/
theorem hopfieldSeqSolve_sound {n : ℕ} {x : Fin n → ℤ} {T : ℤ}
    {starts : List (Fin n → ℝ)} {Y : Finset (Fin n)}
    (hspin : ∀ s₀ ∈ starts, Optimization.Qubo.IsIsingSpinVec s₀)
    (hres : hopfieldSeqSolve x T starts = some Y) :
    IsSubsetSumIdxSol x T Y ∧
      IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) (indicatorVec Y) := by
  rw [hopfieldSeqSolve_def] at hres
  refine hopfieldBatchSolve_sound (fun batch hb s₀ hs₀ ↦ ?_) hres
  rcases List.mem_map.mp hb with ⟨s₁, hs₁, rfl⟩
  rw [List.mem_singleton.mp hs₀]
  exact hspin s₁ hs₁

/-- **Completeness of `hopfieldSeqSolve` on Sampled Global Optima**: if `starts` contains at least
one bipolar state `s₀` encoding an exact subset-sum solution, `hopfieldSeqSolve x T starts`
returns `some Y` with `IsSubsetSumIdxSol x T Y`. -/
theorem hopfieldSeqSolve_complete_of_globalMin_init {n : ℕ} {x : Fin n → ℤ} {T : ℤ}
    {starts : List (Fin n → ℝ)}
    (hspin : ∀ s₀ ∈ starts, Optimization.Qubo.IsIsingSpinVec s₀)
    (hinit : ∃ s₀ ∈ starts,
      IsBinarySubsetSumSol (fun i ↦ (x i : ℝ)) (T : ℝ) (bipolarToBinary s₀)) :
    ∃ Y, hopfieldSeqSolve x T starts = some Y ∧ IsSubsetSumIdxSol x T Y := by
  rw [hopfieldSeqSolve_def]
  obtain ⟨s₀, hs₀, hsol⟩ := hinit
  refine hopfieldBatchSolve_complete_of_globalMin_init (fun batch hb s₁ hs₁ ↦ ?_) ?_
  · rcases List.mem_map.mp hb with ⟨s₂, hs₂, rfl⟩
    rw [List.mem_singleton.mp hs₁]
    exact hspin s₂ hs₂
  · exact ⟨[s₀], List.mem_map.mpr ⟨s₀, hs₀, rfl⟩, s₀, List.mem_singleton.mpr rfl, hsol⟩

end AlgorithmDiscrepanciesAndBatchSolver

end Papers.arxiv_2211_02653
