module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Consensus Subspace, Time-Varying Mixing Matrices, and Metropolis Weights

This module formalizes the stacked network state space, the consensus constraint subspace and
orthogonal averaging projector, the multi-round time-varying consensus subroutine, the mixing
matrix contraction properties and sufficient communication round bounds (both deterministic and in
expectation), and the Metropolis weight construction over $\tau$-connected undirected graph
sequences in Lean with standard axioms.

## Main declarations

* **Network stacked space and consensus geometry**:
  `Papers.«arxiv-2210.03810».NetSpace`, `Papers.«arxiv-2210.03810».netAvg`,
  `Papers.«arxiv-2210.03810».consensusLift`, `Papers.«arxiv-2210.03810».consensusProj`,
  `Papers.«arxiv-2210.03810».consensusSubspace`, `Papers.«arxiv-2210.03810».netAvgCLM`,
  `Papers.«arxiv-2210.03810».consensusLiftCLM`, `Papers.«arxiv-2210.03810».consensusProjCLM`,
  `Papers.«arxiv-2210.03810».consensusProj_eq_kronIdMap`,
  `Papers.«arxiv-2210.03810».norm_netAvg_sq_eq`,
  `Papers.«arxiv-2210.03810».norm_sq_eq_norm_consensusProj_sq_add_norm_sub_sq`,
  `Papers.«arxiv-2210.03810».norm_sub_consensusProj_le_norm_sub_consensusLift`,
  `Papers.«arxiv-2210.03810».norm_sub_consensusProj_le_of_mem_consensusSubspace`.
* **Time-varying mixing matrices, Hilbert lift, and consensus rounds**:
  `Papers.«arxiv-2210.03810».windowProd`, `Papers.«arxiv-2210.03810».IsMixingMatrixSeq`,
  `Papers.«arxiv-2210.03810».IsMixingMatrixSeq.norm_windowProd_sub_consensusProj_le`,
  `Papers.«arxiv-2210.03810».consensusRun`, `Papers.«arxiv-2210.03810».consensusRunLinear`,
  `Papers.«arxiv-2210.03810».consensusRunCLM`,
  `Papers.«arxiv-2210.03810».IsMixingMatrixSeq.norm_consensusRun_sub_consensusProj_le_of_dvd`,
  `Papers.«arxiv-2210.03810».IsMixingMatrixSeq.norm_consensusRun_sub_consensusProj_le`,
  `Papers.«arxiv-2210.03810».commSteps`,
  `Papers.«arxiv-2210.03810».pow_two_mul_le_of_commSteps_le`,
  `Papers.«arxiv-2210.03810».IsMixingMatrixSeq.norm_consensusRun_commSteps_sub_consensusProj_le`,
  `Papers.«arxiv-2210.03810».IsMixingMatrixSeq.integral_norm_consensusRun_sub_consensusProj_sq_le`.
* **Metropolis weights on $\tau$-connected graph sequences and witnesses**:
  `Papers.«arxiv-2210.03810».IsTauConnectedGraphSeq`,
  `Papers.«arxiv-2210.03810».metropolisMatrix`,
  `Papers.«arxiv-2210.03810».metropolisMatrix_mem_doublyStochastic`,
  `Papers.«arxiv-2210.03810».isMixingMatrixSeq_metropolisMatrix`,
  `Papers.«arxiv-2210.03810».lazyPeriodicGraphFinThree`,
  `Papers.«arxiv-2210.03810».isTauConnectedGraphSeq_lazyPeriodicGraphFinThree`,
  `Papers.«arxiv-2210.03810».isMixingMatrixSeq_lazyPeriodicFinThree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.03810v2`):
* Section 1 (`\label{sec:intro}`, `\label{function_FX}`,
  `\label{equiv_main_sum_problem}`): stacked variable `NetSpace`, consensus subspace
  `consensusSubspace`, node average `netAvg`, replication `consensusLift`, and orthogonal consensus
  projection `consensusProj`.
* Section 2.2 (`\label{consensus_procedure}`): Assumption 2.5
  (`\label{w_mixing_matrix}`) as `IsMixingMatrixSeq` with polymorphic Hilbert-space lift
  `IsMixingMatrixSeq.norm_windowProd_sub_consensusProj_le`, $\tau$-connected graph sequences
  `IsTauConnectedGraphSeq`, Metropolis mixing weights `metropolisMatrix` and
  `isMixingMatrixSeq_metropolisMatrix`, and Algorithm 1 (`\label{alg:consensus}`) as
  `consensusRun`.
* Section 3 (`\label{inexact_grad_x_f}`, `\label{ineq_1414}`, `\label{asdfg}`)
  and Appendix C (`\label{app:proof_main_theorem_full}`): norm scaling
  `norm_netAvg_sq_eq`, nearest-point bound `norm_sub_consensusProj_le_of_mem_consensusSubspace`,
  multi-round contraction `IsMixingMatrixSeq.norm_consensusRun_sub_consensusProj_le_of_dvd` and
  `IsMixingMatrixSeq.norm_consensusRun_sub_consensusProj_le`, communication complexity `commSteps`,
  and deterministic / expectation consensus accuracy guarantees.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Network Stacked Space, Consensus Subspace, Average, and Orthogonal Projection -/

section ConsensusGeometry

/-- Stacked network state space equipping `n`-tuples of local node vectors in `E` with the `ℓ²`
product norm (coinciding with the Frobenius norm when `E = ℝ^d`). -/
abbrev NetSpace (n : ℕ) (E : Type*) : Type _ := PiLp 2 (fun _ : Fin n ↦ E)

/-- Uniform node average `(n : ℝ)⁻¹ • ∑ i : Fin n, X i` of a stacked state `X : NetSpace n E`. -/
noncomputable def netAvg {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : E := (n : ℝ)⁻¹ • ∑ i : Fin n, X i

/-- Definitional unfolding of `netAvg`. -/
theorem netAvg_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : netAvg X = (n : ℝ)⁻¹ • ∑ i : Fin n, X i := rfl

/-- Consensus replication map sending `x : E` to the constant tuple `(x, ..., x)`. -/
def consensusLift (n : ℕ) {E : Type*} (x : E) : NetSpace n E :=
  WithLp.toLp 2 (fun _ : Fin n ↦ x)

/-- Definitional unfolding of `consensusLift`. -/
theorem consensusLift_def (n : ℕ) {E : Type*} (x : E) :
    consensusLift n x = WithLp.toLp 2 (fun _ : Fin n ↦ x) := rfl

/-- Coordinate evaluation of `consensusLift`. -/
@[simp, grind =] theorem consensusLift_apply (n : ℕ) {E : Type*} (x : E) (i : Fin n) :
    consensusLift n x i = x := rfl

/-- Consensus projection replacing every node coordinate of `X` by `netAvg X`. -/
noncomputable def consensusProj {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : NetSpace n E := consensusLift n (netAvg X)

/-- Definitional unfolding of `consensusProj`. -/
theorem consensusProj_def {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : consensusProj X = consensusLift n (netAvg X) := rfl

/-- Coordinate evaluation of `consensusProj`. -/
@[simp, grind =] theorem consensusProj_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) (i : Fin n) : consensusProj X i = netAvg X := rfl

/-- Consensus linear subspace consisting of stacked states whose node components all coincide. -/
def consensusSubspace (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℝ E] :
    Submodule ℝ (NetSpace n E) where
  carrier := {X : NetSpace n E | ∀ i j : Fin n, X i = X j}
  zero_mem' _ _ := rfl
  add_mem' hX hY i j := congrArg₂ (· + ·) (hX i j) (hY i j)
  smul_mem' c _ hX i j := congrArg (c • ·) (hX i j)

/-- Definitional carrier characterization of `consensusSubspace`. -/
@[grind =] theorem mem_consensusSubspace_forall_iff {n : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E] {X : NetSpace n E} :
    X ∈ consensusSubspace n E ↔ ∀ i j : Fin n, X i = X j := Iff.rfl

/-- The uniform average of the zero stacked vector is zero. -/
@[simp, grind =] theorem netAvg_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] :
    netAvg (0 : NetSpace n E) = 0 := by
  rw [netAvg_def, WithLp.ofLp_zero]
  simp

/-- `netAvg` preserves vector addition. -/
theorem netAvg_add {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : NetSpace n E) : netAvg (X + Y) = netAvg X + netAvg Y := by
  rw [netAvg_def, netAvg_def, netAvg_def]
  have hadd : ∀ i : Fin n, (X + Y) i = X i + Y i := fun _ ↦ rfl
  simp_rw [hadd, Finset.sum_add_distrib, smul_add]

/-- `netAvg` commutes with real scalar multiplication. -/
theorem netAvg_smul {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (X : NetSpace n E) : netAvg (c • X) = c • netAvg X := by
  rw [netAvg_def, netAvg_def]
  have hsmul : ∀ i : Fin n, (c • X) i = c • X i := fun _ ↦ rfl
  simp_rw [hsmul, ← Finset.smul_sum, smul_comm (n : ℝ)⁻¹ c]

/-- `netAvg` commutes with negation. -/
@[simp] theorem netAvg_neg {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : NetSpace n E) : netAvg (-X) = -netAvg X := by
  rw [netAvg_def, netAvg_def]
  have hneg : ∀ i : Fin n, (-X) i = -(X i) := fun _ ↦ rfl
  simp_rw [hneg, Finset.sum_neg_distrib, smul_neg]

/-- `netAvg` preserves vector subtraction. -/
theorem netAvg_sub {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : NetSpace n E) : netAvg (X - Y) = netAvg X - netAvg Y := by
  rw [sub_eq_add_neg, netAvg_add, netAvg_neg, ← sub_eq_add_neg]

/-- `netAvg` commutes with finite sums. -/
theorem netAvg_sum {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] {ι : Type*}
    (s : Finset ι) (f : ι → NetSpace n E) :
    netAvg (∑ a ∈ s, f a) = ∑ a ∈ s, netAvg (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, netAvg_add, ih]

/-- Replicating the zero vector produces the zero stacked vector. -/
@[simp] theorem consensusLift_zero (n : ℕ) {E : Type*} [AddCommGroup E] :
    consensusLift n (0 : E) = 0 := rfl

/-- `consensusLift` preserves vector addition. -/
theorem consensusLift_add (n : ℕ) {E : Type*} [AddCommGroup E] (x y : E) :
    consensusLift n (x + y) = consensusLift n x + consensusLift n y := rfl

/-- `consensusLift` commutes with real scalar multiplication. -/
theorem consensusLift_smul (n : ℕ) {E : Type*} [SMul ℝ E] (c : ℝ) (x : E) :
    consensusLift n (c • x) = c • consensusLift n x := rfl

/-- `consensusLift` commutes with negation. -/
@[simp] theorem consensusLift_neg (n : ℕ) {E : Type*} [AddCommGroup E] (x : E) :
    consensusLift n (-x) = -consensusLift n x := rfl

/-- `consensusLift` preserves vector subtraction. -/
theorem consensusLift_sub (n : ℕ) {E : Type*} [AddCommGroup E] (x y : E) :
    consensusLift n (x - y) = consensusLift n x - consensusLift n y := rfl

/-- On a nonempty network (`NeZero n`), `consensusLift n` is injective. -/
theorem consensusLift_injective (n : ℕ) [NeZero n] {E : Type*} :
    Function.Injective (consensusLift n (E := E)) := fun _ _ h ↦
  congrArg (fun X : NetSpace n E ↦ X 0) h

/-- The consensus projection of zero is zero. -/
@[simp] theorem consensusProj_zero {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] :
    consensusProj (0 : NetSpace n E) = 0 := by
  rw [consensusProj_def, netAvg_zero, consensusLift_zero]

/-- `consensusProj` preserves vector addition. -/
theorem consensusProj_add {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : NetSpace n E) : consensusProj (X + Y) = consensusProj X + consensusProj Y := by
  rw [consensusProj_def, netAvg_add, consensusLift_add]; rfl

/-- `consensusProj` commutes with real scalar multiplication. -/
theorem consensusProj_smul {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (X : NetSpace n E) : consensusProj (c • X) = c • consensusProj X := by
  rw [consensusProj_def, netAvg_smul, consensusLift_smul]; rfl

/-- `consensusProj` commutes with negation. -/
@[simp] theorem consensusProj_neg {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : NetSpace n E) : consensusProj (-X) = -consensusProj X := by
  rw [consensusProj_def, netAvg_neg, consensusLift_neg]; rfl

/-- `consensusProj` preserves vector subtraction. -/
theorem consensusProj_sub {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X Y : NetSpace n E) : consensusProj (X - Y) = consensusProj X - consensusProj Y := by
  rw [consensusProj_def, netAvg_sub, consensusLift_sub]; rfl

/-- On a nonempty network, the uniform average of `consensusLift n x` is `x`. -/
@[simp] theorem netAvg_consensusLift {n : ℕ} [NeZero n] {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (x : E) : netAvg (consensusLift n x) = x := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [netAvg_def]
  simp only [consensusLift_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- `consensusProj` fixes every replicated consensus state `consensusLift n x`. -/
@[simp] theorem consensusProj_consensusLift {n : ℕ} {E : Type*}
    [AddCommMonoid E] [Module ℝ E] (x : E) :
    consensusProj (consensusLift n x) = consensusLift n x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    rw [consensusProj_def, netAvg_consensusLift]

/-- `consensusProj` is idempotent. -/
@[simp] theorem consensusProj_idem {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : consensusProj (consensusProj X) = consensusProj X :=
  consensusProj_consensusLift (netAvg X)

/-- `consensusProj` preserves the network-wide uniform average `netAvg`. -/
@[simp] theorem netAvg_consensusProj {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X : NetSpace n E) : netAvg (consensusProj X) = netAvg X := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [netAvg_def]
  · have : NeZero n := ⟨hn.ne'⟩
    exact netAvg_consensusLift (netAvg X)

/-- The disagreement component `X - consensusProj X` has zero network average. -/
@[simp] theorem netAvg_sub_consensusProj {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : NetSpace n E) : netAvg (X - consensusProj X) = 0 := by
  rw [netAvg_sub, netAvg_consensusProj, sub_self]

/-- The disagreement component `X - consensusProj X` lies in the kernel of `consensusProj`. -/
@[simp] theorem consensusProj_sub_consensusProj {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : NetSpace n E) : consensusProj (X - consensusProj X) = 0 := by
  rw [consensusProj_sub, consensusProj_idem, sub_self]

/-- Every replicated vector `consensusLift n x` belongs to `consensusSubspace n E`. -/
theorem consensusLift_mem_consensusSubspace {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x : E) : consensusLift n x ∈ consensusSubspace n E := fun _ _ ↦ rfl

/-- Every projected state `consensusProj X` belongs to `consensusSubspace n E`. -/
theorem consensusProj_mem_consensusSubspace {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : NetSpace n E) : consensusProj X ∈ consensusSubspace n E :=
  consensusLift_mem_consensusSubspace (netAvg X)

/-- A stacked state belongs to `consensusSubspace n E` iff it is fixed by `consensusProj`. -/
theorem mem_consensusSubspace_iff {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : NetSpace n E} : X ∈ consensusSubspace n E ↔ consensusProj X = X := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ consensusProj_mem_consensusSubspace X⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact Fin.elim0 i
  · have : NeZero n := ⟨hn.ne'⟩
    have hconst : X = consensusLift n (X 0) := by ext i; exact hX i 0
    rw [hconst, consensusProj_consensusLift]

/-- A stacked state belongs to `consensusSubspace n E` iff it equals `consensusLift n x`. -/
theorem mem_consensusSubspace_iff_exists {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : NetSpace n E} : X ∈ consensusSubspace n E ↔ ∃ x : E, consensusLift n x = X := by
  refine ⟨fun hX ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ consensusLift_mem_consensusSubspace x⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, by ext i; exact Fin.elim0 i⟩
  · have : NeZero n := ⟨hn.ne'⟩
    exact ⟨X 0, by ext i; exact (hX i 0).symm⟩

section HilbertGeometry

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `consensusProj` coincides with the Kronecker lift of `Matrix.completeConsensus (Fin n)`. -/
theorem consensusProj_eq_kronIdMap (X : NetSpace n E) :
    consensusProj X = Matrix.kronIdMap (Matrix.completeConsensus (Fin n)) X := by
  ext i
  simp [consensusProj, netAvg, Matrix.kronIdMap_apply, Matrix.completeConsensus_apply,
    Finset.smul_sum]

/-- Disagreement `X - consensusProj X` coincides with the Kronecker lift of
`Matrix.consensusProjMatrix (Fin n)`. -/
theorem sub_consensusProj_eq_kronIdMap (X : NetSpace n E) :
    X - consensusProj X = Matrix.kronIdMap (Matrix.consensusProjMatrix (Fin n)) X := by
  rw [Matrix.consensusProjMatrix_def, Matrix.kronIdMap_sub, Matrix.kronIdMap_id,
    LinearMap.sub_apply, LinearMap.id_apply, consensusProj_eq_kronIdMap]
  congr 2; ext i j; simp [Matrix.completeConsensus_apply]

/-- Inner product of two consensus-replicated vectors scales by the node count `n`. -/
theorem inner_consensusLift (n : ℕ) (x y : E) :
    ⟪consensusLift n x, consensusLift n y⟫_ℝ = (n : ℝ) * ⟪x, y⟫_ℝ := by
  simp [PiLp.inner_apply, Finset.sum_const, nsmul_eq_mul]

omit [InnerProductSpace ℝ E] in
/-- Squared `L²` norm of `consensusLift n x` equals `(n : ℝ) * ‖x‖ ^ 2`. -/
theorem norm_consensusLift_sq (n : ℕ) (x : E) :
    ‖consensusLift n x‖ ^ 2 = (n : ℝ) * ‖x‖ ^ 2 := by
  simp [PiLp.norm_sq_eq_of_L2, Finset.sum_const, nsmul_eq_mul]

omit [InnerProductSpace ℝ E] in
/-- `L²` norm of `consensusLift n x` equals `Real.sqrt n * ‖x‖`. -/
theorem norm_consensusLift (n : ℕ) (x : E) :
    ‖consensusLift n x‖ = Real.sqrt n * ‖x‖ := by
  have hsq : ‖consensusLift n x‖ ^ 2 = (Real.sqrt n * ‖x‖) ^ 2 := by
    rw [norm_consensusLift_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Squared `L²` norm of `consensusProj X` equals `(n : ℝ) * ‖netAvg X‖ ^ 2`. -/
theorem norm_consensusProj_sq (X : NetSpace n E) :
    ‖consensusProj X‖ ^ 2 = (n : ℝ) * ‖netAvg X‖ ^ 2 :=
  norm_consensusLift_sq n (netAvg X)

/-- Squared norm of the node average equals `(n : ℝ)⁻¹ * ‖consensusProj X‖ ^ 2`. -/
theorem norm_netAvg_sq_eq (X : NetSpace n E) :
    ‖netAvg X‖ ^ 2 = (n : ℝ)⁻¹ * ‖consensusProj X‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [netAvg, consensusProj]
  · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [norm_consensusProj_sq, inv_mul_cancel_left₀ hne]

/-- Disagreement `X - consensusProj X` is orthogonal to every replicated state `consensusLift n y`.
-/
theorem inner_sub_consensusProj_consensusLift (X : NetSpace n E) (y : E) :
    ⟪X - consensusProj X, consensusLift n y⟫_ℝ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PiLp.inner_apply]
  · have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsum : ∑ i : Fin n, (X - consensusProj X) i = 0 := by
      simp only [PiLp.sub_apply, consensusProj_apply, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℝ, netAvg_def, smul_smul, mul_inv_cancel₀ hne, one_smul,
        sub_self]
    simp only [PiLp.inner_apply, consensusLift_apply]
    rw [← sum_inner, hsum, inner_zero_left]

/-- Disagreement `X - consensusProj X` is orthogonal to every element of `consensusSubspace n E`.
-/
theorem inner_sub_consensusProj_of_mem_consensusSubspace (X : NetSpace n E) {Y : NetSpace n E}
    (hY : Y ∈ consensusSubspace n E) : ⟪X - consensusProj X, Y⟫_ℝ = 0 := by
  obtain ⟨y, rfl⟩ := mem_consensusSubspace_iff_exists.mp hY
  exact inner_sub_consensusProj_consensusLift X y

/-- Pythagorean decomposition `‖X‖ ^ 2 = ‖consensusProj X‖ ^ 2 + ‖X - consensusProj X‖ ^ 2`. -/
theorem norm_sq_eq_norm_consensusProj_sq_add_norm_sub_sq (X : NetSpace n E) :
    ‖X‖ ^ 2 = ‖consensusProj X‖ ^ 2 + ‖X - consensusProj X‖ ^ 2 := by
  have horth : ⟪consensusProj X, X - consensusProj X⟫_ℝ = 0 := by
    rw [real_inner_comm, consensusProj_def]
    exact inner_sub_consensusProj_consensusLift X (netAvg X)
  conv_lhs => rw [← add_sub_cancel (consensusProj X) X]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- Orthogonal projection onto the consensus subspace is `1`-nonexpansive. -/
theorem norm_consensusProj_le (X : NetSpace n E) : ‖consensusProj X‖ ≤ ‖X‖ := by
  have hsq : ‖consensusProj X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    linarith [norm_sq_eq_norm_consensusProj_sq_add_norm_sub_sq X, sq_nonneg ‖X - consensusProj X‖]
  exact le_of_sq_le_sq hsq (norm_nonneg X)

/-- Projection onto the disagreement complement `I - Π_C` is `1`-nonexpansive. -/
theorem norm_sub_consensusProj_le (X : NetSpace n E) : ‖X - consensusProj X‖ ≤ ‖X‖ := by
  have hsq : ‖X - consensusProj X‖ ^ 2 ≤ ‖X‖ ^ 2 := by
    linarith [norm_sq_eq_norm_consensusProj_sq_add_norm_sub_sq X, sq_nonneg ‖consensusProj X‖]
  exact le_of_sq_le_sq hsq (norm_nonneg X)

/-- Nearest-point optimality of `consensusProj X` among all replicated vectors `consensusLift n y`.
-/
theorem norm_sub_consensusProj_le_norm_sub_consensusLift (X : NetSpace n E) (y : E) :
    ‖X - consensusProj X‖ ≤ ‖X - consensusLift n y‖ := by
  have hdecomp : X - consensusLift n y =
      (X - consensusProj X) + consensusLift n (netAvg X - y) := by
    rw [consensusLift_sub, ← consensusProj_def]; abel
  have horth : ⟪X - consensusProj X, consensusLift n (netAvg X - y)⟫_ℝ = 0 :=
    inner_sub_consensusProj_consensusLift X (netAvg X - y)
  have hsq : ‖X - consensusProj X‖ ^ 2 ≤ ‖X - consensusLift n y‖ ^ 2 := by
    rw [hdecomp, norm_add_sq_real, horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖consensusLift n (netAvg X - y)‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Nearest-point optimality of `consensusProj X` over `consensusSubspace n E`. -/
theorem norm_sub_consensusProj_le_of_mem_consensusSubspace (X : NetSpace n E) {Y : NetSpace n E}
    (hY : Y ∈ consensusSubspace n E) : ‖X - consensusProj X‖ ≤ ‖X - Y‖ := by
  obtain ⟨y, rfl⟩ := mem_consensusSubspace_iff_exists.mp hY
  exact norm_sub_consensusProj_le_norm_sub_consensusLift X y

/-- Cauchy–Schwarz bound `‖netAvg X‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖X‖ ^ 2` for the network average. -/
theorem norm_netAvg_sq_le (X : NetSpace n E) :
    ‖netAvg X‖ ^ 2 ≤ (n : ℝ)⁻¹ * ‖X‖ ^ 2 := by
  rw [norm_netAvg_sq_eq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_consensusProj_le X) 2)
    (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Norm bound `‖netAvg X‖ ≤ (Real.sqrt n)⁻¹ * ‖X‖` for the network average. -/
theorem norm_netAvg_le (X : NetSpace n E) : ‖netAvg X‖ ≤ (Real.sqrt n)⁻¹ * ‖X‖ := by
  have hsq : ‖netAvg X‖ ^ 2 ≤ ((Real.sqrt n)⁻¹ * ‖X‖) ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact norm_netAvg_sq_le X
  exact le_of_sq_le_sq hsq (by positivity)

end HilbertGeometry

/-- Continuous linear map wrapper `NetSpace n E →L[ℝ] E` for `netAvg`. -/
noncomputable def netAvgCLM (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    NetSpace n E →L[ℝ] E :=
  LinearMap.mkContinuous { toFun := netAvg, map_add' := netAvg_add, map_smul' := netAvg_smul }
    (Real.sqrt n)⁻¹ norm_netAvg_le

/-- Evaluation of `netAvgCLM` agrees with `netAvg`. -/
@[simp, grind =] theorem netAvgCLM_apply (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : NetSpace n E) : netAvgCLM n E X = netAvg X := by rfl

/-- Continuous linear map wrapper `E →L[ℝ] NetSpace n E` for `consensusLift n`. -/
noncomputable def consensusLiftCLM (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : E →L[ℝ] NetSpace n E :=
  LinearMap.mkContinuous
    { toFun := consensusLift n, map_add' := consensusLift_add n, map_smul' := consensusLift_smul n }
    (Real.sqrt n) (fun x ↦ (norm_consensusLift n x).le)

/-- Evaluation of `consensusLiftCLM` agrees with `consensusLift`. -/
@[simp, grind =] theorem consensusLiftCLM_apply (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : consensusLiftCLM n E x = consensusLift n x := by rfl

/-- Continuous linear map wrapper `NetSpace n E →L[ℝ] NetSpace n E` for `consensusProj`. -/
noncomputable def consensusProjCLM (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : NetSpace n E →L[ℝ] NetSpace n E :=
  (consensusLiftCLM n E).comp (netAvgCLM n E)

/-- Evaluation of `consensusProjCLM` agrees with `consensusProj`. -/
@[simp, grind =] theorem consensusProjCLM_apply (n : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : NetSpace n E) : consensusProjCLM n E X = consensusProj X := by rfl

/-- Continuity of `netAvg` on `NetSpace n E`. -/
theorem continuous_netAvg {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Continuous (netAvg (n := n) (E := E)) := (netAvgCLM n E).continuous

/-- Continuity of `consensusLift n` from `E` to `NetSpace n E`. -/
theorem continuous_consensusLift {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Continuous (consensusLift n (E := E)) :=
  (consensusLiftCLM n E).continuous

/-- Continuity of `consensusProj` on `NetSpace n E`. -/
theorem continuous_consensusProj {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Continuous (consensusProj (n := n) (E := E)) :=
  (consensusProjCLM n E).continuous

end ConsensusGeometry

/-! ### 2. Time-Varying Mixing Matrices, Polymorphic Hilbert Lift, and Consensus Subroutine -/

section MixingAndConsensus

/-- Sliding `τ`-step mixing matrix product `W k * W (k - 1) * ⋯ * W (k + 1 - τ)` at step `k`. -/
def windowProd {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (k τ : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.transitionProd W (k + 1 - τ) τ

/-- Definitional unfolding of `windowProd`. -/
theorem windowProd_def {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (k τ : ℕ) :
    windowProd W k τ = Matrix.transitionProd W (k + 1 - τ) τ := rfl

/-- `windowProd` expressed as `Matrix.transitionProd`. -/
theorem windowProd_eq_transitionProd {n : ℕ} (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (k τ : ℕ) :
    windowProd W k τ = Matrix.transitionProd W (k + 1 - τ) τ := rfl

/-- Time-varying mixing matrix conditions over a sequence of undirected communication graphs `G`:
positive window length `0 < τ`, spectral gap parameter `lam ∈ (0, 1)`, off-diagonal sparsity
respecting `G k`, row and column sum preservation (`W k *ᵥ 1 = 1` and `1 ᵥ* W k = 1`), and
`τ`-window contraction `(1 - lam)` on scalar disagreement vectors. -/
def IsMixingMatrixSeq {n : ℕ} (G : ℕ → SimpleGraph (Fin n))
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (τ : ℕ) (lam : ℝ) : Prop :=
  0 < τ ∧ 0 < lam ∧ lam < 1 ∧
    (∀ k (i j : Fin n), i ≠ j → ¬ (G k).Adj i j → W k i j = 0) ∧
    (∀ k, W k *ᵥ 1 = 1) ∧ (∀ k, 1 ᵥ* W k = 1) ∧
    (∀ k, τ ≤ k + 1 → ∀ x : NetSpace n ℝ,
      ‖Matrix.kronIdMap (windowProd W k τ) x - consensusProj x‖ ≤
        (1 - lam) * ‖x - consensusProj x‖)

/-- Definitional unfolding of `IsMixingMatrixSeq`. -/
theorem isMixingMatrixSeq_def {n : ℕ} (G : ℕ → SimpleGraph (Fin n))
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (τ : ℕ) (lam : ℝ) :
    IsMixingMatrixSeq G W τ lam ↔
      0 < τ ∧ 0 < lam ∧ lam < 1 ∧
        (∀ k (i j : Fin n), i ≠ j → ¬ (G k).Adj i j → W k i j = 0) ∧
        (∀ k, W k *ᵥ 1 = 1) ∧ (∀ k, 1 ᵥ* W k = 1) ∧
        (∀ k, τ ≤ k + 1 → ∀ x : NetSpace n ℝ,
          ‖Matrix.kronIdMap (windowProd W k τ) x - consensusProj x‖ ≤
            (1 - lam) * ‖x - consensusProj x‖) := Iff.rfl

private lemma sum_row_of_mulVec_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A *ᵥ 1 = 1)
    (i : Fin n) : ∑ j : Fin n, A i j = 1 := by
  simpa [Matrix.mulVec, dotProduct] using congrFun hA i

private lemma sum_col_of_one_vecMul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : 1 ᵥ* A = 1)
    (j : Fin n) : ∑ i : Fin n, A i j = 1 := by
  simpa [Matrix.vecMul, dotProduct] using congrFun hA j

private lemma transitionProd_mulVec_one {n : ℕ} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hrow : ∀ k, W k *ᵥ 1 = 1) (s d : ℕ) : Matrix.transitionProd W s d *ᵥ 1 = 1 := by
  induction d with
  | zero => simp
  | succ d ih => rw [Matrix.transitionProd_succ, ← Matrix.mulVec_mulVec, ih, hrow]

private lemma mul_completeConsensus_of_mulVec_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A *ᵥ 1 = 1) :
    A * Matrix.completeConsensus (Fin n) = Matrix.completeConsensus (Fin n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul,
    sum_row_of_mulVec_one hA i, one_mul]

private lemma sub_completeConsensus_kronIdMap_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {M : Matrix (Fin n) (Fin n) ℝ} (hM : M *ᵥ 1 = 1) (X : NetSpace n E) :
    Matrix.kronIdMap M X - consensusProj X =
      Matrix.kronIdMap (M - Matrix.completeConsensus (Fin n)) (X - consensusProj X) := by
  let J := Matrix.completeConsensus (Fin n)
  have hP : (M - J) * (1 - J) = M - J := by
    rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, mul_completeConsensus_of_mulVec_one hM,
      Matrix.completeConsensus_mul_self]; abel
  have h1J : Matrix.kronIdMap (1 - J) X = X - consensusProj X := by
    rw [Matrix.kronIdMap_sub, Matrix.kronIdMap_id, LinearMap.sub_apply, LinearMap.id_apply,
      consensusProj_eq_kronIdMap]
  rw [← h1J, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul, hP, Matrix.kronIdMap_sub,
    LinearMap.sub_apply, consensusProj_eq_kronIdMap]

namespace IsMixingMatrixSeq

variable {n : ℕ} {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
  {τ : ℕ} {lam : ℝ}

/-- Window length `τ` is strictly positive. -/
theorem tau_pos (h : IsMixingMatrixSeq G W τ lam) : 0 < τ := h.1

/-- Spectral contraction gap `lam` is strictly positive. -/
theorem lam_pos (h : IsMixingMatrixSeq G W τ lam) : 0 < lam := h.2.1

/-- Spectral contraction gap `lam` is strictly less than `1`. -/
theorem lam_lt_one (h : IsMixingMatrixSeq G W τ lam) : lam < 1 := h.2.2.1

/-- One-window contraction factor `1 - lam` is strictly positive. -/
theorem one_sub_lam_pos (h : IsMixingMatrixSeq G W τ lam) : 0 < 1 - lam :=
  sub_pos.mpr h.lam_lt_one

/-- One-window contraction factor `1 - lam` is nonnegative. -/
theorem one_sub_lam_nonneg (h : IsMixingMatrixSeq G W τ lam) : 0 ≤ 1 - lam :=
  h.one_sub_lam_pos.le

/-- Off-diagonal entries of `W k` vanish outside edges of `G k`. -/
theorem zero_of_not_adj (h : IsMixingMatrixSeq G W τ lam) (k : ℕ) {i j : Fin n}
    (hij : i ≠ j) (hnadj : ¬ (G k).Adj i j) : W k i j = 0 := h.2.2.2.1 k i j hij hnadj

/-- Right all-ones eigenvector condition `W k *ᵥ 1 = 1`. -/
theorem mulVec_one (h : IsMixingMatrixSeq G W τ lam) (k : ℕ) : W k *ᵥ 1 = 1 := h.2.2.2.2.1 k

/-- Left all-ones eigenvector condition `1 ᵥ* W k = 1`. -/
theorem one_vecMul (h : IsMixingMatrixSeq G W τ lam) (k : ℕ) : 1 ᵥ* W k = 1 := h.2.2.2.2.2.1 k

/-- Scalar `τ`-window consensus contraction on `NetSpace n ℝ`. -/
theorem norm_windowProd_sub_consensusProj_real_le (h : IsMixingMatrixSeq G W τ lam) {k : ℕ}
    (hk : τ ≤ k + 1) (x : NetSpace n ℝ) :
    ‖Matrix.kronIdMap (windowProd W k τ) x - consensusProj x‖ ≤
      (1 - lam) * ‖x - consensusProj x‖ := h.2.2.2.2.2.2 k hk x

/-- Polymorphic Hilbert-space lift of the `τ`-window contraction inequality to `NetSpace n E` for
any real inner product space `E`. -/
theorem norm_windowProd_sub_consensusProj_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (h : IsMixingMatrixSeq G W τ lam) {k : ℕ} (hk : τ ≤ k + 1)
    (X : NetSpace n E) :
    ‖Matrix.kronIdMap (windowProd W k τ) X - consensusProj X‖ ≤
      (1 - lam) * ‖X - consensusProj X‖ := by
  let M := windowProd W k τ
  let J := Matrix.completeConsensus (Fin n)
  let P := M - J
  have hM1 : M *ᵥ 1 = 1 := transitionProd_mulVec_one h.mulVec_one (k + 1 - τ) τ
  rw [sub_completeConsensus_kronIdMap_eq hM1 X]
  set c := 1 - lam
  have hc : 0 ≤ c := h.one_sub_lam_nonneg
  have hHerm : (c ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Pᵀ * P).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPSD : (c ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Pᵀ * P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.transpose_transpose, sub_nonneg]
    let x : NetSpace n ℝ := WithLp.toLp 2 z
    have hsub : Matrix.kronIdMap M x - consensusProj x = Matrix.kronIdMap P x := by
      rw [consensusProj_eq_kronIdMap, ← LinearMap.sub_apply, ← Matrix.kronIdMap_sub]
    have hPx : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) = ‖Matrix.kronIdMap M x - consensusProj x‖ ^ 2 := by
      rw [hsub, PiLp.norm_sq_eq_of_L2]
      simp [x, Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct, sq]
    have hzx : z ⬝ᵥ z = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [x, dotProduct, sq]
    have hle : ‖Matrix.kronIdMap M x - consensusProj x‖ ≤ c * ‖x‖ :=
      (h.norm_windowProd_sub_consensusProj_real_le hk x).trans
        (mul_le_mul_of_nonneg_left (norm_sub_consensusProj_le x) hc)
    rw [hPx, hzx, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  exact Matrix.norm_kronIdMap_le_of_mul_transpose hc hPSD (X - consensusProj X)

end IsMixingMatrixSeq

/-- Multi-round time-varying consensus subroutine starting at global communication clock `t₀` and
iterating `Z^{r+1} = (W (t₀ + r) ⊗ I_E) Z^r` for `r = 0, ..., T - 1`. -/
def consensusRun {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℕ) : ℕ → NetSpace n E → NetSpace n E
  | 0 => fun Z ↦ Z
  | T + 1 => fun Z ↦
      let prev := consensusRun W t₀ T Z
      WithLp.toLp 2 fun i ↦ ∑ j : Fin n, W (t₀ + T) i j • prev j

/-- Zero communication rounds leave the stacked state unchanged. -/
@[simp, grind =] theorem consensusRun_zero {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ : ℕ) (Z : NetSpace n E) :
    consensusRun W t₀ 0 Z = Z := rfl

/-- Coordinate recurrence for `consensusRun` at `T + 1` rounds. -/
theorem consensusRun_succ_apply {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z : NetSpace n E) (i : Fin n) :
    consensusRun W t₀ (T + 1) Z i = ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T Z j := rfl

/-- Over any real inner product space `E`, round `T + 1` of `consensusRun` applies
`Matrix.kronIdMap (W (t₀ + T))`. -/
@[simp, grind =] theorem consensusRun_succ {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z : NetSpace n E) :
    consensusRun W t₀ (T + 1) Z = Matrix.kronIdMap (W (t₀ + T)) (consensusRun W t₀ T Z) := rfl

/-- Over any real inner product space `E`, `T` rounds of `consensusRun` equal the Kronecker lift
of `Matrix.transitionProd W t₀ T`. -/
theorem consensusRun_eq_kronIdMap_transitionProd {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z : NetSpace n E) :
    consensusRun W t₀ T Z = Matrix.kronIdMap (Matrix.transitionProd W t₀ T) Z := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [consensusRun_succ, ih, ← LinearMap.comp_apply, ← Matrix.kronIdMap_mul,
      Matrix.transitionProd_succ]

/-- Semigroup composition of consecutive `consensusRun` blocks advancing the clock from `t₀` to
`t₀ + T₁`. -/
theorem consensusRun_add {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T₁ T₂ : ℕ) (Z : NetSpace n E) :
    consensusRun W t₀ (T₁ + T₂) Z = consensusRun W (t₀ + T₁) T₂ (consensusRun W t₀ T₁ Z) := by
  induction T₂ with
  | zero => rfl
  | succ T₂ ih => ext i; simp only [Nat.add_succ, consensusRun_succ_apply, ih, Nat.add_assoc]

/-- `consensusRun` maps the zero vector to zero. -/
@[simp] theorem consensusRun_zero_vec {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) :
    consensusRun W t₀ T (0 : NetSpace n E) = 0 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    ext i
    change ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T (0 : NetSpace n E) j = 0
    rw [ih]
    exact Finset.sum_eq_zero fun j _ ↦ smul_zero (W (t₀ + T) i j)

/-- `consensusRun` preserves vector addition. -/
theorem consensusRun_add_vec {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z₁ Z₂ : NetSpace n E) :
    consensusRun W t₀ T (Z₁ + Z₂) = consensusRun W t₀ T Z₁ + consensusRun W t₀ T Z₂ := by
  induction T with
  | zero => rfl
  | succ T ih =>
    ext i
    change ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T (Z₁ + Z₂) j =
      (∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T Z₁ j) +
        ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T Z₂ j
    rw [ih, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ smul_add (W (t₀ + T) i j) _ _

/-- `consensusRun` commutes with real scalar multiplication. -/
theorem consensusRun_smul {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (c : ℝ) (Z : NetSpace n E) :
    consensusRun W t₀ T (c • Z) = c • consensusRun W t₀ T Z := by
  induction T with
  | zero => rfl
  | succ T ih =>
    ext i
    change ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T (c • Z) j =
      c • ∑ j : Fin n, W (t₀ + T) i j • consensusRun W t₀ T Z j
    rw [ih, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm (W (t₀ + T) i j) c _

/-- `consensusRun` preserves vector subtraction. -/
theorem consensusRun_sub {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z₁ Z₂ : NetSpace n E) :
    consensusRun W t₀ T (Z₁ - Z₂) = consensusRun W t₀ T Z₁ - consensusRun W t₀ T Z₂ := by
  have hneg : consensusRun W t₀ T (-Z₂) = -consensusRun W t₀ T Z₂ := by
    simpa only [neg_one_smul] using consensusRun_smul W t₀ T (-1) Z₂
  rw [sub_eq_add_neg, consensusRun_add_vec, hneg, ← sub_eq_add_neg]

/-- Linear map packaging of `consensusRun W t₀ T`. -/
def consensusRunLinear {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) : NetSpace n E →ₗ[ℝ] NetSpace n E where
  toFun := consensusRun W t₀ T
  map_add' := consensusRun_add_vec W t₀ T
  map_smul' := consensusRun_smul W t₀ T

/-- Evaluation of `consensusRunLinear` agrees with `consensusRun`. -/
@[simp, grind =] theorem consensusRunLinear_apply {n : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z : NetSpace n E) :
    consensusRunLinear W t₀ T Z = consensusRun W t₀ T Z := rfl

/-- Linearity identity for `consensusRun` on linear combinations `a • Z₁ + b • Z₂`. -/
theorem consensusRun_linear {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (a b : ℝ) (Z₁ Z₂ : NetSpace n E) :
    consensusRun W t₀ T (a • Z₁ + b • Z₂) =
      a • consensusRun W t₀ T Z₁ + b • consensusRun W t₀ T Z₂ := by
  rw [consensusRun_add_vec, consensusRun_smul, consensusRun_smul]

/-- Continuous linear map packaging of `consensusRun W t₀ T` over a real inner product space `E`.
-/
noncomputable def consensusRunCLM {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) :
    NetSpace n E →L[ℝ] NetSpace n E := Matrix.kronIdCLM (Matrix.transitionProd W t₀ T)

/-- Evaluation of `consensusRunCLM` agrees with `consensusRun`. -/
@[simp, grind =] theorem consensusRunCLM_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) (Z : NetSpace n E) :
    consensusRunCLM W t₀ T Z = consensusRun W t₀ T Z := by
  rw [consensusRunCLM, Matrix.kronIdCLM_apply, consensusRun_eq_kronIdMap_transitionProd]

/-- Continuity of `consensusRun W t₀ T` on `NetSpace n E`. -/
theorem continuous_consensusRun {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) :
    Continuous (consensusRun W t₀ T : NetSpace n E → NetSpace n E) := by
  have heq : (consensusRun W t₀ T : NetSpace n E → NetSpace n E) = ⇑(consensusRunCLM W t₀ T) :=
    funext fun Z ↦ (consensusRunCLM_apply W t₀ T Z).symm
  exact heq ▸ (consensusRunCLM W t₀ T).continuous

/-- Composition of `consensusRun W t₀ T` with a strongly measurable map is strongly measurable. -/
theorem stronglyMeasurable_consensusRun {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ)
    {Z : Ω → NetSpace n E} (hZ : StronglyMeasurable Z) :
    StronglyMeasurable (fun ω ↦ consensusRun W t₀ T (Z ω)) :=
  (continuous_consensusRun W t₀ T).comp_stronglyMeasurable hZ

/-- Under column-sum preservation `1 ᵥ* W k = 1`, `consensusRun` preserves `netAvg`. -/
theorem netAvg_consensusRun {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ k, 1 ᵥ* W k = 1) (t₀ T : ℕ)
    (Z : NetSpace n E) : netAvg (consensusRun W t₀ T Z) = netAvg Z := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hsum : ∑ i : Fin n, consensusRun W t₀ (T + 1) Z i =
        ∑ j : Fin n, consensusRun W t₀ T Z j := by
      simp only [consensusRun_succ_apply]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_smul, sum_col_of_one_vecMul (hcol (t₀ + T)) j, one_smul]
    rw [netAvg_def, hsum, ← netAvg_def, ih]

/-- Under column-sum preservation `1 ᵥ* W k = 1`, `consensusRun` preserves `consensusProj`. -/
theorem consensusProj_consensusRun {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hcol : ∀ k, 1 ᵥ* W k = 1) (t₀ T : ℕ)
    (Z : NetSpace n E) : consensusProj (consensusRun W t₀ T Z) = consensusProj Z := by
  rw [consensusProj_def, netAvg_consensusRun hcol, ← consensusProj_def]

/-- Under row-sum preservation `W k *ᵥ 1 = 1`, `consensusRun` fixes `consensusLift n x`. -/
theorem consensusRun_consensusLift {n : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hrow : ∀ k, W k *ᵥ 1 = 1) (t₀ T : ℕ) (x : E) :
    consensusRun W t₀ T (consensusLift n x) = consensusLift n x := by
  induction T with
  | zero => rfl
  | succ T ih =>
    ext i; rw [consensusRun_succ_apply, ih]
    simp [← Finset.sum_smul, sum_row_of_mulVec_one (hrow (t₀ + T)) i]

/-- Under row-sum preservation `W k *ᵥ 1 = 1`, every state in `consensusSubspace n E` is a fixed
point of `consensusRun`. -/
theorem consensusRun_of_mem_consensusSubspace {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : ℕ → Matrix (Fin n) (Fin n) ℝ} (hrow : ∀ k, W k *ᵥ 1 = 1) (t₀ T : ℕ) {Z : NetSpace n E}
    (hZ : Z ∈ consensusSubspace n E) : consensusRun W t₀ T Z = Z := by
  obtain ⟨x, rfl⟩ := mem_consensusSubspace_iff_exists.mp hZ
  exact consensusRun_consensusLift hrow t₀ T x

/-- Doubly stochastic transition steps never expand consensus disagreement on `NetSpace n E`. -/
theorem norm_consensusRun_sub_consensusProj_le_self_of_doublyStochastic {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hdoubly : ∀ k, W k ∈ doublyStochastic ℝ (Fin n)) (t₀ T : ℕ) (Z : NetSpace n E) :
    ‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ ‖Z - consensusProj Z‖ := by
  let M := Matrix.transitionProd W t₀ T
  let J := Matrix.completeConsensus (Fin n)
  let P := M - J
  have hM : M ∈ doublyStochastic ℝ (Fin n) :=
    Matrix.transitionProd_mem_doublyStochastic hdoubly _ _
  have hM1 : M *ᵥ 1 = 1 := mulVec_one_of_mem_doublyStochastic hM
  rw [consensusRun_eq_kronIdMap_transitionProd, sub_completeConsensus_kronIdMap_eq hM1 Z]
  have hHerm : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Pᵀ * P).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hPSD : ((1 : ℝ) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) - Pᵀ * P).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun z ↦ ?_
    rw [star_trivial, one_pow, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.transpose_transpose, sub_nonneg]
    have hPz : (P *ᵥ z) ⬝ᵥ (P *ᵥ z) =
        ∑ i : Fin n, ((M *ᵥ z) i - (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin n, z j) ^ 2 := by
      simp [P, J, Matrix.sub_mulVec, Matrix.completeConsensus_mulVec_apply, dotProduct, sq]
    rw [hPz]
    exact (Matrix.sum_sub_mean_sq_transitionProd_le hdoubly t₀ T z).trans
      (Matrix.sum_sub_mean_sq_le_dotProduct z)
  simpa using Matrix.norm_kronIdMap_le_of_mul_transpose zero_le_one hPSD (Z - consensusProj Z)

namespace IsMixingMatrixSeq

variable {n : ℕ} {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
  {τ : ℕ} {lam : ℝ}

/-- Multi-block consensus contraction over `T` communication rounds whenever `τ ∣ T`. -/
theorem norm_consensusRun_sub_consensusProj_le_of_dvd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ) {T : ℕ}
    (hdvd : τ ∣ T) (Z : NetSpace n E) :
    ‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ (1 - lam) ^ (T / τ) * ‖Z - consensusProj Z‖ := by
  obtain ⟨q, rfl⟩ := exists_eq_mul_left_of_dvd hdvd; clear hdvd
  rw [Nat.mul_div_cancel _ hW.tau_pos]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, consensusRun_add]
    set U := consensusRun W t₀ (q * τ) Z
    have hprojU : consensusProj U = consensusProj Z :=
      consensusProj_consensusRun hW.one_vecMul t₀ (q * τ) Z
    let k := t₀ + q * τ + τ - 1
    have hτpos := hW.tau_pos
    have hk : τ ≤ k + 1 := by omega
    have hwin : Matrix.transitionProd W (t₀ + q * τ) τ = windowProd W k τ := by
      rw [windowProd_def, show k + 1 - τ = t₀ + q * τ by omega]
    calc ‖consensusRun W (t₀ + q * τ) τ U - consensusProj Z‖
        = ‖Matrix.kronIdMap (windowProd W k τ) U - consensusProj U‖ := by
          rw [consensusRun_eq_kronIdMap_transitionProd, hwin, hprojU]
      _ ≤ (1 - lam) * ‖U - consensusProj U‖ := hW.norm_windowProd_sub_consensusProj_le hk U
      _ ≤ (1 - lam) * ((1 - lam) ^ q * ‖Z - consensusProj Z‖) := by
          rw [hprojU]; exact mul_le_mul_of_nonneg_left ih hW.one_sub_lam_nonneg
      _ = (1 - lam) ^ (q + 1) * ‖Z - consensusProj Z‖ := by rw [pow_succ', mul_assoc]

/-- General multi-round consensus contraction `‖consensusRun W t₀ T Z - consensusProj Z‖ ≤
(1 - lam) ^ (T / τ) * ‖Z - consensusProj Z‖` for arbitrary `T : ℕ` when each `W k` is doubly
stochastic. -/
theorem norm_consensusRun_sub_consensusProj_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam)
    (hdoubly : ∀ k, W k ∈ doublyStochastic ℝ (Fin n)) (t₀ T : ℕ) (Z : NetSpace n E) :
    ‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ (1 - lam) ^ (T / τ) * ‖Z - consensusProj Z‖ := by
  let q := T / τ
  let r := T % τ
  have hsplit : T = q * τ + r := (Nat.div_add_mod' T τ).symm
  conv_lhs => rw [hsplit, consensusRun_add]
  set U := consensusRun W t₀ (q * τ) Z
  have hprojU : consensusProj U = consensusProj Z :=
    consensusProj_consensusRun hW.one_vecMul t₀ (q * τ) Z
  have hdvd : τ ∣ q * τ := dvd_mul_left τ q
  have hq_div : (q * τ) / τ = q := Nat.mul_div_cancel q hW.tau_pos
  calc ‖consensusRun W (t₀ + q * τ) r U - consensusProj Z‖
      = ‖consensusRun W (t₀ + q * τ) r U - consensusProj U‖ := by rw [hprojU]
    _ ≤ ‖U - consensusProj U‖ :=
        norm_consensusRun_sub_consensusProj_le_self_of_doublyStochastic hdoubly _ r U
    _ = ‖U - consensusProj Z‖ := by rw [hprojU]
    _ ≤ (1 - lam) ^ q * ‖Z - consensusProj Z‖ := by
        simpa only [hq_div] using hW.norm_consensusRun_sub_consensusProj_le_of_dvd t₀ hdvd Z

end IsMixingMatrixSeq

/-! ### 3. Communication Complexity `commSteps` and Consensus Round Guarantees -/

/-- Sufficient number of communication rounds `τ * ⌈(1 / (2 * lam)) * log (D / δ')⌉` to contract
squared consensus disagreement from `D` below `δ'`. -/
noncomputable def commSteps (τ : ℕ) (lam D δ' : ℝ) : ℕ :=
  τ * Nat.ceil ((1 / (2 * lam)) * Real.log (D / δ'))

/-- Definitional unfolding of `commSteps`. -/
theorem commSteps_def (τ : ℕ) (lam D δ' : ℝ) :
    commSteps τ lam D δ' = τ * Nat.ceil ((1 / (2 * lam)) * Real.log (D / δ')) := rfl

/-- `commSteps τ lam D δ'` is always a multiple of the connectivity window `τ`. -/
theorem dvd_commSteps (τ : ℕ) (lam D δ' : ℝ) : τ ∣ commSteps τ lam D δ' := dvd_mul_right τ _

/-- Monotonicity of `commSteps` in the initial squared-disagreement bound `D ≥ 0`. -/
theorem commSteps_mono_D {τ : ℕ} {lam D₁ D₂ δ' : ℝ} (hlam : 0 < lam) (hδ' : 0 < δ')
    (hD₁ : 0 ≤ D₁) (hle : D₁ ≤ D₂) :
    commSteps τ lam D₁ δ' ≤ commSteps τ lam D₂ δ' := by
  rcases eq_or_lt_of_le hD₁ with rfl | hD₁_pos
  · simp [commSteps]
  · refine Nat.mul_le_mul_left τ (Nat.ceil_mono ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hD₁_pos hδ') (div_le_div_of_nonneg_right hle hδ'.le))
      (by positivity)

/-- Core exponential decay bound: whenever `q ≥ commSteps τ lam D δ' / τ` and `0 ≤ A ≤ D`,
`(1 - lam) ^ (2 * q) * A ≤ δ'`. -/
theorem pow_two_mul_le_of_commSteps_le {τ q : ℕ} {lam A D δ' : ℝ}
    (hτ : 0 < τ) (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (hδ' : 0 < δ')
    (hA : 0 ≤ A) (hAD : A ≤ D) (hq : commSteps τ lam D δ' / τ ≤ q) :
    (1 - lam) ^ (2 * q) * A ≤ δ' := by
  rcases le_or_gt D δ' with hDle | hDgt
  · have hpow : (1 - lam) ^ (2 * q) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc (1 - lam) ^ (2 * q) * A ≤ 1 * A := mul_le_mul_of_nonneg_right hpow hA
      _ = A := one_mul A
      _ ≤ δ' := hAD.trans hDle
  · have hD_pos : 0 < D := hδ'.trans hDgt
    have hceil_le : Nat.ceil ((1 / (2 * lam)) * Real.log (D / δ')) ≤ q := by
      simpa only [commSteps, Nat.mul_div_cancel_left _ hτ] using hq
    have hq_real : (1 / (2 * lam)) * Real.log (D / δ') ≤ (q : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    have h2lam : 0 < 2 * lam := by positivity
    have hlog_le : Real.log (D / δ') ≤ 2 * lam * (q : ℝ) :=
      calc Real.log (D / δ')
          = (2 * lam) * ((1 / (2 * lam)) * Real.log (D / δ')) := by field_simp [h2lam.ne']
        _ ≤ 2 * lam * (q : ℝ) := mul_le_mul_of_nonneg_left hq_real h2lam.le
    have hexp_arg : ((2 * q : ℕ) : ℝ) * (-lam) ≤ Real.log (δ' / D) := by
      have hlog_inv : Real.log (δ' / D) = -Real.log (D / δ') := by rw [← inv_div, Real.log_inv]
      rw [hlog_inv, Nat.cast_mul, Nat.cast_ofNat]; linarith
    have h1_sub_le : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
    have hpow_le : (1 - lam) ^ (2 * q) ≤ δ' / D :=
      calc (1 - lam) ^ (2 * q)
          ≤ (Real.exp (-lam)) ^ (2 * q) := pow_le_pow_left₀ (by linarith) h1_sub_le (2 * q)
        _ = Real.exp (((2 * q : ℕ) : ℝ) * (-lam)) := (Real.exp_nat_mul (-lam) (2 * q)).symm
        _ ≤ Real.exp (Real.log (δ' / D)) := Real.exp_le_exp.mpr hexp_arg
        _ = δ' / D := Real.exp_log (div_pos hδ' hD_pos)
    calc (1 - lam) ^ (2 * q) * A
        ≤ (δ' / D) * A := mul_le_mul_of_nonneg_right hpow_le hA
      _ ≤ (δ' / D) * D := mul_le_mul_of_nonneg_left hAD (div_nonneg hδ'.le hD_pos.le)
      _ = δ' := div_mul_cancel₀ δ' hD_pos.ne'

namespace IsMixingMatrixSeq

variable {n : ℕ} {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ}
  {τ : ℕ} {lam : ℝ}

/-- Deterministic consensus round guarantee (squared-norm form): if `τ ∣ T`,
`commSteps τ lam D δ' ≤ T`, and `‖Z - consensusProj Z‖ ^ 2 ≤ D`, then
`‖consensusRun W t₀ T Z - consensusProj Z‖ ^ 2 ≤ δ'`. -/
theorem norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam)
    (t₀ : ℕ) {T : ℕ} {D δ' : ℝ} (hδ' : 0 < δ') (hdvd : τ ∣ T)
    (hT : commSteps τ lam D δ' ≤ T) {Z : NetSpace n E} (hZ : ‖Z - consensusProj Z‖ ^ 2 ≤ D) :
    ‖consensusRun W t₀ T Z - consensusProj Z‖ ^ 2 ≤ δ' := by
  have hcontr := hW.norm_consensusRun_sub_consensusProj_le_of_dvd t₀ hdvd Z
  have hsq : ‖consensusRun W t₀ T Z - consensusProj Z‖ ^ 2 ≤
      (1 - lam) ^ (2 * (T / τ)) * ‖Z - consensusProj Z‖ ^ 2 := by
    calc ‖consensusRun W t₀ T Z - consensusProj Z‖ ^ 2
        ≤ ((1 - lam) ^ (T / τ) * ‖Z - consensusProj Z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hcontr 2
      _ = (1 - lam) ^ (2 * (T / τ)) * ‖Z - consensusProj Z‖ ^ 2 := by rw [mul_pow, ← pow_mul']
  exact hsq.trans (pow_two_mul_le_of_commSteps_le hW.tau_pos hW.lam_pos hW.lam_lt_one hδ'
    (sq_nonneg _) hZ (Nat.div_le_div_right hT))

/-- Deterministic consensus round guarantee (norm form): if `τ ∣ T`, `commSteps τ lam D δ' ≤ T`,
and `‖Z - consensusProj Z‖ ^ 2 ≤ D`, then `‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ √δ'`. -/
theorem norm_consensusRun_sub_consensusProj_le_sqrt_of_commSteps_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam)
    (t₀ : ℕ) {T : ℕ} {D δ' : ℝ} (hδ' : 0 < δ') (hdvd : τ ∣ T)
    (hT : commSteps τ lam D δ' ≤ T) {Z : NetSpace n E} (hZ : ‖Z - consensusProj Z‖ ^ 2 ≤ D) :
    ‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ Real.sqrt δ' := by
  have hsq := hW.norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le t₀ hδ' hdvd hT hZ
  exact le_of_sq_le_sq (by rwa [Real.sq_sqrt hδ'.le]) (Real.sqrt_nonneg δ')

/-- Deterministic consensus round guarantee specialized to `T = commSteps τ lam D δ'`. -/
theorem norm_consensusRun_commSteps_sub_consensusProj_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam)
    (t₀ : ℕ) {D δ' : ℝ} (hδ' : 0 < δ') {Z : NetSpace n E} (hZ : ‖Z - consensusProj Z‖ ^ 2 ≤ D) :
    ‖consensusRun W t₀ (commSteps τ lam D δ') Z - consensusProj Z‖ ≤ Real.sqrt δ' ∧
      ‖consensusRun W t₀ (commSteps τ lam D δ') Z - consensusProj Z‖ ^ 2 ≤ δ' :=
  ⟨hW.norm_consensusRun_sub_consensusProj_le_sqrt_of_commSteps_le t₀ hδ'
      (dvd_commSteps τ lam D δ') le_rfl hZ,
    hW.norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le t₀ hδ'
      (dvd_commSteps τ lam D δ') le_rfl hZ⟩

/-- Almost-everywhere strong measurability preservation under `consensusRun W t₀ T`. -/
theorem aestronglyMeasurable_consensusRun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : ℕ → Matrix (Fin n) (Fin n) ℝ) (t₀ T : ℕ) {Z : Ω → NetSpace n E}
    (hZ : AEStronglyMeasurable Z P) :
    AEStronglyMeasurable (fun ω ↦ consensusRun W t₀ T (Z ω)) P :=
  (continuous_consensusRun W t₀ T).comp_aestronglyMeasurable hZ

/-- Integrability preservation for squared consensus disagreement under `consensusRun W t₀ T` when
`τ ∣ T`. -/
theorem integrable_norm_consensusRun_sub_consensusProj_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ) {T : ℕ} (hdvd : τ ∣ T)
    {Z : Ω → NetSpace n E} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2) P := by
  let L : NetSpace n E →L[ℝ] NetSpace n E := consensusRunCLM W t₀ T - consensusProjCLM n E
  have hcont : Continuous (fun X : NetSpace n E ↦ ‖L X‖ ^ 2) := (L.continuous.norm).pow 2
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2)
      P := by
    simpa only [L, sub_apply, consensusRunCLM_apply, consensusProjCLM_apply]
      using hcont.comp_aestronglyMeasurable hZ_meas
  refine (hZ_int.const_mul ((1 - lam) ^ (2 * (T / τ)))).mono' hmeas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcontr := hW.norm_consensusRun_sub_consensusProj_le_of_dvd t₀ hdvd (Z ω)
  calc ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2
      ≤ ((1 - lam) ^ (T / τ) * ‖Z ω - consensusProj (Z ω)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcontr 2
    _ = (1 - lam) ^ (2 * (T / τ)) * ‖Z ω - consensusProj (Z ω)‖ ^ 2 := by rw [mul_pow, ← pow_mul']

/-- Expectation contraction of squared consensus disagreement over `T` rounds when `τ ∣ T`. -/
theorem integral_norm_consensusRun_sub_consensusProj_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ) {T : ℕ} (hdvd : τ ∣ T)
    {Z : Ω → NetSpace n E} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P) :
    ∫ ω, ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2 ∂P ≤
      (1 - lam) ^ (2 * (T / τ)) * ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P := by
  rw [← integral_const_mul]
  refine integral_mono (hW.integrable_norm_consensusRun_sub_consensusProj_sq t₀ hdvd hZ_meas hZ_int)
    (hZ_int.const_mul _) fun ω ↦ ?_
  have hcontr := hW.norm_consensusRun_sub_consensusProj_le_of_dvd t₀ hdvd (Z ω)
  calc ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2
      ≤ ((1 - lam) ^ (T / τ) * ‖Z ω - consensusProj (Z ω)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcontr 2
    _ = (1 - lam) ^ (2 * (T / τ)) * ‖Z ω - consensusProj (Z ω)‖ ^ 2 := by rw [mul_pow, ← pow_mul']

/-- Expectation consensus round guarantee (second-moment form): for a measurable random state `Z`
with `∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤ D`, running `T` rounds with `τ ∣ T` and
`commSteps τ lam D δ' ≤ T` ensures `∫ ω, ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2 ∂P
≤ δ'`. -/
theorem integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ) {T : ℕ} {D δ' : ℝ}
    (hδ' : 0 < δ') (hdvd : τ ∣ T) (hT : commSteps τ lam D δ' ≤ T) {Z : Ω → NetSpace n E}
    (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P)
    (hZ_bound : ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤ D) :
    ∫ ω, ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ^ 2 ∂P ≤ δ' := by
  have hA_nn : 0 ≤ ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  exact (hW.integral_norm_consensusRun_sub_consensusProj_sq_le t₀ hdvd hZ_meas hZ_int).trans
    (pow_two_mul_le_of_commSteps_le hW.tau_pos hW.lam_pos hW.lam_lt_one hδ' hA_nn hZ_bound
      (Nat.div_le_div_right hT))

/-- Expectation consensus round guarantee specialized to `T = commSteps τ lam D δ'`. -/
theorem integral_norm_consensusRun_commSteps_sub_consensusProj_sq_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ) {D δ' : ℝ}
    (hδ' : 0 < δ') {Z : Ω → NetSpace n E} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P)
    (hZ_bound : ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤ D) :
    ∫ ω, ‖consensusRun W t₀ (commSteps τ lam D δ') (Z ω) - consensusProj (Z ω)‖ ^ 2 ∂P ≤ δ' :=
  hW.integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le t₀ hδ'
    (dvd_commSteps τ lam D δ') le_rfl hZ_meas hZ_int hZ_bound

/-- First-moment expectation bound `𝔼‖consensusRun W t₀ T Z - consensusProj Z‖ ≤ √δ'` on a
probability space under the `commSteps` communication round condition. -/
theorem integral_norm_consensusRun_sub_consensusProj_le_sqrt_of_commSteps_le {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hW : IsMixingMatrixSeq G W τ lam) (t₀ : ℕ)
    {T : ℕ} {D δ' : ℝ} (hδ' : 0 < δ') (hdvd : τ ∣ T) (hT : commSteps τ lam D δ' ≤ T)
    {Z : Ω → NetSpace n E} (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_int : Integrable (fun ω ↦ ‖Z ω - consensusProj (Z ω)‖ ^ 2) P)
    (hZ_bound : ∫ ω, ‖Z ω - consensusProj (Z ω)‖ ^ 2 ∂P ≤ D) :
    Integrable (fun ω ↦ ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖) P ∧
      ∫ ω, ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖ ∂P ≤ Real.sqrt δ' := by
  let L : NetSpace n E →L[ℝ] NetSpace n E := consensusRunCLM W t₀ T - consensusProjCLM n E
  let g : Ω → ℝ := fun ω ↦ ‖consensusRun W t₀ T (Z ω) - consensusProj (Z ω)‖
  have hg_sq_int : Integrable (fun ω ↦ g ω ^ 2) P :=
    hW.integrable_norm_consensusRun_sub_consensusProj_sq t₀ hdvd hZ_meas hZ_int
  have hg_meas : AEStronglyMeasurable g P := by
    simpa only [g, L, sub_apply, consensusRunCLM_apply, consensusProjCLM_apply]
      using (L.continuous.norm).comp_aestronglyMeasurable hZ_meas
  have hg_int : Integrable g P := by
    refine ((integrable_const (1 : ℝ)).add hg_sq_int).mono' hg_meas
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg (g ω - 1)]
  refine ⟨hg_int, ?_⟩
  set s := Real.sqrt δ'
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hδ'
  have hs_sq : s ^ 2 = δ' := Real.sq_sqrt hδ'.le
  have hpoint : ∀ ω, 2 * s * g ω ≤ g ω ^ 2 + δ' := fun ω ↦ by nlinarith [sq_nonneg (g ω - s), hs_sq]
  have hint_le : ∫ ω, (2 * s * g ω) ∂P ≤ ∫ ω, (g ω ^ 2 + δ') ∂P :=
    integral_mono (hg_int.const_mul (2 * s)) (hg_sq_int.add (integrable_const δ')) hpoint
  rw [integral_const_mul, integral_add hg_sq_int (integrable_const δ'), integral_const,
    probReal_univ, one_smul] at hint_le
  have hg_sq_le :=
    hW.integral_norm_consensusRun_sub_consensusProj_sq_le_of_commSteps_le t₀ hδ' hdvd hT
      hZ_meas hZ_int hZ_bound
  have hmul : 2 * s * ∫ ω, g ω ∂P ≤ 2 * s * s := by nlinarith [hs_sq]
  exact le_of_mul_le_mul_left hmul (by positivity)

end IsMixingMatrixSeq

end MixingAndConsensus

/-! ### 4. Metropolis Weights on `τ`-Connected Graph Sequences and `Fin 3` Witnesses -/

section MetropolisAndWitnesses

/-- A sequence of undirected communication graphs `G : ℕ → SimpleGraph (Fin n)` is `τ`-connected
if `0 < τ` and for every time `k`, the `τ`-step edge-union graph `⨆ j : Fin τ, G (k + j)` is
connected. -/
def IsTauConnectedGraphSeq {n : ℕ} (G : ℕ → SimpleGraph (Fin n)) (τ : ℕ) : Prop :=
  0 < τ ∧ ∀ k : ℕ, (⨆ j : Fin τ, G (k + j)).Connected

/-- Definitional unfolding of `IsTauConnectedGraphSeq`. -/
theorem isTauConnectedGraphSeq_def {n : ℕ} (G : ℕ → SimpleGraph (Fin n)) (τ : ℕ) :
    IsTauConnectedGraphSeq G τ ↔ 0 < τ ∧ ∀ k : ℕ, (⨆ j : Fin τ, G (k + j)).Connected := Iff.rfl

/-- Metropolis mixing weight matrix associated with an undirected graph `G : SimpleGraph (Fin n)`,
assigning weight `(1 + max (deg i) (deg j))⁻¹` to edges `{i, j}`, `0` to off-diagonal non-edges,
and residual self-loop weight `1 - ∑_{m ~ i} W_{i m}` on the diagonal. -/
noncomputable def metropolisMatrix {n : ℕ} (G : SimpleGraph (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then
      1 - ∑ m ∈ Finset.univ.filter (G.Adj i), (1 + (max (G.degree i) (G.degree m) : ℝ))⁻¹
    else if G.Adj i j then
      (1 + (max (G.degree i) (G.degree j) : ℝ))⁻¹
    else
      0

/-- Off-diagonal entry of `metropolisMatrix G` at a non-edge vanishes. -/
theorem metropolisMatrix_offDiag_of_not_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : metropolisMatrix G i j = 0 := by
  classical
  simp [metropolisMatrix, hij, hnadj]

/-- Strict positivity of `metropolisMatrix G i j` along every edge `G.Adj i j`. -/
theorem metropolisMatrix_pos_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) {i j : Fin n}
    (hadj : G.Adj i j) : 0 < metropolisMatrix G i j := by
  classical
  have hij : i ≠ j := hadj.ne
  simp only [metropolisMatrix, Matrix.of_apply, hij, ↓reduceIte, hadj]; positivity

/-- `metropolisMatrix G` is symmetric for every undirected graph `G`. -/
theorem metropolisMatrix_isSymm {n : ℕ} (G : SimpleGraph (Fin n)) :
    (metropolisMatrix G).IsSymm := by
  classical
  ext i j
  simp only [Matrix.transpose_apply, metropolisMatrix, Matrix.of_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · have hji : i ≠ j := Ne.symm hij
    simp only [hij, hji, ↓reduceIte, G.adj_comm j i]; rw [max_comm]

/-- Uniform positive diagonal lower bound `((n + 1 : ℝ))⁻¹ ≤ metropolisMatrix G i i`. -/
theorem inv_succ_le_metropolisMatrix_diag {n : ℕ} (G : SimpleGraph (Fin n))
    (i : Fin n) : ((n + 1 : ℝ))⁻¹ ≤ metropolisMatrix G i i := by
  classical
  simp only [metropolisMatrix, Matrix.of_apply, ↓reduceIte]
  have hfilter : Finset.univ.filter (G.Adj i) = G.neighborFinset i := by ext m; simp
  have hdeg_le_n : G.degree i ≤ n := by
    rw [← G.card_neighborFinset_eq_degree i]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have h1d_pos : (0 : ℝ) < 1 + (G.degree i : ℝ) := by positivity
  have hsum_le : ∑ m ∈ Finset.univ.filter (G.Adj i),
      (1 + max (G.degree i : ℝ) (G.degree m : ℝ))⁻¹ ≤
        (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ :=
    calc ∑ m ∈ Finset.univ.filter (G.Adj i), (1 + max (G.degree i : ℝ) (G.degree m : ℝ))⁻¹
        ≤ ∑ _m ∈ Finset.univ.filter (G.Adj i), (1 + (G.degree i : ℝ))⁻¹ :=
          Finset.sum_le_sum fun m _ ↦ inv_anti₀ h1d_pos
            (by linarith [le_max_left (G.degree i : ℝ) (G.degree m : ℝ)])
      _ = (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
          rw [hfilter, Finset.sum_const, G.card_neighborFinset_eq_degree i, nsmul_eq_mul]
  have hres : (1 + (G.degree i : ℝ))⁻¹ = 1 - (G.degree i : ℝ) * (1 + (G.degree i : ℝ))⁻¹ := by
    field_simp [h1d_pos.ne']; ring
  have hinv_le : ((n + 1 : ℝ))⁻¹ ≤ (1 + (G.degree i : ℝ))⁻¹ := by
    refine inv_anti₀ h1d_pos ?_
    have : (G.degree i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hdeg_le_n
    linarith
  linarith

/-- Every strictly positive entry of `metropolisMatrix G` is bounded below by `((n + 1 : ℝ))⁻¹`. -/
theorem inv_succ_le_metropolisMatrix_of_pos {n : ℕ} (G : SimpleGraph (Fin n))
    {i j : Fin n} (hpos : 0 < metropolisMatrix G i j) :
    ((n + 1 : ℝ))⁻¹ ≤ metropolisMatrix G i j := by
  classical
  by_cases hij : i = j
  · subst hij; exact inv_succ_le_metropolisMatrix_diag G i
  · by_cases hadj : G.Adj i j
    · simp only [metropolisMatrix, Matrix.of_apply, hij, ↓reduceIte, hadj]
      have hdi : (G.degree i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
        ((G.card_neighborFinset_eq_degree i ▸ Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      have hdj : (G.degree j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr
        ((G.card_neighborFinset_eq_degree j ▸ Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
      have hmax : max (G.degree i : ℝ) (G.degree j : ℝ) ≤ (n : ℝ) := max_le hdi hdj
      exact inv_anti₀ (by positivity) (by linarith)
    · rw [metropolisMatrix_offDiag_of_not_adj G hij hadj] at hpos
      exact absurd hpos (lt_irrefl 0)

/-- `metropolisMatrix G` is doubly stochastic for every undirected graph `G` on `Fin n`. -/
theorem metropolisMatrix_mem_doublyStochastic {n : ℕ} (G : SimpleGraph (Fin n)) :
    metropolisMatrix G ∈ doublyStochastic ℝ (Fin n) := by
  classical
  rw [mem_doublyStochastic_iff_sum]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, metropolisMatrix G i j = 1 := fun i ↦ by
    rw [Fintype.sum_eq_add_sum_compl i]
    have hcompl : ∑ j ∈ ({i}ᶜ : Finset (Fin n)), metropolisMatrix G i j =
        ∑ m ∈ Finset.univ.filter (G.Adj i), (1 + (max (G.degree i) (G.degree m) : ℝ))⁻¹ := by
      rw [Finset.sum_filter]
      have hcompl_eq : ({i}ᶜ : Finset (Fin n)) = Finset.univ.erase i := by ext j; simp
      rw [hcompl_eq, ← Finset.sum_erase_add (s := Finset.univ)
        (f := fun m ↦ if G.Adj i m then (1 + (max (G.degree i) (G.degree m) : ℝ))⁻¹ else 0)
        (Finset.mem_univ i)]
      simp only [G.irrefl, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      simp [metropolisMatrix, hji]
    rw [hcompl]; simp [metropolisMatrix]
  refine ⟨fun i j ↦ ?_, hrow, fun j ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      exact (by positivity : (0 : ℝ) ≤ ((n + 1 : ℝ))⁻¹).trans
        (inv_succ_le_metropolisMatrix_diag G i)
    · simp only [metropolisMatrix, Matrix.of_apply, hij, ↓reduceIte]; split_ifs <;> positivity
  · simpa only [show ∀ i, metropolisMatrix G i j = metropolisMatrix G j i from
      fun i ↦ congrFun (congrFun (metropolisMatrix_isSymm G) j) i] using hrow j

private lemma isMixingMatrixSeq_of_windowArcConnected {n : ℕ} [NeZero n]
    {G : ℕ → SimpleGraph (Fin n)} {W : ℕ → Matrix (Fin n) (Fin n) ℝ} {τ : ℕ} {η : ℝ}
    (hτ : 0 < τ) (hη₀ : 0 < η) (hη₁ : η < 1)
    (hdec : ∀ k (i j : Fin n), i ≠ j → ¬ (G k).Adj i j → W k i j = 0)
    (hdoubly : ∀ k, W k ∈ doublyStochastic ℝ (Fin n))
    (hdiag : ∀ k i, η ≤ W k i i) (hpos : ∀ k i j, 0 < W k i j → η ≤ W k i j)
    (harc : ∀ m : ℕ,
      (Digraph.ofArcSet {(j, i) | ∃ r : Fin τ, 0 < W (m + r) i j}).IsStronglyConnected) :
    IsMixingMatrixSeq G W τ (η / (4 * (n : ℝ) ^ 2)) := by
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set lam := η / (4 * (n : ℝ) ^ 2)
  have hlam₀ : 0 < lam := by positivity
  have hlam₁ : lam < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  refine ⟨hτ, hlam₀, hlam₁, hdec,
    fun k ↦ mulVec_one_of_mem_doublyStochastic (hdoubly k),
    fun k ↦ ?_, fun k _ x ↦ ?_⟩
  · ext j; simpa [Matrix.vecMul, dotProduct] using sum_col_of_mem_doublyStochastic (hdoubly k) j
  · let s := k + 1 - τ
    let W' : ℕ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ if t = 0 then W s else W (s + (t - 1))
    have hW'_nz : ∀ t : ℕ, t ≠ 0 → W' t = W (s + (t - 1)) := fun t ht ↦ by
      dsimp only [W']; split_ifs with h0; exacts [ absurd h0 ht, rfl]
    have hW'_ds : ∀ t, W' t ∈ doublyStochastic ℝ (Fin n) := fun t ↦ by
      dsimp only [W']; split_ifs <;> exact hdoubly _
    have hW'_diag : ∀ t i, η ≤ W' t i i := fun t i ↦ by
      dsimp only [W']; split_ifs <;> exact hdiag _ i
    have hW'_pos : ∀ t i j, 0 < W' t i j → η ≤ W' t i j := fun t i j h ↦ by
      dsimp only [W'] at h ⊢; split_ifs at h ⊢ <;> exact hpos _ i j h
    have hW'_prod : ∀ d, Matrix.transitionProd W' 1 d = Matrix.transitionProd W s d := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Matrix.transitionProd_succ, Matrix.transitionProd_succ, ih, hW'_nz (1 + d) (by omega),
          show 1 + d - 1 = d by omega]
    have hW'_conn : Matrix.IsPeriodicStronglyConnected W' τ := by
      refine ⟨hτ, fun m ↦ ?_⟩
      have hset : {(j, i) | ∃ l ∈ Finset.Icc 1 τ, 0 < W' (m + l) i j} =
          {(j, i) | ∃ r : Fin τ, 0 < W ((s + m) + r) i j} := by
        ext ⟨j, i⟩
        change (∃ l ∈ Finset.Icc 1 τ, 0 < W' (m + l) i j) ↔
          ∃ r : Fin τ, 0 < W ((s + m) + r) i j
        constructor
        · rintro ⟨l, hl, hw⟩
          obtain ⟨hl1, hlτ⟩ := Finset.mem_Icc.mp hl
          refine ⟨⟨l - 1, by omega⟩, ?_⟩
          rwa [hW'_nz (m + l) (by omega), show s + (m + l - 1) = (s + m) + (l - 1) by omega] at hw
        · rintro ⟨r, hw⟩
          refine ⟨r.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
          rwa [hW'_nz (m + (r.val + 1)) (by omega),
            show s + (m + (r.val + 1) - 1) = (s + m) + r.val by omega]
      rw [hset]; exact harc (s + m)
    have hvar := (Matrix.variance_transitionProd_le_of_isPeriodicStronglyConnected
      hη₀ hW'_ds hW'_diag hW'_pos hW'_conn 0 (fun i ↦ x i)).2
    rw [Nat.zero_add, hW'_prod τ, Fintype.card_fin] at hvar
    have hlhs : ‖Matrix.kronIdMap (windowProd W k τ) x - consensusProj x‖ ^ 2 =
        ∑ i : Fin n, ((Matrix.transitionProd W s τ *ᵥ fun j ↦ x j) i -
          (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [windowProd_def, s, Matrix.kronIdMap_apply, Matrix.mulVec, dotProduct,
        consensusProj_apply, netAvg_def, sq]
    have hrhs : ‖x - consensusProj x‖ ^ 2 =
        ∑ i : Fin n, (x i - (n : ℝ)⁻¹ * ∑ j : Fin n, x j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [consensusProj_apply, netAvg_def, sq]
    have hsq : ‖Matrix.kronIdMap (windowProd W k τ) x - consensusProj x‖ ^ 2 ≤
        ((1 - lam) * ‖x - consensusProj x‖) ^ 2 := by rw [hlhs, mul_pow, hrhs]; exact hvar
    exact le_of_sq_le_sq hsq (mul_nonneg (by linarith) (norm_nonneg _))

/-- Over any `τ`-connected graph sequence on `Fin n` (`NeZero n`), the Metropolis mixing matrix
sequence satisfies the mixing matrix assumptions with window `τ` and contraction gap
`1 / (4 * (n + 1 : ℝ) * (n : ℝ) ^ 2)`. -/
theorem isMixingMatrixSeq_metropolisMatrix {n : ℕ} [NeZero n]
    {G : ℕ → SimpleGraph (Fin n)} {τ : ℕ} (hG : IsTauConnectedGraphSeq G τ) :
    IsMixingMatrixSeq G (fun k ↦ metropolisMatrix (G k)) τ
      (1 / (4 * (n + 1 : ℝ) * (n : ℝ) ^ 2)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hη₀ : (0 : ℝ) < ((n + 1 : ℝ))⁻¹ := by positivity
  have hη₁ : ((n + 1 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have harc : ∀ m : ℕ,
      (Digraph.ofArcSet
        {(j, i) | ∃ r : Fin τ, 0 < metropolisMatrix (G (m + r)) i j}).IsStronglyConnected := by
    intro m u v
    let H := ⨆ r : Fin τ, G (m + r)
    have hreach : H.Reachable u v := (hG.2 m).preconnected u v
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _ hreach
    obtain ⟨r, hr⟩ := SimpleGraph.iSup_adj.mp hab
    exact ⟨r, metropolisMatrix_pos_of_adj (G (m + r)) hr.symm⟩
  have hlam_eq : ((n + 1 : ℝ))⁻¹ / (4 * (n : ℝ) ^ 2) =
      1 / (4 * (n + 1 : ℝ) * (n : ℝ) ^ 2) := by field_simp
  rw [← hlam_eq]
  exact isMixingMatrixSeq_of_windowArcConnected hG.1 hη₀ hη₁
    (fun k _ _ hij hnadj ↦ metropolisMatrix_offDiag_of_not_adj (G k) hij hnadj)
    (fun k ↦ metropolisMatrix_mem_doublyStochastic (G k))
    (fun k i ↦ inv_succ_le_metropolisMatrix_diag (G k) i)
    (fun k _ _ hpos ↦ inv_succ_le_metropolisMatrix_of_pos (G k) hpos)
    harc

/-- Time-varying `2`-periodic undirected graph sequence on `Fin 3`: even steps activate the single
edge `{0, 1}` (isolating `2`), and odd steps activate the single edge `{1, 2}` (isolating `0`). -/
def lazyPeriodicGraphFinThree (k : ℕ) : SimpleGraph (Fin 3) where
  Adj i j :=
    if Even k then (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    else (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by
    by_cases hk : Even k <;> simp only [hk, ↓reduceIte] at h ⊢ <;> tauto⟩
  loopless := ⟨fun i h ↦ by
    by_cases hk : Even k <;> simp only [hk, ↓reduceIte] at h
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
    · rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- At step `0`, `lazyPeriodicGraphFinThree 0` is disconnected (node `2` is isolated). -/
theorem not_connected_lazyPeriodicGraphFinThree_zero :
    ¬ (lazyPeriodicGraphFinThree 0).Connected := by
  intro hconn
  have hreach := (SimpleGraph.reachable_iff_reflTransGen 2 0).mp (hconn.preconnected 2 0)
  have hstay : ∀ {a b : Fin 3},
      Relation.ReflTransGen (lazyPeriodicGraphFinThree 0).Adj a b → a = 2 → b = 2 := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro ha
      have hx : x = 2 := ih ha; subst hx
      have hev : Even 0 := ⟨0, rfl⟩
      simp [lazyPeriodicGraphFinThree, hev] at hxy
  exact absurd (hstay hreach rfl) (by decide)

/-- At step `1`, `lazyPeriodicGraphFinThree 1` is disconnected (node `0` is isolated). -/
theorem not_connected_lazyPeriodicGraphFinThree_one :
    ¬ (lazyPeriodicGraphFinThree 1).Connected := by
  intro hconn
  have hreach := (SimpleGraph.reachable_iff_reflTransGen 0 2).mp (hconn.preconnected 0 2)
  have hstay : ∀ {a b : Fin 3},
      Relation.ReflTransGen (lazyPeriodicGraphFinThree 1).Adj a b → a = 0 → b = 0 := by
    intro a b hab
    induction hab with
    | refl => exact id
    | @tail x y _ hxy ih =>
      intro ha
      have hx : x = 0 := ih ha; subst hx
      have hodd : ¬ Even 1 := Nat.not_even_one
      simp [lazyPeriodicGraphFinThree, hodd] at hxy
  exact absurd (hstay hreach rfl) (by decide)

/-- `lazyPeriodicGraphFinThree` is `2`-connected despite every individual snapshot being
disconnected. -/
theorem isTauConnectedGraphSeq_lazyPeriodicGraphFinThree :
    IsTauConnectedGraphSeq lazyPeriodicGraphFinThree 2 := by
  refine ⟨by norm_num, fun k ↦ ?_⟩
  let H := ⨆ j : Fin 2, lazyPeriodicGraphFinThree (k + j)
  have hev_succ : Even k → ¬ Even (k + 1) := fun he ↦ by rw [Nat.even_add_one]; exact not_not.mpr he
  have hodd_succ : ¬ Even k → Even (k + 1) := fun ho ↦ by rw [Nat.even_add_one]; exact ho
  have h01 : H.Adj 0 1 := by
    rw [SimpleGraph.iSup_adj]
    by_cases hk : Even k
    · exact ⟨0, by simp [lazyPeriodicGraphFinThree, hk]⟩
    · exact ⟨1, by simp [lazyPeriodicGraphFinThree, hodd_succ hk]⟩
  have h12 : H.Adj 1 2 := by
    rw [SimpleGraph.iSup_adj]
    by_cases hk : Even k
    · exact ⟨1, by simp [lazyPeriodicGraphFinThree, hev_succ hk]⟩
    · exact ⟨0, by simp [lazyPeriodicGraphFinThree, hk]⟩
  have hreach1 : ∀ v : Fin 3, H.Reachable 1 v := fun v ↦ by
    fin_cases v; exacts [h01.symm.reachable, .rfl, h12.reachable]
  exact ⟨fun u v ↦ (hreach1 u).symm.trans (hreach1 v)⟩

/-- Metropolis weights on `lazyPeriodicGraphFinThree` satisfy `IsMixingMatrixSeq` with `τ = 2`
and `lam = 1 / 144`. -/
theorem isMixingMatrixSeq_metropolis_lazyPeriodicGraphFinThree :
    IsMixingMatrixSeq lazyPeriodicGraphFinThree
      (fun k ↦ metropolisMatrix (lazyPeriodicGraphFinThree k)) 2 (1 / 144) := by
  have h := isMixingMatrixSeq_metropolisMatrix isTauConnectedGraphSeq_lazyPeriodicGraphFinThree
  norm_num at h; exact h

/-- `Matrix.lazyPeriodicFinThree` is a valid `IsMixingMatrixSeq` over `lazyPeriodicGraphFinThree`
with window `τ = 2` and contraction gap `lam = 1 / 72`. -/
theorem isMixingMatrixSeq_lazyPeriodicFinThree :
    IsMixingMatrixSeq lazyPeriodicGraphFinThree Matrix.lazyPeriodicFinThree 2 (1 / 72) := by
  obtain ⟨hds, hdiag, hpos, -, -⟩ := Matrix.lazyPeriodicFinThree_properties (E := ℝ)
  have hdec : ∀ k (i j : Fin 3), i ≠ j →
      ¬ (lazyPeriodicGraphFinThree k).Adj i j → Matrix.lazyPeriodicFinThree k i j = 0 := by
    intro k i j hij hnadj
    by_cases hk : Even k <;> fin_cases i <;> fin_cases j <;>
      simp [lazyPeriodicGraphFinThree, Matrix.lazyPeriodicFinThree_def, hk] at hij hnadj ⊢
  have harc : ∀ m : ℕ, (Digraph.ofArcSet
      {(j, i) | ∃ r : Fin 2, 0 < Matrix.lazyPeriodicFinThree (m + r) i j}).IsStronglyConnected := by
    intro m u v
    set D := Digraph.ofArcSet
      {(j, i) | ∃ r : Fin 2, 0 < Matrix.lazyPeriodicFinThree (m + r) i j}
    have hev_succ : Even m → ¬ Even (m + 1) := fun he ↦ by
      rw [Nat.even_add_one]; exact not_not.mpr he
    have hodd_succ : ¬ Even m → Even (m + 1) := fun ho ↦ by rw [Nat.even_add_one]; exact ho
    have hadj_symm : ∀ {a b : Fin 3},
        ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) → D.Adj a b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp only [D, Digraph.ofArcSet_adj, Set.mem_ofPred_eq]
      · by_cases hm : Even m
        exacts [⟨0, by norm_num [Matrix.lazyPeriodicFinThree_def, hm]⟩,
          ⟨1, by norm_num [Matrix.lazyPeriodicFinThree_def, hodd_succ hm]⟩]
      · by_cases hm : Even m
        exacts [⟨0, by norm_num [Matrix.lazyPeriodicFinThree_def, hm]⟩,
          ⟨1, by norm_num [Matrix.lazyPeriodicFinThree_def, hodd_succ hm]⟩]
      · by_cases hm : Even m
        exacts [⟨1, by norm_num [Matrix.lazyPeriodicFinThree_def, hev_succ hm]⟩,
          ⟨0, by norm_num [Matrix.lazyPeriodicFinThree_def, hm]⟩]
      · by_cases hm : Even m
        exacts [⟨1, by norm_num [Matrix.lazyPeriodicFinThree_def, hev_succ hm]⟩,
          ⟨0, by norm_num [Matrix.lazyPeriodicFinThree_def, hm]⟩]
    have h01 : D.Adj 0 1 := hadj_symm (Or.inl ⟨rfl, rfl⟩)
    have h10 : D.Adj 1 0 := hadj_symm (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h12 : D.Adj 1 2 := hadj_symm (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have h21 : D.Adj 2 1 := hadj_symm (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    fin_cases u <;> fin_cases v
    exacts [.refl, .single h01, (Relation.ReflTransGen.single h01).tail h12,
      .single h10, .refl, .single h12, (Relation.ReflTransGen.single h21).tail h10,
      .single h21, .refl]
  have hlam : (1 / 2 : ℝ) / (4 * (3 : ℝ) ^ 2) = 1 / 72 := by norm_num
  rw [← hlam]
  exact isMixingMatrixSeq_of_windowArcConnected (n := 3) (by norm_num) (by norm_num) (by norm_num)
    hdec hds hdiag hpos harc

end MetropolisAndWitnesses

end Papers.arxiv_2210_03810
