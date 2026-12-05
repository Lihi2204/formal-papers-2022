module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Rasoodl Faridi, Faraz Masood, Ali
   Haider Thabet Shamsan, Mohammad Luqman, Monir Yahya Salmony, "Blockchain in the Quantum
   World", arXiv:2202.00224, https://arxiv.org/abs/2202.00224, DOI:
   https://doi.org/10.14569/IJACSA.2022.0130167. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Computability.QueryComplexity.Quantum.Simon
public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simon's Algorithm, Grover's Algorithm, and Quantum State Properties

Formalizes the algorithmic complexity statements (Simon's and Grover's algorithms) and quantum
information properties (superposition, Born rule, entanglement, wave-function collapse, pure vs.
mixed states, and trace-preserving completely positive quantum channels) from Section III.B
(lines 216–231) of Faridi et al., *"Blockchain in the Quantum World"* (`arXiv:2202.00224`),
reusing canonical `Cslib.Quantum` declarations under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2202_00224.krausChannel`: Kraus-operator quantum channel
  `ρ ↦ ∑ j, K j * ρ * (K j)ᴴ`.

## Main results

* `grover_unstructured_search`: 1:1 recall of `Cslib.Quantum.grover_success` (`O(√N)` queries,
  success probability `≥ 1 - 1 / N`).
* `simon_algorithm_correctness`, `simon_exponential_separation`: 1:1 recalls of
  `Cslib.Quantum.simonAlg_spec` and `Cslib.Quantum.simon_separation` (`n(n+2)` quantum queries vs.
  classical `Ω(2^{n/2})` lower bound).
* `simon_orthogonal_complement_unique_nonzero`: `n - 1` linearly independent vectors in `𝔽₂ⁿ`
  uniquely determine the nonzero hidden XOR-period `s ∈ 𝔽₂ⁿ` (line 218).
* `born_prob_sum_eq_one`, `born_prob_singleton`: Born rule `|A_v|²` and normalization (line 223).
* `bell_not_prodState`, `bell_correlated_measurement`, `bell_anticorrelated_zero`,
  `bell_postMeasure_deterministic`, `bell_joint_single_outcome_ne_one`: Bell-state entanglement,
  unit agreement probability, deterministic post-measurement collapse, and clarification of
  line 225's joint-vs-conditional probability phrasing.
* `collapse_repeated_measurement_eq_one`: repeated measurement of a collapsed eigenstate yields
  probability `1` (line 227).
* `krausChannel_posSemidef`, `krausChannel_trace`, `krausChannel_isDensityMatrix`,
  `pureState_idempotent`, `bell_reduced_state_mixed`: trace-preserving positivity of quantum
  channels (line 229) and distinction between pure and mixed density matrices (line 221).
-/

public section

namespace Papers.arxiv_2202_00224

open Cslib Cslib.Quantum Cslib.QueryComplexity Cslib.BitString
open scoped Matrix ComplexOrder

/-! ### Grover's Algorithm and Simon's Algorithm (Section III.B, lines 216–220) -/

/-- **Grover's unstructured search theorem** (Section III.B, line 220; recalled 1:1 from
`Cslib.Quantum.grover_success`): for `N ≥ 2` and any marked item `z : Fin N`, running Grover's
algorithm for `⌊π / (4 θ)⌋ ≤ π √N / 4` queries recovers `z` with probability at least
`1 - 1 / N`. -/
theorem grover_unstructured_search {N : ℕ} (hN : 2 ≤ N) (z : Fin N) :
    1 - (N : ℝ)⁻¹ ≤
        regProb (run (grover N) (uniform N) (marked z)
          ⌊Real.pi / (4 * groverAngle N)⌋₊) z ∧
      (⌊Real.pi / (4 * groverAngle N)⌋₊ : ℝ) ≤ Real.pi * Real.sqrt N / 4 :=
  grover_success hN z

/-- **Simon's quantum algorithm specification** (Section III.B, lines 216–218; recalled 1:1 from
`Cslib.Quantum.simonAlg_spec`): with `n + 2` rounds (`n(n + 2)` bit queries), Simon's algorithm
decides Simon's promise problem with error strictly below `1/4`. -/
theorem simon_algorithm_correctness {N n : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N) :
    ‖(simonInit i₀ : State N (SimonWork (n + 2) n))‖ = 1 ∧
      ∀ X s, SimonPromise (simonFun E X) s →
        |measureProb (run (simonAlg (n + 2) E i₀) (simonInit i₀) X ((n + 2) * n))
          (simonAccept (n + 2) n) - bitVal ℝ (decide (s ≠ 0))| < 1 / 4 :=
  simonAlg_spec E i₀

/-- **Exponential quantum–classical separation for Simon's problem** (Section III.B, line 216;
recalled 1:1 from `Cslib.Quantum.simon_separation`): Simon's algorithm uses `n(n + 2)` quantum
queries while every bounded-error classical randomized decision tree has depth `q` satisfying
`2^n ≤ q²` (i.e., `Ω(2^{n/2})`). -/
theorem simon_exponential_separation {N n : ℕ} (E : Fin N ≃ (Fin n → Bool) × Fin n) (i₀ : Fin N)
    (hn : 1 ≤ n) :
    (∀ X s, SimonPromise (simonFun E X) s →
      |measureProb (run (simonAlg (n + 2) E i₀) (simonInit i₀) X ((n + 2) * n))
        (simonAccept (n + 2) n) - bitVal ℝ (decide (s ≠ 0))| < 1 / 4) ∧
    ∀ (μ : RandomizedDecisionTree (Fin N) Bool) (F : (Fin N → Bool) → Bool),
      (∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0)) →
      (∀ X s, SimonPromise (simonFun E X) s → μ.errorProb F X ≤ 1 / 3) →
      2 ^ n ≤ μ.depth ^ 2 :=
  simon_separation E i₀ hn

/-- **Simon's linear-algebraic recovery step** (Section III.B, line 218): given `n - 1` linearly
independent vectors `v : Fin (n - 1) → (Fin n → ZMod 2)` in `𝔽₂ⁿ` (`n ≥ 1`), there exists a
unique nonzero vector `s ∈ 𝔽₂ⁿ` orthogonal to all `n - 1` vectors. -/
theorem simon_orthogonal_complement_unique_nonzero {n : ℕ} (hn : 1 ≤ n)
    {v : Fin (n - 1) → (Fin n → ZMod 2)} (hli : LinearIndependent (ZMod 2) v) :
    ∃! s : Fin n → ZMod 2, s ≠ 0 ∧ ∀ i : Fin (n - 1), dotProduct (v i) s = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A : Matrix (Fin (n - 1)) (Fin n) (ZMod 2) := Matrix.of v
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n - 1) → ZMod 2) := A.mulVecLin
  have hL_apply : ∀ s i, L s i = dotProduct (v i) s := fun s i ↦ rfl
  -- Step 1: `Aᵀ.mulVecLin` is injective because the rows of `A` (`v`) are linearly independent.
  have hAt_inj : Function.Injective Aᵀ.mulVecLin := by
    intro c₁ c₂ hEq
    have hsub : Aᵀ.mulVecLin (c₁ - c₂) = 0 := by rw [map_sub, hEq, sub_self]
    have hlin : ∑ i : Fin (n - 1), (c₁ i - c₂ i) • v i = 0 := by
      funext j
      have hj := congrFun hsub j
      simpa [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using hj
    have hzero := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ c₁ i - c₂ i) hlin
    funext i
    exact sub_eq_zero.mp (hzero i)
  -- Step 2: `rank A = rank Aᵀ = n - 1`, so by rank-nullity `finrank (ker L) = 1`.
  have hrank_At : Aᵀ.rank = n - 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hAt_inj, Module.finrank_fin_fun]
  have hrank_A : Module.finrank (ZMod 2) (LinearMap.range L) = n - 1 := by
    have htr : A.rank = Aᵀ.rank := (Matrix.rank_transpose A).symm
    change A.rank = n - 1
    rw [htr, hrank_At]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker L) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hrank_A, Module.finrank_fin_fun] at hrn
    omega
  -- Step 3: A 1-dimensional space over `ZMod 2` has cardinality `2`, hence a unique nonzero vector.
  have hker_card : Fintype.card (LinearMap.ker L) = 2 := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker L)
    rw [hker_dim, ZMod.card, pow_one] at hcard
    exact hcard
  have hne_exists : ∃ x : LinearMap.ker L, x ≠ 0 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton (LinearMap.ker L) := ⟨fun a b ↦ by rw [h a, h b]⟩
    have hle : Fintype.card (LinearMap.ker L) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨x, hxne⟩ := hne_exists
  refine ⟨x.1, ⟨fun h0 ↦ hxne (Subtype.ext h0), fun i ↦ ?_⟩, ?_⟩
  · have hxker : L x.1 = 0 := LinearMap.mem_ker.mp x.2
    simpa [hL_apply] using congrFun hxker i
  · rintro y ⟨hyne, hyorth⟩
    have hyker : y ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      funext i
      simpa [hL_apply] using hyorth i
    let y' : LinearMap.ker L := ⟨y, hyker⟩
    have hy'ne : y' ≠ 0 := fun h0 ↦ hyne (congrArg Subtype.val h0)
    -- The three elements `0, x, y'` live in a 2-element type, so `y' = x`.
    have hsub : ({0, x} : Finset (LinearMap.ker L)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_pair hxne.symm, hker_card]
    have hmem : y' ∈ ({0, x} : Finset (LinearMap.ker L)) := by
      rw [hsub]
      exact Finset.mem_univ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h0 | hEq
    · exact (hy'ne h0).elim
    · exact congrArg Subtype.val hEq

/-! ### Quantum Properties: Superposition, Entanglement, Collapse, and Channels (Lines 221–231) -/

/-- **Born rule for a single measurement outcome** (Section III.B.1, line 223): measuring a state
`|ψ⟩ = ∑_v A_v |ψ_v⟩` yields outcome `v` with probability `|A_v|²`. -/
theorem born_prob_singleton {ι : Type*} (ψ : EuclideanSpace ℂ ι) (v : ι) :
    measureProb ψ {v} = ‖ψ.ofLp v‖ ^ 2 := by
  simp [measureProb]

/-- **Normalization of Born probabilities** (Section III.B.1, line 223): for any unit state
`‖ψ‖ = 1`, the probabilities `|A_v|²` sum to `1`. -/
theorem born_prob_sum_eq_one {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    ∑ v : ι, ‖ψ.ofLp v‖ ^ 2 = 1 := by
  have h := measureProb_univ ψ
  rw [hψ, one_pow] at h
  simpa [measureProb] using h

/-- **Genuine entanglement of the Bell state** (Section III.B.1, line 225): `Cslib.Quantum.bell`
cannot be written as a product state `|ψ⟩ ⊗ |φ⟩` of two independent single-qubit states. -/
theorem bell_not_prodState (ψ φ : EuclideanSpace ℂ Bool) :
    bell ≠ prodState ψ φ := by
  intro hEq
  have h00 := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) ↦ v.ofLp (false, false)) hEq
  have h11 := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) ↦ v.ofLp (true, true)) hEq
  have h01 := congrArg (fun v : EuclideanSpace ℂ (Bool × Bool) ↦ v.ofLp (false, true)) hEq
  simp only [bell_apply, prodState_apply, ite_true, Bool.false_eq_true, ite_false] at h00 h11 h01
  have hInvNe : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    have hPos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
    exact Complex.ofReal_ne_zero.mpr hPos.ne'
  rcases mul_eq_zero.mp h01.symm with hψ0 | hφ1
  · rw [hψ0, zero_mul] at h00
    exact hInvNe h00
  · rw [hφ1, mul_zero] at h11
    exact hInvNe h11

/-- **Perfect measurement correlation of the Bell state** (Section III.B.1, line 225): measuring
both qubits of `bell` yields equal outcomes (`00` or `11`) with total probability `1`. -/
theorem bell_correlated_measurement :
    measureProb bell (Finset.univ.filter fun p : Bool × Bool ↦ p.1 = p.2) = 1 := by
  have hfilter : (Finset.univ.filter fun p : Bool × Bool ↦ p.1 = p.2) =
      {(false, false), (true, true)} := by
    decide
  rw [hfilter, measureProb, Finset.sum_pair (by decide)]
  simp only [bell_apply, ite_true, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Measuring discordant outcomes (`01` or `10`) on the Bell state has probability `0`. -/
theorem bell_anticorrelated_zero :
    measureProb bell (Finset.univ.filter fun p : Bool × Bool ↦ p.1 ≠ p.2) = 0 := by
  have hfilter : (Finset.univ.filter fun p : Bool × Bool ↦ p.1 ≠ p.2) =
      {(false, true), (true, false)} := by
    decide
  rw [hfilter, measureProb, Finset.sum_pair (by decide)]
  simp [bell_apply]

/-- **Conditional certainty after measuring one half of a Bell pair** (Section III.B.1, line 225):
conditioned on subsystem `X` observing `b ∈ {false, true}`, subsystem `Y` collapses
deterministically to `|b⟩`. -/
theorem bell_postMeasure_deterministic (b : Bool) :
    postMeasure b bell = ket b := by
  have hnorm : ‖condState b bell‖ = (Real.sqrt 2)⁻¹ := by
    have hsq : ‖condState b bell‖ ^ 2 = ((Real.sqrt 2)⁻¹) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      cases b <;>
        simp [condState_apply, bell_apply, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hpos : 0 ≤ (Real.sqrt 2)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg 2)
    nlinarith [norm_nonneg (condState b bell)]
  ext c
  rw [postMeasure_def, PiLp.smul_apply, smul_eq_mul, condState_apply, bell_apply, ket_apply,
    hnorm, inv_inv]
  cases b <;> cases c <;> simp

/-- Clarification for line 225: the *individual* joint outcome `(false, false)` on `bell` has
probability `1/2 ≠ 1` (it is the conditional probability `P(Y = b | X = b)` and total agreement
probability `P(X = Y)` that equal `1`). -/
theorem bell_joint_single_outcome_ne_one :
    measureProb bell {(false, false)} = 1 / 2 ∧ measureProb bell {(false, false)} ≠ 1 := by
  have h : measureProb bell {(false, false)} = 1 / 2 := by
    simp only [measureProb, Finset.sum_singleton, bell_apply, ite_true, Complex.norm_real,
      Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  exact ⟨h, by rw [h]; norm_num⟩

/-- **Wave-function collapse** (Section III.B.1, line 227): once collapsed to eigenstate `|v⟩`,
any subsequent measurement in the computational basis yields `v` with probability `1`. -/
theorem collapse_repeated_measurement_eq_one {ι : Type*} [DecidableEq ι] (v : ι) :
    measureProb (ket v) {v} = 1 := by
  simp [measureProb_ket]

/-- **Kraus quantum channel** `Φ(ρ) = ∑ j, K j * ρ * (K j)ᴴ` (Section III.B.1, line 229). -/
noncomputable def krausChannel {ι ι' α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι' ι ℂ) (ρ : Matrix ι ι ℂ) : Matrix ι' ι' ℂ :=
  ∑ j : α, K j * ρ * (K j)ᴴ

/-- A Kraus channel maps positive semidefinite operators to positive semidefinite operators. -/
theorem krausChannel_posSemidef {ι ι' α : Type*} [Fintype ι] [Fintype α]
    (K : α → Matrix ι' ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    (krausChannel K ρ).PosSemidef := by
  classical
  unfold krausChannel
  refine Finset.sum_induction (fun j ↦ K j * ρ * (K j)ᴴ) (fun M ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦ ?_
  exact Matrix.PosSemidef.mul_mul_conjTranspose_same hρ (K j)

/-- A Kraus channel satisfying `∑ j, (K j)ᴴ * K j = 1` is trace-preserving (line 229). -/
theorem krausChannel_trace {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α] [DecidableEq ι]
    (K : α → Matrix ι' ι ℂ) (hTP : ∑ j : α, (K j)ᴴ * K j = 1) (ρ : Matrix ι ι ℂ) :
    (krausChannel K ρ).trace = ρ.trace := by
  unfold krausChannel
  calc
    (∑ j : α, K j * ρ * (K j)ᴴ).trace
        = ∑ j : α, (K j * ρ * (K j)ᴴ).trace :=
            map_sum (Matrix.traceLinearMap ι' ℂ ℂ) _ _
    _ = ∑ j : α, ((K j)ᴴ * (K j * ρ)).trace := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.trace_mul_comm]
    _ = ∑ j : α, (((K j)ᴴ * K j) * ρ).trace := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_assoc]
    _ = ((∑ j : α, (K j)ᴴ * K j) * ρ).trace := by
        rw [Finset.sum_mul]
        exact (map_sum (Matrix.traceLinearMap ι ℂ ℂ) (fun j ↦ (K j)ᴴ * K j * ρ) Finset.univ).symm
    _ = ρ.trace := by rw [hTP, Matrix.one_mul]

/-- A trace-preserving Kraus quantum channel preserves density matrices
(Section III.B.1, line 229). -/
theorem krausChannel_isDensityMatrix {ι ι' α : Type*} [Fintype ι] [Fintype ι'] [Fintype α]
    [DecidableEq ι] (K : α → Matrix ι' ι ℂ) (hTP : ∑ j : α, (K j)ᴴ * K j = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (krausChannel K ρ) :=
  ⟨krausChannel_posSemidef K hρ.posSemidef, (krausChannel_trace K hTP ρ).trans hρ.trace_eq_one⟩

/-- Every pure state density matrix `|ψ⟩⟨ψ|` (`‖ψ‖ = 1`) is idempotent: `ρ² = ρ`
(Section III.B.1, line 221; recalled from `Cslib.Quantum.pureState_mul_self_of_norm_eq_one`). -/
theorem pureState_idempotent {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ :=
  pureState_mul_self_of_norm_eq_one ψ hψ

/-- The reduced density matrix of one qubit of the entangled Bell pair is strictly mixed
(`IsDensityMatrix ρ` yet `ρ * ρ ≠ ρ`), illustrating pure vs. mixed states (line 221). -/
theorem bell_reduced_state_mixed :
    IsDensityMatrix (partialTraceLeft (pureState bell)) ∧
      partialTraceLeft (pureState bell) * partialTraceLeft (pureState bell) ≠
        partialTraceLeft (pureState bell) := by
  have hred : partialTraceLeft (pureState bell) = ((2 : ℂ)⁻¹) • (1 : Matrix Bool Bool ℂ) := by
    rw [bell_eq_maxEntangled, partialTraceLeft_pureState_maxEntangled]
    simp
  refine ⟨?_, ?_⟩
  · exact (isDensityMatrix_pureState norm_bell).partialTraceLeft
  · rw [hred]
    intro hEq
    have h00 := congrArg (fun M : Matrix Bool Bool ℂ ↦ M false false) hEq
    simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    norm_num at h00

end Papers.arxiv_2202_00224
