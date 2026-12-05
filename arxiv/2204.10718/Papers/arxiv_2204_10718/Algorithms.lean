module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, "Determinants from
   homomorphisms", arXiv:2204.10718 (v1), https://arxiv.org/abs/2204.10718. Original paper
   copyright (c) 2022 Radu Curticapean, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2204_10718.DeterminantFormula
public import Papers.arxiv_2204_10718.TracePolyCircuit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace-Based Determinant Algorithms, Complexity Bounds, and Joint Benchmark

This module combines the combinatorial partition-trace determinant formula from
`DeterminantFormula` with the arithmetic circuit constructions from `TracePolyCircuit` to prove
the algorithmic determinant results of Radu Curticapean, *Determinants from homomorphisms*
(`arXiv:2204.10718v1`, Section 3) under standard Lean axioms, together with a concrete
non-degenerate $3 \times 3$ rational benchmark exercising the full pipeline simultaneously:

1. **Generating-polynomial identity for determinants**:
   `det_eq_tracePartitionSum` and `det_eq_sign_mul_coeff_prod_traceFactorPoly` rewrite `A.det` as
   `tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ))` and as
   `(-1)^n * [X^n] ∏_{ℓ=1}^n p_ℓ(X)`.
2. **$O(n^3)$ trace-to-determinant evaluation**:
   `eval_detFromTracesCircuit_eq_det` and `exists_circuit_det_from_traces_cubic` show that
   `detFromTracesCircuit K n` computes `A.det` from `(tr(A^1), ..., tr(A^n))` in $O(n^3)$ gates.
3. **$O(n^{\omega + 1})$ sequential determinant algorithms**:
   `ComputesDet` and `IsDetExponent`, the nonnegativity lower bound `bddBelow_isDetExponent`, the
   reduction `computesDet_detFromMatMulCircuit` and `isDetExponent_add_one_of_isMatMulExponent`,
   Strassen's upper bound `isDetExponent_strassen_add_one` with `logb_two_seven_add_one_lt_four`,
   and the infimum bound `sInf_isDetExponent_le_matrixMulExp_add_one`.
4. **Parallel $O(\log^2 n)$-depth, $\tilde{O}(n^4)$-size bounded fan-in circuits**:
   `IsSoftBigO`, `computesDet_parallelDetCircuit`, `size_parallelDetCircuit_isSoftBigO`, and
   `exists_parallel_boundedFanIn_det_circuit`.
5. **Concrete $3 \times 3$ non-degenerate rational benchmark**:
   `benchmarkMatrix3` ($\det = 8$, non-symmetric, non-normal) and
   `benchmarkMatrix3_joint_verification`.

## Main declarations

- `Papers.arxiv_2204_10718.det_eq_tracePartitionSum`,
  `Papers.arxiv_2204_10718.det_eq_sign_mul_coeff_prod_traceFactorPoly`
- `Papers.arxiv_2204_10718.eval_detFromTracesCircuit_eq_det`,
  `Papers.arxiv_2204_10718.exists_circuit_det_from_traces_cubic`
- `Papers.arxiv_2204_10718.ComputesDet`, `Papers.arxiv_2204_10718.IsDetExponent`,
  `Papers.arxiv_2204_10718.computesDet_detFromMatMulCircuit`,
  `Papers.arxiv_2204_10718.isDetExponent_add_one_of_isMatMulExponent`,
  `Papers.arxiv_2204_10718.isDetExponent_strassen_add_one`,
  `Papers.arxiv_2204_10718.logb_two_seven_add_one_lt_four`,
  `Papers.arxiv_2204_10718.isDetExponent_matrixMulExp_add_one_add`,
  `Papers.arxiv_2204_10718.sInf_isDetExponent_le_matrixMulExp_add_one`
- `Papers.arxiv_2204_10718.IsSoftBigO`,
  `Papers.arxiv_2204_10718.computesDet_parallelDetCircuit`,
  `Papers.arxiv_2204_10718.size_parallelDetCircuit_isSoftBigO`,
  `Papers.arxiv_2204_10718.exists_parallel_boundedFanIn_det_circuit`
- `Papers.arxiv_2204_10718.benchmarkMatrix3`,
  `Papers.arxiv_2204_10718.benchmarkMatrix3_joint_verification`

## Source correspondence

Corresponds to `simple-det.tex` (`arXiv:2204.10718v1`),
Section 3 (`\label{sec:Algorithmic-applications}`, lines 386–446):

- Generating-polynomial identity and cubic trace-to-determinant reduction (`\label{lem: dp}`):
  `det_eq_tracePartitionSum`, `det_eq_sign_mul_coeff_prod_traceFactorPoly`,
  `eval_detFromTracesCircuit_eq_det`, `exists_circuit_det_from_traces_cubic`.
- $O(n^{\omega + 1})$ determinant circuits:
  `computesDet_detFromMatMulCircuit`, `isDetExponent_add_one_of_isMatMulExponent`,
  `isDetExponent_strassen_add_one`, `isDetExponent_matrixMulExp_add_one_add`,
  `sInf_isDetExponent_le_matrixMulExp_add_one`.
- Parallel bounded fan-in determinant circuits of $O(\log^2 n)$ depth and $\tilde{O}(n^4)$ size:
  `computesDet_parallelDetCircuit`, `size_parallelDetCircuit_isSoftBigO`,
  `exists_parallel_boundedFanIn_det_circuit`.
-/

public section

namespace Papers.arxiv_2204_10718

/-! ### 1. Generating-Polynomial Determinant Identity -/

/-- The determinant of an $n \times n$ matrix `A` over a characteristic-zero field equals
`tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ))`. -/
theorem det_eq_tracePartitionSum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = tracePartitionSum n (fun ℓ ↦ Matrix.trace (A ^ ℓ)) := by
  rw [det_eq_sum_partition_trace_pow, tracePartitionSum_def]

/-- Generating-polynomial formula expressing `A.det` as `(-1)^n` times the degree-`n` coefficient
of the product `∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n (fun m ↦ Matrix.trace (A ^ m)) ℓ`. -/
theorem det_eq_sign_mul_coeff_prod_traceFactorPoly {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    A.det = (-1 : K) ^ n *
      (∏ ℓ ∈ Finset.Icc 1 n, traceFactorPoly n (fun m ↦ Matrix.trace (A ^ m)) ℓ).coeff n := by
  rw [det_eq_tracePartitionSum, tracePartitionSum_eq_sign_mul_coeff_prod]

/-! ### 2. Computing `det(A)` from Traces in $O(n^3)$ Operations -/

/-- Evaluating `detFromTracesCircuit K n` on the first $n$ power traces `tr(A^1), ..., tr(A^n)`
computes `A.det` for every $n \times n$ matrix `A` over a characteristic-zero field `K`. -/
theorem eval_detFromTracesCircuit_eq_det {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (detFromTracesCircuit K n).eval (fun j : Fin n ↦ Matrix.trace (A ^ (j.val + 1))) () =
      A.det := by
  rw [eval_detFromTracesCircuit_trace, det_eq_tracePartitionSum]

/-- Existence of a family of arithmetic circuits computing `A.det` from the power traces
`tr(A^1), ..., tr(A^n)` in $O(n^3)$ arithmetic gates. -/
theorem exists_circuit_det_from_traces_cubic (K : Type*) [Field K] [CharZero K] :
    ∃ C : ∀ n : ℕ, ArithCircuit K (Fin n) Unit,
      (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) K),
        (C n).eval (fun j ↦ Matrix.trace (A ^ (j.val + 1))) () = A.det) ∧
      (fun n : ℕ ↦ ((C n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℕ)) :=
  ⟨detFromTracesCircuit K, fun _ A ↦ eval_detFromTracesCircuit_eq_det A,
    size_detFromTracesCircuit_isBigO K⟩

/-! ### 3. Computing `det(A)` in $O(n^{\omega + 1})$ Operations -/

/-- Predicate asserting that a scalar-output arithmetic circuit `C` on `Fin n × Fin n` computes
the determinant `A.det` for all `n × n` matrices `A` over `R`. -/
@[expose] def ComputesDet {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R (Fin n × Fin n) Unit) : Prop :=
  ∀ A : Matrix (Fin n) (Fin n) R, C.eval (fun p ↦ A p.1 p.2) () = A.det

/-- Definitional unfolding of `ComputesDet`. -/
lemma computesDet_def {R : Type*} [CommRing R] {n : ℕ}
    (C : ArithCircuit R (Fin n × Fin n) Unit) :
    ComputesDet C ↔
      ∀ A : Matrix (Fin n) (Fin n) R, C.eval (fun p ↦ A p.1 p.2) () = A.det := Iff.rfl

/-- Characterization of `ComputesDet`. -/
@[simp, grind =] lemma computesDet_iff {R : Type*} [CommRing R] {n : ℕ}
    {C : ArithCircuit R (Fin n × Fin n) Unit} :
    ComputesDet C ↔
      ∀ A : Matrix (Fin n) (Fin n) R, C.eval (fun p ↦ A p.1 p.2) () = A.det := Iff.rfl

/-- An exponent $\sigma \in \mathbb{R}$ is an achievable determinant circuit-size exponent over
`R` if there exists a family of arithmetic circuits computing `n × n` determinants in $O(n^\sigma)$
gates as $n \to \infty$. -/
@[expose] def IsDetExponent (R : Type*) [CommRing R] (σ : ℝ) : Prop :=
  ∃ C : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n) Unit,
    (∀ n, ComputesDet (C n)) ∧
      (fun n : ℕ ↦ ((C n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ σ)

/-- Definitional unfolding of `IsDetExponent`. -/
lemma isDetExponent_def (R : Type*) [CommRing R] (σ : ℝ) :
    IsDetExponent R σ ↔
      ∃ C : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n) Unit,
        (∀ n, ComputesDet (C n)) ∧
          (fun n : ℕ ↦ ((C n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ σ) := Iff.rfl

/-- Characterization of `IsDetExponent`. -/
@[simp, grind =] lemma isDetExponent_iff {R : Type*} [CommRing R] {σ : ℝ} :
    IsDetExponent R σ ↔
      ∃ C : ∀ n : ℕ, ArithCircuit R (Fin n × Fin n) Unit,
        (∀ n, ComputesDet (C n)) ∧
          (fun n : ℕ ↦ ((C n).size : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ σ) := Iff.rfl

/-- Upward monotonicity of achievable determinant circuit-size exponents. -/
lemma IsDetExponent.mono {R : Type*} [CommRing R] {σ₁ σ₂ : ℝ}
    (h : IsDetExponent R σ₁) (hle : σ₁ ≤ σ₂) : IsDetExponent R σ₂ := by
  rcases h with ⟨C, hC, hO⟩
  refine ⟨C, hC, hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  exact Real.rpow_le_rpow_of_exponent_le hn1 hle

/-- Every determinant circuit for `2 ≤ n` over a nontrivial commutative ring contains at least one
internal gate. -/
theorem one_le_size_of_computesDet {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) {C : ArithCircuit R (Fin n × Fin n) Unit} (hC : ComputesDet C) :
    1 ≤ C.size := by
  by_contra hlt
  have hsz : C.size = 0 := by omega
  cases hw : C.outputs () with
  | const c =>
    have h0 := hC 0
    have h1 := hC 1
    rw [ArithCircuit.eval_apply, ArithCircuit.wireVal_def, hw, ArithWire.evalVal_const] at h0 h1
    have hd0 : (0 : Matrix (Fin n) (Fin n) R).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ fun _ ↦ rfl
    rw [hd0] at h0
    rw [Matrix.det_one] at h1
    exact zero_ne_one (h0.symm.trans h1)
  | input p =>
    let r : Fin n := if p.1.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hr : r ≠ p.1 := by
      dsimp [r]
      split_ifs with hp
      · intro h; exact absurd ((congrArg Fin.val h).trans hp) (by simp)
      · intro h; exact hp (congrArg Fin.val h).symm
    let E : Matrix (Fin n) (Fin n) R :=
      Matrix.of fun i j ↦ if i = p.1 ∧ j = p.2 then 1 else 0
    have hE := hC E
    rw [ArithCircuit.eval_apply, ArithCircuit.wireVal_def, hw, ArithWire.evalVal_input] at hE
    have hEp : E p.1 p.2 = 1 := by simp [E]
    have hEdet : E.det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r fun j ↦ by simp [E, hr]
    rw [hEp, hEdet] at hE
    exact one_ne_zero hE
  | gate g =>
    exact absurd g.isLt (by omega)

/-- Over any nontrivial commutative ring `R`, every achievable determinant exponent is
nonnegative. -/
theorem nonneg_of_isDetExponent {R : Type*} [CommRing R] [Nontrivial R] {σ : ℝ}
    (hσ : IsDetExponent R σ) : 0 ≤ σ := by
  by_contra hlt
  push Not at hlt
  rcases hσ with ⟨C, hC, hO⟩
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨c, hc⟩
  have hbound : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-σ) ≤ c := by
    filter_upwards [hc, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (1 : ℝ) ≤ ((C n).size : ℝ) :=
      Nat.one_le_cast.mpr (one_le_size_of_computesDet hn2 (hC n))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le σ)] at hn
    have hmul := mul_le_mul_of_nonneg_right (le_trans h1 hn)
      (Real.rpow_pos_of_pos hn_pos (-σ)).le
    have hright : c * (n : ℝ) ^ σ * (n : ℝ) ^ (-σ) = c := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    linarith
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-σ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < -σ)).comp tendsto_natCast_atTop_atTop
  rcases (hbound.and (htend.eventually_gt_atTop c)).exists with ⟨n, hle, hgt⟩
  linarith

/-- Over any nontrivial commutative ring `R`, the set of achievable determinant exponents is
bounded below by `0`. -/
theorem bddBelow_isDetExponent (R : Type*) [CommRing R] [Nontrivial R] :
    BddBelow { σ : ℝ | IsDetExponent R σ } :=
  ⟨0, fun _ hσ ↦ nonneg_of_isDetExponent hσ⟩

/-- Whenever `M` computes $n \times n$ matrix multiplication over a characteristic-zero field `K`,
`detFromMatMulCircuit M` computes the $n \times n$ determinant. -/
theorem computesDet_detFromMatMulCircuit {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {M : ArithCircuit K (Fin n × Fin n ⊕ Fin n × Fin n) (Fin n × Fin n)}
    (hM : ComputesMatMul M) :
    ComputesDet (detFromMatMulCircuit M) := by
  intro A
  rw [eval_detFromMatMulCircuit hM A, det_eq_tracePartitionSum]

/-- Any achievable matrix multiplication exponent $\tau$ yields an achievable determinant
exponent $\tau + 1$ over any field `K` of characteristic zero. -/
theorem isDetExponent_add_one_of_isMatMulExponent {K : Type*} [Field K] [CharZero K] {τ : ℝ}
    (hτ : IsMatMulExponent K τ) : IsDetExponent K (τ + 1) := by
  rcases hτ with ⟨M, hM, hO⟩
  exact ⟨fun n ↦ detFromMatMulCircuit (M n),
    fun n ↦ computesDet_detFromMatMulCircuit (hM n),
    size_detFromMatMulCircuit_isBigO hM hO⟩

/-- Instantiation with Strassen's algorithm gives an $O(n^{\log_2 7 + 1})$ determinant circuit
family over any characteristic-zero field `K`. -/
theorem isDetExponent_strassen_add_one (K : Type*) [Field K] [CharZero K] :
    IsDetExponent K (Real.logb 2 7 + 1) :=
  isDetExponent_add_one_of_isMatMulExponent (isMatMulExponent_strassen K)

/-- Sub-quartic upper bound $\log_2 7 + 1 < 4$. -/
theorem logb_two_seven_add_one_lt_four : Real.logb 2 7 + 1 < 4 := by
  linarith [logb_two_seven_lt_three]

/-- For every $\varepsilon > 0$, the exponent $\omega(K) + 1 + \varepsilon$ is an achievable
determinant exponent over any characteristic-zero field `K`. -/
theorem isDetExponent_matrixMulExp_add_one_add (K : Type*) [Field K] [CharZero K] {ε : ℝ}
    (hε : 0 < ε) : IsDetExponent K (matrixMulExp K + 1 + ε) := by
  rcases exists_isMatMulExponent_lt_add K hε with ⟨τ, hτ, hlt⟩
  exact (isDetExponent_add_one_of_isMatMulExponent hτ).mono (by linarith)

/-- The infimum of achievable determinant exponents over any characteristic-zero field `K` is at
most $\omega(K) + 1$. -/
theorem sInf_isDetExponent_le_matrixMulExp_add_one (K : Type*) [Field K] [CharZero K] :
    sInf { σ : ℝ | IsDetExponent K σ } ≤ matrixMulExp K + 1 := by
  refine _root_.le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact csInf_le (bddBelow_isDetExponent K) (isDetExponent_matrixMulExp_add_one_add K hε)

/-! ### 4. Parallel Bounded Fan-In Determinant Circuit in $O(\log^2 n)$ Depth and $\tilde{O}(n^4)$
Size -/

/-- Soft big-O growth bound $f = \tilde{O}(g)$, meaning $f(n) = O(g(n) \cdot (\log n)^k)$ for
some $k \in \mathbb{N}$. -/
@[expose] def IsSoftBigO (f g : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, f =O[Filter.atTop] fun n : ℕ ↦ g n * (Real.log (n : ℝ)) ^ k

/-- Definitional unfolding of `IsSoftBigO`. -/
lemma isSoftBigO_def (f g : ℕ → ℝ) :
    IsSoftBigO f g ↔
      ∃ k : ℕ, f =O[Filter.atTop] fun n : ℕ ↦ g n * (Real.log (n : ℝ)) ^ k := Iff.rfl

/-- Characterization of `IsSoftBigO`. -/
@[simp, grind =] lemma isSoftBigO_iff {f g : ℕ → ℝ} :
    IsSoftBigO f g ↔
      ∃ k : ℕ, f =O[Filter.atTop] fun n : ℕ ↦ g n * (Real.log (n : ℝ)) ^ k := Iff.rfl

/-- `parallelDetCircuit K n` computes the $n \times n$ determinant over any characteristic-zero
field `K`. -/
theorem computesDet_parallelDetCircuit {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ComputesDet (parallelDetCircuit K n) := by
  intro A
  rw [eval_parallelDetCircuit A, det_eq_tracePartitionSum]

/-- `parallelDetCircuit K n` has soft-quartic gate size $\tilde{O}(n^4)$. -/
theorem size_parallelDetCircuit_isSoftBigO (K : Type*) [Field K] :
    IsSoftBigO (fun n : ℕ ↦ ((parallelDetCircuit K n).size : ℝ))
      (fun n : ℕ ↦ (n : ℝ) ^ (4 : ℕ)) :=
  ⟨1, by simpa only [pow_one] using size_parallelDetCircuit_isBigO K⟩

/-- Parallel bounded fan-in determinant circuit family of depth $O(\log^2 n)$ and size
$O(n^4 \log n) = \tilde{O}(n^4)$ over any characteristic-zero field `K`. -/
theorem exists_parallel_boundedFanIn_det_circuit (K : Type*) [Field K] [CharZero K] :
    ∃ C : ∀ n : ℕ, ArithCircuit K (Fin n × Fin n) Unit,
      (∀ (n : ℕ) (k : Fin (C n).size), ((C n).gates k).fanIn ≤ 2) ∧
      (∀ n, ComputesDet (C n)) ∧
      ((fun n : ℕ ↦ ((C n).depth : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (2 : ℕ))) ∧
      ((fun n : ℕ ↦ ((C n).size : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (4 : ℕ) * Real.log (n : ℝ))) ∧
      IsSoftBigO (fun n : ℕ ↦ ((C n).size : ℝ)) (fun n : ℕ ↦ (n : ℝ) ^ (4 : ℕ)) :=
  ⟨parallelDetCircuit K,
    fun n k ↦ ((parallelDetCircuit K n).gates k).fanIn_le_two,
    fun n ↦ computesDet_parallelDetCircuit n,
    depth_parallelDetCircuit_isBigO K,
    size_parallelDetCircuit_isBigO K,
    size_parallelDetCircuit_isSoftBigO K⟩

/-! ### 5. Non-Degenerate $3 \times 3$ Intended-Domain Joint Benchmark over `ℚ` -/

/-- Non-symmetric, non-diagonal, non-normal $3 \times 3$ benchmark matrix over `ℚ` with
determinant `8`, used to jointly witness the combinatorial, polynomial, and circuit identities on
one concrete intended-domain instance. -/
@[expose] def benchmarkMatrix3 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 1 => 1
    | 1, 2 => 3
    | 2, 0 => 1
    | 2, 2 => 2
    | _, _ => 0

private lemma det_submatrix_pair {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    {a b : Fin 3} (hab : a ≠ b) :
    (A.submatrix (fun i : ({a, b} : Finset (Fin 3)) ↦ i.1)
      (fun j : ({a, b} : Finset (Fin 3)) ↦ j.1)).det =
      A a a * A b b - A a b * A b a := by
  let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
    { toFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
      invFun := fun s ↦ if s.1 = a then 0 else 1
      left_inv := fun i ↦ by
        cases i using Fin.cases with
        | zero => simp
        | succ j =>
          have hj : j = 0 := Fin.eq_zero j
          subst hj
          simp [hab.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simp [hab.symm] }
  rw [← Matrix.det_submatrix_equiv_self e]
  rw [Matrix.det_fin_two]
  simp [e]

/-- Joint verification of non-degeneracy, determinant, power traces, partition-trace formula,
generating-polynomial coefficient, $2$-partial determinant, and both sequential and parallel
determinant circuits on `benchmarkMatrix3`. -/
theorem benchmarkMatrix3_joint_verification :
    benchmarkMatrix3.transpose ≠ benchmarkMatrix3 ∧
    benchmarkMatrix3 * benchmarkMatrix3.transpose ≠
      benchmarkMatrix3.transpose * benchmarkMatrix3 ∧
    benchmarkMatrix3.det = 8 ∧
    ((benchmarkMatrix3 ^ 1).trace = 4 ∧ (benchmarkMatrix3 ^ 2).trace = 6 ∧
      (benchmarkMatrix3 ^ 3).trace = 28) ∧
    tracePartitionSum 3 (fun ℓ ↦ (benchmarkMatrix3 ^ ℓ).trace) = 8 ∧
    (-1 : ℚ) ^ 3 * (∏ ℓ ∈ Finset.Icc 1 3,
      traceFactorPoly 3 (fun m ↦ (benchmarkMatrix3 ^ m).trace) ℓ).coeff 3 = 8 ∧
    partialDet 2 benchmarkMatrix3 = 5 ∧
    (detFromTracesCircuit ℚ 3).eval
      (fun j ↦ (benchmarkMatrix3 ^ (j.val + 1)).trace) () = 8 ∧
    (parallelDetCircuit ℚ 3).eval (fun p ↦ benchmarkMatrix3 p.1 p.2) () = 8 := by
  have hdet : benchmarkMatrix3.det = 8 := by
    rw [Matrix.det_fin_three]
    norm_num [benchmarkMatrix3]
  have hntrans : benchmarkMatrix3.transpose ≠ benchmarkMatrix3 := by
    intro h
    have h01 := congrArg (fun M ↦ M 0 1) h
    norm_num [benchmarkMatrix3] at h01
  have hnnorm :
      benchmarkMatrix3 * benchmarkMatrix3.transpose ≠
        benchmarkMatrix3.transpose * benchmarkMatrix3 := by
    intro h
    have h00 := congrArg (fun M ↦ M 0 0) h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h00
    norm_num [benchmarkMatrix3] at h00
  have htr1 : (benchmarkMatrix3 ^ 1).trace = 4 := by
    rw [pow_one, Matrix.trace_fin_three]
    norm_num [benchmarkMatrix3]
  have htr2 : (benchmarkMatrix3 ^ 2).trace = 6 := by
    rw [sq, Matrix.trace_fin_three, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    norm_num [benchmarkMatrix3]
  have htr3 : (benchmarkMatrix3 ^ 3).trace = 28 := by
    rw [pow_succ, sq, Matrix.trace_fin_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    norm_num [benchmarkMatrix3]
  have hpart : tracePartitionSum 3 (fun ℓ ↦ (benchmarkMatrix3 ^ ℓ).trace) = 8 :=
    (det_eq_tracePartitionSum benchmarkMatrix3).symm.trans hdet
  have hpoly :
      (-1 : ℚ) ^ 3 * (∏ ℓ ∈ Finset.Icc 1 3,
        traceFactorPoly 3 (fun m ↦ (benchmarkMatrix3 ^ m).trace) ℓ).coeff 3 = 8 :=
    (det_eq_sign_mul_coeff_prod_traceFactorPoly benchmarkMatrix3).symm.trans hdet
  have hpdet : partialDet 2 benchmarkMatrix3 = 5 := by
    have hpow : (Finset.univ : Finset (Fin 3)).powersetCard 2 =
        ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) := by
      decide
    rw [partialDet_def, hpow,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [det_submatrix_pair benchmarkMatrix3 (by decide : (0 : Fin 3) ≠ 1),
      det_submatrix_pair benchmarkMatrix3 (by decide : (0 : Fin 3) ≠ 2),
      det_submatrix_pair benchmarkMatrix3 (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [benchmarkMatrix3]
  have hseq :
      (detFromTracesCircuit ℚ 3).eval
        (fun j ↦ (benchmarkMatrix3 ^ (j.val + 1)).trace) () = 8 :=
    (eval_detFromTracesCircuit_eq_det benchmarkMatrix3).trans hdet
  have hpar :
      (parallelDetCircuit ℚ 3).eval (fun p ↦ benchmarkMatrix3 p.1 p.2) () = 8 :=
    (computesDet_parallelDetCircuit 3 benchmarkMatrix3).trans hdet
  exact ⟨hntrans, hnnorm, hdet, ⟨htr1, htr2, htr3⟩, hpart, hpoly, hpdet, hseq, hpar⟩

end Papers.arxiv_2204_10718
