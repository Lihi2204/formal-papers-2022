module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric R. Anschuetz, Andreas Bauer, Bobak T.
   Kiani, Seth Lloyd, "Efficient classical algorithms for simulating symmetric quantum systems",
   arXiv:2211.16998, https://arxiv.org/abs/2211.16998, DOI:
   https://doi.org/10.22331/q-2023-11-28-1189. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16998.ClassicalShadows
public import Papers.arxiv_2211_16998.GeneralAlgorithms
public import Papers.arxiv_2211_16998.SchurMatrixElements
public import Papers.arxiv_2211_16998.YoungSymmetrizer
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Permutation-Invariant Quantum Algorithms (Corollaries 1–3) and Non-Degenerate Witnesses

This module formalizes Section 4 (`main.tex:217-273`) of `arXiv:2211.16998` unconditionally under
standard Lean axioms:

* **Corollary 1 (`corollary1_perm_gse`, `main.tex:240-245`)**: Exact ground-state energy of any
  `S_n`-invariant `n`-qubit Hamiltonian via `regularMatrix (symPauliBasis n)` with explicit
  structure constants `pauliStructConst` and `O(n^{3ω})` complexity (`isBigO_perm_gse_cost`).
* **Corollary 2 (`corollary2_perm_gs`, `main.tex:248-253`)**: Exact ground-state energy and
  Schur-basis ground state via `qubitSchurBasis n` with analytical matrix elements
  `schurMatrixElement` and `O(n^{ω + 1})` complexity (`isBigO_perm_gs_cost`).
* **Corollary 3 (`corollary3_perm_classification`, `main.tex:259-272`)**: Simultaneous estimation
  of the binary-classification empirical loss `L̂(θ) = -(1/M) ∑_i y_i ℓ_θ(ρ_i)` at `P` parameter
  points to additive error `< ε` with total probability `≥ 1 - δ`, via union bound over `Fin P`,
  using `O(M ‖O‖² ε⁻² n⁴ log(P/δ))` quantum calls (`O(M ‖O‖² ε⁻² n⁵ log(P/δ))` quantum time for
  depth-`O(n)` Schur transform) and `O(M P n^{ω + 1})` classical block processing.
* **Non-degenerate intended-domain joint-hypothesis witnesses**: Concrete `n = 2` and `n = 3`
  constructions verifying joint-hypothesis satisfiability for Theorems 1–3 and Corollaries 1–3.
-/

public section

namespace Papers.arxiv_2211_16998

open scoped Matrix BigOperators InnerProductSpace Matrix.Norms.L2Operator Nat ComplexOrder
open Matrix Cslib.Probability.PMF Cslib.Quantum

section Corollary1PermGSE

/-- Asymptotic `O(n^{3ω})` bound for diagonalizing a `C(n + 3, 3) × C(n + 3, 3)` matrix. -/
theorem isBigO_perm_gse_cost {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω) :
    (fun n : ℕ => C * (Nat.choose (n + 3) 3 : ℝ) ^ ω) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 * ω)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * (24 : ℝ) ^ ω, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hchoose : (Nat.choose (n + 3) 3 : ℝ) ≤ 24 * (n : ℝ) ^ 3 := by
    have hmul_all : ∀ m : ℕ, 6 * Nat.choose (m + 3) 3 = (m + 3) * (m + 2) * (m + 1) := by
      intro m
      induction m with
      | zero => decide
      | succ k ih =>
        have hc2 : 2 * Nat.choose (k + 3) 2 = (k + 3) * (k + 2) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 3)).two_dvd]
          have hsub : k + 3 - 1 = k + 2 := by omega
          rw [hsub]
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ (k + 3) 2, mul_add]
        linarith
    have hmul := hmul_all n
    have hmulR : 6 * (Nat.choose (n + 3) 3 : ℝ) =
        ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
      exact_mod_cast hmul
    have h1 : (n : ℝ) + 3 ≤ 4 * (n : ℝ) := by linarith
    have h2 : (n : ℝ) + 2 ≤ 3 * (n : ℝ) := by linarith
    have h3 : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    have hprod : ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤ 24 * (n : ℝ) ^ 3 := by
      have h12 : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≤ (4 * (n : ℝ)) * (3 * (n : ℝ)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      have h123 : ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) ≤
          (4 * (n : ℝ)) * (3 * (n : ℝ)) * (2 * (n : ℝ)) :=
        mul_le_mul h12 h3 (by positivity) (by positivity)
      linarith
    linarith
  have hLHS_nn : 0 ≤ C * (Nat.choose (n + 3) 3 : ℝ) ^ ω := by positivity
  have hRHS_nn : 0 ≤ (n : ℝ) ^ (3 * ω) := by positivity
  rw [Real.norm_of_nonneg hLHS_nn, Real.norm_of_nonneg hRHS_nn]
  calc
    C * (Nat.choose (n + 3) 3 : ℝ) ^ ω
        ≤ C * (24 * (n : ℝ) ^ 3) ^ ω := by
          gcongr
    _ = C * ((24 : ℝ) ^ ω * ((n : ℝ) ^ 3) ^ ω) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = C * (24 : ℝ) ^ ω * (n : ℝ) ^ (3 * ω) := by
          rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
          push_cast; ring

/-- **Corollary 1 (`main.tex:240-245`)**: The ground-state energy of any permutation-symmetric
`n`-qubit Hamiltonian `H = ∑ t, h_t A_t` equals the ground-state energy of the
`C(n + 3, 3) × C(n + 3, 3)` left-regular matrix `regularMatrix (symPauliBasis n) h`, whose entries
are given explicitly by `pauliStructConst` (Appendix B), yielding `O(n^{3ω})` diagonalization
time. -/
theorem corollary1_perm_gse (n : ℕ) (h : PauliCount n → ℂ)
    (T_eig : ℕ → ℝ) (C ω : ℝ) (hcost : ∀ d : ℕ, T_eig d ≤ C * (d : ℝ) ^ ω) :
    groundStateEnergy (∑ t : PauliCount n, h t • symPauliOp t) =
        groundStateEnergy (regularMatrix (symPauliBasis n) h) ∧
      (∀ t₃ t₁ : PauliCount n,
        regularMatrix (symPauliBasis n) h t₃ t₁ =
          ∑ t₂ : PauliCount n, h t₂ * pauliStructConst t₂ t₁ t₃) ∧
      Fintype.card (PauliCount n) = Nat.choose (n + 3) 3 ∧
      T_eig (Fintype.card (PauliCount n)) ≤ C * (Nat.choose (n + 3) 3 : ℝ) ^ ω := by
  have hthm := theorem1_general_gse (invariantSubalgebra (permRep n)) (symPauliBasis n) h
    T_eig C ω hcost
  simp only [symPauliBasis_apply, finrank_permInvariantSubalgebra] at hthm
  refine ⟨hthm.1, ?_, card_pauliCount n, hthm.2.2⟩
  intro t₃ t₁
  rw [regularMatrix_apply]
  refine Finset.sum_congr rfl fun t₂ _ => ?_
  rw [structureConstants_symPauliBasis]

end Corollary1PermGSE

section Corollary2PermGS

/-- Asymptotic `O(n^{ω + 1})` bound for diagonalizing all `⌊n/2⌋ + 1` Schur blocks of size
at most `n + 1`. -/
theorem isBigO_perm_gs_cost {C ω : ℝ} (hC : 0 ≤ C) (hω : 0 ≤ ω) :
    (fun n : ℕ => C * ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (ω + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C * 2 * (2 : ℝ) ^ ω, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hdiv : ((n / 2 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : n / 2 + 1 ≤ 2 * n := by omega
    exact_mod_cast hnat
  have hsucc : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have hnat : n + 1 ≤ 2 * n := by omega
    exact_mod_cast hnat
  have hLHS_nn : 0 ≤ C * ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω := by positivity
  have hRHS_nn : 0 ≤ (n : ℝ) ^ (ω + 1) := by positivity
  rw [Real.norm_of_nonneg hLHS_nn, Real.norm_of_nonneg hRHS_nn]
  calc
    C * ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω
        ≤ C * (2 * (n : ℝ)) * (2 * (n : ℝ)) ^ ω := by
          gcongr
    _ = C * (2 * (n : ℝ)) * ((2 : ℝ) ^ ω * (n : ℝ) ^ ω) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
    _ = C * 2 * (2 : ℝ) ^ ω * ((n : ℝ) ^ ω * (n : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
    _ = C * 2 * (2 : ℝ) ^ ω * (n : ℝ) ^ (ω + 1) := by
          rw [← Real.rpow_add (by positivity)]

/-- **Corollary 2 (`main.tex:248-253`)**: For any Hermitian `S_n`-invariant `n`-qubit Hamiltonian
`H = ∑ t, h_t A_t`:
1. Each irreducible Schur block `(qubitSchurBasis n).blockSum (symPauliBasis n) h l1` has explicit
   analytical entries `∑ t, h t * schurMatrixElement t l1 q q'` (Appendix C).
2. The ground-state energy equals `min_{λ₁} GSE(blockSum l1)` and there exists `(l_min, ψ)` such
   that `embedState l_min p ψ` is a ground-state eigenvector of `H` for every ballot path `p`
   (in particular `canonicalBallotPath n l_min`).
3. Diagonalizing all `⌊n/2⌋ + 1` blocks of size `n - 2λ₁ + 1 ≤ n + 1` takes total time at most
   `C * (⌊n/2⌋ + 1) * (n + 1)^ω = O(n^{ω + 1})`. -/
theorem corollary2_perm_gs (n : ℕ) (h : PauliCount n → ℂ)
    (hH : (∑ t : PauliCount n, h t • symPauliOp t).IsHermitian)
    (T_eig : ℕ → ℝ) (C ω : ℝ) (hC : 0 ≤ C) (hω : 0 ≤ ω)
    (hcost : ∀ d : ℕ, T_eig d ≤ C * (d : ℝ) ^ ω) :
    let H : invariantSubalgebra (permRep n) := ∑ t : PauliCount n, h t • symPauliBasis n t
    (∀ (l1 : Fin (n / 2 + 1)) (q q' : Fin (n - 2 * l1.1 + 1)),
      (qubitSchurBasis n).blockSum (symPauliBasis n) h l1 q q' =
        ∑ t : PauliCount n, h t * schurMatrixElement t l1 q q') ∧
    groundStateEnergy H.1 =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨(⟨0, Nat.succ_pos _⟩ : Fin (n / 2 + 1))⟩)
        (fun l1 : (qubitSchurBasis n).Irrep =>
          groundStateEnergy ((qubitSchurBasis n).blockSum (symPauliBasis n) h l1)) ∧
    (∃ (l_min : (qubitSchurBasis n).Irrep)
        (ψ : EuclideanSpace ℂ ((qubitSchurBasis n).Internal l_min)),
      groundStateEnergy ((qubitSchurBasis n).blockSum (symPauliBasis n) h l_min) =
        groundStateEnergy H.1 ∧
      IsGroundState ((qubitSchurBasis n).blockSum (symPauliBasis n) h l_min) ψ ∧
      ∀ p : (qubitSchurBasis n).Mult l_min,
        IsGroundState H.1 ((qubitSchurBasis n).embedState l_min p ψ) ∧
        H.1.toEuclideanLin ((qubitSchurBasis n).embedState l_min p ψ) =
          (groundStateEnergy H.1 : ℂ) •
            (qubitSchurBasis n).embedState l_min p ψ) ∧
    (∑ l1 : (qubitSchurBasis n).Irrep,
      T_eig (Fintype.card ((qubitSchurBasis n).Internal l1))) ≤
      C * ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω := by
  intro H
  have : Nonempty (qubitSchurBasis n).Irrep := ⟨⟨0, Nat.succ_pos _⟩⟩
  have hH' : (∑ t : PauliCount n, h t • (symPauliBasis n t).1).IsHermitian := by
    simpa [symPauliBasis_apply] using hH
  have hthm := theorem2_general_gs (qubitSchurBasis n) (symPauliBasis n) h hH'
    T_eig C ω hC hω hcost
  rw [qubitSchurBasis_numIrreps, qubitSchurBasis_maxIrrepDim] at hthm
  refine ⟨?_, hthm.1, hthm.2.1, hthm.2.2⟩
  intro l1 q q'
  have hbs := BlockDiagBasis.blockSum_eq_sum (qubitSchurBasis n) (symPauliBasis n) h l1
  have hent : (qubitSchurBasis n).blockSum (symPauliBasis n) h l1 q q' =
      ∑ t : PauliCount n, (h t • (qubitSchurBasis n).block (symPauliBasis n t) l1) q q' :=
    (congrFun (congrFun hbs q) q').trans
      (Matrix.sum_apply q q' Finset.univ
        (fun t => h t • (qubitSchurBasis n).block (symPauliBasis n t) l1))
  refine hent.trans (Finset.sum_congr rfl fun t _ => ?_)
  exact (Matrix.smul_apply (h t) ((qubitSchurBasis n).block (symPauliBasis n t) l1) q q').trans
    (by rw [smul_eq_mul, lemma_sn_f_formula])

end Corollary2PermGS

section Corollary3PermClassification

/-- Every qubit Schur basis `qubitSchurBasis n` admits a compact symmetry transform operator
`V_{STO}` with `2^rIrrep ≤ 2 * (⌊n/2⌋ + 1)` and `2^rInternal ≤ 2 * (n + 1)`. -/
theorem exists_compact_qubitSchur_sto (n : ℕ) :
    ∃ S : SymmetryTransformOperator (qubitSchurBasis n),
      2 ^ S.rIrrep ≤ 2 * (n / 2 + 1) ∧ 2 ^ S.rInternal ≤ 2 * (n + 1) := by
  have : Nonempty (qubitSchurBasis n).Irrep := ⟨⟨0, Nat.succ_pos _⟩⟩
  obtain ⟨S, h1, h2⟩ := exists_compact_sto (qubitSchurBasis n)
  rw [qubitSchurBasis_numIrreps] at h1
  rw [qubitSchurBasis_maxIrrepDim] at h2
  exact ⟨S, h1, h2⟩

/-- **Equation (262) of `main.tex`**: Empirical binary-classification loss
`L̂(θ) = -(1/M) ∑_{i=1}^M y_i ℓ_θ(ρ_i)` evaluated at parameter point `p : Fin P`. -/
noncomputable def empiricalLoss {n M P : ℕ}
    (O : invariantSubalgebra (permRep n))
    (U : Fin P → invariantSubalgebra (permRep n))
    (ρ : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y : Fin M → ℝ) (p : Fin P) : ℝ :=
  -(1 / (M : ℝ)) * ∑ i : Fin M,
    y i * (equivariantExpectation O.1 (U p).1 (ρ i)).re

/-- Product distribution of one independent random-Pauli shadow shot on each of the `M` input
states `ρ_1, …, ρ_M` through a symmetry transform operator `S`. -/
noncomputable def multiStateShadowPMF {n M : ℕ}
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    (ρ : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hρ : ∀ i : Fin M, IsDensityMatrix (ρ i)) :
    PMF (Fin M → (Fin (S.rIrrep + S.rInternal) → PauliAxis) ×
      (Fin (S.rIrrep + S.rInternal) → Bool)) :=
  pi fun i : Fin M => stoPauliShadowPMF S (ρ i) (hρ i)

/-- Single-round empirical-loss estimator `-(1/M) ∑_i y_i X_{i,p}` formed from one classical shadow
snapshot per input state `ρ_i`. -/
noncomputable def empLossSample {n M : ℕ}
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    (O U : invariantSubalgebra (permRep n)) (y : Fin M → ℝ)
    (ω : Fin M → (Fin (S.rIrrep + S.rInternal) → PauliAxis) ×
      (Fin (S.rIrrep + S.rInternal) → Bool)) : ℝ :=
  -(1 / (M : ℝ)) * ∑ i : Fin M, y i * stoPauliShadowEstimate S O U (ω i)

/-- Median-of-means estimator for `empiricalLoss O U ρ y p` using `R` batches of `K` rounds
(shared across all `P` parameter points `p : Fin P`). -/
noncomputable def empLossMedianOfMeans {n M P : ℕ}
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    (O : invariantSubalgebra (permRep n))
    (U : Fin P → invariantSubalgebra (permRep n)) (y : Fin M → ℝ) (K R : ℕ)
    (ω : Fin R → Fin K → Fin M → (Fin (S.rIrrep + S.rInternal) → PauliAxis) ×
      (Fin (S.rIrrep + S.rInternal) → Bool))
    (p : Fin P) : ℝ :=
  medianOfFin fun r : Fin R =>
    (∑ j : Fin K, empLossSample S O (U p) y (ω r j)) / (K : ℝ)

/-- Exact unbiasedness of `empLossSample` for `empiricalLoss`. -/
theorem expect_empLossSample {n M P : ℕ}
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    {O : invariantSubalgebra (permRep n)} (hO : O.1.IsHermitian)
    (U : Fin P → invariantSubalgebra (permRep n))
    {ρ : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ i : Fin M, IsDensityMatrix (ρ i)) (y : Fin M → ℝ) (p : Fin P) :
    ∑ ω, (multiStateShadowPMF S ρ hρ ω).toReal * empLossSample S O (U p) y ω =
      empiricalLoss O U ρ y p := by
  simp only [empLossSample, empiricalLoss]
  simp_rw [← mul_assoc, mul_comm _ (-(1 / (M : ℝ))), mul_assoc, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [← mul_assoc, mul_comm _ (y i), mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [multiStateShadowPMF, sum_pi_mul_eval (fun i => stoPauliShadowPMF S (ρ i) (hρ i)) i
    (stoPauliShadowEstimate S O (U p))]
  exact expect_stoPauliShadowEstimate S hO (hρ i)

/-- Variance bound for `empLossSample`: independent sampling over the `M` binary-labeled states
gives variance at most `4^(rIrrep + rInternal) ‖O‖² / M ≤ 4^(rIrrep + rInternal) ‖O‖²`. -/
theorem variance_empLossSample_le {n M P : ℕ} (hM : 1 ≤ M)
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    {O : invariantSubalgebra (permRep n)} (hO : O.1.IsHermitian)
    {U : Fin P → invariantSubalgebra (permRep n)}
    (hU : ∀ p, (U p).1 ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {ρ : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ i : Fin M, IsDensityMatrix (ρ i))
    {y : Fin M → ℝ} (hy : ∀ i : Fin M, y i = 1 ∨ y i = -1) (p : Fin P) :
    ∑ ω, (multiStateShadowPMF S ρ hρ ω).toReal *
        (empLossSample S O (U p) y ω - empiricalLoss O U ρ y p) ^ 2 ≤
      (4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2 := by
  let μ : Fin M → ℝ := fun i =>
    (equivariantExpectation O.1 (U p).1 (ρ i)).re
  let g : ∀ i : Fin M, ((Fin (S.rIrrep + S.rInternal) → PauliAxis) ×
      (Fin (S.rIrrep + S.rInternal) → Bool)) → ℝ :=
    fun i bs => y i * (stoPauliShadowEstimate S O (U p) bs - μ i)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiff : ∀ ω, (empLossSample S O (U p) y ω - empiricalLoss O U ρ y p) ^ 2 =
      ((M : ℝ) ^ 2)⁻¹ * ∑ i₁ : Fin M, ∑ i₂ : Fin M, g i₁ (ω i₁) * g i₂ (ω i₂) := by
    intro ω
    have h1 : empLossSample S O (U p) y ω - empiricalLoss O U ρ y p =
        -(1 / (M : ℝ)) * ∑ i : Fin M, g i (ω i) := by
      simp only [empLossSample, empiricalLoss, g, μ, ← mul_sub, ← Finset.sum_sub_distrib]
    rw [h1, mul_pow]
    have hsq : (-(1 / (M : ℝ))) ^ 2 = ((M : ℝ) ^ 2)⁻¹ := by field_simp
    rw [hsq]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hmean0 : ∀ i : Fin M,
      ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * g i bs = 0 := by
    intro i
    simp only [g]
    simp_rw [← mul_assoc, mul_comm _ (y i), mul_assoc]
    rw [← Finset.mul_sum]
    have hsum1 : ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal = 1 :=
      Cslib.Probability.PMF.sum_toReal _
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1, one_mul,
      expect_stoPauliShadowEstimate S hO (hρ i)]
    simp [μ]
  simp_rw [hdiff, ← mul_assoc, mul_comm _ (((M : ℝ) ^ 2)⁻¹), mul_assoc]
  rw [← Finset.mul_sum]
  have hsum :
      (∑ ω, (multiStateShadowPMF S ρ hρ ω).toReal *
        ∑ i₁ : Fin M, ∑ i₂ : Fin M, g i₁ (ω i₁) * g i₂ (ω i₂)) =
        ∑ i : Fin M, ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * (g i bs) ^ 2 := by
    conv_lhs =>
      arg 2; ext ω
      rw [Finset.mul_sum]
      arg 2; ext i₁
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm, Finset.sum_eq_single i₁]
    · simp_rw [← sq]
      exact sum_pi_mul_eval (fun i => stoPauliShadowPMF S (ρ i) (hρ i)) i₁ (fun bs => (g i₁ bs) ^ 2)
    · intro i₂ _ hi₂
      rw [multiStateShadowPMF,
        sum_pi_mul_pair_ne (fun i => stoPauliShadowPMF S (ρ i) (hρ i)) (Ne.symm hi₂)
          (g i₁) (g i₂), hmean0 i₁, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  have hterm : ∀ i : Fin M,
      (∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * (g i bs) ^ 2) ≤
        (4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2 := by
    intro i
    have hy2 : (y i) ^ 2 = 1 := by rcases hy i with h1 | h1 <;> simp [h1]
    have hgeq : ∀ bs, (g i bs) ^ 2 = (stoPauliShadowEstimate S O (U p) bs - μ i) ^ 2 := fun bs => by
      simp only [g, mul_pow, hy2, one_mul]
    simp_rw [hgeq]
    exact variance_stoPauliShadowEstimate_le S hO (hU p) (hρ i)
  have hsum_le :
      (∑ i : Fin M, ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * (g i bs) ^ 2) ≤
        (M : ℝ) * ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2) := by
    calc
      (∑ i : Fin M, ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * (g i bs) ^ 2)
          ≤ ∑ _i : Fin M, ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => hterm i
      _ = (M : ℝ) * ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hinv_le : ((M : ℝ) ^ 2)⁻¹ * (M : ℝ) ≤ 1 := by
    rw [sq, mul_inv, mul_assoc, inv_mul_cancel₀ (ne_of_gt hMpos), mul_one]
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hM)
  calc
    ((M : ℝ) ^ 2)⁻¹ *
        ∑ i : Fin M, ∑ bs, (stoPauliShadowPMF S (ρ i) (hρ i) bs).toReal * (g i bs) ^ 2
        ≤ ((M : ℝ) ^ 2)⁻¹ * ((M : ℝ) *
            ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (((M : ℝ) ^ 2)⁻¹ * (M : ℝ)) *
          ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2) := by ring
    _ ≤ 1 * ((4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_le (by positivity)
    _ = (4 : ℝ) ^ (S.rIrrep + S.rInternal) * ‖O.1‖ ^ 2 := one_mul _

/-- Finite union bound for a finite `PMF`:
`P(∃ p : Fin P, ω ∈ E p) ≤ ∑ p : Fin P, P(E p)`. -/
private theorem toOuterMeasure_toReal_iUnion_le {α : Type*} [Finite α] (p : PMF α)
    {P : ℕ} (E : Fin P → Set α) :
    (p.toOuterMeasure (⋃ i : Fin P, E i)).toReal ≤
      ∑ i : Fin P, (p.toOuterMeasure (E i)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite α
  simp_rw [toOuterMeasure_toReal_eq_sum_ite]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hp_nn : 0 ≤ (p a).toReal := ENNReal.toReal_nonneg
  by_cases ha : a ∈ ⋃ i : Fin P, E i
  · simp only [ha, ↓reduceIte]
    rw [Set.mem_iUnion] at ha
    rcases ha with ⟨i₀, hi₀⟩
    calc
      (p a).toReal * 1 = (p a).toReal * (if a ∈ E i₀ then 1 else 0) := by simp [hi₀]
      _ ≤ ∑ i : Fin P, (p a).toReal * (if a ∈ E i then 1 else 0) :=
        Finset.single_le_sum (f := fun i => (p a).toReal * if a ∈ E i then 1 else 0)
          (fun i _ => mul_nonneg hp_nn (by split_ifs <;> norm_num)) (Finset.mem_univ i₀)
  · simp only [ha, ↓reduceIte, mul_zero]
    exact Finset.sum_nonneg fun i _ => mul_nonneg hp_nn (by split_ifs <;> norm_num)

/-- **Corollary 3 (`main.tex:259-272`)**: Efficient classical simulation of permutation-invariant
binary-classification quantum machine learning models.

Given `M ≥ 1` input states `ρ_1, …, ρ_M` with labels `y_i ∈ {-1, 1}`, a Hermitian `S_n`-invariant
observable `O`, `P ≥ 1` parameterized `S_n`-invariant unitaries `U(θ_1), …, U(θ_P)`, a compact
symmetry transform operator `S` for `qubitSchurBasis n`, accuracy `ε > 0`, and `0 < δ ≤ 1`:
1. With `K = max 1 ⌈64 ‖O‖² (⌊n/2⌋ + 1)² (n + 1)² / ε²⌉₊` and `R = max 1 ⌈8 log(P / δ)⌉₊`,
   the shared-shadow median-of-means estimator simultaneously approximates `L̂(θ_p)` to additive
   error `< ε` for ALL `p : Fin P` with total probability at least `1 - δ`.
2. Total number of quantum calls across all `M` states is `M * R * K`, bounded by
   `M * (1 + 8 log(P / δ)) * (1 + 64 ‖O‖² (⌊n/2⌋ + 1)² (n + 1)² / ε²)` (`O(M ‖O‖² ε⁻² n⁴ log(P/δ))`,
   hence `O(M ‖O‖² ε⁻² n⁵ log(P/δ))` quantum time with depth-`O(n)` Schur transform).
3. Total classical block-processing work across `M` states and `P` points is at most
   `M * P * (⌊n/2⌋ + 1) * (n + 1)^ω` (`O(M P n^{ω + 1})`). -/
theorem corollary3_perm_classification {n M P : ℕ} (hM : 1 ≤ M) (hP : 1 ≤ P)
    (S : SymmetryTransformOperator (qubitSchurBasis n))
    (hIrrep : 2 ^ S.rIrrep ≤ 2 * (n / 2 + 1))
    (hInternal : 2 ^ S.rInternal ≤ 2 * (n + 1))
    {O : invariantSubalgebra (permRep n)} (hO : O.1.IsHermitian)
    {U : Fin P → invariantSubalgebra (permRep n)}
    (hU : ∀ p, (U p).1 ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ)
    {ρ : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : ∀ i : Fin M, IsDensityMatrix (ρ i))
    {y : Fin M → ℝ} (hy : ∀ i : Fin M, y i = 1 ∨ y i = -1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let K : ℕ := max 1 ⌈64 * ‖O.1‖ ^ 2 *
      ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2⌉₊
    let R : ℕ := max 1 ⌈8 * Real.log ((P : ℝ) / δ)⌉₊
    1 - δ ≤ ((pi fun _ : Fin R => pi fun _ : Fin K => multiStateShadowPMF S ρ hρ).toOuterMeasure
        {ω | ∀ p : Fin P,
          |empLossMedianOfMeans S O U y K R ω p - empiricalLoss O U ρ y p| < ε}).toReal ∧
      ((M * R * K : ℕ) : ℝ) ≤ (M : ℝ) * (1 + 8 * Real.log ((P : ℝ) / δ)) *
        (1 + 64 * ‖O.1‖ ^ 2 *
          ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2) ∧
      ∀ ω : ℝ, 0 ≤ ω →
        ((M * P : ℕ) : ℝ) *
          (∑ l1 : (qubitSchurBasis n).Irrep,
            (Fintype.card ((qubitSchurBasis n).Internal l1) : ℝ) ^ ω) ≤
          ((M * P : ℕ) : ℝ) * ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω := by
  intro K R
  set pRK := pi fun _ : Fin R => pi fun _ : Fin K => multiStateShadowPMF S ρ hρ
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hPge1 : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hδP_pos : 0 < δ / (P : ℝ) := div_pos hδ0 hPpos
  have hK1 : 1 ≤ K := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_left _ _
  have h4pow : (4 : ℝ) ^ (S.rIrrep + S.rInternal) ≤
      16 * ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : ((2 : ℝ) ^ S.rIrrep) ≤ 2 * ((n / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast hIrrep
    have h2 : ((2 : ℝ) ^ S.rInternal) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hInternal
    have h4eq : (4 : ℝ) ^ (S.rIrrep + S.rInternal) =
        ((2 : ℝ) ^ S.rIrrep) ^ 2 * ((2 : ℝ) ^ S.rInternal) ^ 2 := by
      rw [pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2,
        mul_comm 2, pow_mul, pow_mul]
    rw [h4eq]
    have h1sq : ((2 : ℝ) ^ S.rIrrep) ^ 2 ≤ (2 * ((n / 2 + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h2sq : ((2 : ℝ) ^ S.rInternal) ^ 2 ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg ((2 : ℝ) ^ S.rIrrep), sq_nonneg ((2 : ℝ) ^ S.rInternal)]
  have hK_bound :
      4 * (16 * ‖O.1‖ ^ 2 *
          ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ (K : ℝ) * ε ^ 2 := by
    have hceil : 64 * ‖O.1‖ ^ 2 *
        ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hmul := mul_le_mul_of_nonneg_right hceil (sq_nonneg ε)
    rw [div_mul_cancel₀ _ (ne_of_gt (sq_pos_of_pos hε))] at hmul
    linarith
  have hR_bound : 8 * Real.log (1 / (δ / (P : ℝ))) ≤ (R : ℝ) := by
    rw [one_div_div]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  -- Per-point failure probability ≤ δ / P:
  let bad : Fin P → Set _ := fun p =>
    {ω | ε ≤ |empLossMedianOfMeans S O U y K R ω p - empiricalLoss O U ρ y p|}
  have hfail_p : ∀ p : Fin P, (pRK.toOuterMeasure (bad p)).toReal ≤ δ / (P : ℝ) := by
    intro p
    have hvar :
        ∑ ω, (multiStateShadowPMF S ρ hρ ω).toReal *
            (empLossSample S O (U p) y ω -
              ∑ ω', (multiStateShadowPMF S ρ hρ ω').toReal * empLossSample S O (U p) y ω') ^ 2 ≤
          16 * ‖O.1‖ ^ 2 *
            ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [expect_empLossSample S hO U hρ y p]
      refine (variance_empLossSample_le hM S hO hU hρ hy p).trans ?_
      have hOnn : 0 ≤ ‖O.1‖ ^ 2 := sq_nonneg _
      nlinarith
    have h := medianOfMeans_fail_le (multiStateShadowPMF S ρ hρ) (empLossSample S O (U p) y)
      hε hδP_pos hvar hK1 hR1 hK_bound hR_bound
    rwa [expect_empLossSample S hO U hρ y p] at h
  -- Union bound over all `P` parameter points:
  have hfail_union : (pRK.toOuterMeasure (⋃ p : Fin P, bad p)).toReal ≤ δ := by
    calc
      (pRK.toOuterMeasure (⋃ p : Fin P, bad p)).toReal
          ≤ ∑ p : Fin P, (pRK.toOuterMeasure (bad p)).toReal :=
            toOuterMeasure_toReal_iUnion_le pRK bad
      _ ≤ ∑ _p : Fin P, (δ / (P : ℝ)) := Finset.sum_le_sum fun p _ => hfail_p p
      _ = (P : ℝ) * (δ / (P : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = δ := mul_div_cancel₀ δ (ne_of_gt hPpos)
  have hcompl :
      {ω | ∀ p : Fin P, |empLossMedianOfMeans S O U y K R ω p - empiricalLoss O U ρ y p| < ε} =
        (⋃ p : Fin P, bad p)ᶜ := by
    ext ω
    simp [bad, not_le]
  have hsucc :
      1 - δ ≤ (pRK.toOuterMeasure {ω | ∀ p : Fin P,
        |empLossMedianOfMeans S O U y K R ω p - empiricalLoss O U ρ y p| < ε}).toReal := by
    rw [hcompl]
    have hadd := toOuterMeasure_toReal_add_compl pRK (⋃ p : Fin P, bad p)
    linarith
  have hmax_le : ∀ x : ℝ, 0 ≤ x → ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ 1 + x := by
    intro x hx
    rcases le_total 1 ⌈x⌉₊ with h | h
    · rw [max_eq_right h]
      exact le_of_lt ((Nat.ceil_lt_add_one hx).trans_eq (add_comm x 1))
    · rw [max_eq_left h]; push_cast; linarith
  have hlog_nn : 0 ≤ 8 * Real.log ((P : ℝ) / δ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg ((one_le_div hδ0).mpr (hδ1.trans hPge1)))
  have hK_arg_nn : 0 ≤ 64 * ‖O.1‖ ^ 2 *
      ((n / 2 + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2 := by positivity
  refine ⟨hsucc, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, mul_assoc (M : ℝ), mul_assoc (M : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) M)
    exact mul_le_mul (hmax_le _ hlog_nn) (hmax_le _ hK_arg_nn) (Nat.cast_nonneg _) (by linarith)
  · intro ω hω
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg (α := ℝ) (M * P))
    calc
      (∑ l1 : (qubitSchurBasis n).Irrep,
          (Fintype.card ((qubitSchurBasis n).Internal l1) : ℝ) ^ ω)
          ≤ ∑ _l1 : (qubitSchurBasis n).Irrep, ((n + 1 : ℕ) : ℝ) ^ ω := by
            refine Finset.sum_le_sum fun l1 _ => ?_
            have hle : Fintype.card ((qubitSchurBasis n).Internal l1) ≤ n + 1 := by
              rw [← qubitSchurBasis_maxIrrepDim n]
              exact (qubitSchurBasis n).card_internal_le_maxIrrepDim l1
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) hω
      _ = ((n / 2 + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ ω := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← BlockDiagBasis.numIrreps_eq (qubitSchurBasis n), qubitSchurBasis_numIrreps]

end Corollary3PermClassification

section NonDegenerateWitnesses

/-- Concrete 2-qubit `PauliCount` profiles: `X⊗X`, `Z⊗Z`, and `I⊗Z + Z⊗I`. -/
private def pc2_XX : PauliCount 2 :=
  ⟨fun a => match a with | .x => 2 | _ => 0, by rw [sum_pauliLabel]; rfl⟩

private def pc2_ZZ : PauliCount 2 :=
  ⟨fun a => match a with | .z => 2 | _ => 0, by rw [sum_pauliLabel]; rfl⟩

private def pc2_IZ : PauliCount 2 :=
  ⟨fun a => match a with | .id => 1 | .z => 1 | _ => 0, by rw [sum_pauliLabel]; rfl⟩

/-- Concrete non-trivial `S_2`-invariant 2-qubit Hamiltonian `H = X⊗X + Z⊗Z`. -/
private noncomputable def witnessH2Coeffs : PauliCount 2 → ℂ :=
  fun t => if t = pc2_XX ∨ t = pc2_ZZ then 1 else 0

private theorem witnessH2_isHermitian :
    (∑ t : PauliCount 2, witnessH2Coeffs t • symPauliOp t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.conjTranspose_smul, (symPauliOp_isHermitian t).eq]
  dsimp only [witnessH2Coeffs]
  split_ifs <;> simp

/-- Non-degenerate 2-qubit global-`X` unitary `U = X ⊗ X ∈ invariantSubalgebra (permRep 2)`. -/
private noncomputable def witnessU2 : invariantSubalgebra (permRep 2) :=
  ⟨pauliWord (fun _ : Fin 2 => .x), by
    rw [mem_invariantSubalgebra_iff, isInvariantOperator_iff]
    intro π
    rw [permRep_conj_pauliWord]; rfl⟩

private theorem witnessU2_unitary :
    witnessU2.1 ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  change (pauliWord (fun _ : Fin 2 => .x))ᴴ * pauliWord (fun _ : Fin 2 => .x) = 1
  rw [(pauliWord_isHermitian _).eq, pauliWord_mul_self]

private theorem witnessU2_ne_one :
    (witnessU2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ≠ 1 := by
  intro h
  have h00 := congrFun (congrFun h (fun _ => false)) (fun _ => false)
  change (pauliWord (fun _ : Fin 2 => .x)) (fun _ => false) (fun _ => false) = 1 at h00
  rw [pauliWord_apply, Fin.prod_univ_two] at h00
  simp [pauliMat_x, pauliX_apply] at h00

/-- Non-degenerate 2-qubit density matrix `ρ₀ = |00⟩⟨00|`. -/
private noncomputable def witnessRho2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pureState (WithLp.toLp 2 fun x : Fin 2 → Bool => if x = fun _ => false then 1 else 0)

private theorem witnessRho2_isDensityMatrix : IsDensityMatrix witnessRho2 := by
  refine ⟨?_, ?_⟩
  · have hpsd : (pureState (WithLp.toLp 2 fun x : Fin 2 → Bool =>
        if x = fun _ => false then (1 : ℂ) else 0)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun v => ?_⟩
      · ext i j
        by_cases hi : i = fun _ => false <;> by_cases hj : j = fun _ => false <;>
          simp [pureState_apply, Matrix.conjTranspose_apply, hi, hj]
      · have heq : star v ⬝ᵥ (pureState (WithLp.toLp 2 fun x : Fin 2 → Bool =>
            if x = fun _ => false then (1 : ℂ) else 0)) *ᵥ v =
            (star (v (fun _ => false))) * (v (fun _ => false)) := by
          rw [dotProduct, Finset.sum_eq_single (fun _ => false)]
          · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ => false)]
            · simp [pureState_apply]
            · intro y _ hy; simp [pureState_apply, hy]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro x _ hx
            rw [Matrix.mulVec, dotProduct]
            have h0 : ∀ y, pureState (WithLp.toLp 2 fun z : Fin 2 → Bool =>
                if z = fun _ => false then (1 : ℂ) else 0) x y = 0 := fun y => by
              simp [pureState_apply, hx]
            simp only [h0, zero_mul, Finset.sum_const_zero, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [heq]
        refine Complex.le_def.mpr ⟨?_, ?_⟩
        · simp only [Complex.zero_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
            Complex.conj_im, neg_mul, sub_neg_eq_add]
          exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
        · simp only [Complex.zero_im, Complex.mul_im, Complex.star_def, Complex.conj_re,
            Complex.conj_im]
          ring
    exact hpsd
  · rw [witnessRho2, trace_pureState]
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Joint non-vacuity witness for **Corollaries 1 & 2** on the non-trivial 2-qubit `S_2`-invariant
Hamiltonian `H = X⊗X + Z⊗Z` (4-dimensional Hilbert space, 10-dimensional invariant algebra,
2 Schur sectors of dimensions 3 and 1). -/
theorem witness_corollaries12_n2 :
    ∃ h : PauliCount 2 → ℂ,
      (∑ t : PauliCount 2, h t • symPauliOp t).IsHermitian ∧
      (∑ t : PauliCount 2, h t • symPauliOp t) ≠ 0 ∧
      groundStateEnergy (∑ t : PauliCount 2, h t • symPauliOp t) =
        groundStateEnergy (regularMatrix (symPauliBasis 2) h) ∧
      Fintype.card (PauliCount 2) = 10 ∧
      (qubitSchurBasis 2).numIrreps = 2 ∧
      (qubitSchurBasis 2).maxIrrepDim = 3 ∧
      ∃ (l_min : (qubitSchurBasis 2).Irrep)
        (ψ : EuclideanSpace ℂ ((qubitSchurBasis 2).Internal l_min)),
        IsGroundState ((qubitSchurBasis 2).blockSum (symPauliBasis 2) h l_min) ψ := by
  have hc1 := corollary1_perm_gse 2 witnessH2Coeffs (fun d => (d : ℝ) ^ (3 : ℝ)) 1 3
    (fun d => by simp)
  have hc2 := corollary2_perm_gs 2 witnessH2Coeffs witnessH2_isHermitian
    (fun d => (d : ℝ) ^ (3 : ℝ)) 1 3 (by norm_num) (by norm_num) (fun d => by simp)
  have hne0 : (∑ t : PauliCount 2, witnessH2Coeffs t • symPauliOp t) ≠ 0 := by
    intro h0
    have hff := congrFun (congrFun h0 (fun _ => false)) (fun _ => false)
    rw [Matrix.sum_apply, Matrix.zero_apply] at hff
    have hpc_ne : pc2_XX ≠ pc2_ZZ := by
      intro h; have := congrFun (congrArg Subtype.val h) .x; simp [pc2_XX, pc2_ZZ] at this
    have hsum :
        (∑ t : PauliCount 2, (witnessH2Coeffs t • symPauliOp t) (fun _ => false) (fun _ => false)) =
          symPauliOp pc2_XX (fun _ => false) (fun _ => false) +
          symPauliOp pc2_ZZ (fun _ => false) (fun _ => false) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({pc2_XX, pc2_ZZ} : Finset (PauliCount 2)))]
      · rw [Finset.sum_pair hpc_ne]
        simp [witnessH2Coeffs]
      · intro t _ ht
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
        simp [witnessH2Coeffs, ht.1, ht.2]
    rw [hsum] at hff
    have hxx : symPauliOp pc2_XX (fun _ => false) (fun _ => false) = 0 := by
      rw [symPauliOp_eq_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [mem_pauliWordsOfCount] at hw
      have hwx : w 0 = .x := by
        have hcnt := congrFun (congrArg Subtype.val hw) .x
        rw [wordCount_apply] at hcnt
        have h2 : (Finset.univ.filter fun j : Fin 2 => w j = .x).card = 2 := by
          simpa [pc2_XX] using hcnt
        have hall := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h2)
        have hmem : (0 : Fin 2) ∈ Finset.univ.filter fun j : Fin 2 => w j = .x := by
          rw [hall]; exact Finset.mem_univ _
        simpa using hmem
      rw [pauliWord_apply, Fin.prod_univ_two, hwx]
      simp [pauliMat_x, pauliX_apply]
    have hzz : symPauliOp pc2_ZZ (fun _ => false) (fun _ => false) = 1 := by
      rw [symPauliOp_eq_sum, Matrix.sum_apply]
      rw [Finset.sum_eq_single (fun _ : Fin 2 => PauliLabel.z)]
      · rw [pauliWord_apply, Fin.prod_univ_two]; simp [pauliMat_z, pauliZ_apply]
      · intro w hw hne
        rw [mem_pauliWordsOfCount] at hw
        exfalso; apply hne; ext j
        have hcnt := congrFun (congrArg Subtype.val hw) .z
        rw [wordCount_apply] at hcnt
        have h2 : (Finset.univ.filter fun k : Fin 2 => w k = .z).card = 2 := by
          simpa [pc2_ZZ] using hcnt
        have hall := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact h2)
        have hmem : j ∈ Finset.univ.filter fun k : Fin 2 => w k = .z := by
          rw [hall]; exact Finset.mem_univ _
        simpa using hmem
      · intro hnot
        exfalso; apply hnot
        rw [mem_pauliWordsOfCount]
        apply Subtype.ext; ext a; rw [wordCount_apply]; cases a <;> decide
    rw [hxx, hzz, zero_add] at hff
    exact one_ne_zero hff
  rcases hc2.2.2.1 with ⟨l_min, ψ, _, hgs, _⟩
  exact ⟨witnessH2Coeffs, witnessH2_isHermitian, hne0, hc1.1, by rw [hc1.2.2.1]; decide,
    qubitSchurBasis_numIrreps 2, qubitSchurBasis_maxIrrepDim 2, l_min, ψ, hgs⟩

/-- Joint non-vacuity witness for **Theorem 3 & Corollary 3** on `n = 2` qubits with non-trivial
`S_2`-invariant observable `O = I⊗Z + Z⊗I`, non-identity unitary `U = X⊗X`, density matrix
`ρ₀ = |00⟩⟨00|`, `M = 2` labeled samples `y = (1, -1)`, and `P = 2` parameter points. -/
theorem witness_theorem3_corollary3_n2 :
    ∃ (S : SymmetryTransformOperator (qubitSchurBasis 2))
      (O U1 : invariantSubalgebra (permRep 2))
      (ρ₀ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
      (hρ₀ : IsDensityMatrix ρ₀),
      2 ^ S.rIrrep ≤ 4 ∧ 2 ^ S.rInternal ≤ 6 ∧
      (U1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ∈ Matrix.unitaryGroup (Fin 2 → Bool) ℂ ∧
      (U1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ≠ 1 ∧
      (O : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ).IsHermitian ∧
      ∀ (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 →
        let U : Fin 2 → invariantSubalgebra (permRep 2) := fun p => if p.1 = 0 then 1 else U1
        let ρ : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun _ => ρ₀
        let y : Fin 2 → ℝ := fun i => if i.1 = 0 then 1 else -1
        let K : ℕ := max 1 ⌈64 * ‖O.1‖ ^ 2 *
          ((2 / 2 + 1 : ℕ) : ℝ) ^ 2 * ((2 + 1 : ℕ) : ℝ) ^ 2 / ε ^ 2⌉₊
        let R : ℕ := max 1 ⌈8 * Real.log ((2 : ℝ) / δ)⌉₊
        1 - δ ≤ ((pi fun _ : Fin R => pi fun _ : Fin K =>
            multiStateShadowPMF S ρ (fun _ => hρ₀)).toOuterMeasure
          {ω | ∀ p : Fin 2,
            |empLossMedianOfMeans S O U y K R ω p - empiricalLoss O U ρ y p| < ε}).toReal := by
  obtain ⟨S, h1, h2⟩ := exists_compact_qubitSchur_sto 2
  have hO : (symPauliBasis 2 pc2_IZ).1.IsHermitian := by
    rw [symPauliBasis_apply]; exact symPauliOp_isHermitian pc2_IZ
  refine ⟨S, symPauliBasis 2 pc2_IZ, witnessU2, witnessRho2, witnessRho2_isDensityMatrix,
    h1, h2, witnessU2_unitary, witnessU2_ne_one, hO, ?_⟩
  intro ε δ hε hδ0 hδ1
  let U : Fin 2 → invariantSubalgebra (permRep 2) := fun p => if p.1 = 0 then 1 else witnessU2
  have hU : ∀ p : Fin 2, (U p : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) ∈
      Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
    intro p
    dsimp only [U]
    split_ifs
    · exact one_mem _
    · exact witnessU2_unitary
  have hy : ∀ i : Fin 2, (if i.1 = 0 then (1 : ℝ) else -1) = 1 ∨
      (if i.1 = 0 then (1 : ℝ) else -1) = -1 := by
    intro i; split_ifs <;> simp
  exact (corollary3_perm_classification (n := 2) (M := 2) (P := 2) (by omega) (by omega)
    S h1 h2 hO hU (fun _ => witnessRho2_isDensityMatrix) hy hε hδ0 hδ1).1

end NonDegenerateWitnesses

end Papers.arxiv_2211_16998
