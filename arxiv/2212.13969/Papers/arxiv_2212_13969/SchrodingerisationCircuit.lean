module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13969.KroneckerSimulation
public import Papers.arxiv_2212_13969.SmoothedDiscretization
public import Papers.arxiv_2212_13969.BHMTAmplification
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Schrödingerisation Quantum Circuit Assembly and BHMT Post-Selection

This module provides the shared circuit-assembly infrastructure for Theorems 3 and 4 of
Jin–Liu–Yu (`arXiv:2212.13969`):

## Main definitions

* `Papers.arxiv_2212_13969.schrodingerisedTotalMatrix`: the `(m + q)`-qubit Hermitian
  Schrödingerised Hamiltonian `H_total = H ⊗ D + H̄ ⊗ 1` (`main.tex:205`) reindexed onto
  `Fin (m + q) → Bool`.
* `Papers.arxiv_2212_13969.statePrepOraclesGen`: the permitted oracle set for Theorem 4
  combining sparse access to `H_total` with `U_init` and `U_init⁻¹`.

## Main results

* `Papers.arxiv_2212_13969.exp_neg_smul_ne_zero` and
  `Papers.arxiv_2212_13969.norm_exp_neg_smul_le_of_posSemidef`: invertibility and contraction
  of `exp(-t A)` for any `A` with positive-semidefinite Hermitian part `(A + A†)/2 ⪰ 0`.
* `Papers.arxiv_2212_13969.schrodingerisation_postselect_core`: master composition of `U_init`,
  `prepareArbitraryStateCircuit`, frequency-block Hamiltonian simulation, `centeredQftCircuit⁻¹`,
  and BHMT amplitude amplification onto the `[1, 2)` dyadic-prefix ancilla wires.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix Finset Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder

/-! ### Total Schrödingerised Hamiltonian and Oracle Set -/

/-- The `(m + q)`-qubit Hermitian Schrödingerised Hamiltonian `H_total = H ⊗ D + H̄ ⊗ 1`
for `A = H + i H̄` (`main.tex:205`), reindexed onto `Fin (m + q) → Bool` via
`splitBitsEquiv m q`. -/
noncomputable def schrodingerisedTotalMatrix {m : ℕ}
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L : ℝ) :
    Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ :=
  Matrix.reindex (splitBitsEquiv m q).symm (splitBitsEquiv m q).symm
    (schrodingerisedHamiltonian (hermitianPart A) (skewHermitianPart A)
      (Matrix.diagonal fun k : Fin q → Bool ↦
        (freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℂ)))

theorem schrodingerisedTotalMatrix_isHermitian {m : ℕ}
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L : ℝ) :
    (schrodingerisedTotalMatrix A q L).IsHermitian := by
  have hD : (Matrix.diagonal fun k : Fin q → Bool ↦
      (freqGrid (2 ^ q) L (bitstringEquivFin q k) : ℂ)).IsHermitian := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.conjTranspose_apply, h, Ne.symm]
  have hS := schrodingerisedHamiltonian_isHermitian
    (hermitianPart_isHermitian A) (skewHermitianPart_isHermitian A) hD
  ext x y
  simp only [schrodingerisedTotalMatrix, Matrix.conjTranspose_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_symm]
  have := congrFun (congrFun hS.eq (splitBitsEquiv m q x)) (splitBitsEquiv m q y)
  simpa [Matrix.conjTranspose_apply] using this

theorem schrodingerisedTotalMatrix_entry {m : ℕ}
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L : ℝ)
    (w z : Fin (m + q) → Bool) :
    schrodingerisedTotalMatrix A q L w z =
      hermitianPart A (splitBitsEquiv m q w).1 (splitBitsEquiv m q z).1 *
        (if (splitBitsEquiv m q w).2 = (splitBitsEquiv m q z).2 then
          (freqGrid (2 ^ q) L (bitstringEquivFin q (splitBitsEquiv m q w).2) : ℂ) else 0) +
      skewHermitianPart A (splitBitsEquiv m q w).1 (splitBitsEquiv m q z).1 *
        (if (splitBitsEquiv m q w).2 = (splitBitsEquiv m q z).2 then 1 else 0) := by
  simp [schrodingerisedTotalMatrix, schrodingerisedHamiltonian_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.one_apply]

theorem blockDiagFreqTarget_eq_exp_schrodingerisedTotalMatrix {m : ℕ}
    (A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) (q : ℕ) (L t : ℝ) (Φ : Qubits (m + q)) :
    blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q L t Φ =
      Matrix.toEuclideanCLM (n := Fin (m + q) → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • schrodingerisedTotalMatrix A q L)) Φ := by
  exact blockDiagFreqTarget_eq_exp_schrodingerised (hermitianPart A) (skewHermitianPart A)
    q L t Φ

/-- Permitted oracle set for general-PDE Schrödingerisation (Theorem 4): sparse access to
`H_total` on `m + q` qubits together with `U_init` and `U_init⁻¹` on `m` qubits. -/
noncomputable def statePrepOraclesGen {m q s b : ℕ} {scale : ℝ}
    {H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ}
    (saTotal : SparseAccess H_tot s b scale) (U_init : Gate m) :
    Set (Σ k, Gate k) :=
  OracleCircuit.sparseOracles saTotal ∪ {⟨m, U_init⟩, ⟨m, U_init⁻¹⟩}

theorem statePrepOraclesGen_inv_closed {m q s b : ℕ} {scale : ℝ}
    {H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ}
    (saTotal : SparseAccess H_tot s b scale) (U_init : Gate m) :
    ∀ x ∈ statePrepOraclesGen saTotal U_init,
      (⟨x.1, x.2⁻¹⟩ : Σ k, Gate k) ∈ statePrepOraclesGen saTotal U_init := by
  intro x hx
  rcases hx with h | h
  · exact Or.inl (OracleCircuit.sparseOracles_inv_closed saTotal x h)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (by simp))

theorem sparseOracles_subset_statePrepOraclesGen {m q s b : ℕ} {scale : ℝ}
    {H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ}
    (saTotal : SparseAccess H_tot s b scale) (U_init : Gate m) :
    OracleCircuit.sparseOracles saTotal ⊆ statePrepOraclesGen saTotal U_init := by
  exact Set.subset_union_left

theorem mem_statePrepOraclesGen_init {m q s b : ℕ} {scale : ℝ}
    {H_tot : Matrix (Fin (m + q) → Bool) (Fin (m + q) → Bool) ℂ}
    (saTotal : SparseAccess H_tot s b scale) (U_init : Gate m) :
    (⟨m, U_init⟩ : Σ k, Gate k) ∈ statePrepOraclesGen saTotal U_init := by
  exact Or.inr (Set.mem_insert _ _)

/-! ### Basic Matrix-Exponential and Wire-Reindexing Primitives -/

/-- `Matrix.toEuclideanCLM` intertwines the matrix exponential and operator exponential. -/
theorem toEuclideanCLM_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M) := by
  let g := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
  have hcont : Continuous g :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hmap : g (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)) =
      NormedSpace.exp (g (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)) := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    refine ((NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)).hasSum.map g hcont).tsum_eq.symm.trans ?_
    dsimp only [Function.comp_def]
    simp_rw [map_inv_natCast_smul g ℂ ℂ, map_pow]
  have h1 : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
      (NormedSpace.exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) M)) = NormedSpace.exp M := by
    simpa [g] using hmap
  simpa using congrArg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) h1.symm

/-- `exp(-t A)` is invertible, so `exp(-t A) u₀ ≠ 0` whenever `u₀ ≠ 0`. -/
theorem exp_neg_smul_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (t : ℝ) {u₀ : EuclideanSpace ℂ ι} (hu₀ : u₀ ≠ 0) :
    Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀ ≠ 0 := by
  intro hzero
  have hcomm : Commute ((t : ℂ) • A) ((-(t : ℂ)) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  have hmul : NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((-(t : ℂ)) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute ((t : ℂ) • A) ((-(t : ℂ)) • A) hcomm, ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have h1 : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A))
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀) = u₀ := by
    change (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • A)) *
      Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))) u₀ = u₀
    rw [← map_mul, hmul, map_one]; rfl
  rw [hzero, map_zero] at h1
  exact hu₀ h1.symm

/-- For any `A` with positive-semidefinite Hermitian part `(A + A†)/2 ⪰ 0` and any `t ≥ 0`,
`exp(-t A)` is a contraction: `‖exp(-t A) u₀‖ ≤ ‖u₀‖`. -/
theorem norm_exp_neg_smul_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hH : (hermitianPart A).PosSemidef) {t : ℝ} (ht : 0 ≤ t)
    (u₀ : EuclideanSpace ℂ ι) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) u₀‖ ≤ ‖u₀‖ := by
  have heq : (-(t : ℂ)) • A =
      (-Complex.I * (t : ℂ)) • ((-Complex.I) • hermitianPart A + skewHermitianPart A) := by
    rw [smul_add, smul_smul]
    have hI2 : (-Complex.I * (t : ℂ)) * (-Complex.I) = -(t : ℂ) := by
      calc (-Complex.I * (t : ℂ)) * (-Complex.I)
          = (t : ℂ) * (Complex.I * Complex.I) := by ring
        _ = (t : ℂ) * (-1) := by rw [Complex.I_mul_I]
        _ = -(t : ℂ) := by ring
    rw [hI2, show -Complex.I * (t : ℂ) = (-(t : ℂ)) * Complex.I by ring, ← smul_smul,
      ← smul_add, ← hermitianDecomposition_eq]
  rw [heq]
  have hop := opNorm_exp_lowerHalfPlane_le_one hH (skewHermitianPart_isHermitian A) ht
    (z := -Complex.I) (by simp)
  exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_of_le_one_left (norm_nonneg _) hop)

/-- Single-step oracle circuit applying `U : Gate m` on all `m` wires (`queryCount = 1`,
`gateCount = 0`). -/
private def oracleGateCircuit {oracles : Set (Σ k, Gate k)} {m : ℕ} (U : Gate m)
    (hU : (⟨m, U⟩ : Σ k, Gate k) ∈ oracles) : OracleCircuit oracles m :=
  [CircuitStep.oracle ⟨m, U, Function.Embedding.refl (Fin m)⟩ hU]

private theorem oracleGateCircuit_eval {oracles : Set (Σ k, Gate k)} {m : ℕ} (U : Gate m)
    (hU : (⟨m, U⟩ : Σ k, Gate k) ∈ oracles) (ψ : Qubits m) :
    OracleCircuit.eval (oracleGateCircuit U hU) ψ = unitaryEquiv U ψ := by
  rw [oracleGateCircuit, OracleCircuit.eval_singleton_oracle]
  have hmat : PlacedGate.matrix ⟨m, U, Function.Embedding.refl (Fin m)⟩ = U := by
    apply Subtype.ext
    ext y x
    rw [PlacedGate.matrix_apply]
    have htriv : ∀ j : Fin m, (¬ ∃ i : Fin m, (Function.Embedding.refl (Fin m)) i = j) →
        y j = x j := fun j h ↦ absurd ⟨j, rfl⟩ h
    simp only [eq_true htriv, ↓reduceIte]
    rfl
  rw [PlacedGate.eval, hmat]

/-- Linear isometry reindexing qubit wires along an equivalence `e : Fin n₁ ≃ Fin n₂`. -/
private noncomputable def reindexQubits {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    Qubits n₁ ≃ₗᵢ[ℂ] Qubits n₂ :=
  (LinearEquiv.mk
    ({ toFun := fun ψ : Qubits n₁ ↦ WithLp.toLp 2 fun y : Fin n₂ → Bool ↦ ψ.ofLp (y ∘ e)
       map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl
       map_smul' := fun _ _ ↦ PiLp.ext fun _ ↦ rfl } : Qubits n₁ →ₗ[ℂ] Qubits n₂)
    (fun φ : Qubits n₂ ↦ WithLp.toLp 2 fun x : Fin n₁ → Bool ↦ φ.ofLp (x ∘ e.symm))
    (fun ψ ↦ PiLp.ext fun x ↦ congrArg ψ.ofLp (funext fun i ↦ by simp))
    (fun φ ↦ PiLp.ext fun y ↦ congrArg φ.ofLp (funext fun j ↦ by simp))).isometryOfInner
    fun ψ₁ ψ₂ ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    exact Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl Bool)).symm _ _ fun y ↦ by
      dsimp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_apply,
        Equiv.refl_symm]
      rfl

private theorem reindexQubits_ofLp {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (ψ : Qubits n₁) (y : Fin n₂ → Bool) :
    (reindexQubits e ψ).ofLp y = ψ.ofLp (y ∘ e) := rfl

private theorem reindexQubits_ket {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) (x : Fin n₁ → Bool) :
    reindexQubits e (ket x) = ket (x ∘ e.symm) := by
  ext y
  rw [reindexQubits_ofLp, ket_apply, ket_apply]
  have hiff : y ∘ e = x ↔ y = x ∘ e.symm := by
    constructor
    · rintro rfl; ext j; simp
    · rintro rfl; ext i; simp
  by_cases h : y ∘ e = x
  · simp only [eq_true h, eq_true (hiff.mp h), ↓reduceIte]
  · simp only [eq_false h, eq_false (mt hiff.mpr h), ↓reduceIte]

private theorem reindexQubits_zeroBits {n₁ n₂ : ℕ} (e : Fin n₁ ≃ Fin n₂) :
    reindexQubits e (ket (zeroBits n₁)) = ket (zeroBits n₂) := by
  rw [reindexQubits_ket]; congr 1; ext i; simp [zeroBits_apply]

private theorem eval_mapWires_equiv {oracles : Set (Σ k, Gate k)} {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃ Fin n₂) (C : OracleCircuit oracles n₁) (ψ : Qubits n₁) :
    OracleCircuit.eval (OracleCircuit.mapWires e.toEmbedding C) (reindexQubits e ψ) =
      reindexQubits e (OracleCircuit.eval C ψ) := by
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [reindexQubits_ket]
  ext y
  rw [eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, reindexQubits_ofLp,
    eval_ket_ofLp_eq_inner]
  have hall : ∀ w : Fin n₂, (∀ i : Fin n₁, e.toEmbedding i ≠ w) → y w = (x ∘ e.symm) w :=
    fun w hw ↦ absurd (e.apply_symm_apply w) (hw (e.symm w))
  simp only [eq_true hall, ↓reduceIte]
  have hcomp : (x ∘ e.symm) ∘ e.toEmbedding = x := by
    ext i; exact congrArg x (e.symm_apply_apply i)
  rw [hcomp]; rfl

private theorem reindexQubits_patternProj {n₁ n₂ k : ℕ} (e : Fin n₁ ≃ Fin n₂)
    (ctrl : Fin k → Fin n₁) (pat : Fin k → Bool) (ψ : Qubits n₁) :
    reindexQubits e (patternProj ctrl pat ψ) =
      patternProj (fun i ↦ e (ctrl i)) pat (reindexQubits e ψ) := by
  ext y
  rw [reindexQubits_ofLp, patternProj_apply, patternProj_apply, reindexQubits_ofLp]
  rfl

/-- Wire embedding placing the `q + q` wires of `prepareArbitraryStateCircuit` onto the frequency
register (`m .. m + q - 1`) and the trailing preparation ancillas (`m + q + anc_sim .. N - 1`). -/
private def freqPrepEmb (m q anc_sim : ℕ) :
    Fin (q + q) ↪ Fin (((m + q) + anc_sim) + q) where
  toFun i :=
    if h : i.val < q then
      Fin.castAdd q (Fin.castAdd anc_sim (Fin.natAdd m ⟨i.val, h⟩))
    else
      Fin.natAdd ((m + q) + anc_sim) ⟨i.val - q, by omega⟩
  inj' := by
    intro i₁ i₂ h
    have hval := congrArg Fin.val h
    dsimp only at hval
    split_ifs at hval <;> simp at hval <;> exact Fin.ext (by omega)

private theorem freqPrepEmb_val (m q anc_sim : ℕ) (i : Fin (q + q)) :
    (freqPrepEmb m q anc_sim i).val =
      if i.val < q then m + i.val else (m + q) + anc_sim + (i.val - q) := by
  by_cases h : i.val < q <;> simp [freqPrepEmb, h]

private theorem eval_mapWires_freqPrepEmb {oracles : Set (Σ k, Gate k)} {m q anc_sim : ℕ}
    (C : OracleCircuit oracles (q + q)) (u : Qubits m) (v : Qubits q)
    (hC : OracleCircuit.eval C (tensorQubits (ket (zeroBits q)) (ket (zeroBits q))) =
      tensorQubits v (ket (zeroBits q))) :
    OracleCircuit.eval (OracleCircuit.mapWires (freqPrepEmb m q anc_sim) C)
      (tensorQubits (tensorQubits (tensorQubits u (ket (zeroBits q))) (ket (zeroBits anc_sim)))
        (ket (zeroBits q))) =
      tensorQubits (tensorQubits (tensorQubits u v) (ket (zeroBits anc_sim)))
        (ket (zeroBits q)) := by
  rw [← sum_smul_ket u, tensorQubits_sum_left, tensorQubits_sum_left, tensorQubits_sum_left,
    tensorQubits_sum_left, tensorQubits_sum_left, tensorQubits_sum_left, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [tensorQubits_smul_left, tensorQubits_smul_left, tensorQubits_smul_left,
    tensorQubits_smul_left, tensorQubits_smul_left, tensorQubits_smul_left, map_smul]
  congr 1
  set inBit : Fin (((m + q) + anc_sim) + q) → Bool :=
    (splitBitsEquiv ((m + q) + anc_sim) q).symm
      ((splitBitsEquiv (m + q) anc_sim).symm
        ((splitBitsEquiv m q).symm (x, zeroBits q), zeroBits anc_sim), zeroBits q)
  have hket_in : tensorQubits (tensorQubits (tensorQubits (ket x) (ket (zeroBits q)))
      (ket (zeroBits anc_sim))) (ket (zeroBits q)) = ket inBit := by
    rw [tensorQubits_ket, tensorQubits_ket, tensorQubits_ket]
  have hcomp_in : inBit ∘ freqPrepEmb m q anc_sim =
      (splitBitsEquiv q q).symm (zeroBits q, zeroBits q) := by
    ext i
    dsimp only [Function.comp_apply, inBit]
    by_cases hi : i.val < q
    · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply]
      have h1 : freqPrepEmb m q anc_sim i =
          Fin.castAdd q (Fin.castAdd anc_sim (Fin.natAdd m ⟨i.val, hi⟩)) := by
        apply Fin.ext; rw [freqPrepEmb_val]; simp [hi]
      rw [h1, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd,
        splitBitsEquiv_symm_natAdd, zeroBits_apply]
    · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply]
      have h1 : freqPrepEmb m q anc_sim i =
          Fin.natAdd ((m + q) + anc_sim) ⟨i.val - q, by omega⟩ := by
        apply Fin.ext; rw [freqPrepEmb_val]; simp [hi]
      rw [h1, splitBitsEquiv_symm_natAdd, zeroBits_apply]
  ext w
  rw [hket_in, eval_ket_ofLp_eq_inner, inner_ket_eval_mapWires, hcomp_in, ← tensorQubits_ket, hC,
    inner_ket_eq_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp,
    ket_apply, ket_apply, ket_apply]
  set p1 := splitBitsEquiv ((m + q) + anc_sim) q w
  set p2 := splitBitsEquiv (m + q) anc_sim p1.1
  set p3 := splitBitsEquiv m q p2.1
  have hfreq_eq : (splitBitsEquiv q q (w ∘ freqPrepEmb m q anc_sim)).1 = p3.2 := by
    ext i
    rw [splitBitsEquiv_fst_apply, Function.comp_apply, splitBitsEquiv_snd_apply,
      splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply]
    congr 1; apply Fin.ext; rw [freqPrepEmb_val]; simp [i.isLt]
  have htail_eq : (splitBitsEquiv q q (w ∘ freqPrepEmb m q anc_sim)).2 = p1.2 := by
    ext i
    rw [splitBitsEquiv_snd_apply, Function.comp_apply, splitBitsEquiv_snd_apply]
    congr 1; apply Fin.ext; rw [freqPrepEmb_val]; simp
  have hinBit_sys : ∀ i : Fin m,
      inBit (Fin.castAdd q (Fin.castAdd anc_sim (Fin.castAdd q i))) = x i := fun i ↦ by
    dsimp only [inBit]
    rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_castAdd]
  have hinBit_anc : ∀ i : Fin anc_sim,
      inBit (Fin.castAdd q (Fin.natAdd (m + q) i)) = false := fun i ↦ by
    dsimp only [inBit]
    rw [splitBitsEquiv_symm_castAdd, splitBitsEquiv_symm_natAdd, zeroBits_apply]
  have hout_iff : (∀ z, (∀ i, freqPrepEmb m q anc_sim i ≠ z) → w z = inBit z) ↔
      (p3.1 = x ∧ p2.2 = zeroBits anc_sim) := by
    constructor
    · intro hall
      refine ⟨?_, ?_⟩
      · ext i
        have hnot : ∀ j, freqPrepEmb m q anc_sim j ≠
            Fin.castAdd q (Fin.castAdd anc_sim (Fin.castAdd q i)) := by
          intro j hj
          have hval := congrArg Fin.val hj
          rw [freqPrepEmb_val] at hval; simp at hval
          have := i.isLt
          split_ifs at hval <;> omega
        have h1 := hall _ hnot
        rw [hinBit_sys i] at h1
        dsimp only [p3, p2, p1]
        rw [splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply]
        exact h1
      · ext i
        have hnot : ∀ j, freqPrepEmb m q anc_sim j ≠
            Fin.castAdd q (Fin.natAdd (m + q) i) := by
          intro j hj
          have hval := congrArg Fin.val hj
          rw [freqPrepEmb_val] at hval; simp at hval
          have := i.isLt
          split_ifs at hval <;> omega
        have h1 := hall _ hnot
        rw [hinBit_anc i] at h1
        dsimp only [p2, p1]
        rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply]
        exact h1
    · rintro ⟨hx, ha⟩ z hnot
      have hzLt := z.isLt
      by_cases h1 : z.val < m
      · have hz : z = Fin.castAdd q (Fin.castAdd anc_sim (Fin.castAdd q ⟨z.val, h1⟩)) :=
          Fin.ext (by simp)
        rw [hz, hinBit_sys]
        have hx' := congrFun hx ⟨z.val, h1⟩
        dsimp only [p3, p2, p1] at hx'
        rwa [splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply] at hx'
      · by_cases h2 : z.val < m + q
        · refine absurd ?_ (hnot ⟨z.val - m, by omega⟩)
          apply Fin.ext; rw [freqPrepEmb_val]; simp only [show z.val - m < q by omega, ↓reduceIte]
          omega
        · by_cases h3 : z.val < (m + q) + anc_sim
          · have hz : z = Fin.castAdd q (Fin.natAdd (m + q) ⟨z.val - (m + q), by omega⟩) :=
              Fin.ext (by simp; omega)
            rw [hz, hinBit_anc]
            have ha' := congrFun ha ⟨z.val - (m + q), by omega⟩
            dsimp only [p2, p1] at ha'
            rwa [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, zeroBits_apply] at ha'
          · refine absurd ?_ (hnot ⟨q + (z.val - ((m + q) + anc_sim)), by omega⟩)
            apply Fin.ext; rw [freqPrepEmb_val]
            simp only [show ¬ (q + (z.val - ((m + q) + anc_sim)) < q) by omega, ↓reduceIte]
            omega
  rw [hfreq_eq, htail_eq]
  by_cases hout : ∀ z, (∀ i, freqPrepEmb m q anc_sim i ≠ z) → w z = inBit z
  · obtain ⟨hx, ha⟩ := hout_iff.mp hout
    simp only [eq_true hout, eq_true hx, eq_true ha, ↓reduceIte, one_mul, mul_one, ket_apply]
  · have hnot : ¬ (p3.1 = x ∧ p2.2 = zeroBits anc_sim) := fun h ↦ hout (hout_iff.mpr h)
    simp only [eq_false hout, ↓reduceIte]
    by_cases hx : p3.1 = x
    · have ha : p2.2 ≠ zeroBits anc_sim := fun h ↦ hnot ⟨hx, h⟩
      simp [ha]
    · simp [hx]

/-! ### Shared Master Post-Selection & BHMT Amplification Composition Lemma -/

/-- **Shared Schrödingerisation circuit assembly + BHMT post-selection theorem**:
Given any inverse-closed oracle set containing `U_init` and any simulation circuit `C_sim`
approximating `blockDiagFreqTarget H Hbar q (2^ℓ) t` within `δ_sim`, composing `U_init`,
`prepareArbitraryStateCircuit`, `C_sim`, `centeredQftCircuit⁻¹`, BHMT amplitude amplification on
the `[1, 2)` dyadic-prefix wires, and wire reindexing produces a single circuit
`C_final : OracleCircuit oracles (m + anc_total)` that prepares `|u(t)⟩ ⊗ |anc_state⟩` to
precision `ε` with post-selection success probability `≥ 1 / 2` on strictly ancilla wires. -/
theorem schrodingerisation_postselect_core {oracles : Set (Σ k, Gate k)}
    (hInv : ∀ x ∈ oracles, (⟨x.1, x.2⁻¹⟩ : Σ k, Gate k) ∈ oracles)
    {m q ℓ anc_sim : ℕ} {A : Matrix (Fin m → Bool) (Fin m → Bool) ℂ}
    (hH : (hermitianPart A).PosSemidef)
    (U_init : Gate m) (hU : (⟨m, U_init⟩ : Σ k, Gate k) ∈ oracles)
    (hℓ : 2 ≤ ℓ) (hq : ℓ + 2 ≤ q) {t σ δ_sim ε : ℝ}
    (ht : 0 ≤ t) (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hL : t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ) (hermitianPart A)‖ + 6 ≤
      (2 : ℝ) ^ ℓ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (C_sim : OracleCircuit oracles ((m + q) + anc_sim))
    (hC_sim : ∀ Φ : Qubits (m + q),
      ‖OracleCircuit.eval C_sim (tensorQubits Φ (ket (zeroBits anc_sim))) -
        tensorQubits (blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q ((2 : ℝ) ^ ℓ) t
          Φ) (ket (zeroBits anc_sim))‖ ≤ δ_sim * ‖Φ‖)
    (hδ_tot :
      let u₀ := unitaryEquiv U_init (ket (zeroBits m))
      let u_t := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
        (NormedSpace.exp ((-(t : ℂ)) • A)) u₀
      let κ := ‖u₀‖ / ‖u_t‖
      let L : ℝ := (2 : ℝ) ^ ℓ
      let η_pt : ℝ :=
        2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
        16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
          (hermitianPart A)‖ - 2) / 2) +
        6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2)
      64 * κ * (δ_sim + 5 * η_pt) ≤ ε) :
    let u₀ := unitaryEquiv U_init (ket (zeroBits m))
    let u_t := Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (NormedSpace.exp ((-(t : ℂ)) • A)) u₀
    let κ := ‖u₀‖ / ‖u_t‖
    let N := ((m + q) + anc_sim) + q
    let anc_total := ((q + anc_sim) + q) + (N + 1)
    ∃ (k : ℕ) (C_final : OracleCircuit oracles (m + anc_total)) (anc_state : Qubits anc_total),
      ‖anc_state‖ = 1 ∧
      (k : ℝ) ≤ 64 * κ ∧
      OracleCircuit.queryCount C_final = (2 * k + 1) * (1 + OracleCircuit.queryCount C_sim) ∧
      OracleCircuit.gateCount C_final ≤
        (2 * k + 1) * (OracleCircuit.gateCount C_sim + 25 * q * 2 ^ q + (q * q + q + 2)) +
          k * (12 * ℓ + 12 * N + 11) ∧
      let winWires : Fin (ℓ + 1) → Fin (m + anc_total) := fun i ↦
        Fin.natAdd m (Fin.castAdd (N + 1)
          (Fin.castAdd q (Fin.castAdd anc_sim (dyadicPrefixWires q ℓ (by omega) i))))
      let P := patternProj winWires (dyadicIntervalPat ℓ)
      let Ψ := OracleCircuit.eval C_final (ket (zeroBits (m + anc_total)))
      (1 / 2 : ℝ) ≤ ‖P Ψ‖ ^ 2 ∧
      ‖((‖P Ψ‖⁻¹ : ℝ) : ℂ) • P Ψ -
        tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state‖ ≤ ε := by
  intro u₀ u_t κ N anc_total
  set L : ℝ := (2 : ℝ) ^ ℓ
  set η_pt : ℝ :=
    2 * Real.exp (-(1 : ℝ) / (2 * σ ^ 2)) +
    16 * Real.exp (-(L - t * ‖Matrix.toEuclideanCLM (n := Fin m → Bool) (𝕜 := ℂ)
      (hermitianPart A)‖ - 2) / 2) +
    6 * Real.exp (-(σ * (Real.pi * (2 ^ q : ℝ) / (2 * L))) ^ 2 / 2)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]; rw [LinearIsometryEquiv.norm_map, norm_ket]
  have hu₀_ne : u₀ ≠ 0 := by intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
  have hut_ne : u_t ≠ 0 := exp_neg_smul_ne_zero A t hu₀_ne
  have hut_pos : 0 < ‖u_t‖ := norm_pos_iff.mpr hut_ne
  have hκ_pos : 0 < κ := div_pos (by linarith) hut_pos
  have hL4 : 4 ≤ L := by
    dsimp only [L]
    have h2 : 4 ≤ 2 ^ ℓ := le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hℓ)
    exact_mod_cast h2
  have hN_ge : 2 * L ≤ (2 ^ q : ℝ) := by
    dsimp only [L]
    have h1 : 2 ^ (ℓ + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 ^ (ℓ + 1) : ℝ) ≤ (2 ^ q : ℝ) := by exact_mod_cast h1
    rw [pow_succ'] at h2; exact h2
  have hv_freq_norm : ‖smoothedFreqInitNorm q L σ‖ = 1 :=
    norm_smoothedFreqInitNorm (by omega) hL4 hN_ge hσ0 hσ1
  -- Build the 4-stage unamplified circuit `A_circ : OracleCircuit oracles N`
  have hq1 : q - 1 + 1 = q := by omega
  let e_q : Fin (q - 1 + 1) ≃ Fin q := finCongr hq1
  let v_freq_cast : Qubits (q - 1 + 1) := reindexQubits e_q.symm (smoothedFreqInitNorm q L σ)
  have hv_freq_cast_norm : ‖v_freq_cast‖ = 1 := by
    dsimp only [v_freq_cast]; rw [LinearIsometryEquiv.norm_map, hv_freq_norm]
  let e_qq : Fin ((q - 1 + 1) + (q - 1 + 1)) ≃ Fin (q + q) := finCongr (by omega)
  let C_prep_qq : OracleCircuit oracles (q + q) :=
    OracleCircuit.mapWires e_qq.toEmbedding
      (prepareArbitraryStateCircuit (oracles := oracles) (q - 1) v_freq_cast hv_freq_cast_norm)
  have hC_prep_qq_eval :
      OracleCircuit.eval C_prep_qq (tensorQubits (ket (zeroBits q)) (ket (zeroBits q))) =
        tensorQubits (smoothedFreqInitNorm q L σ) (ket (zeroBits q)) := by
    have hinit : tensorQubits (ket (zeroBits q)) (ket (zeroBits q)) =
        reindexQubits e_qq (tensorQubits (ket (zeroBits (q - 1 + 1)))
          (ket (zeroBits (q - 1 + 1)))) := by
      rw [tensorQubits_ket, tensorQubits_ket]
      have h0 : (splitBitsEquiv q q).symm (zeroBits q, zeroBits q) = zeroBits (q + q) := by
        ext i; by_cases hi : i.val < q
        · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply, zeroBits_apply]
        · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply, zeroBits_apply]
      have h1 : (splitBitsEquiv (q - 1 + 1) (q - 1 + 1)).symm
          (zeroBits (q - 1 + 1), zeroBits (q - 1 + 1)) = zeroBits ((q - 1 + 1) + (q - 1 + 1)) := by
        ext i; by_cases hi : i.val < q - 1 + 1
        · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ hi, zeroBits_apply, zeroBits_apply]
        · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ hi, zeroBits_apply, zeroBits_apply]
      rw [h0, h1, reindexQubits_zeroBits]
    rw [hinit, eval_mapWires_equiv, prepareArbitraryStateCircuit_eval]
    ext w
    rw [reindexQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, reindexQubits_ofLp,
      ket_apply, ket_apply]
    have h1 : (splitBitsEquiv (q - 1 + 1) (q - 1 + 1) (w ∘ e_qq)).1 ∘ e_q.symm =
        (splitBitsEquiv q q w).1 := by
      ext i; simp only [Function.comp_apply, splitBitsEquiv_fst_apply, e_qq, e_q]
      congr 1
    have h2 : (splitBitsEquiv (q - 1 + 1) (q - 1 + 1) (w ∘ e_qq)).2 = zeroBits (q - 1 + 1) ↔
        (splitBitsEquiv q q w).2 = zeroBits q := by
      constructor <;> intro h <;> ext i
      · have h' := congrFun h ⟨i.val, by omega⟩
        simp only [splitBitsEquiv_snd_apply, Function.comp_apply, zeroBits_apply] at h' ⊢
        have hidx : e_qq (Fin.natAdd (q - 1 + 1) ⟨i.val, by omega⟩) = Fin.natAdd q i :=
          Fin.ext (by simp [e_qq, hq1])
        rwa [← hidx]
      · have h' := congrFun h ⟨i.val, by omega⟩
        simp only [splitBitsEquiv_snd_apply, Function.comp_apply, zeroBits_apply] at h' ⊢
        have hidx : e_qq (Fin.natAdd (q - 1 + 1) i) = Fin.natAdd q ⟨i.val, by omega⟩ :=
          Fin.ext (by simp [e_qq, hq1])
        rwa [hidx]
    rw [h1]
    by_cases hw : (splitBitsEquiv q q w).2 = zeroBits q
    · simp [hw, h2.mpr hw]
    · simp [hw, mt h2.mp hw]
  let C_u0 : OracleCircuit oracles N :=
    OracleCircuit.mapWires (Fin.castAddEmb q)
      (OracleCircuit.mapWires (Fin.castAddEmb anc_sim)
        (OracleCircuit.mapWires (Fin.castAddEmb q) (oracleGateCircuit U_init hU)))
  let C_prep : OracleCircuit oracles N :=
    OracleCircuit.mapWires (freqPrepEmb m q anc_sim) C_prep_qq
  let C_sim_lift : OracleCircuit oracles N := OracleCircuit.mapWires (Fin.castAddEmb q) C_sim
  let F_inv : OracleCircuit oracles (m + q) :=
    OracleCircuit.mapWires (Fin.natAddEmb m)
      (OracleCircuit.inv hInv (centeredQftCircuit q (by omega)))
  let C_finv_lift : OracleCircuit oracles N :=
    OracleCircuit.mapWires (Fin.castAddEmb q)
      (OracleCircuit.mapWires (Fin.castAddEmb anc_sim) F_inv)
  let A_circ : OracleCircuit oracles N := C_u0 ++ C_prep ++ C_sim_lift ++ C_finv_lift
  -- Query and gate counts of `A_circ`
  have hQ_A : OracleCircuit.queryCount A_circ = 1 + OracleCircuit.queryCount C_sim := by
    simp only [A_circ, C_u0, C_prep, C_prep_qq, C_sim_lift, C_finv_lift, F_inv,
      OracleCircuit.queryCount_append, OracleCircuit.queryCount_mapWires,
      OracleCircuit.queryCount_inv, queryCount_prepareArbitraryStateCircuit,
      queryCount_centeredQftCircuit, oracleGateCircuit, OracleCircuit.queryCount_cons_oracle,
      OracleCircuit.queryCount_nil]
    omega
  have hG_A : OracleCircuit.gateCount A_circ ≤
      OracleCircuit.gateCount C_sim + 25 * q * 2 ^ q + (q * q + q + 2) := by
    simp only [A_circ, C_u0, C_prep, C_prep_qq, C_sim_lift, C_finv_lift, F_inv,
      OracleCircuit.gateCount_append, OracleCircuit.gateCount_mapWires,
      OracleCircuit.gateCount_inv, oracleGateCircuit, OracleCircuit.gateCount_cons_oracle,
      OracleCircuit.gateCount_nil]
    have hgprep := gateCount_prepareArbitraryStateCircuit_le (oracles := oracles) (q - 1)
      v_freq_cast hv_freq_cast_norm
    have hq_nat : 25 * (q - 1 + 1) * 2 ^ (q - 1 + 1) = 25 * q * 2 ^ q := by rw [hq1]
    rw [hq_nat] at hgprep
    have hgqft := gateCount_centeredQftCircuit_le (oracles := oracles) q (by omega)
    omega
  -- Evaluate `A_circ |0^N⟩` and compare to `((w_disc ⊗ |0^{anc_sim}⟩) ⊗ |0^q⟩)`
  let w_disc : Qubits (m + q) :=
    OracleCircuit.eval F_inv
      (blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q L t
        (tensorQubits u₀ (smoothedFreqInitNorm q L σ)))
  have hzero_split : ket (zeroBits N) =
      tensorQubits (tensorQubits (tensorQubits (ket (zeroBits m)) (ket (zeroBits q)))
        (ket (zeroBits anc_sim))) (ket (zeroBits q)) := by
    rw [tensorQubits_ket, tensorQubits_ket, tensorQubits_ket]
    congr 1; ext i
    by_cases h1 : i.val < (m + q) + anc_sim
    · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ h1]
      by_cases h2 : i.val < m + q
      · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ h2]
        by_cases h3 : i.val < m
        · rw [splitBitsEquiv_symm_apply_of_lt _ _ _ h3, zeroBits_apply, zeroBits_apply]
        · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ h3, zeroBits_apply, zeroBits_apply]
      · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ h2, zeroBits_apply, zeroBits_apply]
    · rw [splitBitsEquiv_symm_apply_of_ge _ _ _ h1, zeroBits_apply, zeroBits_apply]
  have hA_approx :
      ‖OracleCircuit.eval A_circ (ket (zeroBits N)) -
        tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q))‖ ≤
      δ_sim := by
    have hstage12 : OracleCircuit.eval (C_u0 ++ C_prep) (ket (zeroBits N)) =
        tensorQubits (tensorQubits (tensorQubits u₀ (smoothedFreqInitNorm q L σ))
          (ket (zeroBits anc_sim))) (ket (zeroBits q)) := by
      rw [OracleCircuit.eval_append, hzero_split]
      have hs1 : OracleCircuit.eval C_u0
          (tensorQubits (tensorQubits (tensorQubits (ket (zeroBits m)) (ket (zeroBits q)))
            (ket (zeroBits anc_sim))) (ket (zeroBits q))) =
          tensorQubits (tensorQubits (tensorQubits u₀ (ket (zeroBits q)))
            (ket (zeroBits anc_sim))) (ket (zeroBits q)) := by
        dsimp only [C_u0]
        rw [eval_mapWires_castAddEmb, eval_mapWires_castAddEmb, eval_mapWires_castAddEmb,
          oracleGateCircuit_eval]
      rw [hs1]
      exact eval_mapWires_freqPrepEmb C_prep_qq u₀ (smoothedFreqInitNorm q L σ) hC_prep_qq_eval
    have hA_eq : OracleCircuit.eval A_circ (ket (zeroBits N)) =
        OracleCircuit.eval C_finv_lift
          (OracleCircuit.eval C_sim_lift
            (tensorQubits (tensorQubits (tensorQubits u₀ (smoothedFreqInitNorm q L σ))
              (ket (zeroBits anc_sim))) (ket (zeroBits q)))) := by
      dsimp only [A_circ]
      rw [OracleCircuit.eval_append, OracleCircuit.eval_append, hstage12]
    have hideal : tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q)) =
        OracleCircuit.eval C_finv_lift
          (tensorQubits
            (tensorQubits
              (blockDiagFreqTarget (hermitianPart A) (skewHermitianPart A) q L t
                (tensorQubits u₀ (smoothedFreqInitNorm q L σ)))
              (ket (zeroBits anc_sim)))
            (ket (zeroBits q))) := by
      dsimp only [C_finv_lift, w_disc]
      rw [eval_mapWires_castAddEmb, eval_mapWires_castAddEmb]
    rw [hA_eq, hideal, ← map_sub, LinearIsometryEquiv.norm_map]
    dsimp only [C_sim_lift]
    rw [eval_mapWires_castAddEmb, ← tensorQubits_sub_left, norm_tensorQubits, norm_ket, mul_one]
    have hsim := hC_sim (tensorQubits u₀ (smoothedFreqInitNorm q L σ))
    rw [norm_tensorQubits, hu₀_norm, hv_freq_norm, mul_one, mul_one] at hsim
    exact hsim
  -- Window projection on the `ℓ + 1` dyadic-prefix wires of the `q`-qubit frequency register
  let winCtrl : Fin (ℓ + 1) → Fin N := fun i ↦
    Fin.castAdd q (Fin.castAdd anc_sim (Fin.natAdd m (dyadicPrefixWires q ℓ (by omega) i)))
  let winPat : Fin (ℓ + 1) → Bool := dyadicIntervalPat ℓ
  have hwin_inj : Function.Injective winCtrl := fun i₁ i₂ h ↦ by
    apply dyadicPrefixWires_injective q ℓ (by omega)
    apply Fin.ext
    have hval := congrArg Fin.val h
    dsimp only [winCtrl] at hval
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
    omega
  have hP_wdisc : patternProj winCtrl winPat
        (tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q))) =
      tensorQubits (tensorQubits (windowProj m q ℓ w_disc) (ket (zeroBits anc_sim)))
        (ket (zeroBits q)) := by
    ext w
    rw [patternProj_apply, tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp,
      tensorQubits_ofLp, windowProj_apply]
    set j : Fin q → Bool :=
      (splitBitsEquiv m q (splitBitsEquiv (m + q) anc_sim
        (splitBitsEquiv ((m + q) + anc_sim) q w).1).1).2
    have hj_eq : ∀ i : Fin (ℓ + 1),
        w (winCtrl i) = j (dyadicPrefixWires q ℓ (by omega) i) := fun i ↦ by
      dsimp only [j, winCtrl]
      rw [splitBitsEquiv_snd_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_fst_apply]
    have hiff : (∀ i : Fin (ℓ + 1), w (winCtrl i) = winPat i) ↔
        ((1 : ℝ) ≤ spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) ∧
         spatialGrid (2 ^ q) ((2 : ℝ) ^ ℓ) (bitstringToNat j) < 2) := by
      simp_rw [hj_eq]
      exact dyadicInterval_iff (by omega) hq j
    by_cases hcond : ∀ i : Fin (ℓ + 1), w (winCtrl i) = winPat i
    · simp only [eq_true hcond, eq_true (hiff.mp hcond), ↓reduceIte]
    · simp only [eq_false hcond, eq_false (fun h ↦ hcond (hiff.mpr h)), ↓reduceIte, zero_mul]
  -- Compare `P (A_circ |0^N⟩)` to `target = ((u_t ⊗ v_tgt) ⊗ |0^{anc_sim}⟩) ⊗ |0^q⟩`
  let v_tgt : Qubits q := smoothedTargetProfile q ℓ σ
  let target : Qubits N :=
    tensorQubits (tensorQubits (tensorQubits u_t v_tgt) (ket (zeroBits anc_sim))) (ket (zeroBits q))
  have hv_tgt_ge : (1 / 32 : ℝ) ≤ ‖v_tgt‖ := norm_smoothedTargetProfile_ge hℓ hq hσ0 hσ1
  have hv_tgt_pos : 0 < ‖v_tgt‖ := by linarith
  have htarget_norm : ‖target‖ = ‖u_t‖ * ‖v_tgt‖ := by
    dsimp only [target]
    rw [norm_tensorQubits, norm_tensorQubits, norm_tensorQubits, norm_ket, norm_ket, mul_one,
      mul_one]
  have htarget_ge : 1 / (32 * κ) ≤ ‖target‖ := by
    rw [htarget_norm]
    have h1 : 1 / κ = ‖u_t‖ := by dsimp only [κ]; rw [hu₀_norm, one_div_one_div]
    calc 1 / (32 * κ) = (1 / κ) * (1 / 32) := by ring
      _ = ‖u_t‖ * (1 / 32) := by rw [h1]
      _ ≤ ‖u_t‖ * ‖v_tgt‖ := mul_le_mul_of_nonneg_left hv_tgt_ge (norm_nonneg _)
  have htarget_pos : 0 < ‖target‖ := lt_of_lt_of_le (by positivity) htarget_ge
  have htarget_ne : target ≠ 0 := norm_pos_iff.mp htarget_pos
  have hwin_err :
      ‖patternProj winCtrl winPat (OracleCircuit.eval A_circ (ket (zeroBits N))) - target‖ ≤
      δ_sim + 5 * η_pt := by
    have hdisc := discrete_schrodingerisation_window_error hInv hH hℓ hq ht hσ0 hσ1 hL u₀
    dsimp only at hdisc
    rw [hu₀_norm, mul_one] at hdisc
    have hsplit : patternProj winCtrl winPat (OracleCircuit.eval A_circ (ket (zeroBits N))) -
        target =
        patternProj winCtrl winPat
          (OracleCircuit.eval A_circ (ket (zeroBits N)) -
            tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q))) +
        (tensorQubits (tensorQubits (windowProj m q ℓ w_disc - tensorQubits u_t v_tgt)
          (ket (zeroBits anc_sim))) (ket (zeroBits q))) := by
      rw [map_sub, hP_wdisc, tensorQubits_sub_left, tensorQubits_sub_left]; abel
    rw [hsplit]
    calc
      ‖patternProj winCtrl winPat _ + _‖
          ≤ ‖patternProj winCtrl winPat
              (OracleCircuit.eval A_circ (ket (zeroBits N)) -
                tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q)))‖ +
            ‖tensorQubits (tensorQubits (windowProj m q ℓ w_disc - tensorQubits u_t v_tgt)
              (ket (zeroBits anc_sim))) (ket (zeroBits q))‖ := norm_add_le _ _
      _ ≤ ‖OracleCircuit.eval A_circ (ket (zeroBits N)) -
              tensorQubits (tensorQubits w_disc (ket (zeroBits anc_sim))) (ket (zeroBits q))‖ +
            ‖windowProj m q ℓ w_disc - tensorQubits u_t v_tgt‖ := by
            rw [norm_tensorQubits, norm_tensorQubits, norm_ket, norm_ket, mul_one, mul_one]
            exact add_le_add (norm_patternProj_le _ _ _) le_rfl
      _ ≤ δ_sim + 5 * η_pt := add_le_add hA_approx hdisc
  have hδ_half : δ_sim + 5 * η_pt ≤ ‖target‖ / 2 := by
    have h1 : δ_sim + 5 * η_pt ≤ ε / (64 * κ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : ε / (64 * κ) ≤ 1 / (64 * κ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : 1 / (64 * κ) = (1 / (32 * κ)) / 2 := by ring
    linarith
  -- Apply BHMT amplitude amplification!
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hℓN : ℓ + 1 ≤ N := by dsimp only [N]; omega
  obtain ⟨k, hk_le, hQ_amp, hG_amp, hprob, hdist⟩ :=
    bhmt_amplify_postselect hInv hN1 hℓN A_circ winCtrl hwin_inj winPat target htarget_ne
      hwin_err hδ_half
  have hk_64 : (k : ℝ) ≤ 64 * κ := by
    calc (k : ℝ) ≤ Real.pi / (2 * ‖target‖) := hk_le
      _ ≤ 4 / (2 * (1 / (32 * κ))) :=
            div_le_div₀ (by norm_num) Real.pi_lt_four.le (by positivity) (by linarith)
      _ = 64 * κ := by field_simp [hκ_pos.ne']; ring
  have hdist_ε : 2 * (δ_sim + 5 * η_pt) / ‖target‖ ≤ ε := by
    have hnn : 0 ≤ δ_sim + 5 * η_pt := le_trans (norm_nonneg _) hwin_err
    calc 2 * (δ_sim + 5 * η_pt) / ‖target‖
        ≤ 2 * (δ_sim + 5 * η_pt) / (1 / (32 * κ)) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) htarget_ge
      _ = 64 * κ * (δ_sim + 5 * η_pt) := by field_simp [hκ_pos.ne']; ring
      _ ≤ ε := hδ_tot
  -- Reindex `N + (N + 1)` to `m + anc_total`
  have hdim : N + (N + 1) = m + anc_total := by dsimp only [N, anc_total]; omega
  let e_fin : Fin (N + (N + 1)) ≃ Fin (m + anc_total) := finCongr hdim
  let C_amp := bhmtAmplifyCircuit hInv hN1 hℓN A_circ winCtrl winPat k
  let C_final : OracleCircuit oracles (m + anc_total) :=
    OracleCircuit.mapWires e_fin.toEmbedding C_amp
  let v_tgt_norm : Qubits q := (((‖v_tgt‖⁻¹ : ℝ) : ℂ)) • v_tgt
  have hv_tgt_norm_one : ‖v_tgt_norm‖ = 1 := by
    dsimp only [v_tgt_norm]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv_tgt_pos.le),
      inv_mul_cancel₀ hv_tgt_pos.ne']
  let anc_state : Qubits anc_total :=
    tensorQubits (tensorQubits (tensorQubits v_tgt_norm (ket (zeroBits anc_sim)))
      (ket (zeroBits q))) (ket (zeroBits (N + 1)))
  have hanc_norm : ‖anc_state‖ = 1 := by
    dsimp only [anc_state]
    rw [norm_tensorQubits, norm_tensorQubits, norm_tensorQubits,
      hv_tgt_norm_one, norm_ket, norm_ket, norm_ket, mul_one, mul_one, mul_one]
  let winWires : Fin (ℓ + 1) → Fin (m + anc_total) := fun i ↦
    Fin.natAdd m (Fin.castAdd (N + 1)
      (Fin.castAdd q (Fin.castAdd anc_sim (dyadicPrefixWires q ℓ (by omega) i))))
  have hwin_eq : (fun i ↦ e_fin (Fin.castAdd (N + 1) (winCtrl i))) = winWires := by
    funext i; apply Fin.ext
    simp only [e_fin, finCongr_apply, Fin.val_cast, Fin.val_castAdd, winCtrl, winWires,
      Fin.val_natAdd]
  set Ψ_out := OracleCircuit.eval C_amp (ket (zeroBits (N + (N + 1))))
  set Ψ_final := OracleCircuit.eval C_final (ket (zeroBits (m + anc_total)))
  have hΨ_eq : Ψ_final = reindexQubits e_fin Ψ_out := by
    dsimp only [Ψ_final, C_final, Ψ_out]
    rw [← reindexQubits_zeroBits e_fin, eval_mapWires_equiv]
  set P_full := patternProj (fun i ↦ Fin.castAdd (N + 1) (winCtrl i)) winPat
  set P_final := patternProj winWires winPat
  have hP_eq : P_final Ψ_final = reindexQubits e_fin (P_full Ψ_out) := by
    dsimp only [P_final, P_full]
    rw [hΨ_eq, ← hwin_eq, ← reindexQubits_patternProj]
  have hP_norm : ‖P_final Ψ_final‖ = ‖P_full Ψ_out‖ := by
    rw [hP_eq, LinearIsometryEquiv.norm_map]
  have htarget_reidx :
      reindexQubits e_fin
        (tensorQubits (((‖target‖⁻¹ : ℝ) : ℂ) • target) (ket (zeroBits (N + 1)))) =
      tensorQubits (((‖u_t‖⁻¹ : ℝ) : ℂ) • u_t) anc_state := by
    ext y
    rw [reindexQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    dsimp only [target, anc_state, v_tgt_norm]
    rw [tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp, tensorQubits_ofLp,
      tensorQubits_ofLp, tensorQubits_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      htarget_norm, mul_inv]
    have h1 : (splitBitsEquiv m q
        (splitBitsEquiv (m + q) anc_sim
          (splitBitsEquiv ((m + q) + anc_sim) q
            (splitBitsEquiv N (N + 1) (y ∘ e_fin)).1).1).1).1 =
        (splitBitsEquiv m anc_total y).1 := by
      ext i; simp only [Function.comp_apply, splitBitsEquiv_fst_apply, e_fin, finCongr_apply]
      congr 1
    have h2 : (splitBitsEquiv m q
        (splitBitsEquiv (m + q) anc_sim
          (splitBitsEquiv ((m + q) + anc_sim) q
            (splitBitsEquiv N (N + 1) (y ∘ e_fin)).1).1).1).2 =
        (splitBitsEquiv q anc_sim
          (splitBitsEquiv (q + anc_sim) q
            (splitBitsEquiv ((q + anc_sim) + q) (N + 1)
              (splitBitsEquiv m anc_total y).2).1).1).1 := by
      ext i
      simp only [Function.comp_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_snd_apply,
        e_fin, finCongr_apply]
      congr 1
    have h3 : (splitBitsEquiv (m + q) anc_sim
        (splitBitsEquiv ((m + q) + anc_sim) q
          (splitBitsEquiv N (N + 1) (y ∘ e_fin)).1).1).2 =
        (splitBitsEquiv q anc_sim
          (splitBitsEquiv (q + anc_sim) q
            (splitBitsEquiv ((q + anc_sim) + q) (N + 1)
              (splitBitsEquiv m anc_total y).2).1).1).2 := by
      ext i
      simp only [Function.comp_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_snd_apply,
        e_fin, finCongr_apply]
      congr 1; exact Fin.ext (by simp; omega)
    have h4 : (splitBitsEquiv ((m + q) + anc_sim) q
        (splitBitsEquiv N (N + 1) (y ∘ e_fin)).1).2 =
        (splitBitsEquiv (q + anc_sim) q
          (splitBitsEquiv ((q + anc_sim) + q) (N + 1)
            (splitBitsEquiv m anc_total y).2).1).2 := by
      ext i
      simp only [Function.comp_apply, splitBitsEquiv_fst_apply, splitBitsEquiv_snd_apply,
        e_fin, finCongr_apply]
      congr 1; exact Fin.ext (by simp; omega)
    have h5 : (splitBitsEquiv N (N + 1) (y ∘ e_fin)).2 =
        (splitBitsEquiv ((q + anc_sim) + q) (N + 1) (splitBitsEquiv m anc_total y).2).2 := by
      ext i
      simp only [Function.comp_apply, splitBitsEquiv_snd_apply, e_fin, finCongr_apply]
      congr 1; exact Fin.ext (by dsimp only [N, Fin.val_cast, Fin.val_natAdd]; omega)
    rw [h1, h2, h3, h4, h5]
    push_cast; ring
  refine ⟨k, C_final, anc_state, hanc_norm, hk_64, ?_, ?_, ?_, ?_⟩
  · dsimp only [C_final, C_amp]
    rw [OracleCircuit.queryCount_mapWires, hQ_amp, hQ_A]
  · dsimp only [C_final, C_amp]
    rw [OracleCircuit.gateCount_mapWires]
    have hmul : (2 * k + 1) * OracleCircuit.gateCount A_circ ≤
        (2 * k + 1) * (OracleCircuit.gateCount C_sim + 25 * q * 2 ^ q + (q * q + q + 2)) :=
      Nat.mul_le_mul_left _ hG_A
    omega
  · rw [hP_norm]; exact hprob
  · rw [hP_norm, hP_eq, ← map_smul, ← htarget_reidx, ← map_sub, LinearIsometryEquiv.norm_map]
    exact le_trans hdist hdist_ε

/-! ### Elementary Parameter-Sizing Helpers -/

theorem sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 2 / 2 ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

theorem ten_le_log_of_ge_160000 {X : ℝ} (hX : 160000 ≤ X) : 10 ≤ Real.log X := by
  have he10 : Real.exp 10 ≤ 160000 := by
    have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have h10 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    calc (Real.exp 1) ^ 10 ≤ (3 : ℝ) ^ 10 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 10
      _ ≤ 160000 := by norm_num
  calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
    _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 10) (le_trans he10 hX)

theorem exp_exp_one_le_256 : Real.exp (Real.exp 1) ≤ 256 := by
  have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr he3
    _ = (Real.exp 1) ^ 3 := h3
    _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 3
    _ ≤ 256 := by norm_num

theorem nat_le_eight_mul_of_two_pow_le {q : ℕ} {Λ : ℝ}
    (h2q : (2 : ℝ) ^ q ≤ Real.exp (4 * Λ)) : (q : ℝ) ≤ 8 * Λ := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog_le : (q : ℝ) * Real.log 2 ≤ 4 * Λ := by
    calc (q : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ q) := (Real.log_pow 2 q).symm
      _ ≤ Real.log (Real.exp (4 * Λ)) := Real.log_le_log (by positivity) h2q
      _ = 4 * Λ := Real.log_exp (4 * Λ)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  nlinarith

end Papers.arxiv_2212_13969
