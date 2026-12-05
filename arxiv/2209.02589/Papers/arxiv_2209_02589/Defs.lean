module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
public import TauCeti.LinearAlgebra.Matrix.Pauli
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Max-Cut and EPR Hamiltonians (`arXiv:2209.02589`, Section 2)

This module formalizes the foundational definitions and basic properties from Section 2 (Results and
Notation) of Robbie King, *An Improved Approximation Algorithm for Quantum Max-Cut*
(`arXiv:2209.02589`):

- Weighted simple graphs `WeightedGraph V` with non-negative edge weights (`W.totalWeight = 1`).
- Single-qubit Pauli matrices `pauliX`, `pauliY`, `pauliZ` via `TauCeti.pauli`, and `n`-qubit
  tensor products `kronFamily`, `singleQubitOp`, and `twoQubitOp` on `V → Fin 2`.
- The Quantum Max-Cut (QMC) Hamiltonian `qmcHamiltonian W` (Problem 1, `problem_QMC`) and the EPR
  Hamiltonian `eprHamiltonian W` (Problem 2, `problem_EPR`).
- Spectral norm / maximum eigenvalue characterization (`stateEnergy_le_norm`,
  `trace_densityMatrix_mul_le_norm`, `exists_unit_stateEnergy_eq_norm`).
- Singlet/EPR projector formulas, positive semidefiniteness, `SU(2)`/`U(2)` rotation invariance
  of `h`, bipartite unitary equivalence `(Y ⊗ I) g (Y ⊗ I) = h` (Eq. `equivalence`), and Bloch
  vector correspondences.
-/

public section

open Matrix Complex Finset
open scoped Kronecker ComplexConjugate ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2209_02589

/-! ### Weighted graphs -/

/-- A weighted simple graph `(V, {w_{ij}})` with non-negative weights supported on edges of a
simple graph `graph` (no self-loops). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- The underlying simple graph. -/
  graph : SimpleGraph V
  /-- Edge weights indexed by unordered pairs `Sym2 V`. -/
  weight : Sym2 V → ℝ
  /-- All edge weights are non-negative. -/
  weight_nonneg : ∀ e, 0 ≤ weight e
  /-- Non-edges (including diagonal pairs) carry weight `0`. -/
  weight_eq_zero_of_not_mem : ∀ e, e ∉ graph.edgeSet → weight e = 0

/-- The weight of the unordered pair `{i, j}` in a weighted graph `W`. -/
def WeightedGraph.edgeWeight {V : Type*} (W : WeightedGraph V) (i j : V) : ℝ :=
  W.weight s(i, j)

/-- The total edge weight `∑_{e} w_e` of a finite weighted graph `W`. -/
def WeightedGraph.totalWeight {V : Type*} [Fintype V] (W : WeightedGraph V) : ℝ :=
  ∑ e : Sym2 V, W.weight e

theorem WeightedGraph.edgeWeight_symm {V : Type*} (W : WeightedGraph V) (i j : V) :
    W.edgeWeight i j = W.edgeWeight j i := by
  simp only [edgeWeight, Sym2.eq_swap]

theorem WeightedGraph.edgeWeight_nonneg {V : Type*} (W : WeightedGraph V) (i j : V) :
    0 ≤ W.edgeWeight i j :=
  W.weight_nonneg s(i, j)

theorem WeightedGraph.edgeWeight_self {V : Type*} (W : WeightedGraph V) (i : V) :
    W.edgeWeight i i = 0 :=
  W.weight_eq_zero_of_not_mem s(i, i) (by simp)

theorem WeightedGraph.edgeWeight_eq_zero_of_not_adj {V : Type*} (W : WeightedGraph V) {i j : V}
    (h : ¬ W.graph.Adj i j) : W.edgeWeight i j = 0 :=
  W.weight_eq_zero_of_not_mem s(i, j) (by simpa using h)

theorem WeightedGraph.totalWeight_nonneg {V : Type*} [Fintype V] (W : WeightedGraph V) :
    0 ≤ W.totalWeight :=
  Finset.sum_nonneg fun e _ ↦ W.weight_nonneg e

theorem WeightedGraph.totalWeight_eq_sum_edgeFinset {V : Type*} [Fintype V]
    (W : WeightedGraph V) [DecidableRel W.graph.Adj] :
    W.totalWeight = ∑ e ∈ W.graph.edgeFinset, W.weight e := by
  classical
  unfold totalWeight
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  exact W.weight_eq_zero_of_not_mem e (by simpa using he)

/-! ### Single-qubit Pauli matrices and states -/

/-- The Pauli `X` matrix `!![0, 1; 1, 0]`, defined via `TauCeti.pauli`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli `Y` matrix `!![0, -I; I, 0]`, defined via `TauCeti.pauli`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli `Z` matrix `!![1, 0; 0, -1]`, defined via `TauCeti.pauli`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem pauliX_apply (a b : Fin 2) :
    pauliX a b = if a = b then 0 else 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliX, TauCeti.pauli_apply]

theorem pauliY_apply (a b : Fin 2) :
    pauliY a b = if a = b then 0 else if a = 0 then -I else I := by
  fin_cases a <;> fin_cases b <;> simp [pauliY, TauCeti.pauli_apply]

theorem pauliZ_apply (a b : Fin 2) :
    pauliZ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
  fin_cases a <;> fin_cases b <;> simp [pauliZ, TauCeti.pauli_apply]

theorem pauliX_isHermitian : pauliX.IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliY_isHermitian : pauliY.IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliZ_isHermitian : pauliZ.IsHermitian :=
  TauCeti.isHermitian_pauli _

theorem pauliX_trace : pauliX.trace = 0 :=
  TauCeti.trace_pauli _

theorem pauliY_trace : pauliY.trace = 0 :=
  TauCeti.trace_pauli _

theorem pauliZ_trace : pauliZ.trace = 0 :=
  TauCeti.trace_pauli _

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  rw [pauliX, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  rw [pauliY, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  rw [pauliZ, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

theorem pauliX_mul_pauliY : pauliX * pauliY = I • pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauliY_mul_pauliX : pauliY * pauliX = -I • pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = I • pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -I • pauliX := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = I • pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -I • pauliY := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [pauliX, pauliY, pauliZ, TauCeti.pauli_apply]

theorem pauli_eq_linear_comb (v : Fin 3 → ℝ) :
    TauCeti.pauli v = (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ := by
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    simp [pauliX_apply, pauliY_apply, pauliZ_apply, TauCeti.pauli_apply]

theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, pauliX_isHermitian.eq]
  exact pauliX_mul_self

theorem pauliY_mem_unitaryGroup : pauliY ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, pauliY_isHermitian.eq]
  exact pauliY_mul_self

theorem pauliZ_mem_unitaryGroup : pauliZ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, pauliZ_isHermitian.eq]
  exact pauliZ_mul_self

theorem pauliY_conj_pauliX : pauliY * pauliX * pauliY = -pauliX := by
  rw [pauliY_mul_pauliX, smul_mul_assoc, pauliZ_mul_pauliY]
  simp [smul_smul]

theorem pauliY_conj_pauliY : pauliY * pauliY * pauliY = pauliY := by
  rw [pauliY_mul_self, one_mul]

theorem pauliY_conj_pauliZ : pauliY * pauliZ * pauliY = -pauliZ := by
  rw [pauliY_mul_pauliZ, smul_mul_assoc, pauliX_mul_pauliY]
  simp [smul_smul]

/-- The two-qubit singlet state `|ψ⁻⟩ = (|01⟩ - |10⟩) / √2`. -/
noncomputable def singletKet : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    if p = (0, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else if p = (1, 0) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else 0

/-- The two-qubit EPR state `|φ⁺⟩ = (|00⟩ + |11⟩) / √2`. -/
noncomputable def eprKet : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun p ↦
    if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

theorem norm_singletKet : ‖singletKet‖ = 1 := by
  have hsq : ‖singletKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [singletKet, WithLp.ofLp_toLp, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  nlinarith [norm_nonneg singletKet]

theorem norm_eprKet : ‖eprKet‖ = 1 := by
  have hsq : ‖eprKet‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eprKet, WithLp.ofLp_toLp, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  nlinarith [norm_nonneg eprKet]

theorem singletKet_apply (p : Fin 2 × Fin 2) :
    singletKet.ofLp p =
      if p = (0, 1) then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else if p = (1, 0) then -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  rfl

theorem eprKet_apply (p : Fin 2 × Fin 2) :
    eprKet.ofLp p = if p.1 = p.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rfl

/-- `eprKet` agrees entrywise with `Cslib.Quantum.bell` under the equivalence `Fin 2 ≃ Bool`. -/
theorem eprKet_eq_bell_reindex (a b : Fin 2) :
    eprKet.ofLp (a, b) = Cslib.Quantum.bell.ofLp (a = 1, b = 1) := by
  fin_cases a <;> fin_cases b <;> simp [eprKet, Cslib.Quantum.bell_apply]

/-- The two-qubit QMC edge operator `h = 2 |ψ⁻⟩⟨ψ⁻| = (I - X⊗X - Y⊗Y - Z⊗Z) / 2`. -/
noncomputable def qmcTwoQubit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 -
    pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY - pauliZ ⊗ₖ pauliZ)

/-- The two-qubit EPR edge operator `g = 2 |φ⁺⟩⟨φ⁺| = (I + X⊗X - Y⊗Y + Z⊗Z) / 2`. -/
noncomputable def eprTwoQubit : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ 1 +
    pauliX ⊗ₖ pauliX - pauliY ⊗ₖ pauliY + pauliZ ⊗ₖ pauliZ)

private theorem matrix_coe_smul_eq_real_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

theorem qmcTwoQubit_eq_two_pureState :
    qmcTwoQubit = (2 : ℂ) • Cslib.Quantum.pureState singletKet := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hp : (2⁻¹ : ℂ) * (1 + 1) = 1 := by norm_num
  have hm : (2⁻¹ : ℂ) * (-1 - 1) = -1 := by norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [qmcTwoQubit, Cslib.Quantum.pureState_apply, singletKet,
      pauliX_apply, pauliY_apply, pauliZ_apply, h2, hp, hm]

theorem eprTwoQubit_eq_two_pureState :
    eprTwoQubit = (2 : ℂ) • Cslib.Quantum.pureState eprKet := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  have hp : (2⁻¹ : ℂ) * (1 + 1) = 1 := by norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [eprTwoQubit, Cslib.Quantum.pureState_apply, eprKet,
      pauliX_apply, pauliY_apply, pauliZ_apply, h2, hp]

theorem qmcTwoQubit_posSemidef : qmcTwoQubit.PosSemidef := by
  rw [qmcTwoQubit_eq_two_pureState, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    matrix_coe_smul_eq_real_smul]
  exact (Cslib.Quantum.posSemidef_pureState singletKet).smul (by norm_num)

theorem eprTwoQubit_posSemidef : eprTwoQubit.PosSemidef := by
  rw [eprTwoQubit_eq_two_pureState, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    matrix_coe_smul_eq_real_smul]
  exact (Cslib.Quantum.posSemidef_pureState eprKet).smul (by norm_num)

/-- Equation (`equivalence`) in Section 2: `(Y ⊗ I) g (Y ⊗ I) = h`. -/
theorem eprTwoQubit_conj_pauliY :
    (pauliY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * eprTwoQubit *
      (pauliY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = qmcTwoQubit := by
  have hneg (A B : Matrix (Fin 2) (Fin 2) ℂ) : (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [kroneckerMap_apply]
  simp only [eprTwoQubit, qmcTwoQubit, mul_smul_comm, smul_mul_assoc, mul_add, mul_sub, add_mul,
    sub_mul, ← mul_kronecker_mul, pauliY_mul_self, one_mul, mul_one, pauliY_conj_pauliX,
    pauliY_conj_pauliZ, hneg]
  abel_nf

/-- Rotation invariance of the QMC two-qubit term (`main.tex:63`): for any single-qubit unitary
`U ∈ U(2)`, `(Uᴴ ⊗ Uᴴ) h (U ⊗ U) = h`. -/
theorem qmcTwoQubit_rotation_invariant {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ unitaryGroup (Fin 2) ℂ) :
    (Uᴴ ⊗ₖ Uᴴ) * qmcTwoQubit * (U ⊗ₖ U) = qmcTwoQubit := by
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hdet : U.det * star U.det = 1 := by
    have h1 := congrArg Matrix.det hUU
    rw [det_mul, det_conjTranspose, det_one] at h1
    rw [mul_comm]
    exact h1
  have hU_singlet : (Uᴴ ⊗ₖ Uᴴ) *ᵥ singletKet.ofLp = (star U.det) • singletKet.ofLp := by
    ext ⟨a, b⟩
    have hdet' : star U.det = star (U 0 0) * star (U 1 1) - star (U 0 1) * star (U 1 0) := by
      rw [det_fin_two]
      simp [star_sub, star_mul']
    fin_cases a <;> fin_cases b <;>
      (simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
        conjTranspose_apply, singletKet, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul, hdet'];
       simp; ring)
  rw [qmcTwoQubit_eq_two_pureState, mul_smul_comm, smul_mul_assoc]
  congr 1
  have hmat :
      (Uᴴ ⊗ₖ Uᴴ) * Cslib.Quantum.pureState singletKet * (U ⊗ₖ U) =
        vecMulVec ((Uᴴ ⊗ₖ Uᴴ) *ᵥ singletKet.ofLp) (star ((Uᴴ ⊗ₖ Uᴴ) *ᵥ singletKet.ofLp)) := by
    ext p q
    simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, vecMulVec_apply, Pi.star_apply,
      mulVec, dotProduct]
    have hsum :
        ∑ k, (∑ l, (Uᴴ ⊗ₖ Uᴴ) p l * (singletKet.ofLp l * star (singletKet.ofLp k))) *
            (U ⊗ₖ U) k q =
          (∑ l, (Uᴴ ⊗ₖ Uᴴ) p l * singletKet.ofLp l) *
            (∑ k, star (singletKet.ofLp k) * (U ⊗ₖ U) k q) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hsum]
    congr 1
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', mul_comm]
    congr 1
    simp [kroneckerMap_apply, conjTranspose_apply]
  rw [hmat, hU_singlet]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    Cslib.Quantum.pureState_apply]
  have hdet'' : star U.det * star (star U.det) = 1 := by
    rw [star_star, mul_comm]
    exact hdet
  calc
    star U.det * singletKet.ofLp (a, b) * (star (star U.det) * star (singletKet.ofLp (c, d))) =
        (star U.det * star (star U.det)) *
          (singletKet.ofLp (a, b) * star (singletKet.ofLp (c, d))) := by ring
    _ = singletKet.ofLp (a, b) * star (singletKet.ofLp (c, d)) := by rw [hdet'', one_mul]

/-! ### `n`-qubit tensor products and product states -/

section NQubit

variable {V : Type*} [Fintype V]

/-- Tensor product `⨂_{k : V} A_k` of single-qubit operators acting on `V → Fin 2`. -/
def kronFamily (A : V → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Matrix.of fun x y ↦ ∏ k : V, A k (x k) (y k)

theorem kronFamily_apply (A : V → Matrix (Fin 2) (Fin 2) ℂ) (x y : V → Fin 2) :
    kronFamily A x y = ∏ k : V, A k (x k) (y k) := by
  rfl

theorem kronFamily_one :
    kronFamily (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  classical
  ext x y
  rw [kronFamily_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h)]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k)
      (by rw [Matrix.one_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hk)])

section NQubitDecEq

variable [DecidableEq V]

theorem kronFamily_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    kronFamily A * kronFamily B = kronFamily (fun k ↦ A k * B k) := by
  ext x y
  simp only [Matrix.mul_apply, kronFamily_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

theorem kronFamily_trace (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (kronFamily A).trace = ∏ k : V, (A k).trace := by
  simp only [Matrix.trace, Matrix.diag, kronFamily_apply]
  rw [Fintype.prod_sum]

end NQubitDecEq

theorem kronFamily_conjTranspose (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (kronFamily A)ᴴ = kronFamily (fun k ↦ (A k)ᴴ) := by
  ext x y
  simp only [conjTranspose_apply, kronFamily_apply, star_prod]

theorem kronFamily_isHermitian {A : V → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ k, (A k).IsHermitian) : (kronFamily A).IsHermitian := by
  rw [Matrix.IsHermitian, kronFamily_conjTranspose]
  congr 1
  funext k
  exact (hA k).eq

section SingleQubit

variable [DecidableEq V]

theorem kronFamily_mem_unitaryGroup {U : V → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ k, U k ∈ unitaryGroup (Fin 2) ℂ) :
    kronFamily U ∈ unitaryGroup (V → Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, kronFamily_conjTranspose, kronFamily_mul]
  have h1 : (fun k ↦ (U k)ᴴ * U k) = fun _ ↦ 1 := by
    funext k
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hU k)
  rw [h1, kronFamily_one]

/-- Single-qubit operator `A` acting on qubit `k` and as identity on all other qubits. -/
def singleQubitOp (k : V) (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  kronFamily (Function.update (fun _ ↦ 1) k A)

theorem singleQubitOp_eq_kronFamily (k : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k A = kronFamily (Function.update (fun _ ↦ 1) k A) := by
  rfl

theorem singleQubitOp_one (k : V) : singleQubitOp k (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [singleQubitOp, kronFamily_one]

theorem singleQubitOp_mul_same (k : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k A * singleQubitOp k B = singleQubitOp k (A * B) := by
  simp only [singleQubitOp, kronFamily_mul]
  congr 1
  funext q
  by_cases h : q = k
  · subst h; simp
  · simp [h]

theorem singleQubitOp_conjTranspose (k : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitOp k A)ᴴ = singleQubitOp k Aᴴ := by
  simp only [singleQubitOp, kronFamily_conjTranspose]
  congr 1
  funext q
  by_cases h : q = k
  · subst h; simp
  · simp [h]

theorem singleQubitOp_isHermitian (k : V) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (singleQubitOp k A).IsHermitian := by
  rw [Matrix.IsHermitian, singleQubitOp_conjTranspose, hA.eq]

theorem singleQubitOp_smul (k : V) (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k (c • A) = c • singleQubitOp k A := by
  ext x y
  rw [Matrix.smul_apply, smul_eq_mul, singleQubitOp, singleQubitOp, kronFamily_apply,
    kronFamily_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.smul_apply, smul_eq_mul]
  have hrest : ∀ q ∈ Finset.univ.erase k,
      Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k (c • A) q (x q) (y q) =
        Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k A q (x q) (y q) := by
    intro q hq
    simp [Finset.ne_of_mem_erase hq]
  rw [Finset.prod_congr rfl hrest]
  ring

theorem singleQubitOp_add (k : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k (A + B) = singleQubitOp k A + singleQubitOp k B := by
  ext x y
  rw [Matrix.add_apply, singleQubitOp, singleQubitOp, singleQubitOp, kronFamily_apply,
    kronFamily_apply, kronFamily_apply]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [Function.update_self, Matrix.add_apply]
  have hrest : ∀ q ∈ Finset.univ.erase k,
      Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k (A + B) q (x q) (y q) =
        Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k A q (x q) (y q) := by
    intro q hq
    simp [Finset.ne_of_mem_erase hq]
  have hrest' : ∀ q ∈ Finset.univ.erase k,
      Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k B q (x q) (y q) =
        Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k A q (x q) (y q) := by
    intro q hq
    simp [Finset.ne_of_mem_erase hq]
  rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest']
  ring

theorem singleQubitOp_neg (k : V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k (-A) = -singleQubitOp k A := by
  simpa using singleQubitOp_smul k (-1 : ℂ) A

theorem singleQubitOp_sub (k : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp k (A - B) = singleQubitOp k A - singleQubitOp k B := by
  rw [sub_eq_add_neg, singleQubitOp_add, singleQubitOp_neg, ← sub_eq_add_neg]

theorem singleQubitOp_comm {i j : V} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitOp i A * singleQubitOp j B = singleQubitOp j B * singleQubitOp i A := by
  simp only [singleQubitOp, kronFamily_mul]
  congr 1
  funext q
  by_cases hqi : q = i
  · subst hqi; simp [hij]
  · by_cases hqj : q = j
    · subst hqj; simp [hij.symm]
    · simp [hqi, hqj]

/-- Two-qubit operator `A_i ⊗ B_j = singleQubitOp i A * singleQubitOp j B`. -/
def twoQubitOp (i j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  singleQubitOp i A * singleQubitOp j B

theorem twoQubitOp_eq_mul (i j : V) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitOp i j A B = singleQubitOp i A * singleQubitOp j B := by
  rfl

theorem twoQubitOp_symm {i j : V} (hij : i ≠ j) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitOp i j A A = twoQubitOp j i A A :=
  singleQubitOp_comm hij A A

theorem twoQubitOp_conjTranspose {i j : V} (hij : i ≠ j) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitOp i j A B)ᴴ = twoQubitOp i j Aᴴ Bᴴ := by
  rw [twoQubitOp, conjTranspose_mul, singleQubitOp_conjTranspose, singleQubitOp_conjTranspose,
    singleQubitOp_comm hij.symm]
  rfl

end SingleQubit

/-- Tensor product state `⨂_{k : V} |v_k⟩` in `EuclideanSpace ℂ (V → Fin 2)`. -/
noncomputable def productKet (v : V → EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 fun x ↦ ∏ k : V, (v k).ofLp (x k)

theorem productKet_apply (v : V → EuclideanSpace ℂ (Fin 2)) (x : V → Fin 2) :
    (productKet v).ofLp x = ∏ k : V, (v k).ofLp (x k) := by
  rfl

section ProductKetDecEq

variable [DecidableEq V]

theorem norm_productKet_sq (v : V → EuclideanSpace ℂ (Fin 2)) :
    ‖productKet v‖ ^ 2 = ∏ k : V, ‖v k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, productKet_apply, norm_prod, ← Finset.prod_pow]
  rw [Fintype.prod_sum]

theorem norm_productKet (v : V → EuclideanSpace ℂ (Fin 2)) :
    ‖productKet v‖ = ∏ k : V, ‖v k‖ := by
  have h1 : 0 ≤ ‖productKet v‖ := norm_nonneg _
  have h2 : 0 ≤ ∏ k : V, ‖v k‖ := Finset.prod_nonneg fun k _ ↦ norm_nonneg _
  have hsq : ‖productKet v‖ ^ 2 = (∏ k : V, ‖v k‖) ^ 2 := by
    rw [norm_productKet_sq, Finset.prod_pow]
  nlinarith

theorem kronFamily_mulVec_productKet (A : V → Matrix (Fin 2) (Fin 2) ℂ)
    (v : V → EuclideanSpace ℂ (Fin 2)) (x : V → Fin 2) :
    (kronFamily A *ᵥ (productKet v).ofLp) x = ∏ k : V, (A k *ᵥ (v k).ofLp) (x k) := by
  simp only [mulVec, dotProduct, kronFamily_apply, productKet_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

theorem star_productKet_dotProduct_kronFamily_mulVec
    (u v : V → EuclideanSpace ℂ (Fin 2)) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    star (productKet u).ofLp ⬝ᵥ (kronFamily A *ᵥ (productKet v).ofLp) =
      ∏ k : V, (star (u k).ofLp ⬝ᵥ (A k *ᵥ (v k).ofLp)) := by
  simp only [dotProduct, Pi.star_apply, productKet_apply, kronFamily_mulVec_productKet, star_prod]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- The all-zero product state `⨂_{k : V} |0⟩`, using `Cslib.Quantum.ket 0`. -/
noncomputable def allZeroKet : EuclideanSpace ℂ (V → Fin 2) :=
  productKet fun _ ↦ Cslib.Quantum.ket (0 : Fin 2)

theorem norm_allZeroKet : ‖(allZeroKet (V := V))‖ = 1 := by
  rw [allZeroKet, norm_productKet]
  simp [Cslib.Quantum.norm_ket]

omit [DecidableEq V] in
theorem allZeroKet_eq_productKet :
    (allZeroKet (V := V)) = productKet fun _ ↦ Cslib.Quantum.ket (0 : Fin 2) := by
  rfl

end ProductKetDecEq

/-! ### QMC and EPR Hamiltonians (`problem_QMC`, `problem_EPR`) -/

section Hamiltonians

variable [DecidableEq V]

/-- The QMC interaction term `h_{ij} = (I - X_i X_j - Y_i Y_j - Z_i Z_j) / 2`. -/
noncomputable def qmcTerm (i j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - twoQubitOp i j pauliX pauliX -
    twoQubitOp i j pauliY pauliY - twoQubitOp i j pauliZ pauliZ)

/-- The EPR interaction term `g_{ij} = (I + X_i X_j - Y_i Y_j + Z_i Z_j) / 2`. -/
noncomputable def eprTerm (i j : V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + twoQubitOp i j pauliX pauliX -
    twoQubitOp i j pauliY pauliY + twoQubitOp i j pauliZ pauliZ)

theorem qmcTerm_symm {i j : V} (hij : i ≠ j) : qmcTerm i j = qmcTerm j i := by
  simp only [qmcTerm, twoQubitOp_symm hij]

theorem eprTerm_symm {i j : V} (hij : i ≠ j) : eprTerm i j = eprTerm j i := by
  simp only [eprTerm, twoQubitOp_symm hij]

/-- The QMC edge operator lifted to unordered pairs `Sym2 V` (zero on diagonal pairs). -/
noncomputable def qmcEdgeOp : Sym2 V → Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else qmcTerm i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, qmcTerm_symm h]⟩

/-- The EPR edge operator lifted to unordered pairs `Sym2 V` (zero on diagonal pairs). -/
noncomputable def eprEdgeOp : Sym2 V → Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else eprTerm i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, eprTerm_symm h]⟩

theorem qmcEdgeOp_mk {i j : V} (hij : i ≠ j) : qmcEdgeOp s(i, j) = qmcTerm i j := by
  simp [qmcEdgeOp, hij]

theorem eprEdgeOp_mk {i j : V} (hij : i ≠ j) : eprEdgeOp s(i, j) = eprTerm i j := by
  simp [eprEdgeOp, hij]

theorem qmcEdgeOp_diag (i : V) : qmcEdgeOp s(i, i) = 0 := by
  simp [qmcEdgeOp]

theorem eprEdgeOp_diag (i : V) : eprEdgeOp s(i, i) = 0 := by
  simp [eprEdgeOp]

theorem qmcTerm_eq_pauli_comb (i j : V) :
    qmcTerm i j = (1 / 2 : ℂ) • (1 - twoQubitOp i j pauliX pauliX -
      twoQubitOp i j pauliY pauliY - twoQubitOp i j pauliZ pauliZ) := by
  rfl

theorem eprTerm_eq_pauli_comb (i j : V) :
    eprTerm i j = (1 / 2 : ℂ) • (1 + twoQubitOp i j pauliX pauliX -
      twoQubitOp i j pauliY pauliY + twoQubitOp i j pauliZ pauliZ) := by
  rfl

/-- The Quantum Max-Cut Hamiltonian `H = ∑_{e} w_e h_e` (Problem 1, `problem_QMC`). -/
noncomputable def qmcHamiltonian (W : WeightedGraph V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e : Sym2 V, (W.weight e : ℂ) • qmcEdgeOp e

/-- The EPR Hamiltonian `G = ∑_{e} w_e g_e` (Problem 2, `problem_EPR`). -/
noncomputable def eprHamiltonian (W : WeightedGraph V) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  ∑ e : Sym2 V, (W.weight e : ℂ) • eprEdgeOp e

theorem qmcHamiltonian_eq_sum (W : WeightedGraph V) :
    qmcHamiltonian W = ∑ e : Sym2 V, (W.weight e : ℂ) • qmcEdgeOp e := by
  rfl

theorem eprHamiltonian_eq_sum (W : WeightedGraph V) :
    eprHamiltonian W = ∑ e : Sym2 V, (W.weight e : ℂ) • eprEdgeOp e := by
  rfl

/-- Reindex a two-qubit matrix acting on distinct qubits `i ≠ j` into `V → Fin 2`. -/
private noncomputable def embedTwoQubit (i j : V)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Matrix (V → Fin 2) (V → Fin 2) ℂ :=
  Matrix.of fun x y ↦
    (if ∀ q, q ≠ i → q ≠ j → x q = y q then 1 else 0) * M (x i, x j) (y i, y j)

private theorem embedTwoQubit_kronecker {i j : V} (hij : i ≠ j)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    embedTwoQubit i j (A ⊗ₖ B) = twoQubitOp i j A B := by
  ext x y
  simp only [embedTwoQubit, twoQubitOp, singleQubitOp, kronFamily_mul, kronFamily_apply,
    Matrix.of_apply, kroneckerMap_apply]
  have hprod :
      ∏ k : V, (Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i A k *
        Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j B k) (x k) (y k) =
        A (x i) (y i) * B (x j) (y j) *
          ∏ k ∈ (Finset.univ.erase i).erase j, (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      mul_one, one_mul]
    rw [← mul_assoc]
    congr 1
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  rw [hprod]
  by_cases hall : ∀ q, q ≠ i → q ≠ j → x q = y q
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h), one_mul]
    have h1 : ∏ k ∈ (Finset.univ.erase i).erase j,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [Matrix.one_apply, hall k hki hkj]
    rw [h1, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall), zero_mul]
    push Not at hall
    obtain ⟨q, hqi, hqj, hne⟩ := hall
    have hq : q ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨hqj, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩⟩
    have h0 : ∏ k ∈ (Finset.univ.erase i).erase j,
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (x k) (y k) = 0 :=
      Finset.prod_eq_zero hq (by simp [hne])
    rw [h0, mul_zero]

private theorem embedTwoQubit_posSemidef {i j : V} (hij : i ≠ j)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hM : M.PosSemidef) :
    (embedTwoQubit i j M).PosSemidef := by
  let rest := {q : V // q ≠ i ∧ q ≠ j}
  let e : (V → Fin 2) ≃ (rest → Fin 2) × (Fin 2 × Fin 2) :=
    { toFun := fun x ↦ (fun q ↦ x q.1, (x i, x j))
      invFun := fun p q ↦
        if hqi : q = i then p.2.1
        else if hqj : q = j then p.2.2
        else p.1 ⟨q, hqi, hqj⟩
      left_inv := fun x ↦ by
        funext q
        by_cases hqi : q = i
        · subst hqi; simp
        · by_cases hqj : q = j
          · subst hqj; simp [hij.symm]
          · simp [hqi, hqj]
      right_inv := fun ⟨r, a, b⟩ ↦ by
        ext q
        · simp [q.2.1, q.2.2]
        · simp
        · simp [hij.symm] }
  have hsub : embedTwoQubit i j M =
      ((1 : Matrix (rest → Fin 2) (rest → Fin 2) ℂ) ⊗ₖ M).submatrix e e := by
    ext x y
    simp only [embedTwoQubit, Matrix.of_apply, submatrix_apply, kroneckerMap_apply, e,
      Equiv.coe_fn_mk]
    rw [Matrix.one_apply]
    have heq : ((fun q : rest ↦ x q.1) = (fun q : rest ↦ y q.1)) ↔
        ∀ q, q ≠ i → q ≠ j → x q = y q := by
      constructor
      · intro h q hqi hqj
        exact congrFun h ⟨q, hqi, hqj⟩
      · intro h
        funext ⟨q, hqi, hqj⟩
        exact h q hqi hqj
    by_cases hall : ∀ q, q ≠ i → q ≠ j → x q = y q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hall h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (heq.mpr hall) h)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (mt heq.mp hall))]
  rw [hsub]
  exact (Matrix.PosSemidef.one.kronecker hM).submatrix e

theorem qmcTerm_posSemidef {i j : V} (hij : i ≠ j) : (qmcTerm i j).PosSemidef := by
  have h : qmcTerm i j = embedTwoQubit i j qmcTwoQubit := by
    unfold qmcTerm qmcTwoQubit
    have h1 : (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) = twoQubitOp i j 1 1 := by
      rw [twoQubitOp, singleQubitOp_one, singleQubitOp_one, one_mul]
    rw [h1, ← embedTwoQubit_kronecker hij 1 1, ← embedTwoQubit_kronecker hij pauliX pauliX,
      ← embedTwoQubit_kronecker hij pauliY pauliY, ← embedTwoQubit_kronecker hij pauliZ pauliZ]
    ext x y
    simp only [embedTwoQubit, Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  rw [h]
  exact embedTwoQubit_posSemidef hij qmcTwoQubit_posSemidef

theorem eprTerm_posSemidef {i j : V} (hij : i ≠ j) : (eprTerm i j).PosSemidef := by
  have h : eprTerm i j = embedTwoQubit i j eprTwoQubit := by
    unfold eprTerm eprTwoQubit
    have h1 : (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) = twoQubitOp i j 1 1 := by
      rw [twoQubitOp, singleQubitOp_one, singleQubitOp_one, one_mul]
    rw [h1, ← embedTwoQubit_kronecker hij 1 1, ← embedTwoQubit_kronecker hij pauliX pauliX,
      ← embedTwoQubit_kronecker hij pauliY pauliY, ← embedTwoQubit_kronecker hij pauliZ pauliZ]
    ext x y
    simp only [embedTwoQubit, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul]
    ring
  rw [h]
  exact embedTwoQubit_posSemidef hij eprTwoQubit_posSemidef

theorem qmcEdgeOp_posSemidef (e : Sym2 V) : (qmcEdgeOp e).PosSemidef := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases h : i = j
    · subst h; simp [qmcEdgeOp, Matrix.PosSemidef.zero]
    · rw [qmcEdgeOp_mk h]; exact qmcTerm_posSemidef h

theorem eprEdgeOp_posSemidef (e : Sym2 V) : (eprEdgeOp e).PosSemidef := by
  induction e using Sym2.ind with
  | _ i j =>
    by_cases h : i = j
    · subst h; simp [eprEdgeOp, Matrix.PosSemidef.zero]
    · rw [eprEdgeOp_mk h]; exact eprTerm_posSemidef h

/-- The QMC Hamiltonian is positive semidefinite (`H ⪰ 0`). -/
theorem qmcHamiltonian_posSemidef (W : WeightedGraph V) : (qmcHamiltonian W).PosSemidef := by
  unfold qmcHamiltonian
  refine Finset.sum_induction _ (fun M : Matrix (V → Fin 2) (V → Fin 2) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun e _ ↦ ?_
  rw [matrix_coe_smul_eq_real_smul]
  exact (qmcEdgeOp_posSemidef e).smul (W.weight_nonneg e)

/-- The EPR Hamiltonian is positive semidefinite (`G ⪰ 0`). -/
theorem eprHamiltonian_posSemidef (W : WeightedGraph V) : (eprHamiltonian W).PosSemidef := by
  unfold eprHamiltonian
  refine Finset.sum_induction _ (fun M : Matrix (V → Fin 2) (V → Fin 2) ℂ ↦ M.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun e _ ↦ ?_
  rw [matrix_coe_smul_eq_real_smul]
  exact (eprEdgeOp_posSemidef e).smul (W.weight_nonneg e)

/-- Bipartite equivalence (`main.tex:81-85`): if `side : V → Bool` is a proper 2-coloring of
`W.graph`, then applying `Y` to all qubits on side `true` unitarily transforms `eprHamiltonian W`
into `qmcHamiltonian W`. -/
theorem bipartite_eprHamiltonian_conj_eq_qmcHamiltonian (W : WeightedGraph V)
    (side : V → Bool) (hbip : ∀ i j, W.graph.Adj i j → side i ≠ side j) :
    let U := kronFamily fun k ↦ if side k then pauliY else 1
    U ∈ unitaryGroup (V → Fin 2) ℂ ∧ U * eprHamiltonian W * U = qmcHamiltonian W := by
  intro U
  refine ⟨kronFamily_mem_unitaryGroup fun k ↦ ?_, ?_⟩
  · split_ifs
    · exact pauliY_mem_unitaryGroup
    · exact one_mem _
  unfold eprHamiltonian qmcHamiltonian
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hadj : W.graph.Adj i j
    · have hij : i ≠ j := W.graph.ne_of_adj hadj
      have hside : side i ≠ side j := hbip i j hadj
      rw [eprEdgeOp_mk hij, qmcEdgeOp_mk hij, mul_smul_comm, smul_mul_assoc]
      congr 1
      have hU2 : U * U = 1 := by
        rw [kronFamily_mul]
        have h1 : (fun k : V ↦ (if side k then pauliY else 1) * (if side k then pauliY else 1)) =
            fun _ ↦ 1 := by
          funext k
          split_ifs <;> simp [pauliY_mul_self]
        rw [h1, kronFamily_one]
      have hconj_single (k : V) (P : Matrix (Fin 2) (Fin 2) ℂ) :
          U * singleQubitOp k P * U =
            singleQubitOp k (if side k then pauliY * P * pauliY else P) := by
        simp only [U, singleQubitOp, kronFamily_mul]
        congr 1
        funext q
        by_cases hqk : q = k
        · subst hqk
          split_ifs <;> simp
        · simp only [Function.update_of_ne hqk, mul_one]
          split_ifs <;> simp [pauliY_mul_self]
      have hstep (P : Matrix (Fin 2) (Fin 2) ℂ) :
          U * twoQubitOp i j P P * U =
            (U * singleQubitOp i P * U) * (U * singleQubitOp j P * U) := by
        calc
          U * twoQubitOp i j P P * U =
              U * singleQubitOp i P * (1 * (singleQubitOp j P * U)) := by
            simp [twoQubitOp, Matrix.mul_assoc]
          _ = U * singleQubitOp i P * ((U * U) * (singleQubitOp j P * U)) := by rw [hU2]
          _ = (U * singleQubitOp i P * U) * (U * singleQubitOp j P * U) := by
            simp [Matrix.mul_assoc]
      have hsingle_neg (k : V) (P : Matrix (Fin 2) (Fin 2) ℂ) :
          singleQubitOp k (-P) = -singleQubitOp k P := by
        rw [← neg_one_smul ℂ P, singleQubitOp_smul, neg_one_smul]
      have hconj_two_neg (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : pauliY * P * pauliY = -P) :
          U * twoQubitOp i j P P * U = -twoQubitOp i j P P := by
        rw [hstep, hconj_single, hconj_single]
        rcases Bool.eq_false_or_eq_true (side i) with hi | hi <;>
          rcases Bool.eq_false_or_eq_true (side j) with hj | hj
        · exact absurd (hi.trans hj.symm) hside
        · simp [hi, hj, hP, hsingle_neg, twoQubitOp]
        · simp [hi, hj, hP, hsingle_neg, twoQubitOp]
        · exact absurd (hi.trans hj.symm) hside
      have hconj_two_pos (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : pauliY * P * pauliY = P) :
          U * twoQubitOp i j P P * U = twoQubitOp i j P P := by
        rw [hstep, hconj_single, hconj_single]
        rcases Bool.eq_false_or_eq_true (side i) with hi | hi <;>
          rcases Bool.eq_false_or_eq_true (side j) with hj | hj
        · exact absurd (hi.trans hj.symm) hside
        · simp [hi, hj, hP, twoQubitOp]
        · simp [hi, hj, hP, twoQubitOp]
        · exact absurd (hi.trans hj.symm) hside
      have hX : U * twoQubitOp i j pauliX pauliX * U = -twoQubitOp i j pauliX pauliX :=
        hconj_two_neg pauliX pauliY_conj_pauliX
      have hY : U * twoQubitOp i j pauliY pauliY * U = twoQubitOp i j pauliY pauliY :=
        hconj_two_pos pauliY pauliY_conj_pauliY
      have hZ : U * twoQubitOp i j pauliZ pauliZ * U = -twoQubitOp i j pauliZ pauliZ :=
        hconj_two_neg pauliZ pauliY_conj_pauliZ
      unfold eprTerm qmcTerm
      rw [mul_smul_comm, smul_mul_assoc]
      congr 1
      simp only [mul_add, mul_sub, add_mul, sub_mul, mul_one, hU2, hX, hY, hZ]
      abel_nf
    · have hw : W.weight s(i, j) = 0 := W.edgeWeight_eq_zero_of_not_adj hadj
      simp [hw]

end Hamiltonians

end NQubit

/-! ### Quantum state energies and spectral norm (`||H||`, `||G||`) -/

section Energy

variable {ι : Type*} [Fintype ι]

/-- `ψᴴ · ψ = ‖ψ‖²` for any vector `ψ : EuclideanSpace ℂ ι`. -/
theorem star_dotProduct_self_eq_norm_sq (ψ : EuclideanSpace ℂ ι) :
    star ψ.ofLp ⬝ᵥ ψ.ofLp = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.conj_mul']

/-- The real expectation value `⟨ψ|H|ψ⟩ = Re (ψᴴ H ψ)` of an operator `H` in a state `ψ`. -/
noncomputable def stateEnergy (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (star ψ.ofLp ⬝ᵥ (H *ᵥ ψ.ofLp)).re

theorem stateEnergy_eq_re (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateEnergy H ψ = (star ψ.ofLp ⬝ᵥ (H *ᵥ ψ.ofLp)).re := by
  rfl

theorem stateEnergy_eq_trace_pureState (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateEnergy H ψ = ((Cslib.Quantum.pureState ψ * H).trace).re := by
  unfold stateEnergy
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Cslib.Quantum.pureState_apply,
    dotProduct, mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem stateEnergy_add (H₁ H₂ : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateEnergy (H₁ + H₂) ψ = stateEnergy H₁ ψ + stateEnergy H₂ ψ := by
  simp [stateEnergy, add_mulVec, dotProduct_add]

theorem stateEnergy_real_smul (c : ℝ) (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateEnergy ((c : ℂ) • H) ψ = c * stateEnergy H ψ := by
  simp [stateEnergy, smul_mulVec]

theorem stateEnergy_sum {α : Type*} (s : Finset α) (H : α → Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    stateEnergy (∑ a ∈ s, H a) ψ = ∑ a ∈ s, stateEnergy (H a) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stateEnergy]
  | insert a s ha ih => rw [Finset.sum_insert ha, stateEnergy_add, ih, Finset.sum_insert ha]

theorem stateEnergy_nonneg {H : Matrix ι ι ℂ} (hH : H.PosSemidef) (ψ : EuclideanSpace ℂ ι) :
    0 ≤ stateEnergy H ψ := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 ψ.ofLp
  simpa [stateEnergy] using (Complex.nonneg_iff.mp h).1

theorem stateEnergy_unitary_conj (H U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    stateEnergy H (WithLp.toLp 2 (U *ᵥ ψ.ofLp)) = stateEnergy (Uᴴ * H * U) ψ := by
  simp only [stateEnergy, star_mulVec, Matrix.mul_assoc, mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_vecMul, dotProduct_mulVec]

/-- For any operator `H` and unit state `ψ`, `⟨ψ|H|ψ⟩ ≤ ‖H‖`. -/
theorem stateEnergy_le_norm [DecidableEq ι] (H : Matrix ι ι ℂ)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    stateEnergy H ψ ≤ ‖H‖ := by
  have hinner : (star ψ.ofLp ⬝ᵥ (H *ᵥ ψ.ofLp)) = ⟪ψ, H.toEuclideanLin ψ⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  have hle : stateEnergy H ψ ≤ ‖⟪ψ, H.toEuclideanLin ψ⟫_ℂ‖ := by
    rw [stateEnergy, hinner]
    exact Complex.re_le_norm _
  have hcs : ‖⟪ψ, H.toEuclideanLin ψ⟫_ℂ‖ ≤ ‖ψ‖ * ‖H.toEuclideanLin ψ‖ :=
    norm_inner_le_norm _ _
  have hop : ‖H.toEuclideanLin ψ‖ ≤ ‖H‖ * ‖ψ‖ := by
    simpa [Matrix.l2_opNorm_def] using
      ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap H.toEuclideanLin) ψ
  have hnorm : ‖ψ‖ = 1 := hψ
  nlinarith [norm_nonneg H, norm_nonneg (H.toEuclideanLin ψ)]

/-- For any positive semidefinite operator `H` on a nonempty Hilbert space, there is a unit
eigenvector `ψ` achieving `⟨ψ|H|ψ⟩ = ‖H‖`. -/
theorem exists_unit_stateEnergy_eq_norm [Nonempty ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.PosSemidef) :
    ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ stateEnergy H ψ = ‖H‖ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let idx : ι := e ⟨0, Fintype.card_pos⟩
  let ψ : EuclideanSpace ℂ ι := hH.isHermitian.eigenvectorBasis idx
  refine ⟨ψ, ?_, ?_⟩
  · exact hH.isHermitian.eigenvectorBasis.orthonormal.1 idx
  · rw [hH.l2_opNorm_eq_eigenvalues₀_zero]
    have hev : hH.isHermitian.eigenvalues idx =
        hH.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
      simp [idx, e, Matrix.IsHermitian.eigenvalues]
    rw [← hev, hH.isHermitian.eigenvalues_eq idx]
    rfl

/-- For any density matrix `ρ` and positive semidefinite `H`, `Re Tr(ρ H) ≤ ‖H‖`. -/
theorem trace_densityMatrix_mul_le_norm [DecidableEq ι] {H ρ : Matrix ι ι ℂ} (hH : H.PosSemidef)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    ((ρ * H).trace).re ≤ ‖H‖ := by
  have hsub : ((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · refine Matrix.IsHermitian.sub ?_ hH.isHermitian
      rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]
      simp
    · by_cases hx : x = 0
      · subst hx; simp
      · let ψ : EuclideanSpace ℂ ι := WithLp.toLp 2 x
        have hψpos : 0 < ‖ψ‖ := norm_pos_iff.mpr (by simpa [ψ] using hx)
        let u : EuclideanSpace ℂ ι := (‖ψ‖⁻¹ : ℝ) • ψ
        have hu : ‖u‖ = 1 := by
          simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hψpos]
          exact inv_mul_cancel₀ (ne_of_gt hψpos)
        have hle := stateEnergy_le_norm H hu
        have hscale : (star x ⬝ᵥ (H *ᵥ x)).re = ‖ψ‖ ^ 2 * stateEnergy H u := by
          simp only [stateEnergy, u, ψ, WithLp.ofLp_smul, Complex.real_smul,
            mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct, star_trivial]
          have hre : ((((‖WithLp.toLp 2 x‖⁻¹ : ℝ) : ℂ) *
              (((‖WithLp.toLp 2 x‖⁻¹ : ℝ) : ℂ) * (star x ⬝ᵥ (H *ᵥ x)))).re) =
              ‖WithLp.toLp 2 x‖⁻¹ * (‖WithLp.toLp 2 x‖⁻¹ * (star x ⬝ᵥ (H *ᵥ x)).re) := by
            simp
          have hne : ‖WithLp.toLp 2 x‖ ≠ 0 := ne_of_gt hψpos
          rw [hre]
          field_simp [hne]
        have him : (star x ⬝ᵥ (H *ᵥ x)).im = 0 :=
          ((Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hH).2 x)).2).symm
        have hdot : star x ⬝ᵥ x = ((‖ψ‖ ^ 2 : ℝ) : ℂ) :=
          star_dotProduct_self_eq_norm_sq ψ
        have hquad : star x ⬝ᵥ (((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H) *ᵥ x) =
            (((‖ψ‖ ^ 2 * (‖H‖ - stateEnergy H u)) : ℝ) : ℂ) := by
          rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
            smul_eq_mul, hdot]
          apply Complex.ext
          · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, hscale]
            ring
          · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, mul_zero, add_zero, sub_zero, him]
        rw [hquad]
        exact Complex.zero_le_real.mpr (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hle))
  have htr : 0 ≤ (ρ * ((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H)).trace :=
    Matrix.PosSemidef.trace_mul_nonneg hρ.posSemidef hsub
  have htr' : (ρ * ((‖H‖ : ℂ) • (1 : Matrix ι ι ℂ) - H)).trace =
      (‖H‖ : ℂ) - (ρ * H).trace := by
    rw [mul_sub, trace_sub, Matrix.mul_smul, mul_one, trace_smul, hρ.trace_eq_one, smul_eq_mul,
      mul_one]
  rw [htr'] at htr
  have hre := (Complex.nonneg_iff.mp htr).1
  simp only [sub_re, ofReal_re] at hre
  linarith

end Energy

/-! ### Bloch vectors and product-state energy (`Bloch_energy`, `main.tex:87`) -/

/-- The Bloch vector `v ∈ ℝ³` of a single-qubit state `|ψ⟩`, with components `⟨ψ|σ_a|ψ⟩`. -/
noncomputable def blochVec (ψ : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℝ :=
  ![stateEnergy pauliX ψ, stateEnergy pauliY ψ, stateEnergy pauliZ ψ]

theorem blochVec_zero (ψ : EuclideanSpace ℂ (Fin 2)) : blochVec ψ 0 = stateEnergy pauliX ψ := by
  rfl

theorem blochVec_one (ψ : EuclideanSpace ℂ (Fin 2)) : blochVec ψ 1 = stateEnergy pauliY ψ := by
  rfl

theorem blochVec_two (ψ : EuclideanSpace ℂ (Fin 2)) : blochVec ψ 2 = stateEnergy pauliZ ψ := by
  rfl

theorem blochVec_dotProduct_self {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    blochVec ψ ⬝ᵥ blochVec ψ = 1 := by
  have hnorm : ‖ψ.ofLp 0‖ ^ 2 + ‖ψ.ofLp 1‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fin.sum_univ_two] at h
    exact h.symm
  have ha : (ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2 +
      ((ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2) = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at hnorm
    nlinarith
  have hx : blochVec ψ 0 =
      2 * ((ψ.ofLp 0).re * (ψ.ofLp 1).re + (ψ.ofLp 0).im * (ψ.ofLp 1).im) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply]; ring
  have hy : blochVec ψ 1 =
      2 * ((ψ.ofLp 0).re * (ψ.ofLp 1).im - (ψ.ofLp 0).im * (ψ.ofLp 1).re) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliY_apply]; ring
  have hz : blochVec ψ 2 =
      ((ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2) - ((ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliZ_apply]; ring
  rw [dotProduct, Fin.sum_univ_three, hx, hy, hz]
  nlinarith [sq_nonneg ((ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2 +
    ((ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2) - 1)]

/-- `|v⟩⟨v| = (I + v · σ) / 2` for any unit single-qubit ket `|v⟩`. -/
theorem pureState_eq_bloch {ψ : EuclideanSpace ℂ (Fin 2)} (hψ : ‖ψ‖ = 1) :
    Cslib.Quantum.pureState ψ = (1 / 2 : ℂ) • (1 + TauCeti.pauli (blochVec ψ)) := by
  have hnorm : (ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2 +
      ((ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq ψ
    rw [hψ, one_pow, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply] at h
    nlinarith
  have hx : blochVec ψ 0 =
      2 * ((ψ.ofLp 0).re * (ψ.ofLp 1).re + (ψ.ofLp 0).im * (ψ.ofLp 1).im) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply]; ring
  have hy : blochVec ψ 1 =
      2 * ((ψ.ofLp 0).re * (ψ.ofLp 1).im - (ψ.ofLp 0).im * (ψ.ofLp 1).re) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliY_apply]; ring
  have hz : blochVec ψ 2 =
      ((ψ.ofLp 0).re ^ 2 + (ψ.ofLp 0).im ^ 2) - ((ψ.ofLp 1).re ^ 2 + (ψ.ofLp 1).im ^ 2) := by
    simp [blochVec, stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliZ_apply]; ring
  ext a b
  fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
    (simp only [Cslib.Quantum.pureState_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, TauCeti.pauli_apply, smul_eq_mul, hx, hy, hz, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, ite_true, ite_false, Fin.reduceEq,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im];
     nlinarith)

/-- Equation (`Bloch_energy`) in Section 5.2: for a product state `⨂_k |v_k⟩` of unit single-qubit
states, `⟨v_i|⟨v_j| h_{ij} |v_i⟩|v_j⟩ = (1 - v_i · v_j) / 2`. -/
theorem stateEnergy_qmcTerm_productKet {V : Type*} [Fintype V] [DecidableEq V]
    {v : V → EuclideanSpace ℂ (Fin 2)} (hv : ∀ k, ‖v k‖ = 1) {i j : V} (hij : i ≠ j) :
    stateEnergy (qmcTerm i j) (productKet v) =
      (1 - blochVec (v i) ⬝ᵥ blochVec (v j)) / 2 := by
  have hsingle (k : V) (P : Matrix (Fin 2) (Fin 2) ℂ) :
      star (productKet v).ofLp ⬝ᵥ (singleQubitOp k P *ᵥ (productKet v).ofLp) =
        star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp) := by
    rw [singleQubitOp, star_productKet_dotProduct_kronFamily_mulVec,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [Function.update_self]
    have hrest : ∏ q ∈ Finset.univ.erase k,
        (star (v q).ofLp ⬝ᵥ ((Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) k P q) *ᵥ
          (v q).ofLp)) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq), one_mulVec,
        star_dotProduct_self_eq_norm_sq, hv q]
      norm_num
    rw [hrest, mul_one]
  have htwo (P : Matrix (Fin 2) (Fin 2) ℂ) :
      star (productKet v).ofLp ⬝ᵥ (twoQubitOp i j P P *ᵥ (productKet v).ofLp) =
        (star (v i).ofLp ⬝ᵥ (P *ᵥ (v i).ofLp)) * (star (v j).ofLp ⬝ᵥ (P *ᵥ (v j).ofLp)) := by
    rw [twoQubitOp, singleQubitOp, singleQubitOp, kronFamily_mul,
      star_productKet_dotProduct_kronFamily_mulVec,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      mul_one, one_mul]
    have hrest : ∏ q ∈ (Finset.univ.erase i).erase j,
        (star (v q).ofLp ⬝ᵥ ((Function.update
          (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i P q *
          Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j P q) *ᵥ
          (v q).ofLp)) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
      have hqi : q ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      rw [Function.update_of_ne hqi, Function.update_of_ne hqj, mul_one, one_mulVec,
        star_dotProduct_self_eq_norm_sq, hv q]
      norm_num
    rw [hrest, mul_one]
  have hreal (k : V) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian) :
      star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp) = (stateEnergy P (v k) : ℂ) := by
    have hstar : star (star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp)) =
        star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp) := by
      calc
        star (star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp)) =
            star (P *ᵥ (v k).ofLp) ⬝ᵥ (v k).ofLp := (star_dotProduct _ _).symm
        _ = (star (v k).ofLp ᵥ* Pᴴ) ⬝ᵥ (v k).ofLp := by rw [star_mulVec]
        _ = (star (v k).ofLp ᵥ* P) ⬝ᵥ (v k).ofLp := by rw [hP.eq]
        _ = star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp) := (dotProduct_mulVec _ _ _).symm
    have him : (star (v k).ofLp ⬝ᵥ (P *ᵥ (v k).ofLp)).im = 0 := by
      have := congrArg Complex.im hstar
      simp only [Complex.star_def, conj_im] at this
      linarith
    apply Complex.ext
    · rfl
    · exact him
  have hone : star (productKet v).ofLp ⬝ᵥ ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) *ᵥ
      (productKet v).ofLp) = 1 := by
    rw [one_mulVec, star_dotProduct_self_eq_norm_sq, norm_productKet]
    simp [hv]
  have hbx (k : V) : blochVec (v k) 0 = stateEnergy pauliX (v k) := rfl
  have hby (k : V) : blochVec (v k) 1 = stateEnergy pauliY (v k) := rfl
  have hbz (k : V) : blochVec (v k) 2 = stateEnergy pauliZ (v k) := rfl
  rw [dotProduct, Fin.sum_univ_three, hbx, hbx, hby, hby, hbz, hbz]
  unfold stateEnergy qmcTerm
  simp only [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul,
    hone, htwo, hreal _ pauliX pauliX_isHermitian, hreal _ pauliY pauliY_isHermitian,
    hreal _ pauliZ pauliZ_isHermitian]
  have hcast : (1 / 2 : ℂ) * (1 - ↑(stateEnergy pauliX (v i)) * ↑(stateEnergy pauliX (v j)) -
      ↑(stateEnergy pauliY (v i)) * ↑(stateEnergy pauliY (v j)) -
      ↑(stateEnergy pauliZ (v i)) * ↑(stateEnergy pauliZ (v j))) =
      (((1 - (stateEnergy pauliX (v i) * stateEnergy pauliX (v j) +
        stateEnergy pauliY (v i) * stateEnergy pauliY (v j) +
        stateEnergy pauliZ (v i) * stateEnergy pauliZ (v j))) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  change ((1 / 2 : ℂ) * (1 - ↑(stateEnergy pauliX (v i)) * ↑(stateEnergy pauliX (v j)) -
      ↑(stateEnergy pauliY (v i)) * ↑(stateEnergy pauliY (v j)) -
      ↑(stateEnergy pauliZ (v i)) * ↑(stateEnergy pauliZ (v j)))).re = _
  rw [hcast, Complex.ofReal_re]
  simp only [Complex.ofReal_re]

/-- Canonical unit single-qubit ket `|v⟩` realizing a unit Bloch vector `v ∈ S²`. -/
noncomputable def ketOfBloch (v : Fin 3 → ℝ) : EuclideanSpace ℂ (Fin 2) :=
  if v 2 = -1 then
    Cslib.Quantum.ket (1 : Fin 2)
  else
    WithLp.toLp 2 ![((Real.sqrt ((1 + v 2) / 2) : ℝ) : ℂ),
      ((v 0 : ℂ) + (v 1 : ℂ) * I) / ((Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ)]

theorem norm_ketOfBloch {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) : ‖ketOfBloch v‖ = 1 := by
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  unfold ketOfBloch
  split_ifs with h
  · exact Cslib.Quantum.norm_ket 1
  · have hpos : 0 < 1 + v 2 := by
      have : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hge : -1 ≤ v 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro heq; exact h (by linarith))
    have hsq : ‖WithLp.toLp 2 ![((Real.sqrt ((1 + v 2) / 2) : ℝ) : ℂ),
        ((v 0 : ℂ) + (v 1 : ℂ) * I) / ((Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ)]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        div_pow, Real.sq_sqrt (show 0 ≤ (1 + v 2) / 2 by linarith),
        Real.sq_sqrt (show 0 ≤ 2 * (1 + v 2) by linarith)]
      have hnum : ‖(v 0 : ℂ) + (v 1 : ℂ) * I‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      rw [hnum]
      field_simp [ne_of_gt hpos]
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![((Real.sqrt ((1 + v 2) / 2) : ℝ) : ℂ),
      ((v 0 : ℂ) + (v 1 : ℂ) * I) / ((Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ)])]

theorem blochVec_ketOfBloch {v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) :
    blochVec (ketOfBloch v) = v := by
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hv
  unfold ketOfBloch
  split_ifs with h
  · have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext a
    fin_cases a <;>
      simp [blochVec, stateEnergy, Cslib.Quantum.ket_apply, pauliX, pauliY, pauliZ,
        TauCeti.pauli_apply, mulVec, dotProduct, h, h0, h1]
  · have hpos : 0 < 1 + v 2 := by
      have : v 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hge : -1 ≤ v 2 := by nlinarith
      exact lt_of_le_of_ne (by linarith) (by intro heq; exact h (by linarith))
    let c0 : ℝ := Real.sqrt ((1 + v 2) / 2)
    let s : ℝ := Real.sqrt (2 * (1 + v 2))
    have hs1 : c0 * s = 1 + v 2 := by
      dsimp only [c0, s]
      rw [← Real.sqrt_mul (by linarith)]
      have : (1 + v 2) / 2 * (2 * (1 + v 2)) = (1 + v 2) ^ 2 := by ring
      rw [this, Real.sqrt_sq (by linarith)]
    have hs2 : s ^ 2 = 2 * (1 + v 2) := Real.sq_sqrt (by linarith)
    have hs3 : c0 ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt (by linarith)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have h2c : 2 * c0 = s := by
      have hsq : (2 * c0) ^ 2 = s ^ 2 := by nlinarith [hs2, hs3]
      nlinarith [Real.sqrt_nonneg ((1 + v 2) / 2), hspos]
    let z : ℂ := ((v 0 / s : ℝ) : ℂ) + ((v 1 / s : ℝ) : ℂ) * I
    have hz_eq : ((v 0 : ℂ) + (v 1 : ℂ) * I) / (s : ℂ) = z := by
      simp only [z, add_div, mul_div_right_comm]
      push_cast; rfl
    have hket : WithLp.toLp 2 ![((Real.sqrt ((1 + v 2) / 2) : ℝ) : ℂ),
        ((v 0 : ℂ) + (v 1 : ℂ) * I) / ((Real.sqrt (2 * (1 + v 2)) : ℝ) : ℂ)] =
        WithLp.toLp 2 ![(c0 : ℂ), z] := by
      ext i; fin_cases i
      · rfl
      · simpa [c0, s] using hz_eq
    rw [hket]
    have h0' : blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 0 =
        stateEnergy pauliX (WithLp.toLp 2 ![(c0 : ℂ), z]) := rfl
    have h1' : blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 1 =
        stateEnergy pauliY (WithLp.toLp 2 ![(c0 : ℂ), z]) := rfl
    have h2' : blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 2 =
        stateEnergy pauliZ (WithLp.toLp 2 ![(c0 : ℂ), z]) := rfl
    ext a
    fin_cases a
    · change blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 0 = v 0
      rw [h0']
      have : stateEnergy pauliX (WithLp.toLp 2 ![(c0 : ℂ), z]) = 2 * c0 * (v 0 / s) := by
        simp [stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliX_apply, z]; ring
      rw [this]
      field_simp [ne_of_gt hspos]
      nlinarith [h2c]
    · change blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 1 = v 1
      rw [h1']
      have : stateEnergy pauliY (WithLp.toLp 2 ![(c0 : ℂ), z]) = 2 * c0 * (v 1 / s) := by
        simp [stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliY_apply, z]; ring
      rw [this]
      field_simp [ne_of_gt hspos]
      nlinarith [h2c]
    · change blochVec (WithLp.toLp 2 ![(c0 : ℂ), z]) 2 = v 2
      rw [h2']
      have : stateEnergy pauliZ (WithLp.toLp 2 ![(c0 : ℂ), z]) =
          c0 ^ 2 - ((v 0 / s) ^ 2 + (v 1 / s) ^ 2) := by
        simp [stateEnergy, mulVec, dotProduct, Fin.sum_univ_two, pauliZ_apply, z]; ring
      rw [this]
      field_simp [ne_of_gt hspos]
      nlinarith [hs2, hs3, hvsq]

end Papers.arxiv_2209_02589
