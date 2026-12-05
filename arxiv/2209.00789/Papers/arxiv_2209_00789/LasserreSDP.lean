module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00789.Pauli

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Quantum Lasserre Hierarchy, Vector SDP `(S)`, and Monogamy of Entanglement

This module formalizes Definitions 4–5 and Lemmas 1–4 of Eunou Lee,
*"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`,
`main.tex:132-379`, Appendix A.1 `main.tex:592-625`):

* Definition 4 (`eq:lasserre`): the level-`k` quantum Lasserre SDP `L_k(G)`.
* Lemma 1 (`lem:q_lasserre`): `L_k(G)` is a relaxation of Quantum Max Cut for all `k ≥ 1`.
* Definition 5 (`eq:sdp`): the vector-form level-2 SDP `(S)` and its optimum `OPT_SDP`.
* Lemma 2 (`main.tex:229-260`): SDP `(S)` is a relaxation of `L_2(G)` (in dimension
  `sdpDim V = 1 + 3|V| + 3|V|(|V|-1)/2 = O(|V|²)`) and achieves its optimum `OPT_SDP ≥ OPT`.
* Lemma 3 (`lem:properties_of_sdp_sol`): geometric sphere and inner-product identities for
  `v_{ij} = v_{ij,1} + v_{ij,2} + v_{ij,3}`.
* Lemma 4 (`lem:monogamy`): monogamy of entanglement on stars for feasible SDP solutions.

## Main definitions

* `Papers.arxiv_2209_00789.LasserreFeasible`: feasibility constraints of `L_k(G)`.
* `Papers.arxiv_2209_00789.lasserreObjective`: objective value of `L_k(G)`.
* `Papers.arxiv_2209_00789.SdpSolution`, `Papers.arxiv_2209_00789.IsSdpFeasible`:
  vector SDP `(S)` variables and feasibility constraints.
* `Papers.arxiv_2209_00789.sdpEdgeVec`, `Papers.arxiv_2209_00789.sdpObjective`,
  `Papers.arxiv_2209_00789.sdpOpt`: edge vector `v_{ij}`, objective, and optimal value `OPT_SDP`.

## Main results

* `Papers.arxiv_2209_00789.lemma_q_lasserre`: Lemma 1 (`L_k(G)` relaxes Quantum Max Cut).
* `Papers.arxiv_2209_00789.sdp_relaxation_of_lasserre2`: Lemma 2 (SDP `(S)` relaxes `L_2(G)`).
* `Papers.arxiv_2209_00789.exists_optimal_sdpSolution` and
  `Papers.arxiv_2209_00789.qmcOpt_le_sdpOpt`: existence of an optimal SDP solution with
  `OPT_SDP ≥ OPT`.
* `Papers.arxiv_2209_00789.sdpEdgeVec_norm_sq`,
  `Papers.arxiv_2209_00789.v0_add_sdpEdgeVec_norm_sq`,
  `Papers.arxiv_2209_00789.inner_sdpEdgeVec_adj`: Lemma 3.
* `Papers.arxiv_2209_00789.monogamy_of_entanglement`: Lemma 4.
-/

public section

namespace Papers.arxiv_2209_00789

open Complex Matrix
open scoped InnerProductSpace

/-! ### Level-`k` Quantum Lasserre SDP (Definition 4 and Lemma 1) -/

/-- Feasibility predicate for the level-`k` quantum Lasserre SDP `L_k(G)`
(Definition 4, `main.tex:132-147`). -/
structure LasserreFeasible (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ)
    (M : Matrix (PauliString V k) (PauliString V k) ℝ) : Prop where
  /-- The moment matrix `M` is real symmetric positive semidefinite (`M ⪰ 0`). -/
  posSemidef : M.PosSemidef
  /-- Diagonal normalization: `M(Φ, Φ) = 1` for all `Φ ∈ 𝒫_n(k)`. -/
  diag_one : ∀ Φ : PauliString V k, M Φ Φ = 1
  /-- Anticommuting Pauli strings have zero moment entry: `ΦΨ + ΨΦ = 0 → M(Φ, Ψ) = 0`. -/
  anticomm_zero : ∀ Φ Ψ : PauliString V k,
    pauliStringOp Φ.val * pauliStringOp Ψ.val + pauliStringOp Ψ.val * pauliStringOp Φ.val = 0 →
      M Φ Ψ = 0
  /-- Equal products yield equal entries: `Φ₁Ψ₁ = Φ₂Ψ₂ → M(Φ₁, Ψ₁) = M(Φ₂, Ψ₂)`. -/
  prod_eq : ∀ Φ₁ Ψ₁ Φ₂ Ψ₂ : PauliString V k,
    pauliStringOp Φ₁.val * pauliStringOp Ψ₁.val = pauliStringOp Φ₂.val * pauliStringOp Ψ₂.val →
      M Φ₁ Ψ₁ = M Φ₂ Ψ₂
  /-- Negated products yield negated entries: `Φ₁Ψ₁ = -Φ₂Ψ₂ → M(Φ₁, Ψ₁) = -M(Φ₂, Ψ₂)`. -/
  prod_neg : ∀ Φ₁ Ψ₁ Φ₂ Ψ₂ : PauliString V k,
    pauliStringOp Φ₁.val * pauliStringOp Ψ₁.val = -(pauliStringOp Φ₂.val * pauliStringOp Ψ₂.val) →
      M Φ₁ Ψ₁ = -M Φ₂ Ψ₂

section Lasserre

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetrized edge contribution in `L_k(G)` for any `k ≥ 1`, using single-qubit Pauli indices
`X_i, Y_i, Z_i ∈ 𝒫_n(k)`. For any feasible `M` with `k ≥ 2`, this equals
`(1/4) * (M(I, I) - M(X_i X_j, I) - M(Y_i Y_j, I) - M(Z_i Z_j, I))`. -/
noncomputable def lasserreEdgeValSym2 {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (PauliString V k) (PauliString V k) ℝ) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun i j ↦
    (1 / 4 : ℝ) * (M (pauliStringI k) (pauliStringI k)
      - (M (pauliStringSingle hk i .X) (pauliStringSingle hk j .X)
        + M (pauliStringSingle hk j .X) (pauliStringSingle hk i .X)) / 2
      - (M (pauliStringSingle hk i .Y) (pauliStringSingle hk j .Y)
        + M (pauliStringSingle hk j .Y) (pauliStringSingle hk i .Y)) / 2
      - (M (pauliStringSingle hk i .Z) (pauliStringSingle hk j .Z)
        + M (pauliStringSingle hk j .Z) (pauliStringSingle hk i .Z)) / 2),
    fun i j ↦ by ring⟩ e

/-- Objective function of the level-`k` quantum Lasserre SDP `L_k(G)`
(Definition 4, `main.tex:135-137`, correcting the `M(Z_i Z_j, I)` typo to `M(Y_i Y_j, I)`). -/
noncomputable def lasserreObjective (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (M : Matrix (PauliString V k) (PauliString V k) ℝ) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * lasserreEdgeValSym2 hk M e

/-- For any feasible `M` of `L_k(G)` with `k ≥ 2`, the edge contribution in `lasserreObjective`
equals `(1/4) * (M(I, I) - M(X_i X_j, I) - M(Y_i Y_j, I) - M(Z_i Z_j, I))`. -/
theorem lasserreEdgeValSym2_eq_pair_form {k : ℕ} (hk : 2 ≤ k)
    {M : Matrix (PauliString V k) (PauliString V k) ℝ} (hM : LasserreFeasible V k M)
    {i j : V} (hij : i ≠ j) :
    lasserreEdgeValSym2 (le_trans (by decide) hk) M s(i, j) =
      (1 / 4 : ℝ) * (M (pauliStringI k) (pauliStringI k)
        - M (pauliStringPair hk i j .X .X) (pauliStringI k)
        - M (pauliStringPair hk i j .Y .Y) (pauliStringI k)
        - M (pauliStringPair hk i j .Z .Z) (pauliStringI k)) := by
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  have hsymm : ∀ Φ Ψ, M Φ Ψ = M Ψ Φ := fun Φ Ψ ↦ by
    have h := congrArg (fun A : Matrix _ _ ℝ ↦ A Ψ Φ) hM.posSemidef.isHermitian.eq
    simpa [Matrix.conjTranspose_apply] using h
  have hpair (P : PauliType) :
      M (pauliStringSingle hk1 i P) (pauliStringSingle hk1 j P) =
        M (pauliStringPair hk i j P P) (pauliStringI k) := by
    apply hM.prod_eq
    simp [pauliStringOp_pauliStringPair hk hij]
  simp only [lasserreEdgeValSym2, Sym2.lift_mk]
  rw [hsymm (pauliStringSingle hk1 j .X), hsymm (pauliStringSingle hk1 j .Y),
      hsymm (pauliStringSingle hk1 j .Z), hpair .X, hpair .Y, hpair .Z]
  ring

/-- The moment matrix `M(Φ, Ψ) = Re ⟨φ | Ψ Φ | φ⟩` induced by an `n`-qubit quantum state `φ`
(Appendix A.1, `main.tex:594-597`). -/
noncomputable def lasserreMomentMatrix (k : ℕ) (φ : EuclideanSpace ℂ (V → Bool)) :
    Matrix (PauliString V k) (PauliString V k) ℝ :=
  Matrix.of fun Φ Ψ ↦
    Complex.re ⟪φ, Matrix.toEuclideanLin (pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ

/-- Helper: `Re ⟨φ | Ψ Φ | φ⟩ = Re ⟨φ | Φ Ψ | φ⟩` because Pauli strings are Hermitian. -/
private theorem re_inner_pauli_comm (φ : EuclideanSpace ℂ (V → Bool)) (p q : V → PauliType) :
    Complex.re ⟪φ, Matrix.toEuclideanLin (pauliStringOp q * pauliStringOp p) φ⟫_ℂ =
      Complex.re ⟪φ, Matrix.toEuclideanLin (pauliStringOp p * pauliStringOp q) φ⟫_ℂ := by
  have hconj :
      star ⟪φ, Matrix.toEuclideanLin (pauliStringOp q * pauliStringOp p) φ⟫_ℂ =
        ⟪φ, Matrix.toEuclideanLin (pauliStringOp p * pauliStringOp q) φ⟫_ℂ := by
    calc star ⟪φ, Matrix.toEuclideanLin (pauliStringOp q * pauliStringOp p) φ⟫_ℂ
        = ⟪Matrix.toEuclideanLin (pauliStringOp q * pauliStringOp p) φ, φ⟫_ℂ :=
            inner_conj_symm _ _
      _ = ⟪φ, Matrix.toEuclideanLin (pauliStringOp q * pauliStringOp p)ᴴ φ⟫_ℂ := by
            rw [← Matrix.toEuclideanCLM_apply, ← ContinuousLinearMap.adjoint_inner_right,
                Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply]
      _ = ⟪φ, Matrix.toEuclideanLin (pauliStringOp p * pauliStringOp q) φ⟫_ℂ := by
            rw [Matrix.conjTranspose_mul, (pauliStringOp_isHermitian p).eq,
                (pauliStringOp_isHermitian q).eq]
  have hre := congrArg Complex.re hconj
  simpa only [Complex.star_def, Complex.conj_re] using hre

/-- The moment matrix of any unit `n`-qubit state `φ` satisfies all constraints of `L_k(G)`
(Appendix A.1, `main.tex:599-617`). -/
theorem lasserreMomentMatrix_feasible (k : ℕ) {φ : EuclideanSpace ℂ (V → Bool)}
    (hφ : ‖φ‖ = 1) : LasserreFeasible V k (lasserreMomentMatrix k φ) := by
  have hsymm : (lasserreMomentMatrix k φ).IsHermitian := by
    ext Φ Ψ
    simp only [Matrix.conjTranspose_apply, star_trivial, lasserreMomentMatrix, Matrix.of_apply]
    exact (re_inner_pauli_comm φ Φ.val Ψ.val).symm
  have hone (x : EuclideanSpace ℂ (V → Bool)) :
      Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ) x = x := by
    ext i
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    simp [Matrix.one_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun v ↦ ?_⟩
    let Φ' : Matrix (V → Bool) (V → Bool) ℂ :=
      ∑ Φ : PauliString V k, (v Φ : ℂ) • pauliStringOp Φ.val
    have hΦ'_herm : Φ'.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun Φ _ ↦ ?_
      rw [Matrix.conjTranspose_smul, (pauliStringOp_isHermitian Φ.val).eq]
      simp
    have hquad :
        star v ⬝ᵥ (lasserreMomentMatrix k φ *ᵥ v) =
          ‖Matrix.toEuclideanLin Φ' φ‖ ^ 2 := by
      have hinner :
          ⟪Matrix.toEuclideanLin Φ' φ, Matrix.toEuclideanLin Φ' φ⟫_ℂ =
            ∑ Φ : PauliString V k, ∑ Ψ : PauliString V k,
              (v Φ : ℂ) * (v Ψ : ℂ) *
                ⟪φ, Matrix.toEuclideanLin (pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ := by
        have hadj : ⟪Matrix.toEuclideanLin Φ' φ, Matrix.toEuclideanLin Φ' φ⟫_ℂ =
            ⟪φ, Matrix.toEuclideanLin (Φ' * Φ') φ⟫_ℂ := by
          have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin Φ' (1 : Matrix _ _ ℂ) φ
          rw [hone, mul_one, hΦ'_herm.eq] at h1
          exact h1
        rw [hadj]
        have hmul : Φ' * Φ' =
            ∑ Φ : PauliString V k, ∑ Ψ : PauliString V k,
              ((v Φ : ℂ) * (v Ψ : ℂ)) • (pauliStringOp Ψ.val * pauliStringOp Φ.val) := by
          dsimp [Φ']
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Φ _ ↦ Finset.sum_congr rfl fun Ψ _ ↦ ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          ext x y
          simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
          ring
        rw [hmul]
        simp only [map_sum, LinearMap.sum_apply, inner_sum, map_smul, LinearMap.smul_apply,
          inner_smul_right]
      have hre : ‖Matrix.toEuclideanLin Φ' φ‖ ^ 2 =
          (∑ Φ : PauliString V k, ∑ Ψ : PauliString V k,
            (v Φ : ℂ) * (v Ψ : ℂ) *
              ⟪φ, Matrix.toEuclideanLin (pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ).re := by
        rw [← hinner, inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [hre]
      simp only [dotProduct, Matrix.mulVec, star_trivial, lasserreMomentMatrix, Matrix.of_apply,
        Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun Φ _ ↦ Finset.sum_congr rfl fun Ψ _ ↦ ?_
      have hcast :
          ((v Φ : ℂ) * (v Ψ : ℂ) *
              ⟪φ, Matrix.toEuclideanLin (pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ).re =
            v Φ * (Complex.re
              ⟪φ, Matrix.toEuclideanLin (pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ *
                v Ψ) := by
        have hmul_c : (v Φ : ℂ) * (v Ψ : ℂ) = ((v Φ * v Ψ : ℝ) : ℂ) := by push_cast; ring
        rw [hmul_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        ring
      exact hcast.symm
    rw [hquad]
    exact sq_nonneg _
  · intro Φ
    simp only [lasserreMomentMatrix, Matrix.of_apply, pauliStringOp_mul_self, hone,
      inner_self_eq_norm_sq_to_K, hφ]
    norm_num
  · intro Φ Ψ hanti
    simp only [lasserreMomentMatrix, Matrix.of_apply]
    have hsum :
        Complex.re ⟪φ, Matrix.toEuclideanLin
            (pauliStringOp Φ.val * pauliStringOp Ψ.val +
              pauliStringOp Ψ.val * pauliStringOp Φ.val) φ⟫_ℂ = 0 := by
      rw [hanti, map_zero, LinearMap.zero_apply, inner_zero_right, Complex.zero_re]
    rw [map_add, LinearMap.add_apply, inner_add_right, Complex.add_re,
        ← re_inner_pauli_comm φ Φ.val Ψ.val] at hsum
    linarith
  · intro Φ₁ Ψ₁ Φ₂ Ψ₂ heq
    simp only [lasserreMomentMatrix, Matrix.of_apply]
    rw [re_inner_pauli_comm φ Φ₁.val Ψ₁.val, re_inner_pauli_comm φ Φ₂.val Ψ₂.val, heq]
  · intro Φ₁ Ψ₁ Φ₂ Ψ₂ hneg
    simp only [lasserreMomentMatrix, Matrix.of_apply]
    rw [re_inner_pauli_comm φ Φ₁.val Ψ₁.val, re_inner_pauli_comm φ Φ₂.val Ψ₂.val, hneg,
        map_neg, LinearMap.neg_apply, inner_neg_right, Complex.neg_re]

/-- The objective value of the state moment matrix in `L_k(G)` equals the Quantum Max Cut energy
`⟨φ | H | φ⟩` (Appendix A.1, `main.tex:618-624`). -/
theorem lasserreObjective_momentMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : 1 ≤ k) (φ : EuclideanSpace ℂ (V → Bool)) :
    lasserreObjective G w hk (lasserreMomentMatrix k φ) =
      stateEnergy (qmcHamiltonian G w) φ := by
  rw [lasserreObjective, stateEnergy_qmcHamiltonian]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  congr 1
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp he)
    rw [qmcEdgeTermSym2_mk hij]
    simp only [lasserreEdgeValSym2, Sym2.lift_mk, lasserreMomentMatrix, Matrix.of_apply,
      pauliStringOp_pauliStringI, pauliStringOp_pauliStringSingle, mul_one]
    have hcomm (P : PauliType) :
        pauliAt j P * pauliAt i P = pauliAt i P * pauliAt j P :=
      (pauliAt_commute_of_ne hij.symm P P).eq
    rw [hcomm .X, hcomm .Y, hcomm .Z, stateEnergy_qmcEdgeTerm]
    ring

/-- **Lemma 1** (`lem:q_lasserre`, `main.tex:149-156`): The level-`k` quantum Lasserre SDP
`L_k(G)` is a relaxation of Quantum Max Cut for any `k ≥ 1`. -/
theorem lemma_q_lasserre (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : 1 ≤ k) (φ : EuclideanSpace ℂ (V → Bool)) (hφ : ‖φ‖ = 1) :
    ∃ M : Matrix (PauliString V k) (PauliString V k) ℝ,
      LasserreFeasible V k M ∧
      stateEnergy (qmcHamiltonian G w) φ ≤ lasserreObjective G w hk M :=
  ⟨lasserreMomentMatrix k φ, lasserreMomentMatrix_feasible k hφ,
    (lasserreObjective_momentMatrix_eq G w hk φ).ge⟩

/-- Corollary of Lemma 1: there is a feasible `L_k(G)` matrix with objective at least `OPT`. -/
theorem exists_lasserre_ge_qmcOpt (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : Matrix (PauliString V k) (PauliString V k) ℝ,
      LasserreFeasible V k M ∧ qmcOpt G w ≤ lasserreObjective G w hk M := by
  obtain ⟨φ, hφ, heq⟩ := exists_unit_state_stateEnergy_eq_qmcOpt G w
  obtain ⟨M, hM, hle⟩ := lemma_q_lasserre G w hk φ hφ
  exact ⟨M, hM, heq ▸ hle⟩

/-- **Counterexample to the repeated-`Z_i Z_j` typo in Definition 4** (`main.tex:136, 622`,
`## Formalization Notes`): on `Fin 2` with `|00⟩` and its feasible level-2 moment matrix `M`,
the literal displayed term `(1/4)(M(I,I) - M(X_0 X_1,I) - M(Z_0 Z_1,I) - M(Z_0 Z_1,I))` evaluates
to `-1/4`, strictly below `⟨00 | H_{01} | 00⟩ = 0` (violating `main.tex:622`). -/
theorem lasserre_repeated_ZZ_counterexample :
    ∃ (φ : EuclideanSpace ℂ (Fin 2 → Bool))
      (M : Matrix (PauliString (Fin 2) 2) (PauliString (Fin 2) 2) ℝ),
      ‖φ‖ = 1 ∧
      LasserreFeasible (Fin 2) 2 M ∧
      (1 / 4 : ℝ) *
        (M (pauliStringI 2) (pauliStringI 2) -
         M (pauliStringPair (k := 2) (by decide) 0 1 .X .X) (pauliStringI 2) -
         M (pauliStringPair (k := 2) (by decide) 0 1 .Z .Z) (pauliStringI 2) -
         M (pauliStringPair (k := 2) (by decide) 0 1 .Z .Z) (pauliStringI 2)) <
        stateEnergy (qmcEdgeTerm (0 : Fin 2) 1) φ := by
  let z0 : Fin 2 → Bool := fun _ ↦ false
  let φ : EuclideanSpace ℂ (Fin 2 → Bool) := Cslib.Quantum.ket z0
  have hφ : ‖φ‖ = 1 := Cslib.Quantum.norm_ket z0
  refine ⟨φ, lasserreMomentMatrix 2 φ, hφ, lasserreMomentMatrix_feasible 2 hφ, ?_⟩
  have hdiag (Q : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
      ⟪φ, Matrix.toEuclideanLin Q φ⟫_ℂ = Q z0 z0 := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simp [φ, dotProduct, Matrix.mulVec, Cslib.Quantum.ket_apply]
  have hpair (P : PauliType) :
      ((pauliAt (0 : Fin 2) P * pauliAt 1 P : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z0 z0) =
        pauliMatrix P false false * pauliMatrix P false false := by
    rw [pauliAt_mul_pauliAt_of_ne (by decide : (0 : Fin 2) ≠ 1), pauliStringOp_apply,
        Fin.prod_univ_two]
    simp [z0]
  have h1 : (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) z0 z0 = 1 := by simp
  have hX : ((pauliAt (0 : Fin 2) .X * pauliAt 1 .X : Matrix _ _ ℂ) z0 z0) = 0 := by
    rw [hpair]; simp
  have hY : ((pauliAt (0 : Fin 2) .Y * pauliAt 1 .Y : Matrix _ _ ℂ) z0 z0) = 0 := by
    rw [hpair]; simp
  have hZ : ((pauliAt (0 : Fin 2) .Z * pauliAt 1 .Z : Matrix _ _ ℂ) z0 z0) = 1 := by
    rw [hpair]; simp
  have hM_pair (P : PauliType) :
      lasserreMomentMatrix 2 φ (pauliStringPair (k := 2) (by decide) 0 1 P P) (pauliStringI 2) =
        Complex.re ((pauliAt (0 : Fin 2) P * pauliAt 1 P : Matrix _ _ ℂ) z0 z0) := by
    simp only [lasserreMomentMatrix, Matrix.of_apply, pauliStringOp_pauliStringI, one_mul,
      pauliStringOp_pauliStringPair (k := 2) (by decide) (by decide : (0 : Fin 2) ≠ 1), hdiag]
  have hM_I : lasserreMomentMatrix 2 φ (pauliStringI 2) (pauliStringI 2) = 1 := by
    simp [lasserreMomentMatrix, hφ]
  rw [hM_I, hM_pair .X, hM_pair .Z, stateEnergy_qmcEdgeTerm, hdiag, hdiag, hdiag, hdiag,
      h1, hX, hY, hZ]
  norm_num

end Lasserre

/-! ### Vector SDP `(S)` (Definition 5 and Lemma 2) -/

/-- Variable assignment `(v₀, (v_{i,a}), (v_{ij,a}))` in `ℝ^N` for the vector SDP `(S)`
(Definition 5, `main.tex:205-226`). Pair vectors `v_{ij,a}` are indexed by unordered pairs
`Sym2 V` so that `v_{ij,a} = v_{ji,a}`. -/
@[ext]
structure SdpSolution (V : Type*) (N : ℕ) where
  /-- Unit reference vector `v₀ ∈ ℝ^N`. -/
  v0 : EuclideanSpace ℝ (Fin N)
  /-- Single-site vectors `v_{i,a} ∈ ℝ^N` for `i ∈ V`, `a ∈ {0, 1, 2}` (`X, Y, Z`). -/
  vVert : V → Fin 3 → EuclideanSpace ℝ (Fin N)
  /-- Pair vectors `v_{ij,a} ∈ ℝ^N` for unordered pairs `{i, j}` and `a ∈ {0, 1, 2}`. -/
  vEdge : Sym2 V → Fin 3 → EuclideanSpace ℝ (Fin N)

/-- Feasibility constraints of the vector SDP `(S)` (Definition 5, `main.tex:211-223`). -/
structure IsSdpFeasible {V : Type*} {N : ℕ} (sol : SdpSolution V N) : Prop where
  /-- `‖v₀‖ = 1` (`main.tex:211`). -/
  norm_v0 : ‖sol.v0‖ = 1
  /-- `‖v_{i,a}‖ = 1` for all `i ∈ V, a ∈ Fin 3` (`main.tex:212`). -/
  norm_vVert : ∀ (i : V) (a : Fin 3), ‖sol.vVert i a‖ = 1
  /-- `v_{i,a} · v_{i,b} = 0` for all `i ∈ V` and distinct `a, b ∈ Fin 3` (`main.tex:213`). -/
  inner_vVert_ortho : ∀ (i : V) {a b : Fin 3}, a ≠ b → ⟪sol.vVert i a, sol.vVert i b⟫_ℝ = 0
  /-- `‖v_{ij,a}‖ = 1` for all distinct `i, j ∈ V` and `a ∈ Fin 3` (`main.tex:214`). -/
  norm_vEdge : ∀ {i j : V}, i ≠ j → ∀ a : Fin 3, ‖sol.vEdge s(i, j) a‖ = 1
  /-- `v_{i,a} · v_{j,a} = v_{ij,a} · v₀` for distinct `i, j ∈ V` (`main.tex:215`). -/
  inner_vVert_eq : ∀ {i j : V}, i ≠ j → ∀ a : Fin 3,
    ⟪sol.vVert i a, sol.vVert j a⟫_ℝ = ⟪sol.vEdge s(i, j) a, sol.v0⟫_ℝ
  /-- `v_{ij,a} · v_{jk,a} = v_{ik,a} · v₀` for distinct `i, j, k ∈ V` (`main.tex:216`). -/
  inner_vEdge_adj_same : ∀ {i j k : V}, i ≠ j → j ≠ k → i ≠ k → ∀ a : Fin 3,
    ⟪sol.vEdge s(i, j) a, sol.vEdge s(j, k) a⟫_ℝ = ⟪sol.vEdge s(i, k) a, sol.v0⟫_ℝ
  /-- `v_{ij,a} · v_{jk,b} = 0` for distinct `i, j, k ∈ V` and `a ≠ b` (`main.tex:217`). -/
  inner_vEdge_adj_ne : ∀ {i j k : V}, i ≠ j → j ≠ k → i ≠ k → ∀ {a b : Fin 3}, a ≠ b →
    ⟪sol.vEdge s(i, j) a, sol.vEdge s(j, k) b⟫_ℝ = 0
  /-- `v_{ij,a} · v_{ij,b} = -v_{ij,c} · v₀` for distinct `i, j` and distinct `a, b, c`
  (`main.tex:218`). -/
  inner_vEdge_same_ne : ∀ {i j : V}, i ≠ j → ∀ {a b c : Fin 3},
    a ≠ b → a ≠ c → b ≠ c →
    ⟪sol.vEdge s(i, j) a, sol.vEdge s(i, j) b⟫_ℝ = -⟪sol.vEdge s(i, j) c, sol.v0⟫_ℝ

section SdpBasics

variable {V : Type*} {N : ℕ}

/-- The combined edge vector `v_{ij} := v_{ij,1} + v_{ij,2} + v_{ij,3}`
(Lemma 3, `eq:def_vij`, `main.tex:268`). -/
def sdpEdgeVec (sol : SdpSolution V N) (e : Sym2 V) : EuclideanSpace ℝ (Fin N) :=
  sol.vEdge e 0 + sol.vEdge e 1 + sol.vEdge e 2

/-- Inner product of the combined edge vector `v_{ij}` with any vector `x`. -/
theorem inner_sdpEdgeVec_left (sol : SdpSolution V N) (e : Sym2 V)
    (x : EuclideanSpace ℝ (Fin N)) :
    ⟪sdpEdgeVec sol e, x⟫_ℝ =
      ⟪sol.vEdge e 0, x⟫_ℝ + ⟪sol.vEdge e 1, x⟫_ℝ + ⟪sol.vEdge e 2, x⟫_ℝ := by
  simp only [sdpEdgeVec, inner_add_left]

/-- The SDP objective contribution `(1/4) * (v₀ - v_{ij}) · v₀` on an edge `e`. -/
noncomputable def sdpEdgeContrib (sol : SdpSolution V N) (e : Sym2 V) : ℝ :=
  (1 / 4 : ℝ) * ⟪sol.v0 - sdpEdgeVec sol e, sol.v0⟫_ℝ

/-- Clearing the `1/4` factor in `sdpEdgeContrib`: `4 * sdpEdgeContrib sol e = (v₀ - v_e) · v₀`. -/
theorem four_mul_sdpEdgeContrib (sol : SdpSolution V N) (e : Sym2 V) :
    4 * sdpEdgeContrib sol e = ⟪sol.v0 - sdpEdgeVec sol e, sol.v0⟫_ℝ := by
  unfold sdpEdgeContrib
  ring

/-- Objective function of SDP `(S)` (`eq:sdp`, `main.tex:209`):
`∑_{(i,j) ∈ E} (1/4) * w_{ij} * (v₀ - v_{ij,1} - v_{ij,2} - v_{ij,3}) · v₀`. -/
noncomputable def sdpObjective [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (sol : SdpSolution V N) : ℝ :=
  ∑ e ∈ G.edgeFinset, w e * sdpEdgeContrib sol e

/-- Edgewise monotonicity for a scalar multiple of the SDP objective. -/
theorem mul_sdpObjective_le_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (sol : SdpSolution V N) (c : ℝ) (f : Sym2 V → ℝ)
    (h : ∀ e ∈ G.edgeFinset, c * (w e * sdpEdgeContrib sol e) ≤ f e) :
    c * sdpObjective G w sol ≤ ∑ e ∈ G.edgeFinset, f e := by
  unfold sdpObjective
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

/-- Any feasible solution of SDP `(S)` lives in a positive-dimensional space `N ≥ 1`
(because `‖v₀‖ = 1`). -/
theorem IsSdpFeasible.neZero_dim {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) : NeZero N := by
  refine ⟨fun h0 ↦ ?_⟩
  subst h0
  have hv : sol.v0 = 0 := Subsingleton.elim _ _
  have h1 := hsol.norm_v0
  rw [hv, norm_zero] at h1
  norm_num at h1

/-! ### Useful Properties of SDP Solutions (Lemma 3) -/

/-- **Lemma 3 (eq. `eq:sdp_property_1`)** (`main.tex:272`):
`‖v_{ij}‖² = 3 - 2 (v_{ij} · v₀)` for distinct `i, j ∈ V`. -/
theorem sdpEdgeVec_norm_sq {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    ‖sdpEdgeVec sol s(i, j)‖ ^ 2 = 3 - 2 * ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ := by
  have h00 : ⟪sol.vEdge s(i, j) 0, sol.vEdge s(i, j) 0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsol.norm_vEdge hij 0]; norm_num
  have h11 : ⟪sol.vEdge s(i, j) 1, sol.vEdge s(i, j) 1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsol.norm_vEdge hij 1]; norm_num
  have h22 : ⟪sol.vEdge s(i, j) 2, sol.vEdge s(i, j) 2⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsol.norm_vEdge hij 2]; norm_num
  have h01 : ⟪sol.vEdge s(i, j) 0, sol.vEdge s(i, j) 1⟫_ℝ = -⟪sol.vEdge s(i, j) 2, sol.v0⟫_ℝ :=
    hsol.inner_vEdge_same_ne hij (by decide) (by decide) (by decide)
  have h12 : ⟪sol.vEdge s(i, j) 1, sol.vEdge s(i, j) 2⟫_ℝ = -⟪sol.vEdge s(i, j) 0, sol.v0⟫_ℝ :=
    hsol.inner_vEdge_same_ne hij (by decide) (by decide) (by decide)
  have h20 : ⟪sol.vEdge s(i, j) 2, sol.vEdge s(i, j) 0⟫_ℝ = -⟪sol.vEdge s(i, j) 1, sol.v0⟫_ℝ :=
    hsol.inner_vEdge_same_ne hij (by decide) (by decide) (by decide)
  have h10 : ⟪sol.vEdge s(i, j) 1, sol.vEdge s(i, j) 0⟫_ℝ =
      ⟪sol.vEdge s(i, j) 0, sol.vEdge s(i, j) 1⟫_ℝ := real_inner_comm _ _
  have h21 : ⟪sol.vEdge s(i, j) 2, sol.vEdge s(i, j) 1⟫_ℝ =
      ⟪sol.vEdge s(i, j) 1, sol.vEdge s(i, j) 2⟫_ℝ := real_inner_comm _ _
  have h02 : ⟪sol.vEdge s(i, j) 0, sol.vEdge s(i, j) 2⟫_ℝ =
      ⟪sol.vEdge s(i, j) 2, sol.vEdge s(i, j) 0⟫_ℝ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, sdpEdgeVec]
  simp only [inner_add_left, inner_add_right, h00, h11, h22, h10, h21, h02, h01, h12, h20]
  ring

/-- **Lemma 3 (eq. `eq:sdp_property_2`)** (`main.tex:273`):
`‖v₀ + v_{ij}‖² = 4` for distinct `i, j ∈ V`. -/
theorem v0_add_sdpEdgeVec_norm_sq {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    ‖sol.v0 + sdpEdgeVec sol s(i, j)‖ ^ 2 = 4 := by
  have hv0 : ⟪sol.v0, sol.v0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsol.norm_v0]; norm_num
  have hsq : ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(i, j)⟫_ℝ =
      3 - 2 * ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sdpEdgeVec_norm_sq hsol hij
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, hv0, hsq, real_inner_comm sol.v0]
  ring

/-- `‖v₀ + v_{ij}‖ = 2` for distinct `i, j ∈ V`. -/
theorem v0_add_sdpEdgeVec_norm {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    ‖sol.v0 + sdpEdgeVec sol s(i, j)‖ = 2 := by
  have hsq := v0_add_sdpEdgeVec_norm_sq hsol hij
  have hnn : 0 ≤ ‖sol.v0 + sdpEdgeVec sol s(i, j)‖ := norm_nonneg _
  nlinarith

/-- **Lemma 3 (eq. `eq:sdp_property_3`)** (`main.tex:274`):
`v_{ij} · v_{jk} = v_{ik} · v₀` for distinct `i, j, k ∈ V`. -/
theorem inner_sdpEdgeVec_adj {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j k : V} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(j, k)⟫_ℝ = ⟪sdpEdgeVec sol s(i, k), sol.v0⟫_ℝ := by
  simp only [sdpEdgeVec, inner_add_left, inner_add_right,
    hsol.inner_vEdge_adj_same hij hjk hik,
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (0 : Fin 3) ≠ 1),
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (0 : Fin 3) ≠ 2),
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (1 : Fin 3) ≠ 0),
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (1 : Fin 3) ≠ 2),
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (2 : Fin 3) ≠ 0),
    hsol.inner_vEdge_adj_ne hij hjk hik (by decide : (2 : Fin 3) ≠ 1)]
  ring

/-- For distinct `i, j ∈ V`, `-3 ≤ v_{ij} · v₀ ≤ 1`. -/
theorem inner_sdpEdgeVec_v0_bounds {sol : SdpSolution V N} (hsol : IsSdpFeasible sol)
    {i j : V} (hij : i ≠ j) :
    -3 ≤ ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ ∧ ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ ≤ 1 := by
  have hcs := abs_real_inner_le_norm (sol.v0 + sdpEdgeVec sol s(i, j)) sol.v0
  rw [v0_add_sdpEdgeVec_norm hsol hij, hsol.norm_v0, mul_one, inner_add_left,
      real_inner_self_eq_norm_sq, hsol.norm_v0, one_pow, abs_le] at hcs
  constructor <;> linarith [hcs.1, hcs.2]

/-! ### Monogamy of Entanglement (Lemma 4) -/

/-- **Lemma 4 (Monogamy of entanglement)** (`lem:monogamy`, `ineq:monogamy`, `main.tex:308-379`):
for any feasible solution to SDP `(S)`, vertex `i`, and finite set `T` of vertices with `i ∉ T`,
`(1 / 4) * ∑_{j ∈ T} (v₀ - v_{ij}) · v₀ ≤ (|T| + 1) / 2`. -/
theorem monogamy_of_entanglement {sol : SdpSolution V N}
    (hsol : IsSdpFeasible sol) (i : V) (T : Finset V) (hi : i ∉ T) :
    (1 / 4 : ℝ) * ∑ j ∈ T, ⟪sol.v0 - sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ ≤
      ((T.card : ℝ) + 1) / 2 := by
  classical
  set S : ℝ := ∑ j ∈ T, ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ
  set d : ℝ := (T.card : ℝ)
  have h00 : ⟪sol.v0, sol.v0⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hsol.norm_v0]; norm_num
  have hsum_eq :
      ∑ j ∈ T, ⟪sol.v0 - sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ = d - S := by
    simp only [inner_sub_left, h00, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, d, S]
  rw [hsum_eq]
  -- Evaluate `‖(-S) • v₀ + ∑_{j ∈ T} v_{ij}‖² ≥ 0`.
  set w : EuclideanSpace ℝ (Fin N) := (-S) • sol.v0 + ∑ j ∈ T, sdpEdgeVec sol s(i, j)
  have hw_nonneg : 0 ≤ ⟪w, w⟫_ℝ := real_inner_self_nonneg
  have hcross_l : ⟪∑ j ∈ T, sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ = S := sum_inner T _ _
  have hcross_r : ⟪sol.v0, ∑ j ∈ T, sdpEdgeVec sol s(i, j)⟫_ℝ = S := by
    rw [real_inner_comm, hcross_l]
  have hdouble :
      ⟪∑ j ∈ T, sdpEdgeVec sol s(i, j), ∑ k ∈ T, sdpEdgeVec sol s(i, k)⟫_ℝ ≤
        3 * d - 2 * S + d * (d - 1) := by
    rw [sum_inner]
    simp_rw [inner_sum]
    have hsplit :
        ∑ j ∈ T, ∑ k ∈ T, ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(i, k)⟫_ℝ =
          ∑ j ∈ T, (‖sdpEdgeVec sol s(i, j)‖ ^ 2 +
            ∑ k ∈ T.erase j, ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(i, k)⟫_ℝ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [← Finset.add_sum_erase T _ hj, real_inner_self_eq_norm_sq]
    rw [hsplit, Finset.sum_add_distrib]
    have hdiag :
        ∑ j ∈ T, ‖sdpEdgeVec sol s(i, j)‖ ^ 2 = 3 * d - 2 * S := by
      have hterm : ∀ j ∈ T,
          ‖sdpEdgeVec sol s(i, j)‖ ^ 2 = 3 - 2 * ⟪sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ :=
        fun j hj ↦ sdpEdgeVec_norm_sq hsol (fun h ↦ hi (h ▸ hj))
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
      ring
    have hoff :
        ∑ j ∈ T, ∑ k ∈ T.erase j, ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(i, k)⟫_ℝ ≤
          d * (d - 1) := by
      calc ∑ j ∈ T, ∑ k ∈ T.erase j, ⟪sdpEdgeVec sol s(i, j), sdpEdgeVec sol s(i, k)⟫_ℝ
          ≤ ∑ j ∈ T, ∑ _k ∈ T.erase j, (1 : ℝ) := by
            refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hkT : k ∈ T := (Finset.mem_erase.mp hk).2
            have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
            have hik : i ≠ k := fun h ↦ hi (h ▸ hkT)
            have hsym : s(i, j) = s(j, i) := Sym2.eq_swap
            rw [hsym, inner_sdpEdgeVec_adj hsol hij.symm hik hkj.symm]
            exact (inner_sdpEdgeVec_v0_bounds hsol hkj.symm).2
        _ = ∑ j ∈ T, ((T.erase j).card : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ by simp
        _ = ∑ j ∈ T, (d - 1) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hpos : 1 ≤ T.card := Finset.card_pos.mpr ⟨j, hj⟩
            rw [Finset.card_erase_of_mem hj, Nat.cast_sub hpos, Nat.cast_one]
        _ = d * (d - 1) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  have hquad : 0 ≤ -S ^ 2 + 3 * d - 2 * S + d * (d - 1) := by
    have hw_exp :
        ⟪w, w⟫_ℝ = S ^ 2 - 2 * S ^ 2 +
          ⟪∑ j ∈ T, sdpEdgeVec sol s(i, j), ∑ k ∈ T, sdpEdgeVec sol s(i, k)⟫_ℝ := by
      dsimp [w]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, h00, hcross_l, hcross_r]
      simp only [conj_trivial]
      ring
    linarith
  have hsq : (S + 1) ^ 2 ≤ (d + 1) ^ 2 := by nlinarith
  have hd_nonneg : 0 ≤ d + 1 := by positivity
  have hS_lb : -(d + 1) ≤ S + 1 := by nlinarith
  linarith

/-- Star-graph specialization of Lemma 4 for a set `T` of neighbors of `i` in `G`. -/
theorem monogamy_of_entanglement_adj (G : SimpleGraph V)
    {sol : SdpSolution V N} (hsol : IsSdpFeasible sol) (i : V) (T : Finset V)
    (hT : ∀ j ∈ T, G.Adj i j) :
    (1 / 4 : ℝ) * ∑ j ∈ T, ⟪sol.v0 - sdpEdgeVec sol s(i, j), sol.v0⟫_ℝ ≤
      ((T.card : ℝ) + 1) / 2 :=
  monogamy_of_entanglement hsol i T fun hi ↦ G.ne_of_adj (hT i hi) rfl

end SdpBasics

/-! ### Canonical Dimension `O(|V|²)`, Relaxation of `L_2` (Lemma 2), and Optimum `OPT_SDP` -/

/-- Canonical index set `T = {I} ∪ {P_i} ∪ {P_i P_j : i ≠ j}` of size
`1 + 3|V| + 3|V|(|V|-1)/2 = O(|V|²)` (`main.tex:223, 235`). -/
abbrev SdpIndex (V : Type*) : Type _ :=
  Unit ⊕ (V × Fin 3) ⊕ ({e : Sym2 V // ¬ e.IsDiag} × Fin 3)

/-- Canonical dimension `N = |T| = 1 + 3|V| + 3|V|(|V|-1)/2` for SDP `(S)`. -/
def sdpDim (V : Type*) [Fintype V] [DecidableEq V] : ℕ :=
  Fintype.card (SdpIndex V)

section Relaxation

variable {V : Type*} [Fintype V] [DecidableEq V]

instance : NeZero (sdpDim V) :=
  ⟨Fintype.card_pos_iff.mpr ⟨Sum.inl ()⟩ |>.ne'⟩

/-- Lifted two-site equal-Pauli string `P_i P_j ∈ 𝒫_n(2)` on unordered pairs `e : Sym2 V`. -/
private def pauliStringPairSym2 (e : Sym2 V) (a : Fin 3) : PauliString V 2 :=
  Sym2.lift ⟨fun i j ↦ pauliStringPair (k := 2) (by decide) i j (pauliOfFin3 a) (pauliOfFin3 a),
    fun i j ↦ pauliStringPair_symm_same (k := 2) (by decide) i j (pauliOfFin3 a)⟩ e

/-- Embedding of the canonical SDP index set `T` into `𝒫_n(2)`. -/
private def sdpIndexToPauli : SdpIndex V → PauliString V 2
  | Sum.inl () => pauliStringI 2
  | Sum.inr (Sum.inl (i, a)) => pauliStringSingle (by decide) i (pauliOfFin3 a)
  | Sum.inr (Sum.inr (⟨e, _⟩, a)) => pauliStringPairSym2 e a

/-- Helper: given a symmetric PSD matrix `G` indexed by `SdpIndex V`, extract vectors in
`EuclideanSpace ℝ (Fin (sdpDim V))` whose Gram matrix is `G`. -/
private theorem exists_vectors_of_posSemidef (G : Matrix (SdpIndex V) (SdpIndex V) ℝ)
    (hG : G.PosSemidef) :
    ∃ w : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)),
      ∀ s t, ⟪w s, w t⟫_ℝ = G s t := by
  obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hG
  let e : SdpIndex V ≃ Fin (sdpDim V) := Fintype.equivFin (SdpIndex V)
  refine ⟨fun s ↦ WithLp.toLp 2 (fun idx : Fin (sdpDim V) ↦ A (e.symm idx) s), fun s t ↦ ?_⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hG_st := congrArg (fun M : Matrix _ _ ℝ ↦ M s t) hA
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial] at hG_st
  rw [hG_st, dotProduct]
  simpa [mul_comm] using
    (Fintype.sum_equiv e.symm (fun idx : Fin (sdpDim V) ↦ A (e.symm idx) t * A (e.symm idx) s)
      (fun k : SdpIndex V ↦ A k t * A k s) (fun _ ↦ rfl))

/-- **Lemma 2** (`main.tex:229-260`): SDP `(S)` is a relaxation of the level-2 Lasserre SDP `L_2`.
Given any feasible matrix `M` of `L_2(G)`, there exists a feasible vector solution `sol` of SDP
`(S)` in dimension `sdpDim V = O(|V|²)` with objective value equal to (hence at least) that of
`M` in `L_2(G)`. -/
theorem sdp_relaxation_of_lasserre2 (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Matrix (PauliString V 2) (PauliString V 2) ℝ}
    (hM : LasserreFeasible V 2 M) :
    ∃ sol : SdpSolution V (sdpDim V),
      IsSdpFeasible sol ∧ lasserreObjective G w (by decide) M ≤ sdpObjective G w sol := by
  let MT : Matrix (SdpIndex V) (SdpIndex V) ℝ := M.submatrix sdpIndexToPauli sdpIndexToPauli
  have hMT : MT.PosSemidef := hM.posSemidef.submatrix sdpIndexToPauli
  obtain ⟨vec, hvec⟩ := exists_vectors_of_posSemidef MT hMT
  let sol : SdpSolution V (sdpDim V) :=
    { v0 := vec (Sum.inl ())
      vVert := fun i a ↦ vec (Sum.inr (Sum.inl (i, a)))
      vEdge := fun e a ↦
        if he : ¬ e.IsDiag then vec (Sum.inr (Sum.inr (⟨e, he⟩, a))) else 0 }
  have hnotdiag {i j : V} (hij : i ≠ j) : ¬ (s(i, j) : Sym2 V).IsDiag := by
    simpa [Sym2.mk_isDiag_iff] using hij
  have hvEdge_eq {i j : V} (hij : i ≠ j) (a : Fin 3) :
      sol.vEdge s(i, j) a = vec (Sum.inr (Sum.inr (⟨s(i, j), hnotdiag hij⟩, a))) := by
    simp [sol, hnotdiag hij]
  have hnorm_of_inner {x : EuclideanSpace ℝ (Fin (sdpDim V))} (hx : ⟪x, x⟫_ℝ = 1) : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hx]
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hfeas : IsSdpFeasible sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hnorm_of_inner (by rw [hvec]; exact hM.diag_one _)
    · intro i a
      exact hnorm_of_inner (by rw [hvec]; exact hM.diag_one _)
    · intro i a b hab
      rw [hvec]
      apply hM.anticomm_zero
      simp only [sdpIndexToPauli, pauliStringOp_pauliStringSingle]
      rw [pauliAt_anticommute_same i (pauliOfFin3_ne_I a) (pauliOfFin3_ne_I b)
        (fun h ↦ hab (pauliOfFin3_injective h))]
      simp
    · intro i j hij a
      rw [hvEdge_eq hij a]
      exact hnorm_of_inner (by rw [hvec]; exact hM.diag_one _)
    · intro i j hij a
      rw [hvEdge_eq hij a, hvec, hvec]
      apply hM.prod_eq
      simp [sdpIndexToPauli, pauliStringPairSym2,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hij]
    · intro i j k hij hjk hik a
      rw [hvEdge_eq hij a, hvEdge_eq hjk a, hvEdge_eq hik a, hvec, hvec]
      apply hM.prod_eq
      simp only [sdpIndexToPauli, pauliStringPairSym2, Sym2.lift_mk, pauliStringOp_pauliStringI,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hij,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hjk,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hik, mul_one]
      rw [mul_assoc, ← mul_assoc (pauliAt j _), pauliAt_mul_self, one_mul]
    · intro i j k hij hjk hik a b hab
      rw [hvEdge_eq hij a, hvEdge_eq hjk b, hvec]
      apply hM.anticomm_zero
      simp only [sdpIndexToPauli, pauliStringPairSym2, Sym2.lift_mk,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hij,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hjk]
      have hcomm_ik := (pauliAt_commute_of_ne hik (pauliOfFin3 a) (pauliOfFin3 b)).eq
      have hcomm_ij := (pauliAt_commute_of_ne hij (pauliOfFin3 a) (pauliOfFin3 b)).eq
      have hcomm_jk := (pauliAt_commute_of_ne hjk (pauliOfFin3 a) (pauliOfFin3 b)).eq
      have hanti := pauliAt_anticommute_same j (pauliOfFin3_ne_I a) (pauliOfFin3_ne_I b)
        (fun h ↦ hab (pauliOfFin3_injective h))
      calc (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 a)) *
              (pauliAt j (pauliOfFin3 b) * pauliAt k (pauliOfFin3 b)) +
            (pauliAt j (pauliOfFin3 b) * pauliAt k (pauliOfFin3 b)) *
              (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 a))
          = pauliAt i (pauliOfFin3 a) * (pauliAt j (pauliOfFin3 a) * pauliAt j (pauliOfFin3 b)) *
              pauliAt k (pauliOfFin3 b) +
            pauliAt i (pauliOfFin3 a) * (pauliAt j (pauliOfFin3 b) * pauliAt j (pauliOfFin3 a)) *
              pauliAt k (pauliOfFin3 b) := by
              congr 1
              · simp [mul_assoc]
              · calc (pauliAt j (pauliOfFin3 b) * pauliAt k (pauliOfFin3 b)) *
                      (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 a))
                    = pauliAt j (pauliOfFin3 b) *
                        (pauliAt k (pauliOfFin3 b) * pauliAt i (pauliOfFin3 a)) *
                        pauliAt j (pauliOfFin3 a) := by simp [mul_assoc]
                  _ = pauliAt j (pauliOfFin3 b) *
                        (pauliAt i (pauliOfFin3 a) * pauliAt k (pauliOfFin3 b)) *
                        pauliAt j (pauliOfFin3 a) := by rw [← hcomm_ik]
                  _ = (pauliAt j (pauliOfFin3 b) * pauliAt i (pauliOfFin3 a)) *
                        (pauliAt k (pauliOfFin3 b) * pauliAt j (pauliOfFin3 a)) := by
                        simp [mul_assoc]
                  _ = (pauliAt i (pauliOfFin3 a) * pauliAt j (pauliOfFin3 b)) *
                        (pauliAt j (pauliOfFin3 a) * pauliAt k (pauliOfFin3 b)) := by
                        rw [← hcomm_ij, ← hcomm_jk]
                  _ = pauliAt i (pauliOfFin3 a) *
                        (pauliAt j (pauliOfFin3 b) * pauliAt j (pauliOfFin3 a)) *
                        pauliAt k (pauliOfFin3 b) := by simp [mul_assoc]
        _ = 0 := by rw [hanti]; simp
    · intro i j hij a b c hab hac hbc
      rw [hvEdge_eq hij a, hvEdge_eq hij b, hvEdge_eq hij c, hvec, hvec]
      apply hM.prod_neg
      simp only [sdpIndexToPauli, pauliStringPairSym2, Sym2.lift_mk, pauliStringOp_pauliStringI,
        pauliStringOp_pauliStringPair (k := 2) (by decide) hij, mul_one]
      exact pauliPair_mul_pauliPair_of_ne hij hab hac hbc
  have hobj : lasserreObjective G w (by decide) M = sdpObjective G w sol := by
    rw [lasserreObjective, sdpObjective]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    congr 1
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [lasserreEdgeValSym2_eq_pair_form (by decide) hM hij]
      unfold sdpEdgeContrib sdpEdgeVec
      rw [inner_sub_left, inner_add_left, inner_add_left,
          hvEdge_eq hij 0, hvEdge_eq hij 1, hvEdge_eq hij 2]
      simp only [sol, hvec, MT, Matrix.submatrix_apply, sdpIndexToPauli, pauliStringPairSym2,
        Sym2.lift_mk, pauliOfFin3_zero, pauliOfFin3_one, pauliOfFin3_two]
      ring
  exact ⟨sol, hfeas, hobj.le⟩

/-- Any feasible solution of SDP `(S)` in an arbitrary dimension `N'` can be compressed to the
canonical dimension `sdpDim V = O(|V|²)` preserving all inner products and the objective value. -/
theorem exists_canonical_dim_sdpSolution (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {N' : ℕ} {sol' : SdpSolution V N'} (hsol' : IsSdpFeasible sol') :
    ∃ sol : SdpSolution V (sdpDim V),
      IsSdpFeasible sol ∧ sdpObjective G w sol = sdpObjective G w sol' := by
  let f : SdpIndex V → EuclideanSpace ℝ (Fin N')
    | Sum.inl () => sol'.v0
    | Sum.inr (Sum.inl (i, a)) => sol'.vVert i a
    | Sum.inr (Sum.inr (⟨e, _⟩, a)) => sol'.vEdge e a
  let Gram : Matrix (SdpIndex V) (SdpIndex V) ℝ := Matrix.of fun s t ↦ ⟪f s, f t⟫_ℝ
  have hGram : Gram.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩
    · ext s t
      simp [Gram, Matrix.conjTranspose_apply, real_inner_comm]
    · have hsum : star c ⬝ᵥ (Gram *ᵥ c) = ‖∑ s : SdpIndex V, c s • f s‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum, inner_smul_left, inner_smul_right, conj_trivial]
        simp only [dotProduct, Matrix.mulVec, star_trivial, Gram, Matrix.of_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hsum]
      exact sq_nonneg _
  obtain ⟨vec, hvec⟩ := exists_vectors_of_posSemidef Gram hGram
  let sol : SdpSolution V (sdpDim V) :=
    { v0 := vec (Sum.inl ())
      vVert := fun i a ↦ vec (Sum.inr (Sum.inl (i, a)))
      vEdge := fun e a ↦
        if he : ¬ e.IsDiag then vec (Sum.inr (Sum.inr (⟨e, he⟩, a))) else 0 }
  have hnotdiag {i j : V} (hij : i ≠ j) : ¬ (s(i, j) : Sym2 V).IsDiag := by
    simpa [Sym2.mk_isDiag_iff] using hij
  have hvEdge_eq {i j : V} (hij : i ≠ j) (a : Fin 3) :
      sol.vEdge s(i, j) a = vec (Sum.inr (Sum.inr (⟨s(i, j), hnotdiag hij⟩, a))) := by
    simp [sol, hnotdiag hij]
  have hnorm_eq {x : EuclideanSpace ℝ (Fin (sdpDim V))} {y : EuclideanSpace ℝ (Fin N')}
      (h : ⟪x, x⟫_ℝ = ⟪y, y⟫_ℝ) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
    have hsq : ‖x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, h, real_inner_self_eq_norm_sq, hy]; norm_num
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith
  have hfeas : IsSdpFeasible sol := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hnorm_eq (by rw [hvec]; rfl) hsol'.norm_v0
    · intro i a
      exact hnorm_eq (by rw [hvec]; rfl) (hsol'.norm_vVert i a)
    · intro i a b hab
      rw [hvec]; exact hsol'.inner_vVert_ortho i hab
    · intro i j hij a
      rw [hvEdge_eq hij a]
      exact hnorm_eq (by rw [hvec]; rfl) (hsol'.norm_vEdge hij a)
    · intro i j hij a
      rw [hvEdge_eq hij a, hvec, hvec]; exact hsol'.inner_vVert_eq hij a
    · intro i j k hij hjk hik a
      rw [hvEdge_eq hij a, hvEdge_eq hjk a, hvEdge_eq hik a, hvec, hvec]
      exact hsol'.inner_vEdge_adj_same hij hjk hik a
    · intro i j k hij hjk hik a b hab
      rw [hvEdge_eq hij a, hvEdge_eq hjk b, hvec]
      exact hsol'.inner_vEdge_adj_ne hij hjk hik hab
    · intro i j hij a b c hab hac hbc
      rw [hvEdge_eq hij a, hvEdge_eq hij b, hvEdge_eq hij c, hvec, hvec]
      exact hsol'.inner_vEdge_same_ne hij hab hac hbc
  have hobj : sdpObjective G w sol = sdpObjective G w sol' := by
    rw [sdpObjective, sdpObjective]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    congr 1
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := G.ne_of_adj (G.mem_edgeFinset.mp he)
      unfold sdpEdgeContrib sdpEdgeVec
      rw [hvEdge_eq hij 0, hvEdge_eq hij 1, hvEdge_eq hij 2]
      simp only [inner_sub_left, inner_add_left, sol, hvec, Gram, Matrix.of_apply, f]
  exact ⟨sol, hfeas, hobj⟩

/-- The optimal value `OPT_SDP` of SDP `(S)` (`main.tex:225`), defined as the supremum of
`sdpObjective G w` over all feasible solutions in canonical dimension `sdpDim V`. -/
noncomputable def sdpOpt (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ sol : SdpSolution V (sdpDim V), IsSdpFeasible sol ∧ sdpObjective G w sol = r}

/-- Encoding of `SdpSolution V (sdpDim V)` as a finite product of vectors for compactness. -/
private def sdpToTuple (sol : SdpSolution V (sdpDim V)) :
    SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V))
  | Sum.inl () => sol.v0
  | Sum.inr (Sum.inl (i, a)) => sol.vVert i a
  | Sum.inr (Sum.inr (⟨e, _⟩, a)) => sol.vEdge e a

private def tupleToSdp (x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V))) :
    SdpSolution V (sdpDim V) where
  v0 := x (Sum.inl ())
  vVert := fun i a ↦ x (Sum.inr (Sum.inl (i, a)))
  vEdge := fun e a ↦
    if he : ¬ e.IsDiag then x (Sum.inr (Sum.inr (⟨e, he⟩, a))) else 0

/-- Existence of an optimal feasible solution to SDP `(S)` achieving `OPT_SDP`, which upper-bounds
all feasible solutions in any dimension `N'`. -/
theorem exists_optimal_sdpSolution (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    ∃ sol : SdpSolution V (sdpDim V),
      IsSdpFeasible sol ∧
      sdpObjective G w sol = sdpOpt G w ∧
      ∀ (N' : ℕ) (sol' : SdpSolution V N'), IsSdpFeasible sol' →
        sdpObjective G w sol' ≤ sdpOpt G w := by
  let S : Set (SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V))) :=
    {x | IsSdpFeasible (tupleToSdp x)}
  have hS_sub : S ⊆ Set.univ.pi (fun _ : SdpIndex V ↦
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (sdpDim V))) 1) := by
    intro x hx idx _
    simp only [Metric.mem_sphere, dist_zero_right]
    rcases idx with ⟨⟩ | ⟨i, a⟩ | ⟨⟨e, he⟩, a⟩
    · exact hx.norm_v0
    · exact hx.norm_vVert i a
    · induction e using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he
        have h := hx.norm_vEdge hij a
        simpa [tupleToSdp, he] using h
  have hS_closed : IsClosed S := by
    have hcont_inner (s t : SdpIndex V) :
        Continuous (fun x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)) ↦
          ⟪x s, x t⟫_ℝ) :=
      Continuous.inner (continuous_apply s) (continuous_apply t)
    have hcont_norm (s : SdpIndex V) :
        Continuous (fun x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)) ↦ ‖x s‖) :=
      (continuous_apply s).norm
    have hEq :
        S =
          {x | ‖x (Sum.inl ())‖ = 1} ∩
          (⋂ (i : V) (a : Fin 3), {x | ‖x (Sum.inr (Sum.inl (i, a)))‖ = 1}) ∩
          (⋂ (i : V) (a : Fin 3) (b : Fin 3) (_ : a ≠ b),
            {x | ⟪x (Sum.inr (Sum.inl (i, a))), x (Sum.inr (Sum.inl (i, b)))⟫_ℝ = 0}) ∩
          (⋂ (e : {e : Sym2 V // ¬ e.IsDiag}) (a : Fin 3),
            {x | ‖x (Sum.inr (Sum.inr (e, a)))‖ = 1}) ∩
          (⋂ (i : V) (j : V) (hij : i ≠ j) (a : Fin 3),
            {x | ⟪x (Sum.inr (Sum.inl (i, a))), x (Sum.inr (Sum.inl (j, a)))⟫_ℝ =
              ⟪x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, a))),
                x (Sum.inl ())⟫_ℝ}) ∩
          (⋂ (i : V) (j : V) (k : V) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : Fin 3),
            {x | ⟪x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, a))),
                x (Sum.inr (Sum.inr (⟨s(j, k), by simpa [Sym2.mk_isDiag_iff] using hjk⟩, a)))⟫_ℝ =
              ⟪x (Sum.inr (Sum.inr (⟨s(i, k), by simpa [Sym2.mk_isDiag_iff] using hik⟩, a))),
                x (Sum.inl ())⟫_ℝ}) ∩
          (⋂ (i : V) (j : V) (k : V) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
              (a : Fin 3) (b : Fin 3) (_ : a ≠ b),
            {x | ⟪x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, a))),
                x (Sum.inr (Sum.inr (⟨s(j, k), by simpa [Sym2.mk_isDiag_iff] using hjk⟩, b)))⟫_ℝ =
              0}) ∩
          (⋂ (i : V) (j : V) (hij : i ≠ j) (a : Fin 3) (b : Fin 3) (c : Fin 3)
              (_ : a ≠ b) (_ : a ≠ c) (_ : b ≠ c),
            {x | ⟪x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, a))),
                x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, b)))⟫_ℝ =
              -⟪x (Sum.inr (Sum.inr (⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩, c))),
                x (Sum.inl ())⟫_ℝ}) := by
      ext x
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro hx
        refine ⟨⟨⟨⟨⟨⟨⟨hx.norm_v0, hx.norm_vVert⟩, fun i a b hab ↦ hx.inner_vVert_ortho i hab⟩,
          fun ⟨e, he⟩ a ↦ ?_⟩, fun i j hij a ↦ ?_⟩, fun i j k hij hjk hik a ↦ ?_⟩,
          fun i j k hij hjk hik a b hab ↦ ?_⟩, fun i j hij a b c hab hac hbc ↦ ?_⟩
        · induction e using Sym2.ind with
          | _ i j =>
            have hij : i ≠ j := by simpa [Sym2.mk_isDiag_iff] using he
            simpa [tupleToSdp, he] using hx.norm_vEdge hij a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij] using hx.inner_vVert_eq hij a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij, hjk, hik] using
            hx.inner_vEdge_adj_same hij hjk hik a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij, hjk, hik] using
            hx.inner_vEdge_adj_ne hij hjk hik hab
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij] using
            hx.inner_vEdge_same_ne hij hab hac hbc
      · rintro ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
        refine ⟨h1, h2, fun i _ _ hab ↦ h3 i _ _ hab, fun {i j} hij a ↦ ?_, fun {i j} hij a ↦ ?_,
          fun {i j k} hij hjk hik a ↦ ?_, fun {i j k} hij hjk hik _ _ hab ↦ ?_,
          fun {i j} hij _ _ _ hab hac hbc ↦ ?_⟩
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij] using
            h4 ⟨s(i, j), by simpa [Sym2.mk_isDiag_iff] using hij⟩ a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij] using h5 i j hij a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij, hjk, hik] using h6 i j k hij hjk hik a
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij, hjk, hik] using h7 i j k hij hjk hik _ _ hab
        · simpa [tupleToSdp, Sym2.mk_isDiag_iff, hij] using h8 i j hij _ _ _ hab hac hbc
    rw [hEq]
    refine ((((((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact isClosed_eq (hcont_norm _) continuous_const
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcont_norm _) continuous_const
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hcont_inner _ _) continuous_const
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hcont_norm _) continuous_const
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_eq (hcont_inner _ _) (hcont_inner _ _)
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun _ ↦ isClosed_eq (hcont_inner _ _) (hcont_inner _ _)
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
            isClosed_eq (hcont_inner _ _) continuous_const
    · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
            isClosed_eq (hcont_inner _ _) (hcont_inner _ _).neg
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦
      isCompact_sphere (0 : EuclideanSpace ℝ (Fin (sdpDim V))) 1).of_isClosed_subset
      hS_closed hS_sub
  have hS_nonempty : S.Nonempty := by
    obtain ⟨M, hM, -⟩ := exists_lasserre_ge_qmcOpt G w (k := 2) (by decide)
    obtain ⟨sol0, hsol0, -⟩ := sdp_relaxation_of_lasserre2 G w hM
    refine ⟨sdpToTuple sol0, ?_⟩
    refine ⟨hsol0.norm_v0, hsol0.norm_vVert, hsol0.inner_vVert_ortho, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using hsol0.norm_vEdge hij a
    · intro i j hij a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using hsol0.inner_vVert_eq hij a
    · intro i j k hij hjk hik a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij, hjk, hik] using
        hsol0.inner_vEdge_adj_same hij hjk hik a
    · intro i j k hij hjk hik a b hab
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij, hjk, hik] using
        hsol0.inner_vEdge_adj_ne hij hjk hik hab
    · intro i j hij a b c hab hac hbc
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using
        hsol0.inner_vEdge_same_ne hij hab hac hbc
  have hobj_cont : Continuous (fun x ↦ sdpObjective G w (tupleToSdp x)) := by
    unfold sdpObjective
    have hterm : ∀ e ∈ G.edgeFinset,
        Continuous (fun x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)) ↦
          w e * sdpEdgeContrib (tupleToSdp x) e) := fun e he ↦ by
      refine Continuous.mul continuous_const ?_
      unfold sdpEdgeContrib sdpEdgeVec
      refine Continuous.mul continuous_const ?_
      have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he
      have hvEdge_cont (a : Fin 3) :
          Continuous (fun x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)) ↦
            (tupleToSdp x).vEdge e a) := by
        simp only [tupleToSdp, hne]
        exact continuous_apply _
      exact Continuous.inner
        ((continuous_apply _).sub (((hvEdge_cont 0).add (hvEdge_cont 1)).add (hvEdge_cont 2)))
        (continuous_apply _)
    have hsum_cont : ∀ s : Finset (Sym2 V), s ⊆ G.edgeFinset →
        Continuous (fun x : SdpIndex V → EuclideanSpace ℝ (Fin (sdpDim V)) ↦
          ∑ e ∈ s, w e * sdpEdgeContrib (tupleToSdp x) e) := by
      intro s
      induction s using Finset.induction with
      | empty => intro _; simp [continuous_const]
      | insert a s ha ih =>
        intro hsub
        have h1 := hterm a (hsub (Finset.mem_insert_self a s))
        have h2 := ih (fun e he ↦ hsub (Finset.mem_insert_of_mem he))
        simp only [Finset.sum_insert ha]
        exact h1.add h2
    exact hsum_cont G.edgeFinset (Finset.Subset.refl _)
  obtain ⟨x_max, hx_mem, hx_max⟩ := hS_compact.exists_isMaxOn hS_nonempty hobj_cont.continuousOn
  have hobj_eq_tuple (sol : SdpSolution V (sdpDim V)) :
      sdpObjective G w (tupleToSdp (sdpToTuple sol)) = sdpObjective G w sol := by
    unfold sdpObjective
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeFinset he
    simp [sdpEdgeContrib, sdpEdgeVec, tupleToSdp, sdpToTuple, hne]
  have hle_max : ∀ sol : SdpSolution V (sdpDim V), IsSdpFeasible sol →
      sdpObjective G w sol ≤ sdpObjective G w (tupleToSdp x_max) := by
    intro sol hsol
    rw [← hobj_eq_tuple sol]
    refine hx_max ?_
    refine ⟨hsol.norm_v0, hsol.norm_vVert, hsol.inner_vVert_ortho, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hij a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using hsol.norm_vEdge hij a
    · intro i j hij a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using hsol.inner_vVert_eq hij a
    · intro i j k hij hjk hik a
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij, hjk, hik] using
        hsol.inner_vEdge_adj_same hij hjk hik a
    · intro i j k hij hjk hik a b hab
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij, hjk, hik] using
        hsol.inner_vEdge_adj_ne hij hjk hik hab
    · intro i j hij a b c hab hac hbc
      simpa [tupleToSdp, sdpToTuple, Sym2.mk_isDiag_iff, hij] using
        hsol.inner_vEdge_same_ne hij hab hac hbc
  have hsSup_eq : sdpOpt G w = sdpObjective G w (tupleToSdp x_max) := by
    unfold sdpOpt
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨sdpObjective G w (tupleToSdp x_max), tupleToSdp x_max, hx_mem, rfl⟩ ?_
      rintro _ ⟨sol, hsol, rfl⟩
      exact hle_max sol hsol
    · refine le_csSup ?_ ⟨tupleToSdp x_max, hx_mem, rfl⟩
      refine ⟨sdpObjective G w (tupleToSdp x_max), ?_⟩
      rintro _ ⟨sol, hsol, rfl⟩
      exact hle_max sol hsol
  refine ⟨tupleToSdp x_max, hx_mem, hsSup_eq.symm, fun N' sol' hsol' ↦ ?_⟩
  obtain ⟨sol, hsol, hobj⟩ := exists_canonical_dim_sdpSolution G w hsol'
  rw [← hobj, hsSup_eq]
  exact hle_max sol hsol

/-- `OPT ≤ OPT_SDP`: combining Lemma 1 (`k = 2`) and Lemma 2. -/
theorem qmcOpt_le_sdpOpt (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) :
    qmcOpt G w ≤ sdpOpt G w := by
  obtain ⟨M, hM, hopt⟩ := exists_lasserre_ge_qmcOpt G w (k := 2) (by decide)
  obtain ⟨sol, hsol, hrel⟩ := sdp_relaxation_of_lasserre2 G w hM
  obtain ⟨_, _, _, hmax⟩ := exists_optimal_sdpSolution G w
  exact (hopt.trans hrel).trans (hmax _ sol hsol)

end Relaxation

end Papers.arxiv_2209_00789
