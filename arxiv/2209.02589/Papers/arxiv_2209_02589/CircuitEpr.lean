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

public import Papers.arxiv_2209_02589.Circuit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EPR Commuting Circuit Energy Formula (`arXiv:2209.02589`, Section 4.1 & Appendix A.1)

This module specializes the commuting circuit Heisenberg calculus of `Circuit.lean` to the EPR
setting (`P = (X - Y) / √2`, `main.tex:253-280`, `main.tex:654-714`):

- EPR Pauli triple `eprPauliTriple` (`P = (X - Y) / √2`, `Q = (X + Y) / √2`, `V = Z`) and
  `g_{ij} = (I + P_i Q_j + Q_i P_j + Z_i Z_j) / 2`.
- Exact arbitrary-graph EPR energy formula (`epr_circuit_energy_exact`).
- Repaired Lemma `rotation_lemma_EPR` (`rotation_lemma_EPR_of_card_common_le_one`, exact equality
  whenever `|K ∩ L| ≤ 1`).
- Universal lower bound (`rotation_lemma_EPR_lower_bound`) on ALL graphs for `θ_e ∈ [0, π/4]`.
- Concrete 4-vertex diamond-graph counterexamples (`epr_rotation_equality_counterexample`,
  `epr_rotation_inequality_sign_counterexample`) demonstrating the common-neighbor discrepancy in
  `main.tex:276, 689-690`.
-/

public section

open Matrix Complex Finset
open scoped ComplexConjugate

namespace Papers.arxiv_2209_02589

/-! ### EPR Pauli frame and exact rotation formula (`main.tex:253-280`) -/

section EprCircuit

/-- The EPR rotation generator `P = (X - Y) / √2` (`main.tex:257`). -/
noncomputable def eprPauliP : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

/-- The transverse EPR operator `Q = (X + Y) / √2`. -/
noncomputable def eprPauliQ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0]

/-- The constant right-handed Pauli triple `(P, Q, Z)` used in the EPR circuit. -/
noncomputable def eprPauliTriple : PauliTriple :=
  pauliTripleOfBloch (v := ![0, 0, 1]) (n := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0])
    (by simp [dotProduct, Fin.sum_univ_three])
    (by
      simp only [one_div, dotProduct_cons, head_cons, tail_cons, mul_neg, neg_mul, neg_neg,
        mul_zero, dotProduct_of_isEmpty, add_zero]
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [ne_of_gt (Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num))]
      linarith)
    (by simp [dotProduct, Fin.sum_univ_three])

theorem eprPauliTriple_P : eprPauliTriple.P = eprPauliP := by
  unfold eprPauliTriple
  rw [pauliTripleOfBloch_P]
  rfl

theorem eprPauliTriple_Q : eprPauliTriple.Q = eprPauliQ := by
  unfold eprPauliTriple
  rw [pauliTripleOfBloch_Q]
  unfold eprPauliQ
  congr 1
  rw [cross3_eq]
  ext i
  fin_cases i <;> simp

theorem eprPauliTriple_V : eprPauliTriple.V = pauliZ := by
  unfold eprPauliTriple
  rw [pauliTripleOfBloch_V, pauli_eq_linear_comb]
  simp

theorem eprPauliP_eq : eprPauliP = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX - pauliY) := by
  rw [eprPauliP, pauli_eq_linear_comb]
  simp [one_div, neg_smul, sub_eq_add_neg]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decomposition `g_{ij} = (I + P_i Q_j + Q_i P_j + Z_i Z_j) / 2` in the EPR Pauli frame. -/
theorem eprTerm_eq_PQZ {i j : V} :
    eprTerm i j = (1 / 2 : ℂ) • (1 + twoQubitOp i j eprPauliP eprPauliQ +
      twoQubitOp i j eprPauliQ eprPauliP + twoQubitOp i j pauliZ pauliZ) := by
  have hP : eprPauliP = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX - pauliY) := eprPauliP_eq
  have hQ : eprPauliQ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX + pauliY) := by
    rw [eprPauliQ, pauli_eq_linear_comb]
    simp [one_div, smul_add]
  have hsum : twoQubitOp i j eprPauliP eprPauliQ + twoQubitOp i j eprPauliQ eprPauliP =
      twoQubitOp i j pauliX pauliX - twoQubitOp i j pauliY pauliY := by
    rw [hP, hQ, twoQubitOp_eq_mul, twoQubitOp_eq_mul, twoQubitOp_eq_mul, twoQubitOp_eq_mul,
      singleQubitOp_smul, singleQubitOp_smul, singleQubitOp_smul, singleQubitOp_smul,
      singleQubitOp_sub, singleQubitOp_add, singleQubitOp_add, singleQubitOp_sub]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
      rw [this]
      norm_num
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, sub_mul, mul_sub]
    ext x y
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination
      2 * ((singleQubitOp i pauliX * singleQubitOp j pauliX) x y -
        (singleQubitOp i pauliY * singleQubitOp j pauliY) x y) * hsq
  rw [eprTerm_eq_pauli_comb]
  congr 1
  rw [add_assoc (1 : Matrix _ _ ℂ), hsum]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply]
  ring

/-- **Exact EPR circuit energy formula on ANY simple graph `G`** (`main.tex:273-278`),
explicitly accounting for common neighbors `C = K ∩ L`. -/
theorem epr_circuit_energy_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j) :
    let U := circuitUnitary G (fun _ ↦ eprPauliP) θ
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    stateEnergy (eprTerm i j) (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp)) =
      (1 / 2 : ℝ) +
      (1 / 2 : ℝ) *
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))) +
          (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)))) / 2) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(i, j)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) := by
  intro U K L
  have hij : i ≠ j := G.ne_of_adj hadj
  have hmem : s(i, j) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
  let S := G.edgeFinset.erase s(i, j)
  have hS_nd : ∀ e ∈ S, ¬ e.IsDiag := fun e he ↦
    G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (Finset.mem_of_mem_erase he))
  have hijS : s(i, j) ∉ S := Finset.notMem_erase _ _
  let T : V → PauliTriple := fun _ ↦ eprPauliTriple
  let ψ : V → EuclideanSpace ℂ (Fin 2) := fun _ ↦ Cslib.Quantum.ket (0 : Fin 2)
  have hnorm : ∀ k, ‖ψ k‖ = 1 := fun _ ↦ Cslib.Quantum.norm_ket 0
  have hP0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).P *ᵥ (ψ k).ofLp) = 0 := fun _ ↦ by
    dsimp only [ψ, T]
    rw [eprPauliTriple_P, eprPauliP_eq]
    simp [Cslib.Quantum.ket_apply, pauliX_apply, pauliY_apply, mulVec, dotProduct]
  have hQ0 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).Q *ᵥ (ψ k).ofLp) = 0 := fun _ ↦ by
    dsimp only [ψ, T]
    rw [eprPauliTriple_Q, eprPauliQ, pauli_eq_linear_comb]
    simp [Cslib.Quantum.ket_apply, pauliX_apply, pauliY_apply, mulVec, dotProduct]
  have hV1 : ∀ k, star (ψ k).ofLp ⬝ᵥ ((T k).V *ᵥ (ψ k).ofLp) = 1 := fun _ ↦ by
    dsimp only [ψ, T]
    rw [eprPauliTriple_V]
    simp [Cslib.Quantum.ket_apply, pauliZ_apply, mulVec, dotProduct]
  let Urem := circuitUnitaryOfSet S (fun k ↦ (T k).P) θ
  let Uij := edgeGate (fun k ↦ (T k).P) θ s(i, j)
  have hU_eq : U = Uij * Urem := by
    have hfun : (fun _ : V ↦ eprPauliP) = (fun k ↦ (T k).P) :=
      funext fun _ ↦ eprPauliTriple_P.symm
    change circuitUnitary G (fun _ ↦ eprPauliP) θ = Uij * Urem
    rw [hfun, circuitUnitary_eq_ofSet, ← Finset.insert_erase hmem, circuitUnitaryOfSet_insert hijS]
  have hKeq : (Finset.univ.erase i).filter (fun w ↦ s(i, w) ∈ S) = K := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, S, K,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, hne, hadj'⟩
      refine ⟨fun h ↦ hne (by rw [h]), hadj'⟩
    · rintro ⟨hwj, hadj'⟩
      refine ⟨(G.ne_of_adj hadj').symm, ?_, hadj'⟩
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact hwj rfl
      · exact hij h1
  have hLeq : (Finset.univ.erase j).filter (fun w ↦ s(j, w) ∈ S) = L := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, S, L,
      SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨_, hne, hadj'⟩
      refine ⟨fun h ↦ hne (by rw [h, Sym2.eq_swap]), hadj'⟩
    · rintro ⟨hwi, hadj'⟩
      refine ⟨(G.ne_of_adj hadj').symm, ?_, hadj'⟩
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, rfl⟩
      · exact hij h1.symm
      · exact hwi rfl
  have hconj_g : Uijᴴ * eprTerm i j * Uij =
      (1 / 2 : ℂ) • (1 + (Real.cos (2 * θ s(i, j)) : ℂ) • twoQubitOp i j (T i).P (T j).Q +
        (Real.sin (2 * θ s(i, j)) : ℂ) • singleQubitOp j (T j).V +
        (Real.cos (2 * θ s(i, j)) : ℂ) • twoQubitOp i j (T i).Q (T j).P +
        (Real.sin (2 * θ s(i, j)) : ℂ) • singleQubitOp i (T i).V +
        twoQubitOp i j (T i).V (T j).V) := by
    have hUij_eq : Uij =
        NormedSpace.exp (((θ s(i, j) : ℂ) * I) • twoQubitOp i j (T i).P (T j).P) := by
      simp [Uij, edgeGate_eq, edgePauli_mk _ hij]
    have hAH : (twoQubitOp i j (T i).P (T j).P).IsHermitian := by
      rw [Matrix.IsHermitian, twoQubitOp_conjTranspose hij, eprPauliTriple.P_herm.eq]
    have hUij_unit : Uijᴴ * Uij = 1 := by
      rw [hUij_eq]
      exact Matrix.mem_unitaryGroup_iff'.mp (matrix_exp_I_smul_mem_unitaryGroup _ hAH _)
    rw [eprTerm_eq_PQZ, ← eprPauliTriple_P, ← eprPauliTriple_Q, ← eprPauliTriple_V]
    change Uijᴴ * ((1 / 2 : ℂ) • (1 + twoQubitOp i j (T i).P (T j).Q +
      twoQubitOp i j (T i).Q (T j).P + twoQubitOp i j (T i).V (T j).V)) * Uij = _
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hUij_unit]
    congr 1
    rw [hUij_eq, edgeGate_conj_P_mul_Q hij (θ s(i, j)), edgeGate_conj_Q_mul_P hij (θ s(i, j)),
      edgeGate_conj_V_mul_V hij (θ s(i, j))]
    abel
  rw [stateEnergy_unitary_conj, allZeroKet_eq_productKet]
  change stateEnergy (Uᴴ * eprTerm i j * U) (productKet ψ) = _
  have hUU : Uᴴ * eprTerm i j * U = Uremᴴ * (Uijᴴ * eprTerm i j * Uij) * Urem := by
    rw [hU_eq, Matrix.conjTranspose_mul]
    simp only [mul_assoc]
  rw [hUU, hconj_g]
  have hUrem_unit : Uremᴴ * Urem = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp
      (circuitUnitaryOfSet_mem_unitaryGroup S (fun k ↦ (T k).P_herm) θ)
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, mul_one, hUrem_unit,
    hhalf, stateEnergy_real_smul, stateEnergy_add]
  have hone : stateEnergy (1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) (productKet ψ) = 1 := by
    rw [stateEnergy_eq_re, one_mulVec, star_dotProduct_self_eq_norm_sq, norm_productKet]
    simp [hnorm]
  have hall := circuitUnitaryOfSet_expect_all_ops S hS_nd hij hijS T θ ψ hnorm hP0 hQ0 hV1
  have hall' := circuitUnitaryOfSet_expect_all_ops S hS_nd hij.symm
    (by simpa [Sym2.eq_swap] using hijS) T θ ψ hnorm hP0 hQ0 hV1
  rw [hKeq, hLeq] at hall
  rw [hLeq] at hall'
  have hcos_L : ∏ l ∈ L, Real.cos (2 * θ s(j, l)) = ∏ l ∈ L, Real.cos (2 * θ s(l, j)) :=
    Finset.prod_congr rfl fun l _ ↦ by rw [Sym2.eq_swap]
  rw [hone, hall.1, hall'.1, hcos_L, hall.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1]
  ring

/-- **Repaired Lemma `rotation_lemma_EPR` (`main.tex:273-278`)**: exact equality holds whenever
`i` and `j` share at most one common neighbor (`|(N(i)\{j}) ∩ (N(j)\{i})| ≤ 1`). -/
theorem rotation_lemma_EPR_of_card_common_le_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hcommon : ((G.neighborFinset i).erase j ∩ (G.neighborFinset j).erase i).card ≤ 1) :
    let U := circuitUnitary G (fun _ ↦ eprPauliP) θ
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    stateEnergy (eprTerm i j) (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp)) =
      (1 / 2 : ℝ) +
      (1 / 2 : ℝ) * (∏ k ∈ K, Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ L, Real.cos (2 * θ s(l, j))) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(i, j)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) := by
  intro U K L
  rw [epr_circuit_energy_exact G θ hadj]
  have hmid :
      (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))) +
          (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)))) / 2) =
      (∏ k ∈ K, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L, Real.cos (2 * θ s(l, j))) := by
    have hK_split : ∏ k ∈ K, Real.cos (2 * θ s(i, k)) =
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w))) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter K L), Finset.sdiff_union_inter]
    have hL_split : ∏ l ∈ L, Real.cos (2 * θ s(l, j)) =
        (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(w, j))) := by
      rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter L K),
        Finset.sdiff_union_inter]
    rw [hK_split, hL_split]
    have hC : ((∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))) +
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)))) / 2 =
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(w, j))) := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcommon with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; norm_num
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        rw [hw, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          Finset.prod_singleton, Real.cos_sub, Real.cos_add]
        ring
    rw [hC]
    ring
  have hreassoc : (1 / 2 : ℝ) * (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
      (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
      (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))) +
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)))) / 2) =
      (1 / 2 : ℝ) * ((∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j))) +
          (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)))) / 2)) := by ring
  rw [hreassoc, hmid]
  ring

/-- Helper: for any `c, s : α → ℝ` with `c w ≥ 0` and `s w ≥ 0` on `C`,
`∏_{w ∈ C} c w ≤ (∏_{w ∈ C} (c w + s w) + ∏_{w ∈ C} (c w - s w)) / 2`. -/
private theorem prod_le_avg_add_sub {α : Type*} (C : Finset α)
    (c s : α → ℝ) (hc : ∀ w ∈ C, 0 ≤ c w) (hs : ∀ w ∈ C, 0 ≤ s w) :
    (∏ w ∈ C, c w) ≤ ((∏ w ∈ C, (c w + s w)) + (∏ w ∈ C, (c w - s w))) / 2 ∧
    0 ≤ ((∏ w ∈ C, (c w + s w)) - (∏ w ∈ C, (c w - s w))) / 2 := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert w t hw ih =>
    have hcw : 0 ≤ c w := hc w (Finset.mem_insert_self w t)
    have hsw : 0 ≤ s w := hs w (Finset.mem_insert_self w t)
    obtain ⟨hE, hO⟩ := ih (fun u hu ↦ hc u (Finset.mem_insert_of_mem hu))
      (fun u hu ↦ hs u (Finset.mem_insert_of_mem hu))
    have hE0 : 0 ≤ ((∏ u ∈ t, (c u + s u)) + (∏ u ∈ t, (c u - s u))) / 2 :=
      le_trans (Finset.prod_nonneg fun u hu ↦ hc u (Finset.mem_insert_of_mem hu)) hE
    rw [Finset.prod_insert hw, Finset.prod_insert hw, Finset.prod_insert hw]
    have hEqE : ((c w + s w) * ∏ u ∈ t, (c u + s u) + (c w - s w) * ∏ u ∈ t, (c u - s u)) / 2 =
        c w * (((∏ u ∈ t, (c u + s u)) + (∏ u ∈ t, (c u - s u))) / 2) +
        s w * (((∏ u ∈ t, (c u + s u)) - (∏ u ∈ t, (c u - s u))) / 2) := by ring
    have hEqO : ((c w + s w) * ∏ u ∈ t, (c u + s u) - (c w - s w) * ∏ u ∈ t, (c u - s u)) / 2 =
        c w * (((∏ u ∈ t, (c u + s u)) - (∏ u ∈ t, (c u - s u))) / 2) +
        s w * (((∏ u ∈ t, (c u + s u)) + (∏ u ∈ t, (c u - s u))) / 2) := by ring
    rw [hEqE, hEqO]
    exact ⟨by nlinarith [mul_nonneg hsw hO], by nlinarith [mul_nonneg hcw hO, mul_nonneg hsw hE0]⟩

/-- **Universal EPR rotation lower bound on ALL graphs (`main.tex:276` repaired)**:
whenever all angles lie in `[0, π / 4]` (the exact regime of Algorithm `alg_EPR`), the EPR energy
is always `≥` the RHS of Equation `rotation_lemma_EPR_eq`, even with arbitrary common neighbors. -/
theorem rotation_lemma_EPR_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : Sym2 V → ℝ) (hθ : ∀ e ∈ G.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4)
    {i j : V} (hadj : G.Adj i j) :
    let U := circuitUnitary G (fun _ ↦ eprPauliP) θ
    let K := (G.neighborFinset i).erase j
    let L := (G.neighborFinset j).erase i
    (1 / 2 : ℝ) +
      (1 / 2 : ℝ) * (∏ k ∈ K, Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ L, Real.cos (2 * θ s(l, j))) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(i, j)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) ≤
      stateEnergy (eprTerm i j) (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp)) := by
  intro U K L
  rw [epr_circuit_energy_exact G θ hadj]
  have hcos_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ Real.cos (2 * θ e) := fun e he ↦ by
    obtain ⟨h0, h1⟩ := hθ e he
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ Real.sin (2 * θ e) := fun e he ↦ by
    obtain ⟨h0, h1⟩ := hθ e he
    exact Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hPK0 : 0 ≤ ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k)) :=
    Finset.prod_nonneg fun k hk ↦ hcos_nonneg _ (G.mem_edgeFinset.mpr
      ((G.mem_neighborFinset i k).mp (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hk).1)))
  have hPL0 : 0 ≤ ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j)) :=
    Finset.prod_nonneg fun l hl ↦ hcos_nonneg _ (G.mem_edgeFinset.mpr
      (((G.mem_neighborFinset j l).mp
        (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hl).1)).symm))
  have hC := (prod_le_avg_add_sub (K ∩ L)
    (fun w ↦ Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)))
    (fun w ↦ Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j)))
    (fun w hw ↦ mul_nonneg
      (hcos_nonneg _ (G.mem_edgeFinset.mpr ((G.mem_neighborFinset i w).mp
        (Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).1))))
      (hcos_nonneg _ (G.mem_edgeFinset.mpr (((G.mem_neighborFinset j w).mp
        (Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).2)).symm))))
    (fun w hw ↦ mul_nonneg
      (hsin_nonneg _ (G.mem_edgeFinset.mpr ((G.mem_neighborFinset i w).mp
        (Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).1))))
      (hsin_nonneg _ (G.mem_edgeFinset.mpr (((G.mem_neighborFinset j w).mp
        (Finset.mem_of_mem_erase (Finset.mem_inter.mp hw).2)).symm))))).1
  have hsub_eq : ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) +
      Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) =
      ∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) - 2 * θ s(w, j)) :=
    Finset.prod_congr rfl fun w _ ↦ (Real.cos_sub _ _).symm
  have hadd_eq : ∏ w ∈ K ∩ L, (Real.cos (2 * θ s(i, w)) * Real.cos (2 * θ s(w, j)) -
      Real.sin (2 * θ s(i, w)) * Real.sin (2 * θ s(w, j))) =
      ∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w) + 2 * θ s(w, j)) :=
    Finset.prod_congr rfl fun w _ ↦ (Real.cos_add _ _).symm
  rw [hsub_eq, hadd_eq, Finset.prod_mul_distrib] at hC
  have hK_split : ∏ k ∈ K, Real.cos (2 * θ s(i, k)) =
      (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(i, w))) := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter K L), Finset.sdiff_union_inter]
  have hL_split : ∏ l ∈ L, Real.cos (2 * θ s(l, j)) =
      (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) * (∏ w ∈ K ∩ L, Real.cos (2 * θ s(w, j))) := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter L K),
      Finset.sdiff_union_inter]
  rw [hK_split, hL_split]
  have hmul := mul_le_mul_of_nonneg_left hC (mul_nonneg hPK0 hPL0)
  linarith

end EprCircuit

/-! ### Formalization Note Counterexamples for Lemma `rotation_lemma_EPR` (`main.tex:276`) -/

section EprCounterexamples

/-- The 4-vertex diamond graph (`K_4` minus edge `(2, 3)`), where edge `(0, 1)` shares two common
neighbors `2` and `3`. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))))

/-- **Counterexample to equality in Lemma `rotation_lemma_EPR` (`main.tex:276`)**:
on `diamondGraph` (edge `(0, 1)` has two common neighbors `2, 3`) with `θ_{01} = 0` and
`θ_{02} = θ_{12} = θ_{03} = θ_{13} = π / 4`, the actual EPR energy on `(0, 1)` is `1`, strictly
exceeding the paper's formula `1 / 2`. -/
theorem epr_rotation_equality_counterexample :
    let θ : Sym2 (Fin 4) → ℝ := fun e ↦ if e = s((0 : Fin 4), 1) then 0 else Real.pi / 4
    let U := circuitUnitary diamondGraph (fun _ ↦ eprPauliP) θ
    let K := (diamondGraph.neighborFinset 0).erase 1
    let L := (diamondGraph.neighborFinset 1).erase 0
    stateEnergy (eprTerm (0 : Fin 4) 1) (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := Fin 4)).ofLp)) = 1 ∧
    (1 / 2 : ℝ) +
      (1 / 2 : ℝ) * (∏ k ∈ K, Real.cos (2 * θ s(0, k))) *
        (∏ l ∈ L, Real.cos (2 * θ s(l, 1))) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(0, 1)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(0, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, 1)))) = 1 / 2 := by
  intro θ U K L
  have hadj : diamondGraph.Adj 0 1 := by decide
  have hK : K = ({2, 3} : Finset (Fin 4)) := by decide
  have hL : L = ({2, 3} : Finset (Fin 4)) := by decide
  have hexact := epr_circuit_energy_exact diamondGraph θ hadj
  dsimp only at hexact
  have hKL : K \ L = ∅ := by rw [hK, hL]; decide
  have hLK : L \ K = ∅ := by rw [hK, hL]; decide
  have hI : K ∩ L = ({2, 3} : Finset (Fin 4)) := by rw [hK, hL]; decide
  have hθ01 : θ s((0 : Fin 4), 1) = 0 := by simp [θ]
  have hθ02 : θ s((0 : Fin 4), 2) = Real.pi / 4 := by
    simp [θ, show s((0 : Fin 4), 2) ≠ s(0, 1) by decide]
  have hθ03 : θ s((0 : Fin 4), 3) = Real.pi / 4 := by
    simp [θ, show s((0 : Fin 4), 3) ≠ s(0, 1) by decide]
  have hθ21 : θ s((2 : Fin 4), 1) = Real.pi / 4 := by
    simp [θ, show s((2 : Fin 4), 1) ≠ s(0, 1) by decide]
  have hθ31 : θ s((3 : Fin 4), 1) = Real.pi / 4 := by
    simp [θ, show s((3 : Fin 4), 1) ≠ s(0, 1) by decide]
  have hcos_half : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos_pi : Real.cos (2 * (Real.pi / 4) + 2 * (Real.pi / 4)) = -1 := by
    rw [show 2 * (Real.pi / 4) + 2 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  constructor
  · change stateEnergy (eprTerm (0 : Fin 4) 1)
      (WithLp.toLp 2 (circuitUnitary diamondGraph (fun _ ↦ eprPauliP) θ *ᵥ
        (allZeroKet (V := Fin 4)).ofLp)) = 1
    rw [hexact]
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∏ k ∈ K \ L, Real.cos (2 * θ s(0, k))) *
      (∏ l ∈ L \ K, Real.cos (2 * θ s(l, 1))) *
      (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(0, w) - 2 * θ s(w, 1))) +
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(0, w) + 2 * θ s(w, 1)))) / 2) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(0, 1)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(0, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, 1)))) = 1
    rw [hKL, hLK, hI, hθ01]
    simp [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide), hθ02, hθ03, hθ21, hθ31, hcos_pi]
    norm_num
  · rw [hK, hL, hθ01]
    simp [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide), hθ02, hθ03, hθ21, hθ31, hcos_half]

/-- **Counterexample to unconstrained `≥` in Lemma `rotation_lemma_EPR` (`main.tex:276`)**:
flipping `θ_{13}` to `-π / 4` on `diamondGraph` yields actual EPR energy `0 < 1 / 2`. -/
theorem epr_rotation_inequality_sign_counterexample :
    let θ : Sym2 (Fin 4) → ℝ := fun e ↦
      if e = s((0 : Fin 4), 1) then 0
      else if e = s((1 : Fin 4), 3) then -(Real.pi / 4)
      else Real.pi / 4
    let U := circuitUnitary diamondGraph (fun _ ↦ eprPauliP) θ
    let K := (diamondGraph.neighborFinset 0).erase 1
    let L := (diamondGraph.neighborFinset 1).erase 0
    stateEnergy (eprTerm (0 : Fin 4) 1) (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := Fin 4)).ofLp)) = 0 ∧
    (1 / 2 : ℝ) +
      (1 / 2 : ℝ) * (∏ k ∈ K, Real.cos (2 * θ s(0, k))) *
        (∏ l ∈ L, Real.cos (2 * θ s(l, 1))) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(0, 1)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(0, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, 1)))) = 1 / 2 := by
  intro θ U K L
  have hadj : diamondGraph.Adj 0 1 := by decide
  have hK : K = ({2, 3} : Finset (Fin 4)) := by decide
  have hL : L = ({2, 3} : Finset (Fin 4)) := by decide
  have hexact := epr_circuit_energy_exact diamondGraph θ hadj
  dsimp only at hexact
  have hKL : K \ L = ∅ := by rw [hK, hL]; decide
  have hLK : L \ K = ∅ := by rw [hK, hL]; decide
  have hI : K ∩ L = ({2, 3} : Finset (Fin 4)) := by rw [hK, hL]; decide
  have hθ01 : θ s((0 : Fin 4), 1) = 0 := by simp [θ]
  have hθ02 : θ s((0 : Fin 4), 2) = Real.pi / 4 := by
    simp [θ, show s((0 : Fin 4), 2) ≠ s(0, 1) by decide,
      show s((0 : Fin 4), 2) ≠ s(1, 3) by decide]
  have hθ03 : θ s((0 : Fin 4), 3) = Real.pi / 4 := by
    simp [θ, show s((0 : Fin 4), 3) ≠ s(0, 1) by decide,
      show s((0 : Fin 4), 3) ≠ s(1, 3) by decide]
  have hθ21 : θ s((2 : Fin 4), 1) = Real.pi / 4 := by
    simp [θ, show s((2 : Fin 4), 1) ≠ s(0, 1) by decide,
      show s((2 : Fin 4), 1) ≠ s(1, 3) by decide]
  have hθ31 : θ s((3 : Fin 4), 1) = -(Real.pi / 4) := by
    have h2 : s((3 : Fin 4), 1) = s(1, 3) := by decide
    simp [θ, h2]
  have hcos_half : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos_pi : Real.cos (2 * (Real.pi / 4) + 2 * (Real.pi / 4)) = -1 := by
    rw [show 2 * (Real.pi / 4) + 2 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  have hcos_sub_pi : Real.cos (2 * (Real.pi / 4) - 2 * -(Real.pi / 4)) = -1 := by
    rw [show 2 * (Real.pi / 4) - 2 * -(Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  constructor
  · change stateEnergy (eprTerm (0 : Fin 4) 1)
      (WithLp.toLp 2 (circuitUnitary diamondGraph (fun _ ↦ eprPauliP) θ *ᵥ
        (allZeroKet (V := Fin 4)).ofLp)) = 0
    rw [hexact]
    change (1 / 2 : ℝ) + (1 / 2 : ℝ) * (∏ k ∈ K \ L, Real.cos (2 * θ s(0, k))) *
      (∏ l ∈ L \ K, Real.cos (2 * θ s(l, 1))) *
      (((∏ w ∈ K ∩ L, Real.cos (2 * θ s(0, w) - 2 * θ s(w, 1))) +
        (∏ w ∈ K ∩ L, Real.cos (2 * θ s(0, w) + 2 * θ s(w, 1)))) / 2) +
      (1 / 2 : ℝ) * Real.sin (2 * θ s(0, 1)) *
        ((∏ k ∈ K, Real.cos (2 * θ s(0, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, 1)))) = 0
    rw [hKL, hLK, hI, hθ01]
    simp [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide), hθ02, hθ03, hθ21, hθ31, hcos_pi]
  · rw [hK, hL, hθ01]
    simp [Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide), hθ02, hθ03, hθ21, hθ31, hcos_half]

end EprCounterexamples

end Papers.arxiv_2209_02589
