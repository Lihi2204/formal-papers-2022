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

public import Papers.arxiv_2209_02589.CircuitEpr
public import Papers.arxiv_2209_02589.Starbound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic `1 / √2`-Approximation Algorithm for EPR (`arXiv:2209.02589`, Section 6.1)

This module formalizes Section 6.1 (Algorithm `alg_EPR` and Theorem at `main.tex:470-472` /
Theorem at `main.tex:95-97`) of Robbie King, *An Improved Approximation Algorithm for Quantum
Max-Cut* (`arXiv:2209.02589`):

- Edge angles `eprAngle` (`sin 2θ_{ij} = max(0, y_{ij})`), average `eprEta`, rotated state
  `eprRotatedState`, and deterministic algorithm output `eprAlgState` (Algorithm `alg_EPR`).
- Repaired per-edge lower bound `⟨g_{ij}⟩ ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2` (`main.tex:428`, valid
  on arbitrary graphs including triangles) and a compiling counterexample
  (`epr_edge_lemma_middle_ineq_counterexample`) refuting the literal middle `1/2 ≥ 1/2 + y + y^2/2`
  copy-paste typo at `main.tex:428`.
- Jensen's inequality (`epr_rotated_energy_ge`) and the deterministic `(1 / √2)`-approximation
  theorem (`epr_algorithm_energy_bounds`, `exists_epr_approximation_state`), plus a concrete
  non-vacuity witness on the weighted triangle `K_3`.
-/

public section

open Matrix Complex Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2209_02589

section EprAlg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lifted edge variable `y_{ij}` on unordered pairs `Sym2 V` (zero on diagonals). -/
noncomputable def yValEdge (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else yVal (le_refl 2) M i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, yVal_symm]⟩

theorem yValEdge_mk (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) {i j : V} (hij : i ≠ j) :
    yValEdge M s(i, j) = yVal (le_refl 2) M i j := by
  simp [yValEdge, hij]

/-- Edge rotation angle `θ_{ij}` in Algorithm `alg_EPR` (`main.tex:398-402`):
`sin(2θ_{ij}) = y_{ij}` if `y_{ij} ≥ 0`, and `0` otherwise. -/
noncomputable def eprAngle (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) (e : Sym2 V) : ℝ :=
  if 0 ≤ yValEdge M e then Real.arcsin (yValEdge M e) / 2 else 0

/-- Weighted average `η = ∑_{e} w_e y_e` (`main.tex:403, 462`). -/
noncomputable def eprEta (W : WeightedGraph V)
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) : ℝ :=
  ∑ e : Sym2 V, W.weight e * yValEdge M e

omit [DecidableEq V] in
private theorem totalWeight_eq_sum_univ (W : WeightedGraph V) :
    W.totalWeight = ∑ e : Sym2 V, W.weight e := by
  classical
  rw [W.totalWeight_eq_sum_edgeFinset]
  refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
  exact W.weight_eq_zero_of_not_mem e (by simpa using he)

theorem lasserreEprObj_eq_totalWeight_add_eprEta (W : WeightedGraph V)
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) :
    lasserreEprObj W (le_refl 2) M = W.totalWeight + eprEta W M := by
  rw [lasserreEprObj_eq_sum, totalWeight_eq_sum_univ]
  unfold eprEta
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      have h0 : W.weight s(i, i) = 0 := by
        have := W.weight_eq_zero_of_not_mem (e := s(i, i)) (by simp)
        exact this
      simp [h0]
    · rw [eprEdgeVal_mk (le_refl 2) M hij, yValEdge_mk M hij]
      ring

/-- The rotated circuit state `U |0⟩^{⊗ V}` constructed in Algorithm `alg_EPR` (`main.tex:404`). -/
noncomputable def eprRotatedState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) : EuclideanSpace ℂ (V → Fin 2) :=
  WithLp.toLp 2 (circuitUnitary W.graph (fun _ ↦ eprPauliP) (eprAngle M) *ᵥ
    (allZeroKet (V := V)).ofLp)

/-- Output quantum state of Algorithm `alg_EPR` (`main.tex:404`). -/
noncomputable def eprAlgState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) : EuclideanSpace ℂ (V → Fin 2) :=
  if Real.sqrt 2 - 1 ≤ eprEta W M then eprRotatedState W M else allZeroKet

private lemma norm_eprCircuitState (G : SimpleGraph V) [DecidableRel G.Adj] (θ : Sym2 V → ℝ) :
    ‖WithLp.toLp 2 (circuitUnitary G (fun _ ↦ eprPauliP) θ *ᵥ
      (allZeroKet (V := V)).ofLp)‖ = 1 := by
  let U := circuitUnitary G (fun _ ↦ eprPauliP) θ
  have hU_mem : U ∈ unitaryGroup (V → Fin 2) ℂ := by
    have hfun : (fun _ : V ↦ eprPauliP) = (fun _ : V ↦ eprPauliTriple.P) :=
      funext fun _ ↦ eprPauliTriple_P.symm
    dsimp only [U]
    rw [hfun]
    exact circuitUnitary_mem_unitaryGroup G (fun _ ↦ eprPauliTriple.P_herm) θ
  have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hsq : ‖WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp)‖ ^ 2 = 1 := by
    have h1 : ((‖WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp)‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← star_dotProduct_self_eq_norm_sq]
      change star (U *ᵥ (allZeroKet (V := V)).ofLp) ⬝ᵥ (U *ᵥ (allZeroKet (V := V)).ofLp) = 1
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hU, vecMul_one,
        star_dotProduct_self_eq_norm_sq, norm_allZeroKet]
      norm_num
    exact_mod_cast h1
  nlinarith [norm_nonneg (WithLp.toLp 2 (U *ᵥ (allZeroKet (V := V)).ofLp))]

theorem norm_eprRotatedState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) :
    ‖eprRotatedState W M‖ = 1 :=
  norm_eprCircuitState W.graph (eprAngle M)

theorem norm_eprAlgState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) :
    ‖eprAlgState W M‖ = 1 := by
  unfold eprAlgState
  split_ifs
  · exact norm_eprRotatedState W M
  · exact norm_allZeroKet

/-- On any edge `(i, j)`, the all-zero state achieves energy `1` on `g_{ij}`. -/
theorem stateEnergy_eprTerm_allZeroKet {i j : V} (hij : i ≠ j) :
    stateEnergy (eprTerm i j) (allZeroKet (V := V)) = 1 := by
  rw [stateEnergy_eq_re, eprTerm_eq_pauli_comb, allZeroKet_eq_productKet]
  have hone : star (productKet fun _ : V ↦ Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
      ((1 : Matrix (V → Fin 2) (V → Fin 2) ℂ) *ᵥ
        (productKet fun _ : V ↦ Cslib.Quantum.ket (0 : Fin 2)).ofLp) = 1 := by
    rw [one_mulVec, star_dotProduct_self_eq_norm_sq, norm_productKet]
    simp [Cslib.Quantum.norm_ket]
  have htwo (P : Matrix (Fin 2) (Fin 2) ℂ) :
      star (productKet fun _ : V ↦ Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
        (twoQubitOp i j P P *ᵥ (productKet fun _ : V ↦ Cslib.Quantum.ket (0 : Fin 2)).ofLp) =
        (star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ (P *ᵥ (Cslib.Quantum.ket (0 : Fin 2)).ofLp)) *
        (star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
          (P *ᵥ (Cslib.Quantum.ket (0 : Fin 2)).ofLp)) := by
    rw [twoQubitOp_eq_mul, singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily, kronFamily_mul,
      star_productKet_dotProduct_kronFamily_mulVec]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj, ← mul_assoc]
    simp only [Function.update_self, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      mul_one, one_mul]
    have hrest : ∏ q ∈ (Finset.univ.erase i).erase j,
        (star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
          ((Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i P q *
            Function.update (fun _ : V ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) j P q) *ᵥ
            (Cslib.Quantum.ket (0 : Fin 2)).ofLp)) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      have hqj : q ≠ j := (Finset.mem_erase.mp hq).1
      have hqi : q ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      rw [Function.update_of_ne hqi, Function.update_of_ne hqj, mul_one, one_mulVec,
        star_dotProduct_self_eq_norm_sq, Cslib.Quantum.norm_ket]
      norm_num
    rw [hrest, mul_one]
  have hX : star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
      (pauliX *ᵥ (Cslib.Quantum.ket (0 : Fin 2)).ofLp) = 0 := by
    simp [Cslib.Quantum.ket_apply, pauliX_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hY : star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
      (pauliY *ᵥ (Cslib.Quantum.ket (0 : Fin 2)).ofLp) = 0 := by
    simp [Cslib.Quantum.ket_apply, pauliY_apply, mulVec, dotProduct, Fin.sum_univ_two]
  have hZ : star (Cslib.Quantum.ket (0 : Fin 2)).ofLp ⬝ᵥ
      (pauliZ *ᵥ (Cslib.Quantum.ket (0 : Fin 2)).ofLp) = 1 := by
    simp [Cslib.Quantum.ket_apply, pauliZ_apply, mulVec, dotProduct]
  simp only [smul_mulVec, add_mulVec, sub_mulVec, dotProduct_smul, dotProduct_add, dotProduct_sub,
    smul_eq_mul, hone, htwo, hX, hY, hZ]
  norm_num

/-- The all-zero state achieves energy `W.totalWeight` (`= 1`) on `eprHamiltonian W`
(`main.tex:404, 466`). -/
theorem stateEnergy_eprHamiltonian_allZeroKet (W : WeightedGraph V) :
    stateEnergy (eprHamiltonian W) (allZeroKet (V := V)) = W.totalWeight := by
  rw [eprHamiltonian_eq_sum, stateEnergy_sum, totalWeight_eq_sum_univ]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [stateEnergy_real_smul]
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i = j
    · subst hij
      have h0 : W.weight s(i, i) = 0 := W.weight_eq_zero_of_not_mem (e := s(i, i)) (by simp)
      simp [h0]
    · rw [eprEdgeOp_mk hij, stateEnergy_eprTerm_allZeroKet hij, mul_one]

/-- **Repaired Lemma at `main.tex:426-430`** (valid on ALL graphs, including graphs with arbitrary
common neighbors): for every edge `i ~ j` and feasible `M`,
`⟨g_{ij}⟩ ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2`. -/
theorem epr_rotated_edge_energy_ge (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    {i j : V} (hadj : W.graph.Adj i j) :
    (1 / 2 : ℝ) + yVal (le_refl 2) M i j + (1 / 2 : ℝ) * (yVal (le_refl 2) M i j) ^ 2 ≤
      stateEnergy (eprTerm i j) (eprRotatedState W M) := by
  have hij : i ≠ j := W.graph.ne_of_adj hadj
  have hθ_range : ∀ e ∈ W.graph.edgeFinset, 0 ≤ eprAngle M e ∧ eprAngle M e ≤ Real.pi / 4 := by
    intro e he
    have hnd : ¬ e.IsDiag := W.graph.not_isDiag_of_mem_edgeSet (W.graph.mem_edgeFinset.mp he)
    unfold eprAngle
    split_ifs with h0
    · have h1 : yValEdge M e ≤ 1 := by
        induction e using Sym2.ind with
        | _ a b =>
          have hab : a ≠ b := by simpa using hnd
          rw [yValEdge_mk M hab]
          exact yVal_le_one (le_refl 2) hM a b
      constructor
      · exact div_nonneg (Real.arcsin_nonneg.mpr h0) (by norm_num)
      · linarith [Real.arcsin_le_pi_div_two (yValEdge M e)]
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hlb := rotation_lemma_EPR_lower_bound W.graph (eprAngle M) hθ_range hadj
  change _ ≤ stateEnergy (eprTerm i j) (eprRotatedState W M) at hlb
  let K := (W.graph.neighborFinset i).erase j
  let L := (W.graph.neighborFinset j).erase i
  have hcos_nonneg : ∀ e ∈ W.graph.edgeFinset, 0 ≤ Real.cos (2 * eprAngle M e) := fun e he ↦ by
    obtain ⟨h0, h1⟩ := hθ_range e he
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos_eq : ∀ u v : V, u ≠ v → Real.cos (2 * eprAngle M s(u, v)) =
      if 0 ≤ yVal (le_refl 2) M u v then
        Real.sqrt (1 - (yVal (le_refl 2) M u v) ^ 2) else 1 := by
    intro u v huv
    unfold eprAngle
    rw [yValEdge_mk M huv]
    split_ifs with h0
    · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.cos_arcsin]
    · simp
  have hsin_eq : ∀ u v : V, u ≠ v → Real.sin (2 * eprAngle M s(u, v)) =
      if 0 ≤ yVal (le_refl 2) M u v then yVal (le_refl 2) M u v else 0 := by
    intro u v huv
    unfold eprAngle
    rw [yValEdge_mk M huv]
    split_ifs with h0
    · rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.sin_arcsin
        (yVal_ge_neg_one (le_refl 2) hM huv) (yVal_le_one (le_refl 2) hM u v)]
    · simp
  have hprodK : ∏ k ∈ K, Real.cos (2 * eprAngle M s(i, k)) =
      ∏ k ∈ K.filter (fun k ↦ 0 ≤ yVal (le_refl 2) M i k),
        Real.sqrt (1 - (yVal (le_refl 2) M i k) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not K (fun k ↦ 0 ≤ yVal (le_refl 2) M i k)]
    have h1 : ∏ k ∈ K.filter (fun k ↦ 0 ≤ yVal (le_refl 2) M i k),
        Real.cos (2 * eprAngle M s(i, k)) =
        ∏ k ∈ K.filter (fun k ↦ 0 ≤ yVal (le_refl 2) M i k),
          Real.sqrt (1 - (yVal (le_refl 2) M i k) ^ 2) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hik : i ≠ k := W.graph.ne_of_adj ((W.graph.mem_neighborFinset i k).mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).1))
      rw [hcos_eq i k hik, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hk).2 h]
    have h2 : ∏ k ∈ K.filter (fun k ↦ ¬ 0 ≤ yVal (le_refl 2) M i k),
        Real.cos (2 * eprAngle M s(i, k)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hik : i ≠ k := W.graph.ne_of_adj ((W.graph.mem_neighborFinset i k).mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hk).1))
      rw [hcos_eq i k hik, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hk).2]
    rw [h1, h2, mul_one]
  have hprodL : ∏ l ∈ L, Real.cos (2 * eprAngle M s(l, j)) =
      ∏ l ∈ L.filter (fun l ↦ 0 ≤ yVal (le_refl 2) M j l),
        Real.sqrt (1 - (yVal (le_refl 2) M j l) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun l ↦ 0 ≤ yVal (le_refl 2) M j l)]
    have h1 : ∏ l ∈ L.filter (fun l ↦ 0 ≤ yVal (le_refl 2) M j l),
        Real.cos (2 * eprAngle M s(l, j)) =
        ∏ l ∈ L.filter (fun l ↦ 0 ≤ yVal (le_refl 2) M j l),
          Real.sqrt (1 - (yVal (le_refl 2) M j l) ^ 2) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hjl : j ≠ l := W.graph.ne_of_adj ((W.graph.mem_neighborFinset j l).mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hl).1))
      rw [Sym2.eq_swap, hcos_eq j l hjl,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hl).2 h]
    have h2 : ∏ l ∈ L.filter (fun l ↦ ¬ 0 ≤ yVal (le_refl 2) M j l),
        Real.cos (2 * eprAngle M s(l, j)) = 1 := by
      refine Finset.prod_eq_one fun l hl ↦ ?_
      have hjl : j ≠ l := W.graph.ne_of_adj ((W.graph.mem_neighborFinset j l).mp
        (Finset.mem_of_mem_erase (Finset.mem_filter.mp hl).1))
      rw [Sym2.eq_swap, hcos_eq j l hjl,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hl).2]
    rw [h1, h2, mul_one]
  let y := yVal (le_refl 2) M i j
  have hy_lo : -1 ≤ y := yVal_ge_neg_one (le_refl 2) hM hij
  have hy_hi : y ≤ 1 := yVal_le_one (le_refl 2) hM i j
  by_cases hy0 : 0 ≤ y
  · have hPK : Real.sqrt (1 - (1 - y) ^ 2) ≤ ∏ k ∈ K, Real.cos (2 * eprAngle M s(i, k)) := by
      rw [hprodK]
      simpa [y] using starbound_corollary_yVal_part2 (le_refl 2) hM W.graph hij
        (β := 1) zero_le_one le_rfl
    have hPL : Real.sqrt (1 - (1 - y) ^ 2) ≤ ∏ l ∈ L, Real.cos (2 * eprAngle M s(l, j)) := by
      rw [hprodL]
      simpa [y, yVal_symm (le_refl 2) M j i] using starbound_corollary_yVal_part2 (le_refl 2) hM
        W.graph hij.symm (β := 1) zero_le_one le_rfl
    have hrad : 0 ≤ 1 - (1 - y) ^ 2 := by nlinarith
    have hsqrt_ge_y : y ≤ Real.sqrt (1 - (1 - y) ^ 2) := by
      rw [Real.le_sqrt hy0 hrad]
      nlinarith
    have hprod_ge : 1 - (1 - y) ^ 2 ≤
        (∏ k ∈ K, Real.cos (2 * eprAngle M s(i, k))) *
        (∏ l ∈ L, Real.cos (2 * eprAngle M s(l, j))) := by
      have hmul := mul_le_mul hPK hPL (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _) hPK)
      rwa [Real.mul_self_sqrt hrad] at hmul
    have hsin_y : Real.sin (2 * eprAngle M s(i, j)) = y := by
      rw [hsin_eq i j hij, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h]
    rw [hsin_y] at hlb
    nlinarith [hPK, hPL, hsqrt_ge_y, hprod_ge, hlb]
  · have hsin_0 : Real.sin (2 * eprAngle M s(i, j)) = 0 := by
      rw [hsin_eq i j hij, ite_eq_right_iff.mpr fun h ↦ absurd h hy0]
    have hPK0 : 0 ≤ ∏ k ∈ K, Real.cos (2 * eprAngle M s(i, k)) :=
      Finset.prod_nonneg fun k hk ↦ hcos_nonneg _ (W.graph.mem_edgeFinset.mpr
        ((W.graph.mem_neighborFinset i k).mp (Finset.mem_of_mem_erase hk)))
    have hPL0 : 0 ≤ ∏ l ∈ L, Real.cos (2 * eprAngle M s(l, j)) :=
      Finset.prod_nonneg fun l hl ↦ hcos_nonneg _ (W.graph.mem_edgeFinset.mpr
        (((W.graph.mem_neighborFinset j l).mp (Finset.mem_of_mem_erase hl)).symm))
    rw [hsin_0] at hlb
    have hhalf_ge : (1 / 2 : ℝ) + y + (1 / 2 : ℝ) * y ^ 2 ≤ 1 / 2 := by nlinarith
    nlinarith [mul_nonneg hPK0 hPL0, hlb]

/-- **Counterexample to the literal middle inequality at `main.tex:428`**:
the paper printed `⟨g_{ij}⟩ ≥ 1/2 ≥ 1/2 + y_{ij} + (1/2) y_{ij}^2` unconditionally for all edges
(rather than only for `y_{ij} < 0` as in `main.tex:446`). On the unit-weight single-edge graph `W`
with an optimal `Lasserre_2(G)` matrix `M`, `y_{01} = 1`, so `1/2 + y_{01} + (1/2) y_{01}^2 = 2`,
refuting the literal second inequality `1/2 ≥ 1/2 + y_{01} + (1/2) y_{01}^2`. -/
theorem epr_edge_lemma_middle_ineq_counterexample :
    ∃ (W : WeightedGraph (Fin 2)) (M : Matrix (PauliBasis (Fin 2) 2) (PauliBasis (Fin 2) 2) ℝ),
      W.totalWeight = 1 ∧ W.graph.Adj 0 1 ∧ LasserreFeasible 2 M ∧
      lasserreEprObj W (le_refl 2) M = lasserreEprValue W 2 (le_refl 2) ∧
      yVal (le_refl 2) M 0 1 = 1 ∧
      ¬ ((1 / 2 : ℝ) ≥ (1 / 2 : ℝ) + yVal (le_refl 2) M 0 1 +
          (1 / 2 : ℝ) * (yVal (le_refl 2) M 0 1) ^ 2) := by
  let W : WeightedGraph (Fin 2) :=
    { graph := ⊤
      weight := fun e ↦ if e.IsDiag then 0 else 1
      weight_nonneg := fun e ↦ by split_ifs <;> norm_num
      weight_eq_zero_of_not_mem := fun e he ↦ by
        have hd : e.IsDiag := by
          induction e using Sym2.ind with
          | _ a b => simpa using he
        simp [hd] }
  have hW : W.totalWeight = 1 := by
    rw [WeightedGraph.totalWeight_eq_sum_edgeFinset]
    have hedges : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s((0 : Fin 2), 1)} := by decide
    simp [W, hedges]
  have hadj : W.graph.Adj 0 1 := by decide
  let θ : Sym2 (Fin 2) → ℝ := fun _ ↦ Real.pi / 4
  let ψ : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    WithLp.toLp 2 (circuitUnitary W.graph (fun _ ↦ eprPauliP) θ *ᵥ (allZeroKet (V := Fin 2)).ofLp)
  have hψ_norm : ‖ψ‖ = 1 := norm_eprCircuitState W.graph θ
  have hH_eq : eprHamiltonian W = eprTerm (0 : Fin 2) 1 := by
    rw [eprHamiltonian_eq_sum, Finset.sum_eq_single (s((0 : Fin 2), 1))]
    · have hnd : ¬ (s((0 : Fin 2), 1)).IsDiag := by decide
      simp [W, hnd, eprEdgeOp_mk (by decide : (0 : Fin 2) ≠ 1)]
    · intro e _ he
      have hd : e.IsDiag := by
        induction e using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;> simp_all
      simp [W, hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hψ_energy : stateEnergy (eprHamiltonian W) ψ = 2 := by
    rw [hH_eq]
    have hex := epr_circuit_energy_exact W.graph θ hadj
    have hK : (W.graph.neighborFinset (0 : Fin 2)).erase 1 = ∅ := by decide
    have hL : (W.graph.neighborFinset (1 : Fin 2)).erase 0 = ∅ := by decide
    dsimp only [ψ]
    rw [hex]
    simp only [hK, hL, Finset.prod_empty, θ]
    have hsin : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin]
    norm_num
  have hnorm_ge : 2 ≤ ‖eprHamiltonian W‖ := by
    rw [← hψ_energy]
    exact stateEnergy_le_norm (eprHamiltonian W) hψ_norm
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreEpr W 2 (le_refl 2)
  have heta : eprEta W M = yVal (le_refl 2) M 0 1 := by
    unfold eprEta
    rw [Finset.sum_eq_single (s((0 : Fin 2), 1))]
    · have hnd : ¬ (s((0 : Fin 2), 1)).IsDiag := by decide
      simp [W, hnd, yValEdge_mk M (by decide : (0 : Fin 2) ≠ 1)]
    · intro e _ he
      have hd : e.IsDiag := by
        induction e using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;> simp_all
      simp [W, hd]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hobj : lasserreEprObj W (le_refl 2) M = 1 + yVal (le_refl 2) M 0 1 := by
    rw [lasserreEprObj_eq_totalWeight_add_eprEta, hW, heta]
  have hy_ge : 1 ≤ yVal (le_refl 2) M 0 1 := by
    have h1 := norm_eprHamiltonian_le_lasserreEprValue W 2 (le_refl 2)
    linarith
  have hy_le : yVal (le_refl 2) M 0 1 ≤ 1 := yVal_le_one (le_refl 2) hM 0 1
  have hy_eq : yVal (le_refl 2) M 0 1 = 1 := le_antisymm hy_le hy_ge
  refine ⟨W, M, hW, hadj, hM, hopt, hy_eq, ?_⟩
  rw [hy_eq]
  norm_num

/-- **Jensen lower bound for the rotated EPR state (`main.tex:454-464`)**:
when `W.totalWeight = 1`, `⟨G⟩ ≥ 1/2 + η + (1/2) η^2`. -/
theorem epr_rotated_energy_ge (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (hW : W.totalWeight = 1)
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M) :
    (1 / 2 : ℝ) + eprEta W M + (1 / 2 : ℝ) * (eprEta W M) ^ 2 ≤
      stateEnergy (eprHamiltonian W) (eprRotatedState W M) := by
  rw [eprHamiltonian_eq_sum, stateEnergy_sum]
  have hterm : ∀ e : Sym2 V,
      W.weight e * ((1 / 2 : ℝ) + yValEdge M e + (1 / 2 : ℝ) * (yValEdge M e) ^ 2) ≤
        stateEnergy ((W.weight e : ℂ) • eprEdgeOp e) (eprRotatedState W M) := by
    intro e
    rw [stateEnergy_real_smul]
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hadj : W.graph.Adj i j
      · have hij : i ≠ j := W.graph.ne_of_adj hadj
        rw [eprEdgeOp_mk hij, yValEdge_mk M hij]
        exact mul_le_mul_of_nonneg_left (epr_rotated_edge_energy_ge W hM hadj) (W.weight_nonneg _)
      · have h0 : W.weight s(i, j) = 0 := W.weight_eq_zero_of_not_mem (e := s(i, j)) hadj
        simp [h0]
  have hsum : ∑ e : Sym2 V,
      W.weight e * ((1 / 2 : ℝ) + yValEdge M e + (1 / 2 : ℝ) * (yValEdge M e) ^ 2) ≤
      ∑ e : Sym2 V, stateEnergy ((W.weight e : ℂ) • eprEdgeOp e) (eprRotatedState W M) :=
    Finset.sum_le_sum fun e _ ↦ hterm e
  have hjensen : (eprEta W M) ^ 2 ≤ ∑ e : Sym2 V, W.weight e * (yValEdge M e) ^ 2 := by
    have hnonneg : 0 ≤ ∑ e : Sym2 V, W.weight e * (yValEdge M e - eprEta W M) ^ 2 :=
      Finset.sum_nonneg fun e _ ↦ mul_nonneg (W.weight_nonneg e) (sq_nonneg _)
    have hexp : ∑ e : Sym2 V, W.weight e * (yValEdge M e - eprEta W M) ^ 2 =
        (∑ e : Sym2 V, W.weight e * (yValEdge M e) ^ 2) -
          2 * eprEta W M * (∑ e : Sym2 V, W.weight e * yValEdge M e) +
          (eprEta W M) ^ 2 * (∑ e : Sym2 V, W.weight e) := by
      have hpt : ∀ e : Sym2 V, W.weight e * (yValEdge M e - eprEta W M) ^ 2 =
          W.weight e * (yValEdge M e) ^ 2 - 2 * eprEta W M * (W.weight e * yValEdge M e) +
          (eprEta W M) ^ 2 * W.weight e := fun e ↦ by ring
      simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have htot : (∑ e : Sym2 V, W.weight e) = 1 := by rw [← totalWeight_eq_sum_univ, hW]
    have heta : (∑ e : Sym2 V, W.weight e * yValEdge M e) = eprEta W M := rfl
    rw [hexp, htot, heta] at hnonneg
    linarith
  have hlin : ∑ e : Sym2 V, W.weight e *
      ((1 / 2 : ℝ) + yValEdge M e + (1 / 2 : ℝ) * (yValEdge M e) ^ 2) =
      (1 / 2 : ℝ) * W.totalWeight + eprEta W M +
        (1 / 2 : ℝ) * (∑ e : Sym2 V, W.weight e * (yValEdge M e) ^ 2) := by
    have hpt : ∀ e : Sym2 V,
        W.weight e * ((1 / 2 : ℝ) + yValEdge M e + (1 / 2 : ℝ) * (yValEdge M e) ^ 2) =
        (1 / 2 : ℝ) * W.weight e + W.weight e * yValEdge M e +
        (1 / 2 : ℝ) * (W.weight e * (yValEdge M e) ^ 2) := fun e ↦ by ring
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← totalWeight_eq_sum_univ]
    rfl
  rw [hlin, hW] at hsum
  linarith

/-- **Theorem (`main.tex:470-472`)**: for any weighted graph with `W.totalWeight = 1` and any
optimal solution `M` to `\text{Lasserre}_2(G)`, the deterministic output state `eprAlgState W M`
of Algorithm `alg_EPR` satisfies
`(1 / √2) ‖G‖ ≤ (1 / √2) Lasserre_2(G) ≤ ⟨G⟩ ≤ ‖G‖`. -/
theorem epr_algorithm_energy_bounds (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    (hW : W.totalWeight = 1)
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    (hopt : lasserreEprObj W (le_refl 2) M = lasserreEprValue W 2 (le_refl 2)) :
    (1 / Real.sqrt 2) * ‖eprHamiltonian W‖ ≤
        stateEnergy (eprHamiltonian W) (eprAlgState W M) ∧
      stateEnergy (eprHamiltonian W) (eprAlgState W M) ≤ ‖eprHamiltonian W‖ := by
  have hnorm_le_sdp : ‖eprHamiltonian W‖ ≤ lasserreEprValue W 2 (le_refl 2) :=
    norm_eprHamiltonian_le_lasserreEprValue W 2 (le_refl 2)
  have hsdp_eq : lasserreEprValue W 2 (le_refl 2) = 1 + eprEta W M := by
    rw [← hopt, lasserreEprObj_eq_totalWeight_add_eprEta, hW]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hupper : stateEnergy (eprHamiltonian W) (eprAlgState W M) ≤ ‖eprHamiltonian W‖ :=
    stateEnergy_le_norm (eprHamiltonian W) (norm_eprAlgState W M)
  have hlower_sdp : (1 / Real.sqrt 2) * (1 + eprEta W M) ≤
      stateEnergy (eprHamiltonian W) (eprAlgState W M) := by
    unfold eprAlgState
    split_ifs with hη
    · have hrot := epr_rotated_energy_ge W hW hM
      have halg : (1 / Real.sqrt 2) * (1 + eprEta W M) ≤
          (1 / 2 : ℝ) + eprEta W M + (1 / 2 : ℝ) * (eprEta W M) ^ 2 := by
        have hsq_nonneg : 0 ≤ (eprEta W M + 1 - Real.sqrt 2) ^ 2 := sq_nonneg _
        have hmul : 1 + eprEta W M ≤
            Real.sqrt 2 * ((1 / 2 : ℝ) + eprEta W M + (1 / 2 : ℝ) * (eprEta W M) ^ 2) := by
          have hid : Real.sqrt 2 * ((1 / 2 : ℝ) + eprEta W M + (1 / 2 : ℝ) * (eprEta W M) ^ 2) -
              (1 + eprEta W M) =
              (Real.sqrt 2 / 2) * (eprEta W M + 1 - Real.sqrt 2) ^ 2 +
              (eprEta W M - (Real.sqrt 2 - 1)) := by
            linear_combination (eprEta W M + 1 - Real.sqrt 2 / 2) * hs2_sq
          nlinarith [hs2_pos, hsq_nonneg, hη, hid]
        rw [one_div, inv_mul_le_iff₀ hs2_pos]
        exact hmul
      linarith
    · rw [stateEnergy_eprHamiltonian_allZeroKet, hW]
      rw [one_div, inv_mul_le_iff₀ hs2_pos]
      linarith
  have hlower : (1 / Real.sqrt 2) * ‖eprHamiltonian W‖ ≤
      stateEnergy (eprHamiltonian W) (eprAlgState W M) := by
    have h1 : (1 / Real.sqrt 2) * ‖eprHamiltonian W‖ ≤ (1 / Real.sqrt 2) * (1 + eprEta W M) := by
      rw [← hsdp_eq]
      exact mul_le_mul_of_nonneg_left hnorm_le_sdp (by positivity)
    linarith
  exact ⟨hlower, hupper⟩

/-- **Theorem (`main.tex:95-97`, `main.tex:470-472`)**: for every weighted graph `W` with
`W.totalWeight = 1`, there exists a unit `n`-qubit quantum state (produced deterministically by
Algorithm `alg_EPR`) achieving `(1 / √2) ‖G‖ ≤ ⟨ψ|G|ψ⟩ ≤ ‖G‖`. -/
theorem exists_epr_approximation_state (W : WeightedGraph V)
    (hW : W.totalWeight = 1) :
    ∃ ψ : EuclideanSpace ℂ (V → Fin 2), ‖ψ‖ = 1 ∧
      (1 / Real.sqrt 2) * ‖eprHamiltonian W‖ ≤ stateEnergy (eprHamiltonian W) ψ ∧
      stateEnergy (eprHamiltonian W) ψ ≤ ‖eprHamiltonian W‖ := by
  classical
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreEpr W 2 (le_refl 2)
  obtain ⟨hlo, hhi⟩ := epr_algorithm_energy_bounds W hW hM hopt
  exact ⟨eprAlgState W M, norm_eprAlgState W M, hlo, hhi⟩

/-- Joint non-vacuity witness for `epr_algorithm_energy_bounds` on the uniformly weighted triangle
graph `K_3` (`Fin 3`, total weight `1`). -/
theorem epr_algorithm_nonvacuous_triangle :
    ∃ (W : WeightedGraph (Fin 3)) (_ : DecidableRel W.graph.Adj)
      (M : Matrix (PauliBasis (Fin 3) 2) (PauliBasis (Fin 3) 2) ℝ),
      W.totalWeight = 1 ∧ LasserreFeasible 2 M ∧
      lasserreEprObj W (le_refl 2) M = lasserreEprValue W 2 (le_refl 2) ∧
      (1 / Real.sqrt 2) * ‖eprHamiltonian W‖ ≤
        stateEnergy (eprHamiltonian W) (eprAlgState W M) := by
  let W : WeightedGraph (Fin 3) :=
    { graph := ⊤
      weight := fun e ↦ if e.IsDiag then 0 else (1 / 3 : ℝ)
      weight_nonneg := fun e ↦ by split_ifs <;> norm_num
      weight_eq_zero_of_not_mem := fun e he ↦ by
        have hd : e.IsDiag := by
          induction e using Sym2.ind with
          | _ a b =>
            simpa using he
        simp [hd] }
  have hW : W.totalWeight = 1 := by
    rw [WeightedGraph.totalWeight_eq_sum_edgeFinset]
    have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
    have hsum : ∑ e ∈ W.graph.edgeFinset, W.weight e =
        ∑ _e ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, (1 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnd : ¬ e.IsDiag := W.graph.not_isDiag_of_mem_edgeSet (W.graph.mem_edgeFinset.mp he)
      simp [W, hnd]
    rw [hsum, Finset.sum_const, hcard]
    norm_num
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreEpr W 2 (le_refl 2)
  exact ⟨W, inferInstance, M, hW, hM, hopt,
    (epr_algorithm_energy_bounds W hW hM hopt).1⟩

end EprAlg

end Papers.arxiv_2209_02589
