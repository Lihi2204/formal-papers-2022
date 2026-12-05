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

public import Papers.arxiv_2209_02589.CircuitQmc
public import Papers.arxiv_2209_02589.QmcAnalysis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `0.582`-Approximation Algorithm for Quantum Max-Cut (`arXiv:2209.02589`, Section 6.2 & Theorem 1)

This module formalizes Section 6.2 (Algorithm `alg_QMC`, Lemma `beta_lower_bound`, Theorem at
`main.tex:576-578`) and Theorem 1 (`main.tex:91-93`) of Robbie King, *An Improved Approximation
Algorithm for Quantum Max-Cut* (`arXiv:2209.02589`):

- Edge angles `qmcAngle` (`sin 2θ_{ij} = β x_{ij}` if `x_{ij} ≥ 0`, else `0`).
- **Lemma `beta_lower_bound`** (`qmc_rotated_edge_energy_ge`, `main.tex:537-563`), proved
  unconditionally on arbitrary simple graphs (including graphs with triangles) via
  `qmc_circuit_expected_energy_lower_bound` and `starbound_commonNeighbor_prod_ge`.
- **Algorithm `alg_QMC`** (`qmcAlgState`), expected energy bounds
  (`qmc_algorithm_expected_energy_ge_lasserre`, `qmc_algorithm_expected_energy_bounds`), and
  **Theorem 1** (`exists_qmc_approximation_state`), plus joint non-vacuity witnesses on `K_2` and
  `K_3`.
-/

public section

open Matrix Complex Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2209_02589

/-! ### Edge angles and Lemma `beta_lower_bound` (`main.tex:504-563`) -/

section QmcEdgeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lifted edge variable `x_{ij}` on unordered pairs `Sym2 V` (zero on diagonals). -/
noncomputable def xValEdge (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ if i = j then 0 else xVal (le_refl 2) M i j, fun i j ↦ by
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, xVal_symm]⟩

/-- Evaluation of `xValEdge` on distinct vertices. -/
theorem xValEdge_mk (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ) {i j : V} (hij : i ≠ j) :
    xValEdge M s(i, j) = xVal (le_refl 2) M i j := by
  simp [xValEdge, hij]

/-- Edge rotation angle `θ_{ij}` in Algorithm `alg_QMC` (`main.tex:504-508, 523-529`):
`sin(2 θ_{ij}) = β x_{ij}` if `x_{ij} ≥ 0`, and `0` otherwise. -/
noncomputable def qmcAngle (β : ℝ) (M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ)
    (e : Sym2 V) : ℝ :=
  if 0 ≤ xValEdge M e then Real.arcsin (β * xValEdge M e) / 2 else 0

/-- `sin(2 θ_{ij}) = max(0, β x_{ij})` for `β ∈ [0, 1]` and feasible `M`. -/
theorem sin_two_mul_qmcAngle {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    {i j : V} (hij : i ≠ j) :
    Real.sin (2 * qmcAngle β M s(i, j)) =
      if 0 ≤ xVal (le_refl 2) M i j then β * xVal (le_refl 2) M i j else 0 := by
  unfold qmcAngle
  rw [xValEdge_mk M hij]
  split_ifs with hx
  · have hle : β * xVal (le_refl 2) M i j ≤ 1 := by
      have hx1 : xVal (le_refl 2) M i j ≤ 1 := xVal_le_one (le_refl 2) hM i j
      nlinarith
    have hge : -1 ≤ β * xVal (le_refl 2) M i j := by
      have : 0 ≤ β * xVal (le_refl 2) M i j := mul_nonneg hβ0 hx
      linarith
    rw [show 2 * (Real.arcsin (β * xVal (le_refl 2) M i j) / 2) =
        Real.arcsin (β * xVal (le_refl 2) M i j) by ring]
    exact Real.sin_arcsin hge hle
  · simp

/-- `cos(2 θ_{ij}) = √(1 - max(0, β x_{ij})²)` for `β ∈ [0, 1]` and feasible `M`. -/
theorem cos_two_mul_qmcAngle {β : ℝ}
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ}
    {i j : V} (hij : i ≠ j) :
    Real.cos (2 * qmcAngle β M s(i, j)) =
      Real.sqrt (1 -
        (if 0 ≤ xVal (le_refl 2) M i j then β * xVal (le_refl 2) M i j else 0) ^ 2) := by
  unfold qmcAngle
  rw [xValEdge_mk M hij]
  split_ifs with hx
  · rw [show 2 * (Real.arcsin (β * xVal (le_refl 2) M i j) / 2) =
        Real.arcsin (β * xVal (le_refl 2) M i j) by ring]
    exact Real.cos_arcsin (β * xVal (le_refl 2) M i j)
  · simp

/-- **Lemma `beta_lower_bound` (`main.tex:537-563`) on ARBITRARY simple graphs**:
for any simple graph `G`, unit Bloch vectors `v`, `β ∈ [0, 1]`, feasible `Lasserre_2` matrix `M`,
and edge `(i, j)` of `G`, the angle-averaged QMC circuit edge energy satisfies
`((1 - v_i · v_j) / 2) * qmcFactor β x_{ij} ≤ 𝔼_φ[⟨h_{ij}⟩(φ)]`. -/
theorem qmc_rotated_edge_energy_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    {i j : V} (hadj : G.Adj i j) :
    ((1 - v i ⬝ᵥ v j) / 2) * qmcFactor β (xVal (le_refl 2) M i j) ≤
      ∫ φ, stateEnergy (qmcTerm i j) (qmcCircuitState G v (qmcAngle β M) φ)
        ∂qmcAngleMeasure V := by
  have hij : i ≠ j := G.ne_of_adj hadj
  let θ := qmcAngle β M
  let x := xVal (le_refl 2) M i j
  let E := (1 - v i ⬝ᵥ v j) / 2
  let K := (G.neighborFinset i).erase j
  let L := (G.neighborFinset j).erase i
  let a : V → ℝ := fun k ↦ if 0 ≤ xVal (le_refl 2) M i k then β * xVal (le_refl 2) M i k else 0
  let b : V → ℝ := fun l ↦ if 0 ≤ xVal (le_refl 2) M l j then β * xVal (le_refl 2) M l j else 0
  have hE0 : 0 ≤ E := by
    have hnorm := (norm_qmcCoupling (hv i) (hv j)).1
    have hnn : 0 ≤ ‖qmcCouplingPlus (v i) (v j)‖ := norm_nonneg _
    dsimp only [E]; linarith
  have ha0 : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; split_ifs with h
    · exact mul_nonneg hβ0 h
    · exact le_rfl
  have hb0 : ∀ l, 0 ≤ b l := fun l ↦ by
    dsimp only [b]; split_ifs with h
    · exact mul_nonneg hβ0 h
    · exact le_rfl
  have ha_sin (k : V) (hk : k ∈ K) : Real.sin (2 * θ s(i, k)) = a k := by
    have hik : i ≠ k := G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)
    exact sin_two_mul_qmcAngle hβ0 hβ1 hM hik
  have ha_cos (k : V) (hk : k ∈ K) : Real.cos (2 * θ s(i, k)) = Real.sqrt (1 - (a k) ^ 2) := by
    have hik : i ≠ k := G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)
    exact cos_two_mul_qmcAngle hik
  have hb_sin (l : V) (hl : l ∈ L) : Real.sin (2 * θ s(l, j)) = b l := by
    have hlj : l ≠ j :=
      (G.ne_of_adj ((G.mem_neighborFinset j l).mp (Finset.mem_erase.mp hl).2)).symm
    exact sin_two_mul_qmcAngle hβ0 hβ1 hM hlj
  have hb_cos (l : V) (hl : l ∈ L) : Real.cos (2 * θ s(l, j)) = Real.sqrt (1 - (b l) ^ 2) := by
    have hlj : l ≠ j :=
      (G.ne_of_adj ((G.mem_neighborFinset j l).mp (Finset.mem_erase.mp hl).2)).symm
    exact cos_two_mul_qmcAngle hlj
  have hsum_a_split : ∑ k ∈ K \ L, a k + ∑ w ∈ K ∩ L, a w = ∑ k ∈ K, a k := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter K L), Finset.sdiff_union_inter]
  have hsum_b_split : ∑ l ∈ L \ K, b l + ∑ w ∈ K ∩ L, b w = ∑ l ∈ L, b l := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter L K),
      Finset.sdiff_union_inter]
  have hsum_a_filter : ∑ k ∈ K, a k =
      β * ∑ k ∈ K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k), xVal (le_refl 2) M i k := by
    rw [Finset.mul_sum, Finset.sum_filter]
  have hsum_b_filter : ∑ l ∈ L, b l =
      β * ∑ l ∈ L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l), xVal (le_refl 2) M j l := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ by
      simp only [b, xVal_symm (le_refl 2) M l j]
  have hi_not_K : i ∉ K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k) := fun h ↦
    G.loopless.irrefl i
      ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
  have hj_not_L : j ∉ L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l) := fun h ↦
    G.loopless.irrefl j
      ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
  have hj_not_Kf : j ∉ K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k) := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hi_not_Lf : i ∉ L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l) := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hVV_lb (B : ℝ) (hB1 : B ≤ 1) (hsumA : ∑ k ∈ K, a k ≤ B) (hsumB : ∑ l ∈ L, b l ≤ B)
      (φ : V → AddCircle (2 * Real.pi)) :
      1 - B ^ 2 ≤
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) *
        (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        qmcCommonEvenProd (K ∩ L)
          (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
          (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
          (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) := by
    have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun k _ ↦ ha0 k) hsumA
    have hsq : Real.sqrt (1 - B ^ 2) * Real.sqrt (1 - B ^ 2) = 1 - B ^ 2 :=
      Real.mul_self_sqrt (by nlinarith)
    rw [← hsq]
    have hPK : ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k)) =
        ∏ k ∈ K \ L, Real.sqrt (1 - (a k) ^ 2) :=
      Finset.prod_congr rfl fun k hk ↦ ha_cos k (Finset.sdiff_subset hk)
    have hPL : ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j)) =
        ∏ l ∈ L \ K, Real.sqrt (1 - (b l) ^ 2) :=
      Finset.prod_congr rfl fun l hl ↦ hb_cos l (Finset.sdiff_subset hl)
    have hEven : qmcCommonEvenProd (K ∩ L)
        (fun w ↦ Real.cos (2 * θ s(i, w))) (fun w ↦ Real.cos (2 * θ s(w, j)))
        (fun w ↦ Real.sin (2 * θ s(i, w))) (fun w ↦ Real.sin (2 * θ s(w, j)))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) =
        commonNeighborEvenProd (K ∩ L) a b
          (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) := by
      have h1 := qmcCommonEvenProd_eq_commonNeighborEvenProd (K ∩ L)
        (fun w ↦ 2 * θ s(i, w)) (fun w ↦ 2 * θ s(w, j))
        (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j))
        (fun w hw ↦ by
          rw [ha_cos w (Finset.mem_of_mem_inter_left hw)]
          exact Real.sqrt_nonneg _)
        (fun w hw ↦ by
          rw [hb_cos w (Finset.mem_of_mem_inter_right hw)]
          exact Real.sqrt_nonneg _)
      rw [h1, commonNeighborEvenProd_eq, commonNeighborEvenProd_eq]
      congr 1; congr 1
      · refine Finset.prod_congr rfl fun w hw ↦ by
          rw [ha_sin w (Finset.mem_of_mem_inter_left hw),
            hb_sin w (Finset.mem_of_mem_inter_right hw)]
      · refine Finset.prod_congr rfl fun w hw ↦ by
          rw [ha_sin w (Finset.mem_of_mem_inter_left hw),
            hb_sin w (Finset.mem_of_mem_inter_right hw)]
    rw [hPK, hPL, hEven]
    exact starbound_commonNeighbor_prod_ge (K \ L) (L \ K) (K ∩ L) a b
      (fun w ↦ qmcEdgeSign v φ s(i, w) * qmcEdgeSign v φ s(w, j)) B B
      (fun k _ ↦ ha0 k) (fun l _ ↦ hb0 l) (fun w _ ↦ ha0 w) (fun w _ ↦ hb0 w)
      (fun w _ ↦ by
        rcases qmcEdgeSign_eq_one_or_neg_one v φ s(i, w) with h1 | h1 <;>
        rcases qmcEdgeSign_eq_one_or_neg_one v φ s(w, j) with h2 | h2 <;>
        simp [h1, h2])
      (by linarith) hB1 (by linarith) hB1
  by_cases hx : 0 ≤ x
  · -- Case 1: `x_{ij} ≥ 0`
    have hx1 : x ≤ 1 := xVal_le_one (le_refl 2) hM i j
    have hsumA : ∑ k ∈ K, a k ≤ β * (1 - x) := by
      rw [hsum_a_filter]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      have hi_ins : i ∉ insert j (K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k)) := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hmem
        · exact hij rfl
        · exact hi_not_K hmem
      have hst := starbound_xVal (le_refl 2) hM i
        (insert j (K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k))) hi_ins
      rw [Finset.sum_insert hj_not_Kf] at hst
      linarith
    have hsumB : ∑ l ∈ L, b l ≤ β * (1 - x) := by
      rw [hsum_b_filter]
      refine mul_le_mul_of_nonneg_left ?_ hβ0
      have hj_ins : j ∉ insert i (L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l)) := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hmem
        · exact hij rfl
        · exact hj_not_L hmem
      have hst := starbound_xVal (le_refl 2) hM j
        (insert i (L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l))) hj_ins
      rw [Finset.sum_insert hi_not_Lf, xVal_symm (le_refl 2) M j i] at hst
      linarith
    have hB1 : β * (1 - x) ≤ 1 := by nlinarith
    have hlow := qmc_circuit_expected_energy_lower_bound G hv θ hadj
      (1 - (β * (1 - x)) ^ 2) (hVV_lb (β * (1 - x)) hB1 hsumA hsumB)
    dsimp only at hlow
    have hsin_ij : Real.sin (2 * θ s(i, j)) = β * x := by
      rw [sin_two_mul_qmcAngle hβ0 hβ1 hM hij]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
    have hprodK : Real.sqrt (1 - β ^ 2 * (1 - x) ^ 2) ≤ ∏ k ∈ K, Real.cos (2 * θ s(i, k)) := by
      have hsub : ∏ k ∈ K, Real.cos (2 * θ s(i, k)) =
          ∏ k ∈ K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k),
            Real.sqrt (1 - β ^ 2 * (xVal (le_refl 2) M i k) ^ 2) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [ha_cos k hk]
        dsimp only [a]
        split_ifs <;> simp [mul_pow]
      rw [hsub]
      exact starbound_corollary_xVal_part2 (le_refl 2) hM G hij hβ0 hβ1
    have hprodL : Real.sqrt (1 - β ^ 2 * (1 - x) ^ 2) ≤ ∏ l ∈ L, Real.cos (2 * θ s(l, j)) := by
      have hsub : ∏ l ∈ L, Real.cos (2 * θ s(l, j)) =
          ∏ l ∈ L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l),
            Real.sqrt (1 - β ^ 2 * (xVal (le_refl 2) M j l) ^ 2) := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun l hl ↦ ?_
        rw [hb_cos l hl]
        dsimp only [b]
        rw [xVal_symm (le_refl 2) M l j]
        split_ifs <;> simp [mul_pow]
      rw [hsub]
      have h := starbound_corollary_xVal_part2 (le_refl 2) hM G hij.symm hβ0 hβ1
      rwa [xVal_symm (le_refl 2) M j i] at h
    have hlin := sqrt_one_sub_beta_sq_ge_linear hβ0 hβ1 hx hx1
    have hterm_ge :
        (2 / Real.pi) * β * x * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x) ≤
        (1 / Real.pi) * Real.sin (2 * θ s(i, j)) *
          ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) := by
      rw [hsin_ij]
      have hc0 : 0 ≤ (1 / Real.pi) * (β * x) := by have := Real.pi_pos; positivity
      have hsum_cos : 2 * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x) ≤
          (∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j))) := by
        linarith
      calc
        (2 / Real.pi) * β * x * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x) =
            (1 / Real.pi) * (β * x) *
              (2 * (Real.sqrt (1 - β ^ 2) + (1 - Real.sqrt (1 - β ^ 2)) * x)) := by ring
        _ ≤ (1 / Real.pi) * (β * x) *
              ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) :=
          mul_le_mul_of_nonneg_left hsum_cos hc0
    have hbr_ge : qmcFactor β x ≤
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 - (β * (1 - x)) ^ 2) +
        (1 / Real.pi) * Real.sin (2 * θ s(i, j)) *
          ((∏ k ∈ K, Real.cos (2 * θ s(i, k))) + (∏ l ∈ L, Real.cos (2 * θ s(l, j)))) := by
      rw [qmcFactor_eq]
      have hsq : (β * (1 - x)) ^ 2 = β ^ 2 * (1 - x) ^ 2 := by ring
      rw [hsq]
      linarith
    have hmul_E := mul_le_mul_of_nonneg_left hbr_ge hE0
    dsimp only [E, K, L, θ, x] at hmul_E hlow ⊢
    linarith
  · -- Case 2: `x_{ij} < 0`
    have hx_le : x ≤ 0 := le_of_not_ge hx
    have hx_ge : -1 ≤ x := xVal_ge_neg_one (le_refl 2) hM hij
    have hsumA : ∑ k ∈ K, a k ≤ β := by
      rw [hsum_a_filter]
      have hst := starbound_xVal (le_refl 2) hM i
        (K.filter (fun k ↦ 0 ≤ xVal (le_refl 2) M i k)) hi_not_K
      have := mul_le_mul_of_nonneg_left hst hβ0
      linarith
    have hsumB : ∑ l ∈ L, b l ≤ β := by
      rw [hsum_b_filter]
      have hst := starbound_xVal (le_refl 2) hM j
        (L.filter (fun l ↦ 0 ≤ xVal (le_refl 2) M j l)) hj_not_L
      have := mul_le_mul_of_nonneg_left hst hβ0
      linarith
    have hlow := qmc_circuit_expected_energy_lower_bound G hv θ hadj
      (1 - β ^ 2) (hVV_lb β hβ1 hsumA hsumB)
    dsimp only at hlow
    have hsin_ij : Real.sin (2 * θ s(i, j)) = 0 := by
      rw [sin_two_mul_qmcAngle hβ0 hβ1 hM hij]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    rw [hsin_ij, mul_zero, zero_mul, add_zero] at hlow
    have hfac := qmcFactor_le_of_nonpos hβ0 hβ1 hx_ge hx_le
    have hmul_E := mul_le_mul_of_nonneg_left hfac hE0
    dsimp only [E, θ, x] at hmul_E hlow ⊢
    linarith

end QmcEdgeBound

/-! ### Algorithm `alg_QMC` and Theorem 1 (`main.tex:91-93, 496-518, 576-586`) -/

section QmcAlg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Randomized output state of Algorithm `alg_QMC` (`main.tex:496-518`) on weighted graph `W`
given a feasible `Lasserre_2` solution `M`, Gaussian rounding draw `g : Fin 3 → ℝ^V`, and random
transverse axis angles `φ : V → AddCircle (2π)`. -/
noncomputable def qmcAlgState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    (g : Fin 3 → EuclideanSpace ℝ V) (φ : V → AddCircle (2 * Real.pi)) :
    EuclideanSpace ℂ (V → Fin 2) :=
  qmcCircuitState W.graph (gpBlochVec (by decide) hM g) (qmcAngle qmcOptimalBeta M) φ

/-- Every draw of `qmcAlgState` is a unit `n`-qubit quantum state. -/
theorem norm_qmcAlgState (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    (g : Fin 3 → EuclideanSpace ℝ V) (φ : V → AddCircle (2 * Real.pi)) :
    ‖qmcAlgState W hM g φ‖ = 1 :=
  norm_qmcCircuitState W.graph (gpBlochVec_dotProduct_self (by decide) hM g)
    (qmcAngle qmcOptimalBeta M) φ

/-! #### Joint measurability and integrability of the randomized circuit energy -/

private theorem measurable_blochBasis1 : Measurable blochBasis1 := by
  have hfn : blochBasis1 = fun v : Fin 3 → ℝ ↦
      if |v 0| ≤ 1 / 2 then
        ![0, -v 2 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2), v 1 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2)]
      else
        ![-v 1 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2), v 0 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2), 0] := by
    funext v
    by_cases h : |v 0| ≤ 1 / 2
    · rw [blochBasis1_of_abs_le h, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    · rw [blochBasis1_of_abs_gt (lt_of_not_ge h), ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
  rw [hfn]
  have hc (a : Fin 3) : Measurable (fun v : Fin 3 → ℝ ↦ v a) := measurable_pi_apply a
  have hcond : MeasurableSet { v : Fin 3 → ℝ | |v 0| ≤ 1 / 2 } :=
    measurableSet_le (continuous_abs.measurable.comp (hc 0)) measurable_const
  have hr1 : Measurable fun v : Fin 3 → ℝ ↦ Real.sqrt (v 1 ^ 2 + v 2 ^ 2) :=
    Real.continuous_sqrt.measurable.comp (((hc 1).pow_const 2).add ((hc 2).pow_const 2))
  have hr2 : Measurable fun v : Fin 3 → ℝ ↦ Real.sqrt (v 0 ^ 2 + v 1 ^ 2) :=
    Real.continuous_sqrt.measurable.comp (((hc 0).pow_const 2).add ((hc 1).pow_const 2))
  have hb1 : Measurable fun v : Fin 3 → ℝ ↦
      (![0, -v 2 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2), v 1 / Real.sqrt (v 1 ^ 2 + v 2 ^ 2)] :
        Fin 3 → ℝ) := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    fin_cases a
    · exact measurable_const
    · exact (hc 2).neg.div hr1
    · exact (hc 1).div hr1
  have hb2 : Measurable fun v : Fin 3 → ℝ ↦
      (![-v 1 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2), v 0 / Real.sqrt (v 0 ^ 2 + v 1 ^ 2), 0] :
        Fin 3 → ℝ) := by
    refine measurable_pi_iff.mpr fun a ↦ ?_
    fin_cases a
    · exact (hc 1).neg.div hr2
    · exact (hc 0).div hr2
    · exact measurable_const
  exact Measurable.ite hcond hb1 hb2

private theorem measurable_blochBasis2 : Measurable blochBasis2 := by
  have hc (a : Fin 3) : Measurable (fun v : Fin 3 → ℝ ↦ v a) := measurable_pi_apply a
  have hb1 (a : Fin 3) : Measurable (fun v : Fin 3 → ℝ ↦ blochBasis1 v a) :=
    (measurable_pi_apply a).comp measurable_blochBasis1
  refine measurable_pi_iff.mpr fun a ↦ ?_
  have hfn (v : Fin 3 → ℝ) : blochBasis2 v a = cross3 v (blochBasis1 v) a := by
    rw [blochBasis2_eq_cross3]
  simp_rw [hfn, cross3_eq]
  fin_cases a
  · exact ((hc 1).mul (hb1 2)).sub ((hc 2).mul (hb1 1))
  · exact ((hc 2).mul (hb1 0)).sub ((hc 0).mul (hb1 2))
  · exact ((hc 0).mul (hb1 1)).sub ((hc 1).mul (hb1 0))

private theorem measurable_qmcAxisN_joint :
    Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ qmcAxisN p.1 p.2 := by
  refine measurable_pi_iff.mpr fun a ↦ ?_
  simp_rw [qmcAxisN_apply]
  have hcos : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ cosCircle p.2 :=
    continuous_cosCircle.measurable.comp measurable_snd
  have hsin : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ sinCircle p.2 :=
    continuous_sinCircle.measurable.comp measurable_snd
  have hb1 : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ blochBasis1 p.1 a :=
    ((measurable_pi_apply a).comp measurable_blochBasis1).comp measurable_fst
  have hb2 : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ blochBasis2 p.1 a :=
    ((measurable_pi_apply a).comp measurable_blochBasis2).comp measurable_fst
  exact (hcos.mul hb1).add (hsin.mul hb2)

private theorem measurable_qmcAxisM_joint :
    Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ qmcAxisM p.1 p.2 := by
  refine measurable_pi_iff.mpr fun a ↦ ?_
  simp_rw [qmcAxisM_apply]
  have hcos : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ cosCircle p.2 :=
    continuous_cosCircle.measurable.comp measurable_snd
  have hsin : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ sinCircle p.2 :=
    continuous_sinCircle.measurable.comp measurable_snd
  have hb1 : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ blochBasis1 p.1 a :=
    ((measurable_pi_apply a).comp measurable_blochBasis1).comp measurable_fst
  have hb2 : Measurable fun p : (Fin 3 → ℝ) × AddCircle (2 * Real.pi) ↦ blochBasis2 p.1 a :=
    ((measurable_pi_apply a).comp measurable_blochBasis2).comp measurable_fst
  exact (hsin.neg.mul hb1).add (hcos.mul hb2)

private theorem measurable_dot3 {α : Type*} [MeasurableSpace α]
    {f g : α → Fin 3 → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ f x ⬝ᵥ g x := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact ((((measurable_pi_apply (0 : Fin 3)).comp hf).mul
    ((measurable_pi_apply (0 : Fin 3)).comp hg)).add
    (((measurable_pi_apply (1 : Fin 3)).comp hf).mul
      ((measurable_pi_apply (1 : Fin 3)).comp hg))).add
    (((measurable_pi_apply (2 : Fin 3)).comp hf).mul
      ((measurable_pi_apply (2 : Fin 3)).comp hg))

private theorem measurable_qmcEdgeSign_gp
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M) (e : Sym2 V) :
    Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      qmcEdgeSign (gpBlochVec (by decide) hM p.1) p.2 e := by
  induction e using Sym2.ind with
  | _ i j =>
    have hEq : (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        qmcEdgeSign (gpBlochVec (by decide) hM p.1) p.2 s(i, j)) =
        fun p ↦ qmcEdgeSignPair (gpBlochVec (by decide) hM p.1 i)
          (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j) :=
      funext fun _ ↦ qmcEdgeSign_mk _ _ i j
    rw [hEq]
    have hvi : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        gpBlochVec (by decide) hM p.1 i :=
      (measurable_gpBlochVec (by decide) hM i).comp measurable_fst
    have hvj : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        gpBlochVec (by decide) hM p.1 j :=
      (measurable_gpBlochVec (by decide) hM j).comp measurable_fst
    have hφi : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        p.2 i := (measurable_pi_apply i).comp measurable_snd
    have hφj : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        p.2 j := (measurable_pi_apply j).comp measurable_snd
    have hni := measurable_qmcAxisN_joint.comp (hvi.prodMk hφi)
    have hnj := measurable_qmcAxisN_joint.comp (hvj.prodMk hφj)
    have hmi := measurable_qmcAxisM_joint.comp (hvi.prodMk hφi)
    have hmj := measurable_qmcAxisM_joint.comp (hvj.prodMk hφj)
    have hov : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        qmcOverlap (gpBlochVec (by decide) hM p.1 i)
          (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j) := by
      have hfn : (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
          qmcOverlap (gpBlochVec (by decide) hM p.1 i)
            (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)) =
          fun p ↦
            (((qmcAxisN (gpBlochVec (by decide) hM p.1 i) (p.2 i) ⬝ᵥ
                qmcAxisN (gpBlochVec (by decide) hM p.1 j) (p.2 j) -
              qmcAxisM (gpBlochVec (by decide) hM p.1 i) (p.2 i) ⬝ᵥ
                qmcAxisM (gpBlochVec (by decide) hM p.1 j) (p.2 j)) / 2 : ℝ) : ℂ) +
            ((-(qmcAxisM (gpBlochVec (by decide) hM p.1 i) (p.2 i) ⬝ᵥ
                qmcAxisN (gpBlochVec (by decide) hM p.1 j) (p.2 j) +
              qmcAxisN (gpBlochVec (by decide) hM p.1 i) (p.2 i) ⬝ᵥ
                qmcAxisM (gpBlochVec (by decide) hM p.1 j) (p.2 j)) / 2 : ℝ) : ℂ) * I := by
        funext p
        exact qmcOverlap_eq (gpBlochVec_dotProduct_self (by decide) hM p.1 i)
          (gpBlochVec_dotProduct_self (by decide) hM p.1 j) (p.2 i) (p.2 j)
      rw [hfn]
      exact (Complex.continuous_ofReal.measurable.comp
        (((measurable_dot3 hni hnj).sub (measurable_dot3 hmi hmj)).div_const 2)).add
        ((Complex.continuous_ofReal.measurable.comp
          ((((measurable_dot3 hmi hnj).add (measurable_dot3 hni hmj)).neg).div_const 2)).mul
          measurable_const)
    have harg : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        (qmcOverlap (gpBlochVec (by decide) hM p.1 i)
          (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)).arg :=
      Complex.measurable_arg.comp hov
    have hset : MeasurableSet { p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) |
        0 ≤ (qmcOverlap (gpBlochVec (by decide) hM p.1 i)
            (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)).arg ∧
        (qmcOverlap (gpBlochVec (by decide) hM p.1 i)
            (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)).arg < Real.pi } :=
      (measurableSet_le measurable_const harg).inter (measurableSet_lt harg measurable_const)
    have hite : (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        qmcEdgeSignPair (gpBlochVec (by decide) hM p.1 i)
          (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)) =
        fun p ↦ if 0 ≤ (qmcOverlap (gpBlochVec (by decide) hM p.1 i)
            (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)).arg ∧
          (qmcOverlap (gpBlochVec (by decide) hM p.1 i)
            (gpBlochVec (by decide) hM p.1 j) (p.2 i) (p.2 j)).arg < Real.pi then 1 else -1 :=
      funext fun _ ↦ qmcEdgeSignPair_eq_ite_arg _ _ _ _
    rw [hite]
    exact Measurable.ite hset measurable_const measurable_const

private theorem measurable_stateEnergy_qmcTerm_joint (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j) :
    Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      stateEnergy (qmcTerm i j) (qmcCircuitState G (gpBlochVec (by decide) hM p.1) θ p.2) := by
  let K := (G.neighborFinset i).erase j
  let L := (G.neighborFinset j).erase i
  have hfn : (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      stateEnergy (qmcTerm i j) (qmcCircuitState G (gpBlochVec (by decide) hM p.1) θ p.2)) =
      fun p ↦
        let v := gpBlochVec (by decide) hM p.1
        let α := qmcSignedAngle v θ p.2
        let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
        let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
        let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) + 2 * α s(w, j))
        let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) - 2 * α s(w, j))
        let VV := PK * PL * ((Pneg + Ppos) / 2)
        let QQ := PK * PL * ((Pneg - Ppos) / 2)
        let Vi := ∏ k ∈ K, Real.cos (2 * θ s(i, k))
        let Vj := ∏ l ∈ L, Real.cos (2 * θ s(l, j))
        (1 / 2 : ℝ) * (1 - (v i ⬝ᵥ v j) * VV -
          (qmcAxisM (v i) (p.2 i) ⬝ᵥ qmcAxisM (v j) (p.2 j)) * QQ -
          Real.sin (2 * α s(i, j)) *
            ((qmcAxisM (v i) (p.2 i) ⬝ᵥ qmcAxisN (v j) (p.2 j)) * Vi +
             (qmcAxisN (v i) (p.2 i) ⬝ᵥ qmcAxisM (v j) (p.2 j)) * Vj)) :=
    funext fun p ↦ qmc_circuit_energy_fixed G (gpBlochVec_dotProduct_self (by decide) hM p.1)
      θ p.2 hadj
  rw [hfn]
  have hα (e : Sym2 V) :
      Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 e := by
    simp_rw [qmcSignedAngle_apply]
    exact (measurable_qmcEdgeSign_gp hM e).mul measurable_const
  have hvi : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      gpBlochVec (by decide) hM p.1 i :=
    (measurable_gpBlochVec (by decide) hM i).comp measurable_fst
  have hvj : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      gpBlochVec (by decide) hM p.1 j :=
    (measurable_gpBlochVec (by decide) hM j).comp measurable_fst
  have hφi : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      p.2 i := (measurable_pi_apply i).comp measurable_snd
  have hφj : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      p.2 j := (measurable_pi_apply j).comp measurable_snd
  have hni := measurable_qmcAxisN_joint.comp (hvi.prodMk hφi)
  have hnj := measurable_qmcAxisN_joint.comp (hvj.prodMk hφj)
  have hmi := measurable_qmcAxisM_joint.comp (hvi.prodMk hφi)
  have hmj := measurable_qmcAxisM_joint.comp (hvj.prodMk hφj)
  have hPpos : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      ∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) +
        2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j)) :=
    Finset.measurable_prod (K ∩ L) fun w _ ↦
      Real.continuous_cos.measurable.comp
        ((measurable_const.mul (hα s(i, w))).add (measurable_const.mul (hα s(w, j))))
  have hPneg : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      ∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) -
        2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j)) :=
    Finset.measurable_prod (K ∩ L) fun w _ ↦
      Real.continuous_cos.measurable.comp
        ((measurable_const.mul (hα s(i, w))).sub (measurable_const.mul (hα s(w, j))))
  have hVV : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        (((∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) -
            2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j))) +
          (∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) +
            2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j)))) / 2) :=
    measurable_const.mul ((hPneg.add hPpos).div_const 2)
  have hQQ : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
        (((∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) -
            2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j))) -
          (∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, w) +
            2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(w, j)))) / 2) :=
    measurable_const.mul ((hPneg.sub hPpos).div_const 2)
  have hsin_ij : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      Real.sin (2 * qmcSignedAngle (gpBlochVec (by decide) hM p.1) θ p.2 s(i, j)) :=
    Real.continuous_sin.measurable.comp (measurable_const.mul (hα s(i, j)))
  exact measurable_const.mul
    (((measurable_const.sub ((measurable_dot3 hvi hvj).mul hVV)).sub
      ((measurable_dot3 hmi hmj).mul hQQ)).sub
      (hsin_ij.mul
        (((measurable_dot3 hmi hnj).mul measurable_const).add
         ((measurable_dot3 hni hmj).mul measurable_const))))

private theorem integrable_stateEnergy_qmcHamiltonian_joint (W : WeightedGraph V)
    [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M) (θ : Sym2 V → ℝ) :
    Integrable (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        stateEnergy (qmcHamiltonian W)
          (qmcCircuitState W.graph (gpBlochVec (by decide) hM p.1) θ p.2))
      ((gpGaussianMeasure V).prod (qmcAngleMeasure V)) := by
  have hmeas : Measurable fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
      stateEnergy (qmcHamiltonian W)
        (qmcCircuitState W.graph (gpBlochVec (by decide) hM p.1) θ p.2) := by
    have hEq : (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        stateEnergy (qmcHamiltonian W)
          (qmcCircuitState W.graph (gpBlochVec (by decide) hM p.1) θ p.2)) =
        fun p ↦ ∑ e : Sym2 V, W.weight e * stateEnergy (qmcEdgeOp e)
          (qmcCircuitState W.graph (gpBlochVec (by decide) hM p.1) θ p.2) := by
      funext p
      rw [qmcHamiltonian_eq_sum, stateEnergy_sum]
      refine Finset.sum_congr rfl fun e _ ↦ stateEnergy_real_smul (W.weight e) _ _
    rw [hEq]
    refine Finset.measurable_sum Finset.univ fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hadj : W.graph.Adj i j
      · have hij : i ≠ j := W.graph.ne_of_adj hadj
        simp_rw [qmcEdgeOp_mk hij]
        exact measurable_const.mul (measurable_stateEnergy_qmcTerm_joint W.graph hM θ hadj)
      · have hw0 : W.weight s(i, j) = 0 :=
          W.weight_eq_zero_of_not_mem (e := s(i, j)) (by simpa using hadj)
        simp only [hw0, zero_mul]
        exact measurable_const
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖qmcHamiltonian W‖
    (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (stateEnergy_nonneg (qmcHamiltonian_posSemidef W) _)]
  exact stateEnergy_le_norm (qmcHamiltonian W)
    (norm_qmcCircuitState W.graph (gpBlochVec_dotProduct_self (by decide) hM p.1) θ p.2)

private theorem integrable_stateEnergy_qmcTerm_angle (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : V → Fin 3 → ℝ} (hv : ∀ k, v k ⬝ᵥ v k = 1) (θ : Sym2 V → ℝ)
    {i j : V} (hadj : G.Adj i j) :
    Integrable (fun φ : V → AddCircle (2 * Real.pi) ↦
        stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ)) (qmcAngleMeasure V) := by
  let K := (G.neighborFinset i).erase j
  let L := (G.neighborFinset j).erase i
  have hfn : (fun φ : V → AddCircle (2 * Real.pi) ↦
      stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ)) =
      fun φ ↦
        let α := qmcSignedAngle v θ φ
        let PK := ∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))
        let PL := ∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))
        let Ppos := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) + 2 * α s(w, j))
        let Pneg := ∏ w ∈ K ∩ L, Real.cos (2 * α s(i, w) - 2 * α s(w, j))
        let VV := PK * PL * ((Pneg + Ppos) / 2)
        let QQ := PK * PL * ((Pneg - Ppos) / 2)
        let Vi := ∏ k ∈ K, Real.cos (2 * θ s(i, k))
        let Vj := ∏ l ∈ L, Real.cos (2 * θ s(l, j))
        (1 / 2 : ℝ) * (1 - (v i ⬝ᵥ v j) * VV -
          (qmcAxisM (v i) (φ i) ⬝ᵥ qmcAxisM (v j) (φ j)) * QQ -
          Real.sin (2 * α s(i, j)) *
            ((qmcAxisM (v i) (φ i) ⬝ᵥ qmcAxisN (v j) (φ j)) * Vi +
             (qmcAxisN (v i) (φ i) ⬝ᵥ qmcAxisM (v j) (φ j)) * Vj)) :=
    funext fun φ ↦ qmc_circuit_energy_fixed G hv θ φ hadj
  have hmeas : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
      stateEnergy (qmcTerm i j) (qmcCircuitState G v θ φ) := by
    rw [hfn]
    have hα (e : Sym2 V) : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        qmcSignedAngle v θ φ e := by
      simp_rw [qmcSignedAngle_apply]
      exact (measurable_qmcEdgeSign v e).mul measurable_const
    have hni : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦ qmcAxisN (v i) (φ i) :=
      measurable_qmcAxisN_joint.comp (measurable_const.prodMk (measurable_pi_apply i))
    have hnj : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦ qmcAxisN (v j) (φ j) :=
      measurable_qmcAxisN_joint.comp (measurable_const.prodMk (measurable_pi_apply j))
    have hmi : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦ qmcAxisM (v i) (φ i) :=
      measurable_qmcAxisM_joint.comp (measurable_const.prodMk (measurable_pi_apply i))
    have hmj : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦ qmcAxisM (v j) (φ j) :=
      measurable_qmcAxisM_joint.comp (measurable_const.prodMk (measurable_pi_apply j))
    have hPpos : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        ∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) +
          2 * qmcSignedAngle v θ φ s(w, j)) :=
      Finset.measurable_prod (K ∩ L) fun w _ ↦
        Real.continuous_cos.measurable.comp
          ((measurable_const.mul (hα s(i, w))).add (measurable_const.mul (hα s(w, j))))
    have hPneg : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        ∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) -
          2 * qmcSignedAngle v θ φ s(w, j)) :=
      Finset.measurable_prod (K ∩ L) fun w _ ↦
        Real.continuous_cos.measurable.comp
          ((measurable_const.mul (hα s(i, w))).sub (measurable_const.mul (hα s(w, j))))
    have hVV : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
          (((∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) -
              2 * qmcSignedAngle v θ φ s(w, j))) +
            (∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) +
              2 * qmcSignedAngle v θ φ s(w, j)))) / 2) :=
      measurable_const.mul ((hPneg.add hPpos).div_const 2)
    have hQQ : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        (∏ k ∈ K \ L, Real.cos (2 * θ s(i, k))) * (∏ l ∈ L \ K, Real.cos (2 * θ s(l, j))) *
          (((∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) -
              2 * qmcSignedAngle v θ φ s(w, j))) -
            (∏ w ∈ K ∩ L, Real.cos (2 * qmcSignedAngle v θ φ s(i, w) +
              2 * qmcSignedAngle v θ φ s(w, j)))) / 2) :=
      measurable_const.mul ((hPneg.sub hPpos).div_const 2)
    have hsin_ij : Measurable fun φ : V → AddCircle (2 * Real.pi) ↦
        Real.sin (2 * qmcSignedAngle v θ φ s(i, j)) :=
      Real.continuous_sin.measurable.comp (measurable_const.mul (hα s(i, j)))
    exact measurable_const.mul
      (((measurable_const.sub (measurable_const.mul hVV)).sub
        ((measurable_dot3 hmi hmj).mul hQQ)).sub
        (hsin_ij.mul
          (((measurable_dot3 hmi hnj).mul measurable_const).add
           ((measurable_dot3 hni hmj).mul measurable_const))))
  refine Integrable.of_bound hmeas.aestronglyMeasurable ‖qmcTerm (V := V) i j‖
    (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (stateEnergy_nonneg (qmcTerm_posSemidef (G.ne_of_adj hadj)) _)]
  exact stateEnergy_le_norm (qmcTerm i j) (norm_qmcCircuitState G hv θ φ)

/-- **Expected energy bound for Algorithm `alg_QMC` relative to `Lasserre_2(H)`**
(`main.tex:516, 580-585`): for any weighted graph `W` and any feasible `Lasserre_2` matrix `M`,
the double expectation over GP rounding `g` and circuit axes `φ` satisfies
`0.582 * lasserreQmcObj W M ≤ 𝔼_g 𝔼_φ[⟨H⟩] ≤ ‖H‖`. -/
theorem qmc_algorithm_expected_energy_ge_lasserre (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M) :
    (582 / 1000 : ℝ) * lasserreQmcObj W (le_refl 2) M ≤
      ∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)
          ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V ∧
    (∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)
          ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V) ≤ ‖qmcHamiltonian W‖ := by
  let θ := qmcAngle qmcOptimalBeta M
  have hβ := qmcOptimalBeta_mem
  let edgeLB (e : Sym2 V) (g : Fin 3 → EuclideanSpace ℝ V) : ℝ :=
    Sym2.lift ⟨fun i j ↦ if i = j then 0 else
      ((1 - gpBlochVec (by decide) hM g i ⬝ᵥ gpBlochVec (by decide) hM g j) / 2) *
        qmcFactor qmcOptimalBeta (xVal (le_refl 2) M i j), fun i j ↦ by
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h, dotProduct_comm, xVal_symm]⟩ e
  have hedgeLB_mk (g : Fin 3 → EuclideanSpace ℝ V) {i j : V} (hij : i ≠ j) :
      edgeLB s(i, j) g =
        ((1 - gpBlochVec (by decide) hM g i ⬝ᵥ gpBlochVec (by decide) hM g j) / 2) *
          qmcFactor qmcOptimalBeta (xVal (le_refl 2) M i j) := by
    simp [edgeLB, hij]
  have hedgeLB_int (e : Sym2 V) :
      Integrable (fun g ↦ W.weight e * edgeLB e g) (gpGaussianMeasure V) := by
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hij : i = j
      · subst hij
        have h0 : W.weight s(i, i) = 0 := W.weight_eq_zero_of_not_mem (e := s(i, i)) (by simp)
        simp only [h0, zero_mul]
        exact integrable_const 0
      · simp_rw [hedgeLB_mk _ hij]
        exact ((integrable_gp_edge_energy (by decide) hM i j).mul_const _).const_mul _
  have hpoint_g (g : Fin 3 → EuclideanSpace ℝ V) :
      ∑ e : Sym2 V, W.weight e * edgeLB e g ≤
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V := by
    have hsplit : (fun φ : V → AddCircle (2 * Real.pi) ↦
        stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)) =
        fun φ ↦ ∑ e : Sym2 V, W.weight e * stateEnergy (qmcEdgeOp e) (qmcAlgState W hM g φ) := by
      funext φ
      rw [qmcHamiltonian_eq_sum, stateEnergy_sum]
      refine Finset.sum_congr rfl fun e _ ↦ stateEnergy_real_smul (W.weight e) _ _
    have hint_e (e : Sym2 V) :
        Integrable (fun φ : V → AddCircle (2 * Real.pi) ↦
          W.weight e * stateEnergy (qmcEdgeOp e) (qmcAlgState W hM g φ)) (qmcAngleMeasure V) := by
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hadj : W.graph.Adj i j
        · have hij : i ≠ j := W.graph.ne_of_adj hadj
          simp_rw [qmcEdgeOp_mk hij]
          exact (integrable_stateEnergy_qmcTerm_angle W.graph
            (gpBlochVec_dotProduct_self (by decide) hM g) θ hadj).const_mul _
        · have hw0 : W.weight s(i, j) = 0 :=
            W.weight_eq_zero_of_not_mem (e := s(i, j)) (by simpa using hadj)
          simp only [hw0, zero_mul]
          exact integrable_const 0
    rw [hsplit, MeasureTheory.integral_finsetSum _ fun e _ ↦ hint_e e]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hadj : W.graph.Adj i j
      · have hij : i ≠ j := W.graph.ne_of_adj hadj
        rw [hedgeLB_mk g hij, qmcEdgeOp_mk hij, integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (qmc_rotated_edge_energy_ge W.graph (gpBlochVec_dotProduct_self (by decide) hM g)
            hβ.1 hβ.2 hM hadj)
          (W.weight_nonneg s(i, j))
      · have hw0 : W.weight s(i, j) = 0 :=
          W.weight_eq_zero_of_not_mem (e := s(i, j)) (by simpa using hadj)
        simp [hw0]
  have hint_joint := integrable_stateEnergy_qmcHamiltonian_joint W hM θ
  have hint_outer : Integrable (fun g : Fin 3 → EuclideanSpace ℝ V ↦
      ∫ φ : V → AddCircle (2 * Real.pi),
        stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V)
      (gpGaussianMeasure V) := hint_joint.integral_prod_left
  have hint_LB : Integrable (fun g ↦ ∑ e : Sym2 V, W.weight e * edgeLB e g)
      (gpGaussianMeasure V) :=
    MeasureTheory.integrable_finsetSum _ fun e _ ↦ hedgeLB_int e
  have hlower : (582 / 1000 : ℝ) * lasserreQmcObj W (le_refl 2) M ≤
      ∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V := by
    have h1 : ∫ g, (∑ e : Sym2 V, W.weight e * edgeLB e g) ∂gpGaussianMeasure V ≤
        ∫ g, ∫ φ, stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V
          ∂gpGaussianMeasure V :=
      integral_mono hint_LB hint_outer hpoint_g
    have h2 : ∫ g, (∑ e : Sym2 V, W.weight e * edgeLB e g) ∂gpGaussianMeasure V =
        ∑ e : Sym2 V, W.weight e * (∫ g, edgeLB e g ∂gpGaussianMeasure V) := by
      rw [MeasureTheory.integral_finsetSum _ fun e _ ↦ hedgeLB_int e]
      refine Finset.sum_congr rfl fun e _ ↦ integral_const_mul _ _
    have h3 : (582 / 1000 : ℝ) * lasserreQmcObj W (le_refl 2) M ≤
        ∑ e : Sym2 V, W.weight e * (∫ g, edgeLB e g ∂gpGaussianMeasure V) := by
      rw [lasserreQmcObj_eq_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ i j =>
        by_cases hij : i = j
        · subst hij
          have h0 : W.weight s(i, i) = 0 := W.weight_eq_zero_of_not_mem (e := s(i, i)) (by simp)
          simp [h0]
        · rw [qmcEdgeVal_mk (le_refl 2) M hij]
          have hEg : ∫ g, edgeLB s(i, j) g ∂gpGaussianMeasure V =
              qmcF qmcOptimalBeta (xVal (le_refl 2) M i j) := by
            simp_rw [hedgeLB_mk _ hij]
            rw [integral_mul_const, gp_rounding_expected_bloch_edge_eq (le_refl 2) hM hij, qmcF_eq]
          rw [hEg]
          have hx_mem : xVal (le_refl 2) M i j ∈ Set.Icc (-1 : ℝ) 1 :=
            ⟨xVal_ge_neg_one (le_refl 2) hM hij, xVal_le_one (le_refl 2) hM i j⟩
          have hF := qmcF_qmcOptimalBeta_ge hx_mem
          have hmul := mul_le_mul_of_nonneg_left hF (W.weight_nonneg s(i, j))
          linarith
    linarith
  have hupper : (∫ g : Fin 3 → EuclideanSpace ℝ V,
      ∫ φ : V → AddCircle (2 * Real.pi),
        stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V
      ∂gpGaussianMeasure V) ≤ ‖qmcHamiltonian W‖ := by
    have hinner (g : Fin 3 → EuclideanSpace ℝ V) :
        (∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V) ≤
        ‖qmcHamiltonian W‖ := by
      have hint_g : Integrable (fun φ ↦
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)) (qmcAngleMeasure V) := by
        have hsplit : (fun φ : V → AddCircle (2 * Real.pi) ↦
            stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)) =
            fun φ ↦ ∑ e : Sym2 V, W.weight e *
              stateEnergy (qmcEdgeOp e) (qmcAlgState W hM g φ) := by
          funext φ
          rw [qmcHamiltonian_eq_sum, stateEnergy_sum]
          refine Finset.sum_congr rfl fun e _ ↦ stateEnergy_real_smul (W.weight e) _ _
        rw [hsplit]
        refine MeasureTheory.integrable_finsetSum _ fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ i j =>
          by_cases hadj : W.graph.Adj i j
          · simp_rw [qmcEdgeOp_mk (W.graph.ne_of_adj hadj)]
            exact (integrable_stateEnergy_qmcTerm_angle W.graph
              (gpBlochVec_dotProduct_self (by decide) hM g) θ hadj).const_mul _
          · have hw0 : W.weight s(i, j) = 0 :=
              W.weight_eq_zero_of_not_mem (e := s(i, j)) (by simpa using hadj)
            simp only [hw0, zero_mul]
            exact integrable_const 0
      calc
        ∫ φ, stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V ≤
            ∫ _φ, ‖qmcHamiltonian W‖ ∂qmcAngleMeasure V :=
          integral_mono hint_g (integrable_const _) fun φ ↦
            stateEnergy_le_norm (qmcHamiltonian W) (norm_qmcAlgState W hM g φ)
        _ = ‖qmcHamiltonian W‖ := by rw [integral_const, probReal_univ, one_smul]
    calc
      ∫ g, ∫ φ, stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V
          ∂gpGaussianMeasure V ≤
        ∫ _g, ‖qmcHamiltonian W‖ ∂gpGaussianMeasure V :=
        integral_mono hint_outer (integrable_const _) hinner
      _ = ‖qmcHamiltonian W‖ := by rw [integral_const, probReal_univ, one_smul]
  exact ⟨hlower, hupper⟩

/-- **Theorem (`main.tex:576-578`)**: for any weighted graph `W` and any optimal `Lasserre_2(H)`
solution `M`, the expected output energy `E` of Algorithm `alg_QMC` satisfies
`0.582 * ‖H‖ ≤ E ≤ ‖H‖`. -/
theorem qmc_algorithm_expected_energy_bounds (W : WeightedGraph V) [DecidableRel W.graph.Adj]
    {M : Matrix (PauliBasis V 2) (PauliBasis V 2) ℝ} (hM : LasserreFeasible 2 M)
    (hopt : lasserreQmcObj W (le_refl 2) M = lasserreQmcValue W 2 (le_refl 2)) :
    (582 / 1000 : ℝ) * ‖qmcHamiltonian W‖ ≤
      ∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)
          ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V ∧
    (∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)
          ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V) ≤ ‖qmcHamiltonian W‖ := by
  obtain ⟨hlo, hhi⟩ := qmc_algorithm_expected_energy_ge_lasserre W hM
  have hnorm_le : ‖qmcHamiltonian W‖ ≤ lasserreQmcObj W (le_refl 2) M := by
    rw [hopt]
    exact norm_qmcHamiltonian_le_lasserreQmcValue W 2 (le_refl 2)
  exact ⟨by linarith, hhi⟩

private theorem exists_ge_of_le_integral_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hc : c ≤ ∫ ω, f ω ∂μ) : ∃ ω : Ω, c ≤ f ω := by
  by_contra h
  push Not at h
  have hdiff_int : Integrable (fun ω ↦ c - f ω) μ := (integrable_const c).sub hf
  have hdiff_pos : 0 < ∫ ω, (c - f ω) ∂μ := by
    have hnn : 0 ≤ᵐ[μ] fun ω ↦ c - f ω :=
      Filter.Eventually.of_forall fun ω ↦ le_of_lt (sub_pos.mpr (h ω))
    have hsupp : Function.support (fun ω ↦ c - f ω) = Set.univ := by
      ext ω
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (sub_pos.mpr (h ω))
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae hnn hdiff_int, hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, one_smul] at hdiff_pos
  linarith

/-- **Theorem 1 (`main.tex:91-93`, `main.tex:576-578`)**: for every weighted graph `W`, there exists
a unit `n`-qubit quantum state `ψ` (in the support of Algorithm `alg_QMC`) achieving
`0.582 * ‖H‖ ≤ ⟨ψ|H|ψ⟩ ≤ ‖H‖`. -/
theorem exists_qmc_approximation_state (W : WeightedGraph V) :
    ∃ ψ : EuclideanSpace ℂ (V → Fin 2), ‖ψ‖ = 1 ∧
      (582 / 1000 : ℝ) * ‖qmcHamiltonian W‖ ≤ stateEnergy (qmcHamiltonian W) ψ ∧
      stateEnergy (qmcHamiltonian W) ψ ≤ ‖qmcHamiltonian W‖ := by
  classical
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreQmc W 2 (le_refl 2)
  obtain ⟨hlo, _⟩ := qmc_algorithm_expected_energy_bounds W hM hopt
  have hint_joint : Integrable
      (fun p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)) ↦
        stateEnergy (qmcHamiltonian W) (qmcAlgState W hM p.1 p.2))
      ((gpGaussianMeasure V).prod (qmcAngleMeasure V)) :=
    integrable_stateEnergy_qmcHamiltonian_joint W hM (qmcAngle qmcOptimalBeta M)
  have hprod_eq :
      ∫ p : (Fin 3 → EuclideanSpace ℝ V) × (V → AddCircle (2 * Real.pi)),
        stateEnergy (qmcHamiltonian W) (qmcAlgState W hM p.1 p.2)
        ∂((gpGaussianMeasure V).prod (qmcAngleMeasure V)) =
      ∫ g : Fin 3 → EuclideanSpace ℝ V,
        ∫ φ : V → AddCircle (2 * Real.pi),
          stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ) ∂qmcAngleMeasure V
        ∂gpGaussianMeasure V :=
    MeasureTheory.integral_prod _ hint_joint
  obtain ⟨⟨g, φ⟩, hge⟩ := exists_ge_of_le_integral_prob
    (c := (582 / 1000 : ℝ) * ‖qmcHamiltonian W‖) hint_joint (by rw [hprod_eq]; exact hlo)
  exact ⟨qmcAlgState W hM g φ, norm_qmcAlgState W hM g φ, hge,
    stateEnergy_le_norm (qmcHamiltonian W) (norm_qmcAlgState W hM g φ)⟩

/-- Joint non-vacuity witness for `qmc_algorithm_expected_energy_bounds` on the single-edge graph
`singleEdgeGraph` (`K_2`, where `‖H‖ = 2`). -/
theorem qmc_algorithm_nonvacuous_singleEdge :
    ∃ (_ : DecidableRel singleEdgeGraph.graph.Adj)
      (M : Matrix (PauliBasis (Fin 2) 2) (PauliBasis (Fin 2) 2) ℝ) (hM : LasserreFeasible 2 M),
      lasserreQmcObj singleEdgeGraph (le_refl 2) M =
        lasserreQmcValue singleEdgeGraph 2 (le_refl 2) ∧
      (582 / 1000 : ℝ) * ‖qmcHamiltonian singleEdgeGraph‖ ≤
        ∫ g, ∫ φ, stateEnergy (qmcHamiltonian singleEdgeGraph)
            (qmcAlgState singleEdgeGraph hM g φ) ∂qmcAngleMeasure (Fin 2)
          ∂gpGaussianMeasure (Fin 2) := by
  classical
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreQmc singleEdgeGraph 2 (le_refl 2)
  exact ⟨inferInstance, M, hM, hopt,
    (qmc_algorithm_expected_energy_bounds singleEdgeGraph hM hopt).1⟩

/-- Joint non-vacuity witness for `qmc_algorithm_expected_energy_bounds` on the uniformly weighted
triangle graph `K_3` (`Fin 3`, total weight `1`, exercising common-neighbor triangles). -/
theorem qmc_algorithm_nonvacuous_triangle :
    ∃ (W : WeightedGraph (Fin 3)) (_ : DecidableRel W.graph.Adj)
      (M : Matrix (PauliBasis (Fin 3) 2) (PauliBasis (Fin 3) 2) ℝ) (hM : LasserreFeasible 2 M),
      W.totalWeight = 1 ∧
      lasserreQmcObj W (le_refl 2) M = lasserreQmcValue W 2 (le_refl 2) ∧
      (582 / 1000 : ℝ) * ‖qmcHamiltonian W‖ ≤
        ∫ g, ∫ φ, stateEnergy (qmcHamiltonian W) (qmcAlgState W hM g φ)
          ∂qmcAngleMeasure (Fin 3) ∂gpGaussianMeasure (Fin 3) := by
  let W : WeightedGraph (Fin 3) :=
    { graph := ⊤
      weight := fun e ↦ if e.IsDiag then 0 else (1 / 3 : ℝ)
      weight_nonneg := fun e ↦ by split_ifs <;> norm_num
      weight_eq_zero_of_not_mem := fun e he ↦ by
        have hd : e.IsDiag := by
          induction e using Sym2.ind with
          | _ a b => simpa using he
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
  obtain ⟨M, hM, hopt⟩ := exists_optimal_lasserreQmc W 2 (le_refl 2)
  exact ⟨W, inferInstance, M, hM, hW, hopt,
    (qmc_algorithm_expected_energy_bounds W hM hopt).1⟩

end QmcAlg

end Papers.arxiv_2209_02589
