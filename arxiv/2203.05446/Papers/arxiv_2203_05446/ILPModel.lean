module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro O. Pinheiro, Alexsandro Oliveira
   Alexandrino, Andre R. Oliveira, Cid C. de Souza, Zanoni Dias, "Algorithms for the Maximum
   Eulerian Cycle Decomposition Problem", arXiv:2203.05446, https://arxiv.org/abs/2203.05446.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2203_05446.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Integer Linear Programming Model, LP Duality, and Pricing Algorithms

This module formalizes Section 3 of Pinheiro, Alexandrino, Oliveira, de Souza,
and Dias, *Algorithms for the Maximum Eulerian Cycle Decomposition Problem* (`arXiv:2203.05446`,
`main.tex:415-488`), reusing `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`
for linear programming weak and strong duality.

## Main definitions

- `IsLPFeasible`, `IsILPFeasible`, `ilpObj`: primal ILP model (1)–(3) and its LP relaxation
  (`main.tex:420-430`).
- `IsDualFeasible`, `dualObj`, `cycleIncidenceMatrix`: dual LP model (4)–(6) (`main.tex:440-450`).
- `cycleWeight`, `minCycleWeight`, `walkWeight`: edge-weighted cycle and walk weights in
  `WithTop ℝ`.
- `distDP`, `edgeMinCycleWeight`, `minimumCycleWeightAlg`: Bellman–Ford shortest-path DP and
  Algorithm 1 (`MINIMUM-CYCLE`, `main.tex:467-487`).
- `ForbiddenChoice`, `forbiddenCopyWeight`: branch-and-bound altered copies `G_{z_1,...,z_k}`
  for forbidden-cycle pricing (`main.tex:465`).

## Main results

- `isILPFeasible_packingIndicator_iff`: binary feasible solutions of (2)–(3) correspond 1-to-1
  with cycle packings (`main.tex:432`).
- `exists_strictly_better_packing_of_noncovering`, `isCycleDecomposition_of_isILPOptimal`,
  `exists_isILPOptimal_eq_maxECD`: on any finite even-degree or Eulerian graph, every optimal
  solution of ILP (1)–(3) covers all edges and attains `maxECD G` (`main.tex:433`).
- `lp_weak_duality`, `lp_strong_duality`: weak and strong duality between the LP relaxation of
  (1)–(3) and the dual LP (4)–(6).
- `dual_violated_iff_minCycleWeight_lt_one`, `columnGeneration_optimal_of_one_le_minCycleWeight`:
  separation equivalence and column-generation optimality certificate (`main.tex:459-461`).
- `edgeMinCycleWeight_eq_inf_containing`, `minimumCycleWeightAlg_eq_minCycleWeight`,
  `minimumCycleAlg_exists_witness`: correctness of Algorithm 1 (`MINIMUM-CYCLE`,
  `main.tex:463, 467-487`).
- `forbiddenPricing_eq_minCycleWeight_sdiff`, `forbiddenPricing_exists_witness`: correctness of
  branch-and-bound forbidden-cycle pricing via altered copies `G_{z_1,...,z_k}` (`main.tex:465`).
-/

public section

namespace Papers.arxiv_2203_05446

open SimpleGraph Matrix

section PrimalAndDualLP

variable {V : Type*}

/-- Edge-cycle incidence matrix of `G`: entry `(e, C)` is `1` if `e ∈ C.edges` and `0` otherwise.
-/
noncomputable def cycleIncidenceMatrix [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix G.edgeFinset (CycleOf G) ℝ :=
  Matrix.of fun e C ↦ by
    classical
    exact if e.1 ∈ C.edges then 1 else 0

/-- Objective function `\sum_{C \in \mathcal{C}} x_C` of the primal ILP/LP model (1)
(`main.tex:420-423`). -/
noncomputable def ilpObj [Fintype V] {G : SimpleGraph V} (x : CycleOf G → ℝ) : ℝ :=
  ∑ C : CycleOf G, x C

/-- Feasibility for the linear relaxation of (1)–(3): `x_C ≥ 0` and
`\sum_{C : e \in C} x_C ≤ 1` for every edge `e ∈ E` (`main.tex:425-430`). -/
def IsLPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : CycleOf G → ℝ) : Prop :=
  (∀ C : CycleOf G, 0 ≤ x C) ∧
    ∀ e ∈ G.edgeFinset, ∑ C ∈ Finset.univ.filter (fun C : CycleOf G ↦ e ∈ C.edges), x C ≤ 1

/-- Feasibility for the binary ILP model (2)–(3): `x_C ∈ {0, 1}` and
`\sum_{C : e \in C} x_C ≤ 1` for every edge `e ∈ E` (`main.tex:425-430`). -/
def IsILPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : CycleOf G → ℝ) : Prop :=
  (∀ C : CycleOf G, x C = 0 ∨ x C = 1) ∧
    ∀ e ∈ G.edgeFinset, ∑ C ∈ Finset.univ.filter (fun C : CycleOf G ↦ e ∈ C.edges), x C ≤ 1

/-- Optimality of a binary feasible solution `x` for the ILP model (1)–(3). -/
def IsILPOptimal [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : CycleOf G → ℝ) : Prop :=
  IsILPFeasible G x ∧ ∀ x' : CycleOf G → ℝ, IsILPFeasible G x' → ilpObj x' ≤ ilpObj x

/-- Every binary ILP-feasible solution is feasible for the LP relaxation. -/
theorem IsILPFeasible.isLPFeasible [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : CycleOf G → ℝ} (hx : IsILPFeasible G x) : IsLPFeasible G x := by
  refine ⟨fun C ↦ ?_, hx.2⟩
  rcases hx.1 C with h0 | h1 <;> linarith

/-- Characteristic binary vector `x_C ∈ {0, 1}` of a cycle collection `H ⊆ \mathcal{C}`. -/
def packingIndicator [DecidableEq V] {G : SimpleGraph V} (H : Finset (CycleOf G)) :
    CycleOf G → ℝ :=
  fun C ↦ if C ∈ H then 1 else 0

/-- The collection `\mathcal{H} = \{ C \in \mathcal{C} \mid x_C = 1 \}` selected by a binary
vector `x` (`main.tex:418`). -/
noncomputable def supportCycles [Fintype V] {G : SimpleGraph V} (x : CycleOf G → ℝ) :
    Finset (CycleOf G) := by
  classical
  exact Finset.univ.filter (fun C ↦ x C = 1)

/-- The objective value of `packingIndicator H` is `H.card`. -/
theorem ilpObj_packingIndicator [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (H : Finset (CycleOf G)) : ilpObj (packingIndicator H) = (H.card : ℝ) := by
  unfold ilpObj packingIndicator
  simp

/-- For a binary vector `x`, `x = packingIndicator (supportCycles x)`. -/
theorem eq_packingIndicator_supportCycles [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x : CycleOf G → ℝ} (hbin : ∀ C, x C = 0 ∨ x C = 1) :
    x = packingIndicator (supportCycles x) := by
  ext C
  unfold packingIndicator supportCycles
  rcases hbin C with h0 | h1
  · simp [h0]
  · simp [h1]

/-- `supportCycles (packingIndicator H) = H`. -/
theorem supportCycles_packingIndicator [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (H : Finset (CycleOf G)) : supportCycles (packingIndicator H) = H := by
  ext C
  unfold supportCycles packingIndicator
  by_cases hC : C ∈ H <;> simp [hC]

/-- **Section 3 (`main.tex:432`)**: `packingIndicator H` is feasible for ILP (2)–(3) if and only
if `H` is a cycle packing (pairwise edge-disjoint cycles). -/
theorem isILPFeasible_packingIndicator_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (H : Finset (CycleOf G)) :
    IsILPFeasible G (packingIndicator H) ↔ IsCyclePacking G H := by
  have hsum : ∀ e : Sym2 V,
      ∑ C ∈ Finset.univ.filter (fun C : CycleOf G ↦ e ∈ C.edges), packingIndicator H C =
        ((H.filter fun C : CycleOf G ↦ e ∈ C.edges).card : ℝ) := by
    intro e
    unfold packingIndicator
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext C
    simp [and_comm]
  constructor
  · intro hfeas
    rw [isCyclePacking_iff]
    intro C₁ h₁ C₂ h₂ hne
    change Disjoint C₁.edges C₂.edges
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heG : e ∈ G.edgeFinset := C₁.edges_subset_edgeFinset he₁
    have hle := hfeas.2 e heG
    rw [hsum e] at hle
    have hsub : ({C₁, C₂} : Finset (CycleOf G)) ⊆ H.filter (fun C ↦ e ∈ C.edges) := by
      intro C hC
      rw [Finset.mem_insert, Finset.mem_singleton] at hC
      rw [Finset.mem_filter]
      rcases hC with rfl | rfl
      · exact ⟨h₁, he₁⟩
      · exact ⟨h₂, he₂⟩
    have hcard : 2 ≤ (H.filter (fun C ↦ e ∈ C.edges)).card := by
      have hpair : ({C₁, C₂} : Finset (CycleOf G)).card = 2 := Finset.card_pair hne
      exact hpair ▸ Finset.card_le_card hsub
    have hcardR : (2 : ℝ) ≤ ((H.filter (fun C ↦ e ∈ C.edges)).card : ℝ) := by exact_mod_cast hcard
    linarith
  · intro hpack
    rw [isCyclePacking_iff] at hpack
    refine ⟨fun C ↦ by unfold packingIndicator; split_ifs <;> simp, fun e _ ↦ ?_⟩
    rw [hsum e]
    have hle1 : (H.filter (fun C ↦ e ∈ C.edges)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro C₁ h₁ C₂ h₂
      rw [Finset.mem_filter] at h₁ h₂
      by_contra hne
      exact Finset.disjoint_left.mp (hpack h₁.1 h₂.1 hne) h₁.2 h₂.2
    exact_mod_cast hle1

/-- **Section 3 (`main.tex:433`)**: on an even-degree finite graph, any cycle packing that fails
to cover all edges can be strictly enlarged by one edge-disjoint cycle, so it cannot be optimal. -/
theorem exists_strictly_better_packing_of_noncovering [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : ∀ v : V, Even (G.degree v))
    {H : Finset (CycleOf G)} (hH : IsCyclePacking G H) (hnot : ¬ IsCycleDecomposition G H) :
    ∃ C : CycleOf G, C ∉ H ∧ IsCyclePacking G (insert C H) := by
  classical
  let K : SimpleGraph V := removePacking G H
  have hK_even : ∀ v : V, Even (K.degree v) := even_degree_removePacking hG hH
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hnot
    rw [isCycleDecomposition_iff]
    refine ⟨hH, Set.Subset.antisymm ?_ ?_⟩
    · intro e he
      rw [Set.mem_iUnion₂] at he
      obtain ⟨C, _, heC⟩ := he
      exact C.edges_subset_edgeSet heC
    · intro e he
      by_contra heH
      have heK : e ∈ K.edgeSet := by
        rw [edgeSet_removePacking, Set.mem_sdiff]
        exact ⟨he, heH⟩
      rw [hbot, edgeSet_bot] at heK
      exact heK
  obtain ⟨CK⟩ := exists_cycle_of_ne_bot_of_even_degree hK_ne hK_even
  let C : CycleOf G := CK.mapLe (removePacking_le H)
  have hdisj_all : ∀ D ∈ H, Disjoint C.edges D.edges := by
    intro D hD
    rw [Finset.disjoint_left]
    intro e heC heD
    have heK : e ∈ K.edgeSet := CK.edges_subset_edgeSet (by simpa [C] using heC)
    rw [edgeSet_removePacking, Set.mem_sdiff] at heK
    exact heK.2 (Set.mem_iUnion₂.mpr ⟨D, hD, heD⟩)
  have hnotMem : C ∉ H := by
    intro hC
    obtain ⟨e, he⟩ := C.edges_nonempty
    exact Finset.disjoint_left.mp (hdisj_all C hC) he he
  refine ⟨C, hnotMem, ?_⟩
  rw [isCyclePacking_iff]
  intro C₁ h₁ C₂ h₂ hne
  rw [Finset.mem_coe, Finset.mem_insert] at h₁ h₂
  rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
  · exact (hne rfl).elim
  · exact hdisj_all C₂ h₂
  · exact (hdisj_all C₁ h₁).symm
  · exact (isCyclePacking_iff.mp hH) h₁ h₂ hne

/-- **Section 3 (`main.tex:433`)**: on any finite even-degree (in particular Eulerian) graph, every
optimal solution `x` of the ILP (1)–(3) corresponds to a full cycle decomposition of `G` attaining
`maxECD G`. -/
theorem isCycleDecomposition_of_isILPOptimal [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : ∀ v : V, Even (G.degree v)) {x : CycleOf G → ℝ}
    (hopt : IsILPOptimal G x) :
    IsCycleDecomposition G (supportCycles x) ∧ ilpObj x = (maxECD G : ℝ) := by
  have hx_eq : x = packingIndicator (supportCycles x) :=
    eq_packingIndicator_supportCycles hopt.1.1
  have hpack : IsCyclePacking G (supportCycles x) := by
    rw [← isILPFeasible_packingIndicator_iff, ← hx_eq]
    exact hopt.1
  have hdecomp : IsCycleDecomposition G (supportCycles x) := by
    by_contra hnot
    obtain ⟨C, hCnot, hpack'⟩ := exists_strictly_better_packing_of_noncovering hG hpack hnot
    have hfeas' : IsILPFeasible G (packingIndicator (insert C (supportCycles x))) :=
      (isILPFeasible_packingIndicator_iff _).mpr hpack'
    have hle := hopt.2 _ hfeas'
    have hobj_x : ilpObj x = ((supportCycles x).card : ℝ) := by
      conv_lhs => rw [hx_eq]
      exact ilpObj_packingIndicator _
    rw [hobj_x, ilpObj_packingIndicator, Finset.card_insert_of_notMem hCnot, Nat.cast_add,
      Nat.cast_one] at hle
    linarith
  refine ⟨hdecomp, ?_⟩
  have hle_max : ilpObj x ≤ (maxECD G : ℝ) := by
    have hobj_x : ilpObj x = ((supportCycles x).card : ℝ) := by
      conv_lhs => rw [hx_eq]
      exact ilpObj_packingIndicator _
    rw [hobj_x]
    exact_mod_cast hdecomp.card_le_maxECD
  have hge_max : (maxECD G : ℝ) ≤ ilpObj x := by
    obtain ⟨Hopt, hHopt, hcard⟩ := exists_maxCycleDecomposition_of_even_degree hG
    have hfeas_opt : IsILPFeasible G (packingIndicator Hopt) :=
      (isILPFeasible_packingIndicator_iff Hopt).mpr hHopt.packing
    have := hopt.2 _ hfeas_opt
    rw [ilpObj_packingIndicator, hcard] at this
    exact this
  linarith

/-- **Section 3 (`main.tex:433`)**: every finite Eulerian graph has an optimal binary ILP solution
whose objective value equals `maxECD G`. -/
theorem exists_isILPOptimal_eq_maxECD [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : HasEulerianCircuit G) :
    ∃ x : CycleOf G → ℝ, IsILPOptimal G x ∧ IsCycleDecomposition G (supportCycles x) ∧
      ilpObj x = (maxECD G : ℝ) := by
  classical
  obtain ⟨Hopt, hHopt, hcard⟩ := exists_maxCycleDecomposition_of_even_degree hG.even_degree
  refine ⟨packingIndicator Hopt, ⟨(isILPFeasible_packingIndicator_iff Hopt).mpr hHopt.packing, ?_⟩,
    ?_, ?_⟩
  · intro x' hx'
    have hx'_eq := eq_packingIndicator_supportCycles hx'.1
    have hpack' : IsCyclePacking G (supportCycles x') :=
      (isILPFeasible_packingIndicator_iff _).mp (hx'_eq ▸ hx')
    let K : SimpleGraph V := removePacking G (supportCycles x')
    have hK_even : ∀ v : V, Even (K.degree v) := even_degree_removePacking hG.even_degree hpack'
    obtain ⟨Hrem, hHrem⟩ := exists_cycleDecomposition_of_even_degree hK_even
    let f : CycleOf K → CycleOf G := CycleOf.mapLe (removePacking_le (supportCycles x'))
    have hfull : IsCycleDecomposition G (supportCycles x' ∪ Hrem.image f) := by
      rw [isCycleDecomposition_iff]
      refine ⟨?_, ?_⟩
      · rw [isCyclePacking_iff]
        intro C₁ h₁ C₂ h₂ hne
        rw [Finset.mem_coe, Finset.mem_union] at h₁ h₂
        have hdisj_cross : ∀ C ∈ supportCycles x', ∀ D ∈ Hrem, Disjoint C.edges (f D).edges := by
          intro C hC D _
          rw [Finset.disjoint_left]
          intro e heC heD
          have heK : e ∈ K.edgeSet := D.edges_subset_edgeSet (by simpa [f] using heD)
          rw [edgeSet_removePacking, Set.mem_sdiff] at heK
          exact heK.2 (Set.mem_iUnion₂.mpr ⟨C, hC, heC⟩)
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
        · exact (isCyclePacking_iff.mp hpack') h₁ h₂ hne
        · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₂
          exact hdisj_cross C₁ h₁ D hD
        · obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h₁
          exact (hdisj_cross C₂ h₂ D hD).symm
        · obtain ⟨D₁, hD₁, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨D₂, hD₂, rfl⟩ := Finset.mem_image.mp h₂
          have hdisjD : Disjoint D₁.edges D₂.edges :=
            (isCyclePacking_iff.mp hHrem.packing) hD₁ hD₂ (fun h ↦ hne (h ▸ rfl))
          simpa [Function.onFun, f] using hdisjD
      · ext e
        simp only [Set.mem_iUnion, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨C, hC | ⟨D, _, rfl⟩, heC⟩
          · exact C.edges_subset_edgeSet heC
          · exact edgeSet_mono (removePacking_le _)
              (D.edges_subset_edgeSet (by simpa [f] using heC))
        · intro heG
          by_cases heH : e ∈ ⋃ C ∈ supportCycles x', (C.edges : Set (Sym2 V))
          · rw [Set.mem_iUnion₂] at heH
            obtain ⟨C, hC, heC⟩ := heH
            exact ⟨C, Or.inl hC, heC⟩
          · have heK : e ∈ K.edgeSet := by
              rw [edgeSet_removePacking, Set.mem_sdiff]
              exact ⟨heG, heH⟩
            rw [← hHrem.iUnion_eq, Set.mem_iUnion₂] at heK
            obtain ⟨D, hD, heD⟩ := heK
            exact ⟨f D, Or.inr ⟨D, hD, rfl⟩, by simpa [f] using heD⟩
    have hcard_le : (supportCycles x').card ≤ maxECD G :=
      le_trans (Finset.card_le_card Finset.subset_union_left) hfull.card_le_maxECD
    have hobj_x' : ilpObj x' = ((supportCycles x').card : ℝ) := by
      conv_lhs => rw [hx'_eq]
      exact ilpObj_packingIndicator _
    rw [hobj_x', ilpObj_packingIndicator, hcard]
    exact_mod_cast hcard_le
  · rwa [supportCycles_packingIndicator]
  · rw [ilpObj_packingIndicator, hcard]

/-- Objective function `\sum_{e \in E} y_e` of the dual LP (4) (`main.tex:440-443`). -/
def dualObj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (y : G.edgeFinset → ℝ) : ℝ :=
  ∑ e : G.edgeFinset, y e

/-- Feasibility for the dual LP (5)–(6): `y_e ≥ 0` and `\sum_{e \in C} y_e ≥ 1` for every cycle
`C ∈ \mathcal{C}` (`main.tex:445-450`). -/
def IsDualFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y : G.edgeFinset → ℝ) : Prop :=
  (∀ e : G.edgeFinset, 0 ≤ y e) ∧
    ∀ C : CycleOf G, 1 ≤ ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ C.edges), y e

private lemma mulVec_cycleIncidenceMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : CycleOf G → ℝ) (e : G.edgeFinset) :
    (cycleIncidenceMatrix G *ᵥ x) e =
      ∑ C ∈ Finset.univ.filter (fun C : CycleOf G ↦ e.1 ∈ C.edges), x C := by
  classical
  simp only [Matrix.mulVec, dotProduct, cycleIncidenceMatrix, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_filter]

private lemma vecMul_cycleIncidenceMatrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : G.edgeFinset → ℝ) (C : CycleOf G) :
    (y ᵥ* cycleIncidenceMatrix G) C =
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ C.edges), y e := by
  classical
  simp only [Matrix.vecMul, dotProduct, cycleIncidenceMatrix, Matrix.of_apply, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_filter]

private lemma isLPFeasible_iff_matrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : CycleOf G → ℝ) :
    IsLPFeasible G x ↔ 0 ≤ x ∧ cycleIncidenceMatrix G *ᵥ x ≤ (fun _ ↦ (1 : ℝ)) := by
  constructor
  · rintro ⟨hx0, hle⟩
    refine ⟨hx0, fun e ↦ ?_⟩
    rw [mulVec_cycleIncidenceMatrix]
    exact hle e.1 e.2
  · rintro ⟨hx0, hle⟩
    refine ⟨hx0, fun e he ↦ ?_⟩
    have := hle ⟨e, he⟩
    rwa [mulVec_cycleIncidenceMatrix] at this

private lemma isDualFeasible_iff_matrix [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : G.edgeFinset → ℝ) :
    IsDualFeasible G y ↔ 0 ≤ y ∧ (fun _ ↦ (1 : ℝ)) ≤ y ᵥ* cycleIncidenceMatrix G := by
  constructor
  · rintro ⟨hy0, hge⟩
    refine ⟨hy0, fun C ↦ ?_⟩
    rw [vecMul_cycleIncidenceMatrix]
    exact hge C
  · rintro ⟨hy0, hge⟩
    refine ⟨hy0, fun C ↦ ?_⟩
    have := hge C
    rwa [vecMul_cycleIncidenceMatrix] at this

/-- **LP Weak Duality (`main.tex:420-450`)**: every primal LP-feasible solution `x` and dual
LP-feasible solution `y` satisfy `ilpObj x ≤ dualObj y`. -/
theorem lp_weak_duality [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : CycleOf G → ℝ} {y : G.edgeFinset → ℝ}
    (hx : IsLPFeasible G x) (hy : IsDualFeasible G y) :
    ilpObj x ≤ dualObj y := by
  obtain ⟨hx0, hAx⟩ := (isLPFeasible_iff_matrix G x).mp hx
  obtain ⟨hy0, hc⟩ := (isDualFeasible_iff_matrix G y).mp hy
  have h := Matrix.dotProduct_le_dotProduct_of_nonneg_of_mulVec_le (A := cycleIncidenceMatrix G)
    (b := fun _ ↦ (1 : ℝ)) (c := fun _ ↦ (1 : ℝ)) hx0 hAx hy0 hc
  simpa [ilpObj, dualObj, dotProduct] using h

/-- **LP Strong Duality (`main.tex:439-450`)**: the primal LP relaxation of (1)–(3) and its dual
(4)–(6) are both feasible and attain a common optimal value. -/
theorem lp_strong_duality [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ v : ℝ,
      IsGreatest (ilpObj '' { x : CycleOf G → ℝ | IsLPFeasible G x }) v ∧
      IsLeast (dualObj '' { y : G.edgeFinset → ℝ | IsDualFeasible G y }) v := by
  have hP : ∃ x : CycleOf G → ℝ, 0 ≤ x ∧ cycleIncidenceMatrix G *ᵥ x ≤ (fun _ ↦ (1 : ℝ)) := by
    refine ⟨0, le_rfl, fun e ↦ ?_⟩
    simp
  have hD : ∃ y : G.edgeFinset → ℝ,
      0 ≤ y ∧ (fun _ ↦ (1 : ℝ)) ≤ y ᵥ* cycleIncidenceMatrix G := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun C ↦ ?_⟩
    rw [vecMul_cycleIncidenceMatrix]
    have hcard : (Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ C.edges)).card =
        C.edges.card := by
      refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
      exact ⟨⟨e, C.edges_subset_edgeFinset he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    have h3 : (3 : ℝ) ≤ (C.edges.card : ℝ) := by exact_mod_cast C.three_le_card_edges
    linarith
  obtain ⟨v, hmax, hmin⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg
    (cycleIncidenceMatrix G) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) hP hD
  refine ⟨v, ?_, ?_⟩
  · convert hmax using 2
    · ext x; simp [ilpObj, dotProduct]
    · ext x; exact (isLPFeasible_iff_matrix G x)
  · convert hmin using 2
    · ext y; simp [dualObj, dotProduct]
    · ext y; exact (isDualFeasible_iff_matrix G y)

/-- Restricted master primal LP feasibility over a subset of cycles `C' ⊆ \mathcal{C}`
(`main.tex:435`). -/
def IsRestrictedLPFeasible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C' : Finset (CycleOf G)) (x : CycleOf G → ℝ) : Prop :=
  IsLPFeasible G x ∧ ∀ C : CycleOf G, C ∉ C' → x C = 0

/-- Edge-weight function induced by dual variables `y : G.edgeFinset → ℝ` (`main.tex:461`). -/
def dualEdgeWeight [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (y : G.edgeFinset → ℝ) (e : Sym2 V) : WithTop ℝ :=
  if he : e ∈ G.edgeFinset then (y ⟨e, he⟩ : WithTop ℝ) else ⊤

/-- Total weight of a cycle `C` under an edge-weight function `w : Sym2 V → WithTop ℝ`. -/
def cycleWeight {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) (C : CycleOf G) : WithTop ℝ :=
  ∑ e ∈ C.edges, w e

/-- Minimum weight over all simple cycles of `G` (`⊤` when `G` is acyclic). -/
noncomputable def minCycleWeight [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → WithTop ℝ) : WithTop ℝ :=
  Finset.univ.inf (cycleWeight (G := G) w)

/-- Cycle weight under a constant real edge weight `a` equals `C.edges.card * a`. -/
theorem cycleWeight_const {G : SimpleGraph V} (a : ℝ) (C : CycleOf G) :
    cycleWeight (fun _ ↦ (a : WithTop ℝ)) C = (((C.edges.card : ℝ) * a : ℝ) : WithTop ℝ) := by
  unfold cycleWeight
  rw [← WithTop.coe_sum, Finset.sum_const, nsmul_eq_mul]

/-- The minimum cycle weight is at most the weight of any simple cycle `C`. -/
theorem minCycleWeight_le [Fintype V] {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ)
    (C : CycleOf G) : minCycleWeight G w ≤ cycleWeight w C :=
  Finset.inf_le (Finset.mem_univ C)

/-- Lower-bound characterization of `minCycleWeight`. -/
theorem le_minCycleWeight_iff [Fintype V] {G : SimpleGraph V} {w : Sym2 V → WithTop ℝ}
    {b : WithTop ℝ} : b ≤ minCycleWeight G w ↔ ∀ C : CycleOf G, b ≤ cycleWeight w C := by
  unfold minCycleWeight
  simp only [Finset.le_inf_iff, Finset.mem_univ, true_implies]

/-- Weight of `C` under `dualEdgeWeight y` equals the finite dual constraint LHS
`\sum_{e \in C} y_e`. -/
theorem cycleWeight_dualEdgeWeight [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (y : G.edgeFinset → ℝ) (C : CycleOf G) :
    cycleWeight (dualEdgeWeight y) C =
      ((∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ C.edges), y e : ℝ) : WithTop ℝ) := by
  unfold cycleWeight
  have hsum :
      ∑ e ∈ C.edges, dualEdgeWeight y e =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∈ C.edges), (y e : WithTop ℝ) := by
    refine Finset.sum_bij (fun e he ↦ ⟨e, C.edges_subset_edgeFinset he⟩)
      (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.1, (Finset.mem_filter.mp he).2, Subtype.ext rfl⟩)
      (fun e he ↦ ?_)
    simp [dualEdgeWeight, C.edges_subset_edgeFinset he]
  rw [hsum, WithTop.coe_sum]

/-- **Pricing / Separation Equivalence (`main.tex:459-461`)**: for `y ≥ 0`, a dual constraint (5)
is violated if and only if the minimum-weight cycle in `(G, y)` has weight strictly less than `1`.
-/
theorem dual_violated_iff_minCycleWeight_lt_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {y : G.edgeFinset → ℝ} (hy0 : ∀ e, 0 ≤ y e) :
    ¬ IsDualFeasible G y ↔ minCycleWeight G (dualEdgeWeight y) < (1 : WithTop ℝ) := by
  have hdual : IsDualFeasible G y ↔
      ∀ C : CycleOf G, (1 : WithTop ℝ) ≤ cycleWeight (dualEdgeWeight y) C := by
    constructor
    · intro h C
      rw [cycleWeight_dualEdgeWeight]
      exact WithTop.coe_le_coe.mpr (h.2 C)
    · intro h
      refine ⟨hy0, fun C ↦ ?_⟩
      have hC := h C
      rw [cycleWeight_dualEdgeWeight] at hC
      exact WithTop.coe_le_coe.mp hC
  rw [hdual, ← not_le]
  simp only [minCycleWeight, Finset.le_inf_iff, Finset.mem_univ, true_implies]

/-- **Column Generation Optimality Criterion (`main.tex:461`)**: if a restricted-master feasible
pair `(x, y)` satisfies `ilpObj x = dualObj y` and the minimum-weight cycle in `(G, y)` has weight
`≥ 1`, then `x` is globally optimal for the full LP relaxation and `y` is globally optimal for the
full dual LP. -/
theorem columnGeneration_optimal_of_one_le_minCycleWeight [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C' : Finset (CycleOf G)}
    {x : CycleOf G → ℝ} {y : G.edgeFinset → ℝ}
    (hx : IsRestrictedLPFeasible G C' x) (hy0 : ∀ e, 0 ≤ y e) (heq : ilpObj x = dualObj y)
    (hmin : (1 : WithTop ℝ) ≤ minCycleWeight G (dualEdgeWeight y)) :
    (∀ x' : CycleOf G → ℝ, IsLPFeasible G x' → ilpObj x' ≤ ilpObj x) ∧
    (∀ y' : G.edgeFinset → ℝ, IsDualFeasible G y' → dualObj y ≤ dualObj y') := by
  have hy : IsDualFeasible G y := by
    by_contra hnot
    have hlt := (dual_violated_iff_minCycleWeight_lt_one hy0).mp hnot
    exact not_lt_of_ge hmin hlt
  refine ⟨fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
  · rw [heq]; exact lp_weak_duality hx' hy
  · rw [← heq]; exact lp_weak_duality hx.1 hy'

end PrimalAndDualLP

section AlgorithmOneAndForbiddenPricing

variable {V : Type*}

/-- Weight of a walk `p` as the sum of weights of its edges in `WithTop ℝ`. -/
def walkWeight {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) {u v : V} (p : G.Walk u v) :
    WithTop ℝ :=
  (p.edges.map w).sum

@[simp]
theorem walkWeight_nil {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) (u : V) :
    walkWeight w (Walk.nil : G.Walk u u) = 0 := by
  rfl

@[simp]
theorem walkWeight_cons {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := by
  rfl

/-- Reversing a walk preserves its weight. -/
theorem walkWeight_reverse {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) {u v : V}
    (p : G.Walk u v) : walkWeight w p.reverse = walkWeight w p := by
  unfold walkWeight
  rw [Walk.edges_reverse, List.map_reverse, List.sum_reverse]

/-- Weight of concatenating a single edge at the end of a walk. -/
theorem walkWeight_concat {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) {u v z : V}
    (p : G.Walk u v) (h : G.Adj v z) :
    walkWeight w (p.concat h) = walkWeight w p + w s(v, z) := by
  unfold walkWeight
  rw [Walk.edges_concat, List.map_concat, List.sum_concat]

/-- For a simple cycle walk `c`, `walkWeight w c = cycleWeight w (CycleOf.ofWalk c hc)`. -/
theorem walkWeight_eq_cycleWeight_ofWalk {G : SimpleGraph V} (w : Sym2 V → WithTop ℝ) {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) :
    walkWeight w c = cycleWeight w (CycleOf.ofWalk c hc) := by
  unfold walkWeight cycleWeight
  rw [CycleOf.edges_ofWalk]
  change (c.edges.map w).sum = ((Multiset.ofList c.edges).map w).sum
  simp

private lemma list_sum_le_of_sublist {α : Type*} {w : α → WithTop ℝ} (hw : ∀ a, 0 ≤ w a)
    {l₁ l₂ : List α} (hsub : List.Sublist l₁ l₂) : (l₁.map w).sum ≤ (l₂.map w).sum := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans ih (le_add_of_nonneg_left (hw a))
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add le_rfl ih

/-- Bypassing cycles in a walk does not increase its weight when all edge weights are nonnegative.
-/
theorem walkWeight_bypass_le [DecidableEq V] {G : SimpleGraph V} {w : Sym2 V → WithTop ℝ}
    (hw : ∀ e, 0 ≤ w e) {u v : V} (p : G.Walk u v) :
    walkWeight w p.bypass ≤ walkWeight w p :=
  list_sum_le_of_sublist hw p.edges_bypass_sublist_edges

private lemma list_sum_eq_top_iff {α : Type*} {w : α → WithTop ℝ} {l : List α} :
    (l.map w).sum = ⊤ ↔ ∃ a ∈ l, w a = ⊤ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, WithTop.add_eq_top, ih, List.mem_cons,
      exists_eq_or_imp]

/-- Bellman–Ford shortest-path dynamic programming recurrence up to `k` edges from source `u`. -/
def distDP [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) (u : V) : ℕ → V → WithTop ℝ
  | 0, v => if v = u then 0 else ⊤
  | k + 1, v =>
      min (distDP G w u k v)
        ((G.neighborFinset v).inf fun z ↦ distDP G w u k z + w s(z, v))

/-- `distDP` is non-increasing in the step bound `k`. -/
theorem distDP_antitone [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) (u v : V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    distDP G w u k₂ v ≤ distDP G w u k₁ v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (min_le_left _ _) ih

/-- Every walk from `u` to `v` of length at most `k` has weight at least `distDP G w u k v`. -/
theorem distDP_le_walkWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) {u v : V} {k : ℕ} (p : G.Walk u v) (hlen : p.length ≤ k) :
    distDP G w u k v ≤ walkWeight w p := by
  induction k generalizing v with
  | zero =>
    have hp0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
    cases p with
    | nil => simp [distDP]
    | cons _ _ => simp at hp0
  | succ k ih =>
    cases p with
    | nil =>
      exact le_trans (min_le_left _ _) (ih Walk.nil (Nat.zero_le k))
    | @cons _ b _ hab q =>
      have hne : ¬ (Walk.cons hab q).Nil := by simp
      set p' := Walk.cons hab q
      have hlast : G.Adj p'.penultimate v := p'.adj_penultimate hne
      have hconcat : p'.dropLast.concat hlast = p' := p'.concat_dropLast hlast
      have hlen_drop : p'.dropLast.length ≤ k := by
        have hc := congrArg Walk.length hconcat
        rw [Walk.length_concat] at hc
        omega
      have hih := ih p'.dropLast hlen_drop
      have hmem : p'.penultimate ∈ G.neighborFinset v :=
        (G.mem_neighborFinset v p'.penultimate).mpr hlast.symm
      have hstep :
          (G.neighborFinset v).inf (fun z ↦ distDP G w u k z + w s(z, v)) ≤
            distDP G w u k p'.penultimate + w s(p'.penultimate, v) :=
        Finset.inf_le hmem
      have hwt : walkWeight w p' = walkWeight w p'.dropLast + w s(p'.penultimate, v) := by
        conv_lhs => rw [← hconcat]
        rw [walkWeight_concat]
      calc
        distDP G w u (k + 1) v
            ≤ (G.neighborFinset v).inf (fun z ↦ distDP G w u k z + w s(z, v)) := min_le_right _ _
        _ ≤ distDP G w u k p'.penultimate + w s(p'.penultimate, v) := hstep
        _ ≤ walkWeight w p'.dropLast + w s(p'.penultimate, v) := add_le_add hih le_rfl
        _ = walkWeight w p' := hwt.symm

/-- Whenever `distDP G w u k v ≠ ⊤`, there exists a walk from `u` to `v` of length at most `k`
whose weight equals `distDP G w u k v`. -/
theorem exists_walk_eq_distDP [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) {u v : V} {k : ℕ} (hfin : distDP G w u k v ≠ ⊤) :
    ∃ p : G.Walk u v, p.length ≤ k ∧ walkWeight w p = distDP G w u k v := by
  induction k generalizing v with
  | zero =>
    by_cases hvu : v = u
    · subst hvu
      exact ⟨Walk.nil, le_rfl, by simp [distDP]⟩
    · simp [distDP, hvu] at hfin
  | succ k ih =>
    simp only [distDP] at hfin ⊢
    rcases le_total (distDP G w u k v)
        ((G.neighborFinset v).inf fun z ↦ distDP G w u k z + w s(z, v)) with hle | hle
    · rw [min_eq_left hle] at hfin ⊢
      obtain ⟨p, hlen, hwt⟩ := ih hfin
      exact ⟨p, Nat.le_succ_of_le hlen, hwt⟩
    · rw [min_eq_right hle] at hfin ⊢
      have hne_nb : (G.neighborFinset v).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hfin
        exact hfin rfl
      obtain ⟨z, hz_mem, hz_eq⟩ :=
        Finset.exists_mem_eq_inf (G.neighborFinset v) hne_nb
          (fun z ↦ distDP G w u k z + w s(z, v))
      rw [hz_eq] at hfin ⊢
      have hz_fin : distDP G w u k z ≠ ⊤ := fun htop ↦ hfin (by simp [htop])
      obtain ⟨p, hlen, hwt⟩ := ih hz_fin
      have hzv : G.Adj z v := ((G.mem_neighborFinset v z).mp hz_mem).symm
      refine ⟨p.concat hzv, ?_, ?_⟩
      · rw [Walk.length_concat]; omega
      · rw [walkWeight_concat, hwt]

/-- For nonnegative weights `w`, `distDP G w u (Fintype.card V - 1) v` bounds the weight of EVERY
walk from `u` to `v`, regardless of length. -/
theorem distDP_card_sub_one_le_walkWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e) {u v : V}
    (p : G.Walk u v) :
    distDP G w u (Fintype.card V - 1) v ≤ walkWeight w p := by
  have hlen_bypass : p.bypass.length ≤ Fintype.card V - 1 := by
    have hnd : p.bypass.support.Nodup := p.bypass_isPath.support_nodup
    have hcard : p.bypass.support.length ≤ Fintype.card V := hnd.length_le_card
    have hsupp := p.bypass.length_support
    omega
  exact le_trans (distDP_le_walkWeight G w p.bypass hlen_bypass) (walkWeight_bypass_le hw p)

/-- Symmetry of shortest-path distance in an undirected weighted graph with nonnegative weights. -/
theorem distDP_card_sub_one_symm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e) (u v : V) :
    distDP G w u (Fintype.card V - 1) v = distDP G w v (Fintype.card V - 1) u := by
  have hle : ∀ a b : V, distDP G w a (Fintype.card V - 1) b ≤
      distDP G w b (Fintype.card V - 1) a := by
    intro a b
    by_cases htop : distDP G w b (Fintype.card V - 1) a = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨p, _, hp⟩ := exists_walk_eq_distDP G w htop
      rw [← hp, ← walkWeight_reverse w p]
      exact distDP_card_sub_one_le_walkWeight G hw p.reverse
  exact le_antisymm (hle u v) (hle v u)

/-- For an edge `e = s(u, v)`, the candidate minimum cycle weight produced in one iteration of
Algorithm 1 (`main.tex:476-480`): set `w'[e] ← ∞`, compute `minimum_weight_path(u, v, G, w')`,
and add `w[e]`. -/
def edgeMinCycleWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) (hw : ∀ e, 0 ≤ w e) (e : Sym2 V) : WithTop ℝ :=
  Sym2.lift
    ⟨fun u v ↦
      distDP G (Function.update w s(u, v) ⊤) u (Fintype.card V - 1) v + w s(u, v),
     fun u v ↦ by
      dsimp only
      have hw' : ∀ e', 0 ≤ Function.update w s(u, v) ⊤ e' := by
        intro e'
        by_cases h : e' = s(u, v)
        · subst h; simp
        · simp [h, hw e']
      have hsymm := distDP_card_sub_one_symm G hw' u v
      rw [Sym2.eq_swap (a := v) (b := u)]
      exact congrArg (· + w s(u, v)) hsymm⟩ e

/-- **Algorithm 1 (`MINIMUM-CYCLE`, `main.tex:467-487`)**: minimum candidate cycle weight across
all edges `e ∈ E`. -/
def minimumCycleWeightAlg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → WithTop ℝ) (hw : ∀ e, 0 ≤ w e) : WithTop ℝ :=
  G.edgeFinset.inf (edgeMinCycleWeight G w hw)

private lemma exists_path_avoiding_of_mem_cycle {G : SimpleGraph V} {u v : V}
    (C : CycleOf G) (huv : s(u, v) ∈ C.edges) :
    ∃ q : G.Walk u v, q.IsPath ∧ s(u, v) ∉ q.edges ∧
      ∀ e : Sym2 V, e ∈ C.edges ↔ e = s(u, v) ∨ e ∈ q.edges := by
  classical
  obtain ⟨u₀, c, hc, hce⟩ := isCycleEdgeSet_iff.mp C.isCycle
  have hec : s(u, v) ∈ c.edges := by rw [← Walk.mem_edgeSet, hce]; exact huv
  have hu : u ∈ c.support := c.mem_support_of_mem_edges hec (by simp)
  let c₁ : G.Walk u u := c.rotate u hu
  have hc₁ : c₁.IsCycle := (Walk.isCycle_rotate hu).mpr hc
  have hmem₁ : ∀ e : Sym2 V, e ∈ c₁.edges ↔ e ∈ C.edges := fun e ↦ by
    rw [(c.rotate_edges u hu).mem_iff, ← Walk.mem_edgeSet, hce, Finset.mem_coe]
  cases hc₁_eq : c₁ with
  | nil => exact (hc₁.ne_nil hc₁_eq).elim
  | @cons _ b _ hub p =>
    rw [hc₁_eq] at hc₁ hmem₁
    by_cases hbv : b = v
    · subst hbv
      have hp : p.IsPath := by
        rw [Walk.isPath_def]
        simpa using hc₁.support_nodup
      have hnot : s(u, b) ∉ p.edges := (Walk.isTrail_cons hub p).mp hc₁.isTrail |>.2
      refine ⟨p.reverse, hp.reverse, ?_, ?_⟩
      · simpa using hnot
      · intro e
        rw [← hmem₁ e, Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse]
    · -- Otherwise `s(u, v)` is the last edge of `c₁`, so `c₁.reverse` starts with `s(u, v)`.
      have hc₂ : c₁.reverse.IsCycle := hc₁_eq ▸ hc₁.reverse
      cases hc₂_eq : c₁.reverse with
      | nil => exact (hc₂.ne_nil hc₂_eq).elim
      | @cons _ b' _ hub' p' =>
        have hb'_eq : b' = v := by
          -- Both `s(u, b)` and `s(u, b')` are distinct edges of `c₁` incident to `u`,
          -- and `c₁` has only 2 edges incident to `u`, so `s(u, v)` must be `s(u, b')`.
          have hcount2 : (C.edges.filter (u ∈ ·)).card = 2 := by
            rcases card_filter_cycle_edges_mem C u with h0 | h2
            · have hpos : 0 < (C.edges.filter (u ∈ ·)).card :=
                Finset.card_pos.mpr ⟨s(u, v), Finset.mem_filter.mpr ⟨huv, by simp⟩⟩
              omega
            · exact h2
          have hmem_b : s(u, b) ∈ C.edges.filter (u ∈ ·) :=
            Finset.mem_filter.mpr ⟨(hmem₁ _).mp (by simp), by simp⟩
          have hmem_b' : s(u, b') ∈ C.edges.filter (u ∈ ·) := by
            have he' : s(u, b') ∈ c₁.reverse.edges := by rw [hc₂_eq]; simp
            rw [Walk.edges_reverse, List.mem_reverse] at he'
            exact Finset.mem_filter.mpr ⟨(hmem₁ _).mp (hc₁_eq ▸ he'), by simp⟩
          have hne_bb' : s(u, b) ≠ s(u, b') := by
            intro heq
            have hbb' : b = b' := by
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact (hub'.ne h).elim
            subst hbb'
            have hlast_in_p : s(u, b) ∈ p.edges := by
              have hrev : c₁.reverse.edges = (Walk.cons hub p).reverse.edges := by
                rw [hc₁_eq]
              rw [hc₂_eq, Walk.edges_cons] at hrev
              have hrev2 : (Walk.cons hub p).reverse.edges = p.reverse.edges ++ [s(u, b)] := by
                rw [Walk.edges_reverse, Walk.edges_cons, List.reverse_cons, Walk.edges_reverse]
              rw [hrev2] at hrev
              cases hpe : p.reverse.edges with
              | nil =>
                have hlen0 : p.length = 0 := by
                  have := congrArg List.length hpe
                  simpa using this
                cases p with
                | nil => exact (hub.ne rfl).elim
                | cons _ _ => simp at hlen0
              | cons e0 es =>
                rw [hpe] at hrev
                simp only [List.cons_append, List.cons.injEq] at hrev
                have he0 : s(u, b) ∈ p.reverse.edges := by rw [hpe, ← hrev.1]; simp
                simpa using he0
            exact ((Walk.isTrail_cons hub p).mp hc₁.isTrail).2 hlast_in_p
          have hpair_eq : ({s(u, b), s(u, b')} : Finset (Sym2 V)) = C.edges.filter (u ∈ ·) := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro e he
              rw [Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl <;> assumption
            · rw [hcount2, Finset.card_pair hne_bb']
          have hv_in : s(u, v) ∈ ({s(u, b), s(u, b')} : Finset (Sym2 V)) := by
            rw [hpair_eq]
            exact Finset.mem_filter.mpr ⟨huv, by simp⟩
          rw [Finset.mem_insert, Finset.mem_singleton] at hv_in
          rcases hv_in with heq | heq
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact (hbv h.symm).elim
            · exact (hub.ne h).elim
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, h⟩ | ⟨h, _⟩
            · exact h.symm
            · exact (hub'.ne h).elim
        subst hb'_eq
        rw [hc₂_eq] at hc₂
        have hp' : p'.IsPath := by
          rw [Walk.isPath_def]
          simpa using hc₂.support_nodup
        have hnot' : s(u, b') ∉ p'.edges := (Walk.isTrail_cons hub' p').mp hc₂.isTrail |>.2
        refine ⟨p'.reverse, hp'.reverse, ?_, ?_⟩
        · simpa using hnot'
        · intro e
          rw [← hmem₁ e, ← hc₁_eq, ← List.mem_reverse, ← Walk.edges_reverse, hc₂_eq,
            Walk.edges_cons, List.mem_cons, Walk.edges_reverse, List.mem_reverse]

/-- **Section 3 (`main.tex:463`)**: for every edge `e = (u, v) ∈ E`, finding a minimum-weight path
from `u` to `v` under `w'[e] = ∞` and adding `w[e]` gives the exact minimum weight of all cycles
containing `e`. -/
theorem edgeMinCycleWeight_eq_inf_containing [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) :
    edgeMinCycleWeight G w hw e =
      (Finset.univ.filter (fun C : CycleOf G ↦ e ∈ C.edges)).inf (cycleWeight w) := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    let w' : Sym2 V → WithTop ℝ := Function.update w s(u, v) ⊤
    have hw' : ∀ e', 0 ≤ w' e' := by
      intro e'
      by_cases h : e' = s(u, v)
      · subst h; simp [w']
      · simp [w', h, hw e']
    change distDP G w' u (Fintype.card V - 1) v + w s(u, v) = _
    refine le_antisymm ?_ ?_
    · rw [Finset.le_inf_iff]
      intro C hC
      have heC : s(u, v) ∈ C.edges := (Finset.mem_filter.mp hC).2
      obtain ⟨q, hq_path, hq_not, hq_edges⟩ := exists_path_avoiding_of_mem_cycle C heC
      have hq_wt : walkWeight w' q = walkWeight w q := by
        unfold walkWeight
        congr 1
        refine List.map_congr_left fun e' he' ↦ ?_
        have hne : e' ≠ s(u, v) := fun h ↦ hq_not (h ▸ he')
        simp [w', hne]
      have hC_eq : cycleWeight w C = walkWeight w q + w s(u, v) := by
        have hC_sdiff : C.edges = insert s(u, v) hq_path.isTrail.edgesFinset := by
          ext e'
          rw [Finset.mem_insert, hq_edges e']
          simp [Walk.IsTrail.edgesFinset]
        have hnot_fin : s(u, v) ∉ hq_path.isTrail.edgesFinset := by
          simpa [Walk.IsTrail.edgesFinset] using hq_not
        have hsum_q : ∑ e' ∈ hq_path.isTrail.edgesFinset, w e' = walkWeight w q := by
          unfold walkWeight Walk.IsTrail.edgesFinset
          change ((Multiset.ofList q.edges).map w).sum = (q.edges.map w).sum
          simp
        unfold cycleWeight
        rw [hC_sdiff, Finset.sum_insert hnot_fin, hsum_q, add_comm]
      rw [hC_eq, ← hq_wt]
      exact add_le_add (distDP_card_sub_one_le_walkWeight G hw' q) le_rfl
    · by_cases htop : distDP G w' u (Fintype.card V - 1) v + w s(u, v) = ⊤
      · rw [htop]; exact le_top
      · have hd_fin : distDP G w' u (Fintype.card V - 1) v ≠ ⊤ := fun h ↦ htop (by simp [h])
        obtain ⟨p, _, hp_wt⟩ := exists_walk_eq_distDP G w' hd_fin
        let q : G.Walk u v := p.bypass
        have hq_path : q.IsPath := p.bypass_isPath
        have hq_le : walkWeight w' q ≤ distDP G w' u (Fintype.card V - 1) v :=
          hp_wt ▸ walkWeight_bypass_le hw' p
        have hq_ge : distDP G w' u (Fintype.card V - 1) v ≤ walkWeight w' q :=
          distDP_card_sub_one_le_walkWeight G hw' q
        have hq_eq : walkWeight w' q = distDP G w' u (Fintype.card V - 1) v :=
          le_antisymm hq_le hq_ge
        have hq_not : s(u, v) ∉ q.edges := by
          intro hmem
          have hq_top : walkWeight w' q = ⊤ := by
            rw [walkWeight, list_sum_eq_top_iff]
            exact ⟨s(u, v), hmem, by simp [w']⟩
          exact hd_fin (hq_eq.symm.trans hq_top)
        have hq_w_eq : walkWeight w' q = walkWeight w q := by
          unfold walkWeight
          congr 1
          refine List.map_congr_left fun e' he' ↦ ?_
          have hne : e' ≠ s(u, v) := fun h ↦ hq_not (h ▸ he')
          simp [w', hne]
        let c : G.Walk v v := Walk.cons huv.symm q
        have hc : c.IsCycle := by
          refine ⟨⟨(Walk.isTrail_cons huv.symm q).mpr ⟨hq_path.isTrail, ?_⟩, ?_⟩, ?_⟩
          · simpa [Sym2.eq_swap] using hq_not
          · simp [c]
          · simpa [c] using hq_path.support_nodup
        let C : CycleOf G := CycleOf.ofWalk c hc
        have hC_mem : C ∈ Finset.univ.filter (fun C' : CycleOf G ↦ s(u, v) ∈ C'.edges) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [C, c, Walk.IsTrail.edgesFinset, Sym2.eq_swap]
        have hC_wt : cycleWeight w C = distDP G w' u (Fintype.card V - 1) v + w s(u, v) := by
          rw [← walkWeight_eq_cycleWeight_ofWalk w c hc]
          simp only [c, walkWeight_cons, Sym2.eq_swap, ← hq_w_eq, hq_eq, add_comm]
        exact hC_wt ▸ Finset.inf_le hC_mem

/-- **Algorithm 1 (`MINIMUM-CYCLE`) Correctness (`main.tex:463, 467-487`)**: for every finite
graph `G` with nonnegative edge weights `w`, `minimumCycleWeightAlg G w hw` computes the exact
minimum weight over all simple cycles of `G`. -/
theorem minimumCycleWeightAlg_eq_minCycleWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e) :
    minimumCycleWeightAlg G w hw = minCycleWeight G w := by
  unfold minimumCycleWeightAlg minCycleWeight
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf_iff]
    intro C _
    obtain ⟨e, heC⟩ := C.edges_nonempty
    have heG : e ∈ G.edgeFinset := C.edges_subset_edgeFinset heC
    calc
      G.edgeFinset.inf (edgeMinCycleWeight G w hw)
          ≤ edgeMinCycleWeight G w hw e := Finset.inf_le heG
      _ = (Finset.univ.filter (fun C' : CycleOf G ↦ e ∈ C'.edges)).inf (cycleWeight w) :=
            edgeMinCycleWeight_eq_inf_containing G hw heG
      _ ≤ cycleWeight w C := Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩)
  · rw [Finset.le_inf_iff]
    intro e heG
    rw [edgeMinCycleWeight_eq_inf_containing G hw heG, Finset.le_inf_iff]
    intro C _
    exact Finset.inf_le (Finset.mem_univ C)

/-- Whenever Algorithm 1 returns a finite minimum weight (`≠ ⊤`), there exists a simple cycle `C*`
attaining `cycleWeight w C* = minimumCycleWeightAlg G w hw` and minimizing `cycleWeight w` over
all cycles of `G` (`main.tex:467-487`). -/
theorem minimumCycleAlg_exists_witness [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e)
    (hfin : minimumCycleWeightAlg G w hw ≠ ⊤) :
    ∃ C : CycleOf G,
      cycleWeight w C = minimumCycleWeightAlg G w hw ∧
      ∀ C' : CycleOf G, cycleWeight w C ≤ cycleWeight w C' := by
  rw [minimumCycleWeightAlg_eq_minCycleWeight] at hfin ⊢
  unfold minCycleWeight at hfin ⊢
  have hne : (Finset.univ : Finset (CycleOf G)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hfin
    exact hfin rfl
  obtain ⟨C, _, hC⟩ := Finset.exists_mem_eq_inf Finset.univ hne (cycleWeight w)
  exact ⟨C, hC.symm, fun C' ↦ hC ▸ Finset.inf_le (Finset.mem_univ C')⟩

/-- Indexing type of altered copies `G_{z_1, ..., z_k}` (`1 ≤ z_i ≤ |C_i|`) for branch-and-bound
forbidden-cycle pricing (`main.tex:465`). -/
abbrev ForbiddenChoice {G : SimpleGraph V} {k : ℕ} (F : Fin k → CycleOf G) : Type _ :=
  ∀ i : Fin k, { e : Sym2 V // e ∈ (F i).edges }

/-- Edge-weight function of altered copy `G_{z_1, ..., z_k}` obtained by setting the weight of the
`z_i`-th edge of each forbidden cycle `F i` to `∞` (`main.tex:465`). -/
def forbiddenCopyWeight [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    (w : Sym2 V → WithTop ℝ) (F : Fin k → CycleOf G) (z : ForbiddenChoice F)
    (e : Sym2 V) : WithTop ℝ :=
  if ∃ i : Fin k, (z i).1 = e then ⊤ else w e

/-- Nonnegativity is preserved in every altered copy `G_{z_1, ..., z_k}`. -/
theorem forbiddenCopyWeight_nonneg [DecidableEq V] {G : SimpleGraph V} {k : ℕ}
    {w : Sym2 V → WithTop ℝ} (hw : ∀ e, 0 ≤ w e) (F : Fin k → CycleOf G)
    (z : ForbiddenChoice F) (e : Sym2 V) :
    0 ≤ forbiddenCopyWeight w F z e := by
  unfold forbiddenCopyWeight
  split_ifs
  · exact le_top
  · exact hw e

/-- **Branch-and-Bound Forbidden-Cycle Pricing Correctness (`main.tex:465`)**: running Algorithm 1
(`MINIMUM-CYCLE`) on every altered copy `G_{z_1, ..., z_k}` (`z : ForbiddenChoice F`) and taking
the minimum yields the exact minimum weight over all simple cycles of `G` not in
`{F 0, ..., F(k-1)}` (and `⊤` if every cycle of `G` is forbidden). -/
theorem forbiddenPricing_eq_minCycleWeight_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (F : Fin k → CycleOf G) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Finset.univ.inf (fun z : ForbiddenChoice F ↦
        minimumCycleWeightAlg G (forbiddenCopyWeight (fun e ↦ (w e : WithTop ℝ)) F z)
          (forbiddenCopyWeight_nonneg (fun e ↦ WithTop.coe_nonneg.mpr (hw e)) F z)) =
      (Finset.univ.filter (fun C : CycleOf G ↦ ∀ i : Fin k, C ≠ F i)).inf
        (cycleWeight (fun e ↦ (w e : WithTop ℝ))) := by
  let wTop : Sym2 V → WithTop ℝ := fun e ↦ (w e : WithTop ℝ)
  have hwTop : ∀ e, 0 ≤ wTop e := fun e ↦ WithTop.coe_nonneg.mpr (hw e)
  refine le_antisymm ?_ ?_
  · -- Every non-forbidden cycle `C` avoids at least one edge of each forbidden `F i` (by
    -- minimal support of simple cycles), so `C` survives with original weight in some copy `G_z`.
    rw [Finset.le_inf_iff]
    intro C hC
    have hnotF : ∀ i : Fin k, C ≠ F i := (Finset.mem_filter.mp hC).2
    have hex_z : ∀ i : Fin k, ∃ e : Sym2 V, e ∈ (F i).edges ∧ e ∉ C.edges := by
      intro i
      by_contra! hsub
      exact hnotF i (CycleOf.eq_of_edges_subset hsub).symm
    let z : ForbiddenChoice F := fun i ↦ ⟨(hex_z i).choose, (hex_z i).choose_spec.1⟩
    have hz_notMem : ∀ i : Fin k, (z i).1 ∉ C.edges := fun i ↦ (hex_z i).choose_spec.2
    have hwt_eq : cycleWeight (forbiddenCopyWeight wTop F z) C = cycleWeight wTop C := by
      unfold cycleWeight
      refine Finset.sum_congr rfl fun e heC ↦ ?_
      unfold forbiddenCopyWeight
      have hno : ¬ ∃ i : Fin k, (z i).1 = e := by
        rintro ⟨i, rfl⟩
        exact hz_notMem i heC
      simp [hno]
    calc
      Finset.univ.inf (fun z' : ForbiddenChoice F ↦
          minimumCycleWeightAlg G (forbiddenCopyWeight wTop F z')
            (forbiddenCopyWeight_nonneg hwTop F z'))
          ≤ minimumCycleWeightAlg G (forbiddenCopyWeight wTop F z)
              (forbiddenCopyWeight_nonneg hwTop F z) := Finset.inf_le (Finset.mem_univ z)
      _ = minCycleWeight G (forbiddenCopyWeight wTop F z) :=
            minimumCycleWeightAlg_eq_minCycleWeight G _
      _ ≤ cycleWeight (forbiddenCopyWeight wTop F z) C := Finset.inf_le (Finset.mem_univ C)
      _ = cycleWeight wTop C := hwt_eq
  · -- Conversely, in every copy `G_z`, every forbidden cycle `F i` has weight `⊤`, and every
    -- non-forbidden cycle has weight at least its original weight.
    rw [Finset.le_inf_iff]
    intro z _
    rw [minimumCycleWeightAlg_eq_minCycleWeight G _, minCycleWeight, Finset.le_inf_iff]
    intro C _
    by_cases hF : ∃ i : Fin k, C = F i
    · obtain ⟨i, rfl⟩ := hF
      have htop : cycleWeight (forbiddenCopyWeight wTop F z) (F i) = ⊤ := by
        unfold cycleWeight
        rw [WithTop.sum_eq_top]
        exact ⟨(z i).1, (z i).2, by simp [forbiddenCopyWeight]⟩
      rw [htop]
      exact le_top
    · push Not at hF
      have hle_wt : cycleWeight wTop C ≤ cycleWeight (forbiddenCopyWeight wTop F z) C := by
        unfold cycleWeight
        refine Finset.sum_le_sum fun e _ ↦ ?_
        unfold forbiddenCopyWeight
        split_ifs
        · exact le_top
        · exact le_rfl
      exact le_trans (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hF⟩)) hle_wt

/-- Witness version of branch-and-bound forbidden-cycle pricing (`main.tex:465`): whenever some
altered copy `G_z` yields a finite-weight cycle, the overall minimum is attained by a valid
non-forbidden cycle `C* ∉ {F 0, ..., F(k-1)}`. -/
theorem forbiddenPricing_exists_witness [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (F : Fin k → CycleOf G) {w : Sym2 V → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hfin :
      Finset.univ.inf (fun z : ForbiddenChoice F ↦
          minimumCycleWeightAlg G (forbiddenCopyWeight (fun e ↦ (w e : WithTop ℝ)) F z)
            (forbiddenCopyWeight_nonneg (fun e ↦ WithTop.coe_nonneg.mpr (hw e)) F z)) ≠ ⊤) :
    ∃ C : CycleOf G, (∀ i : Fin k, C ≠ F i) ∧
      cycleWeight (fun e ↦ (w e : WithTop ℝ)) C =
        Finset.univ.inf (fun z : ForbiddenChoice F ↦
          minimumCycleWeightAlg G (forbiddenCopyWeight (fun e ↦ (w e : WithTop ℝ)) F z)
            (forbiddenCopyWeight_nonneg (fun e ↦ WithTop.coe_nonneg.mpr (hw e)) F z)) ∧
      ∀ C' : CycleOf G, (∀ i : Fin k, C' ≠ F i) →
        cycleWeight (fun e ↦ (w e : WithTop ℝ)) C ≤
          cycleWeight (fun e ↦ (w e : WithTop ℝ)) C' := by
  rw [forbiddenPricing_eq_minCycleWeight_sdiff G F hw] at hfin ⊢
  let S : Finset (CycleOf G) := Finset.univ.filter (fun C : CycleOf G ↦ ∀ i : Fin k, C ≠ F i)
  change S.inf (cycleWeight (fun e ↦ (w e : WithTop ℝ))) ≠ ⊤ at hfin
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.inf_empty] at hfin
    exact hfin rfl
  obtain ⟨C, hCS, hC⟩ :=
    Finset.exists_mem_eq_inf S hne (cycleWeight (fun e ↦ (w e : WithTop ℝ)))
  refine ⟨C, (Finset.mem_filter.mp hCS).2, hC.symm, fun C' hC' ↦ ?_⟩
  exact hC ▸ Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ C', hC'⟩)

end AlgorithmOneAndForbiddenPricing

end Papers.arxiv_2203_05446
