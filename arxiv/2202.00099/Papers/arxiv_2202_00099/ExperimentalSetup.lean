module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicklas Sindlev Andersen, Marco Chiarandini,
   and Kristian Debrabant, "A Comparison of Different Approaches to Dynamic Origin-Destination
   Matrix Estimation in Urban Traffic", arXiv:2202.00099 (v1), https://arxiv.org/abs/2202.00099.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Experimental Setup, Demand Scenarios, and Hyperparameter Grids

This module formalizes the combinatorial network specification, demand box bounds, prior
low-demand (LD) and high-demand (HD) seed scenarios, congestion delay ratio arithmetic,
hyperparameter search grids, and dynamic traffic assignment (DTA) evaluation budgets from
Andersen, Chiarandini, and Debrabant, *A Comparison of Different Approaches to Dynamic
Origin-Destination Matrix Estimation in Urban Traffic* (`arXiv:2202.00099v1`).

## Main declarations

- **Grid network combinatorics**:
  - `TrafficDODE.GridNode`, `TrafficDODE.isGridArc`, `TrafficDODE.gridArcs`,
    `TrafficDODE.isPerimeterNode`, `TrafficDODE.perimeterNodes`, `TrafficDODE.gridODPairs`.
  - Exact counts: `TrafficDODE.card_gridNode` (`16`), `TrafficDODE.card_gridArcs` (`48`),
    `TrafficDODE.card_perimeterNodes` (`12`), `TrafficDODE.card_gridODPairs` (`132`),
    `TrafficDODE.card_demandVars` (`528`), `TrafficDODE.card_countVars` (`192`), and
    `TrafficDODE.analysisIntervalDuration` (`3600 / 4 = 900`).
- **Demand box bounds and LD/HD prior seed scenarios**:
  - `TrafficDODE.demandLowerBound`, `TrafficDODE.demandUpperBound`,
    `TrafficDODE.groundTruth_mem_box`, `TrafficDODE.ones_mem_box`.
  - `TrafficDODE.ldSeed`, `TrafficDODE.hdSeed`, `TrafficDODE.ldSeed_mem_Icc`,
    `TrafficDODE.hdSeed_mem_Icc`, `TrafficDODE.ldSeed_le_hdSeed`, `TrafficDODE.ldSeed_mem_box`,
    `TrafficDODE.hdSeed_mem_box`.
  - Uniform expectation identities: `TrafficDODE.integral_ldFactor`,
    `TrafficDODE.integral_hdFactor`, `TrafficDODE.integral_ldSeed_coord`,
    `TrafficDODE.integral_hdSeed_coord`.
- **Congestion delay ratio arithmetic**:
  - `TrafficDODE.delay_ratio_eq_two_div_thirteen`,
    `TrafficDODE.delay_ratio_gt_fifteen_percent`,
    `TrafficDODE.delay_ratio_lt_sixteen_percent`,
    `TrafficDODE.delay_ratio_ne_zero_point_fifteen_percent`.
- **Hyperparameter grids and computational budgets**:
  - `TrafficDODE.fnnHiddenWidths` and exact evaluations `TrafficDODE.fnnHiddenWidths_528_zero`,
    `TrafficDODE.fnnHiddenWidths_528_one`, `TrafficDODE.fnnHiddenWidths_528_two`.
  - `TrafficDODE.knnNeighborGrid`, `TrafficDODE.knnNeighborGrid_zero`,
    `TrafficDODE.knnNeighborGrid_last`, `TrafficDODE.knnNeighborGrid_twelve`,
    `TrafficDODE.monotone_knnNeighborGrid`.
  - `TrafficDODE.amBasedEvals`, `TrafficDODE.amFreeEvals`, `TrafficDODE.mlTotalEvals`,
    `TrafficDODE.amBasedEvals_le_amFreeEvals`,
    `TrafficDODE.amFreeEvals_eq_two_mul_amBasedEvals`, `TrafficDODE.mlTotalEvals_200`.

## Source correspondence

- Section 4.1.4 (Computational Complexity of the Gradient-based Approaches): DTA evaluation counts
  per iteration (`amBasedEvals`, `amFreeEvals`).
- Section 5 (Experimental Setup, Eqs. (20)–(23)): irregular $4 \times 4$ grid network
  (`GridNode`, `gridArcs`, `perimeterNodes`, `gridODPairs`), $4$-interval discretization
  (`analysisIntervalDuration`), box bounds (`demandLowerBound`, `demandUpperBound`), all-ones
  initial iterate (`ones_mem_box`), and LD/HD seed distributions (`ldSeed`, `hdSeed`).
- Section 6.1–6.2 (Experimental Results, Table 2): $201$-DTA evaluation budget
  (`mlTotalEvals`, `mlTotalEvals_200`), FNN hidden layer widths (`fnnHiddenWidths`), and $k$-NN
  logarithmic neighbor grid (`knnNeighborGrid`, attaining $k = 43$ at $i = 12$).

## Formalization notes

- In Section 5 (Experimental Setup, `arXiv:2202.00099v1`), the congestion delay proportion
  is written as $52\text{ seconds} / 338\text{ seconds} = 0.15\%$, omitting the factor of $100$
  needed to convert a decimal proportion to a percentage. The exact ratio is
  $52 / 338 = 2 / 13 \approx 0.1538 = 15.38\%$, strictly between $15\%$ and $16\%$ and distinct
  from $0.15\% = 15 / 10000$; see `TrafficDODE.delay_ratio_eq_two_div_thirteen`,
  `TrafficDODE.delay_ratio_gt_fifteen_percent`, `TrafficDODE.delay_ratio_lt_sixteen_percent`, and
  `TrafficDODE.delay_ratio_ne_zero_point_fifteen_percent`.
-/

@[expose] public section

namespace Papers.arxiv_2202_00099.TrafficDODE

/-! ### $4 \times 4$ Grid Network Combinatorics -/

/-- A node in the $4 \times 4$ grid network, indexed by integer lattice coordinates in
`Fin 4 × Fin 4`. -/
abbrev GridNode := Fin 4 × Fin 4

/-- Directed adjacency relation on the $4 \times 4$ grid network: two nodes are connected by a
directed arc iff they differ by $1$ in one coordinate and agree in the other. -/
def isGridArc (u v : GridNode) : Prop :=
  ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
    (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))

/-- Decidability of the directed grid adjacency relation `isGridArc`. -/
instance instDecidableRelIsGridArc : DecidableRel isGridArc :=
  fun u v ↦
    inferInstanceAs
      (Decidable
        (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
          (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))))

/-- Definitional unfolding of `isGridArc`. -/
theorem isGridArc_def (u v : GridNode) :
    isGridArc u v =
      (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val))) :=
  rfl

@[simp, grind =]
theorem isGridArc_iff (u v : GridNode) :
    isGridArc u v ↔
      ((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val)) :=
  Iff.rfl

/-- No node in the $4 \times 4$ grid has a self-loop arc. -/
theorem isGridArc_irrefl (u : GridNode) : ¬ isGridArc u u := by
  simp [isGridArc_iff]

/-- Every undirected grid edge is represented by a symmetric pair of opposing directed arcs. -/
theorem isGridArc_symm {u v : GridNode} (h : isGridArc u v) : isGridArc v u := by
  rw [isGridArc_iff] at h ⊢
  rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨Or.inr h1, h2.symm⟩
  · exact Or.inl ⟨Or.inl h1, h2.symm⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- The finite set of all $48$ directed arcs in the $4 \times 4$ grid network, constructed as the
disjoint union of horizontal rightward, horizontal leftward, vertical upward, and vertical
downward arcs. -/
def gridArcs : Finset (GridNode × GridNode) :=
  (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.1.castSucc, p.2), (p.1.succ, p.2))) ∪
  (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.1.succ, p.2), (p.1.castSucc, p.2))) ∪
  (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.2, p.1.castSucc), (p.2, p.1.succ))) ∪
  (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.2, p.1.succ), (p.2, p.1.castSucc)))

/-- Definitional unfolding of `gridArcs`. -/
theorem gridArcs_def :
    gridArcs =
      (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.1.castSucc, p.2), (p.1.succ, p.2))) ∪
      (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.1.succ, p.2), (p.1.castSucc, p.2))) ∪
      (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.2, p.1.castSucc), (p.2, p.1.succ))) ∪
      (Finset.univ.image fun p : Fin 3 × Fin 4 ↦ ((p.2, p.1.succ), (p.2, p.1.castSucc))) :=
  rfl

@[simp, grind =]
theorem mem_gridArcs_iff (e : GridNode × GridNode) : e ∈ gridArcs ↔ isGridArc e.1 e.2 := by
  rcases e with ⟨⟨u1, u2⟩, ⟨v1, v2⟩⟩
  rw [gridArcs_def, isGridArc_iff]
  constructor
  · intro he
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ((⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩) | ⟨p, hp⟩ <;>
      simp only [Prod.mk.injEq] at hp <;>
      rcases hp with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨Or.inl (by simp [Fin.val_castSucc]), rfl⟩
    · exact Or.inl ⟨Or.inr (by simp [Fin.val_castSucc]), rfl⟩
    · exact Or.inr ⟨rfl, Or.inl (by simp [Fin.val_castSucc])⟩
    · exact Or.inr ⟨rfl, Or.inr (by simp [Fin.val_castSucc])⟩
  · intro h
    dsimp only at h
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rcases h with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩
    · left; left; left
      refine ⟨(⟨u1.val, by omega⟩, u2), ?_⟩
      ext <;> simp [h1, h2]
    · left; left; right
      refine ⟨(⟨v1.val, by omega⟩, u2), ?_⟩
      ext <;> simp [h1, h2]
    · left; right
      refine ⟨(⟨u2.val, by omega⟩, u1), ?_⟩
      ext <;> simp [h1, h2]
    · right
      refine ⟨(⟨v2.val, by omega⟩, u1), ?_⟩
      ext <;> simp [h1, h2]

/-- Predicate characterizing perimeter nodes of the $4 \times 4$ grid, which serve as both origins
and destinations ($O = D$). -/
def isPerimeterNode (u : GridNode) : Prop :=
  u.1 = 0 ∨ u.1 = 3 ∨ u.2 = 0 ∨ u.2 = 3

/-- Decidability of the perimeter node predicate `isPerimeterNode`. -/
instance instDecidablePredIsPerimeterNode : DecidablePred isPerimeterNode :=
  fun u ↦ inferInstanceAs (Decidable (u.1 = 0 ∨ u.1 = 3 ∨ u.2 = 0 ∨ u.2 = 3))

/-- Definitional unfolding of `isPerimeterNode`. -/
theorem isPerimeterNode_def (u : GridNode) :
    isPerimeterNode u = (u.1 = 0 ∨ u.1 = 3 ∨ u.2 = 0 ∨ u.2 = 3) :=
  rfl

@[simp, grind =]
theorem isPerimeterNode_iff (u : GridNode) :
    isPerimeterNode u ↔ u.1 = 0 ∨ u.1 = 3 ∨ u.2 = 0 ∨ u.2 = 3 :=
  Iff.rfl

/-- The finite set of $12$ perimeter nodes of the $4 \times 4$ grid network. -/
def perimeterNodes : Finset GridNode :=
  Finset.univ.filter isPerimeterNode

/-- Definitional unfolding of `perimeterNodes`. -/
theorem perimeterNodes_def : perimeterNodes = Finset.univ.filter isPerimeterNode :=
  rfl

@[simp, grind =]
theorem mem_perimeterNodes_iff (u : GridNode) : u ∈ perimeterNodes ↔ isPerimeterNode u := by
  simp [perimeterNodes_def]

/-- The finite set of $132$ ordered origin-destination (OD) pairs between distinct perimeter nodes
of the $4 \times 4$ grid network. -/
def gridODPairs : Finset (GridNode × GridNode) :=
  (perimeterNodes ×ˢ perimeterNodes).filter (fun w ↦ w.1 ≠ w.2)

/-- Definitional unfolding of `gridODPairs`. -/
theorem gridODPairs_def :
    gridODPairs = (perimeterNodes ×ˢ perimeterNodes).filter (fun w ↦ w.1 ≠ w.2) :=
  rfl

@[simp, grind =]
theorem mem_gridODPairs_iff (w : GridNode × GridNode) :
    w ∈ gridODPairs ↔ isPerimeterNode w.1 ∧ isPerimeterNode w.2 ∧ w.1 ≠ w.2 := by
  simp [gridODPairs_def, and_assoc]

/-- The $4 \times 4$ grid network has $16$ nodes. -/
theorem card_gridNode : Fintype.card GridNode = 16 := by
  rw [Fintype.card_prod, Fintype.card_fin]

/-- The $4 \times 4$ grid network has $48$ directed arcs. -/
theorem card_gridArcs : gridArcs.card = 48 := by
  let fR : Fin 3 × Fin 4 → GridNode × GridNode :=
    fun p ↦ ((p.1.castSucc, p.2), (p.1.succ, p.2))
  let fL : Fin 3 × Fin 4 → GridNode × GridNode :=
    fun p ↦ ((p.1.succ, p.2), (p.1.castSucc, p.2))
  let fU : Fin 3 × Fin 4 → GridNode × GridNode :=
    fun p ↦ ((p.2, p.1.castSucc), (p.2, p.1.succ))
  let fD : Fin 3 × Fin 4 → GridNode × GridNode :=
    fun p ↦ ((p.2, p.1.succ), (p.2, p.1.castSucc))
  have hfR : Function.Injective fR := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fR, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective 3 h.1.1) h.1.2
  have hfL : Function.Injective fL := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fL, Prod.mk.injEq] at h
    exact Prod.ext (Fin.succ_injective 3 h.1.1) h.1.2
  have hfU : Function.Injective fU := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fU, Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective 3 h.1.2) h.1.1
  have hfD : Function.Injective fD := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fD, Prod.mk.injEq] at h
    exact Prod.ext (Fin.succ_injective 3 h.1.2) h.1.1
  have hRL : Disjoint (Finset.univ.image fR) (Finset.univ.image fL) := by
    rw [Finset.disjoint_left]
    intro e heR heL
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at heR heL
    rcases heR with ⟨p, rfl⟩
    rcases heL with ⟨q, hq⟩
    have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.1.val) hq
    have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.1.val) hq
    simp only [fR, fL, Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  have hHU :
      Disjoint (Finset.univ.image fR ∪ Finset.univ.image fL) (Finset.univ.image fU) := by
    rw [Finset.disjoint_left]
    intro e heH heU
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at heH heU
    rcases heU with ⟨q, rfl⟩
    rcases heH with ⟨p, hp⟩ | ⟨p, hp⟩
    · have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.1.val) hp
      have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.1.val) hp
      simp only [fR, fU, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.1.val) hp
      have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.1.val) hp
      simp only [fL, fU, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  have hHUD :
      Disjoint (Finset.univ.image fR ∪ Finset.univ.image fL ∪ Finset.univ.image fU)
        (Finset.univ.image fD) := by
    rw [Finset.disjoint_left]
    intro e heHUD heD
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at heHUD heD
    rcases heD with ⟨q, rfl⟩
    rcases heHUD with (⟨p, hp⟩ | ⟨p, hp⟩) | ⟨p, hp⟩
    · have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.1.val) hp
      have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.1.val) hp
      simp only [fR, fD, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.1.val) hp
      have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.1.val) hp
      simp only [fL, fD, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
    · have h1 := congrArg (fun x : GridNode × GridNode ↦ x.1.2.val) hp
      have h2 := congrArg (fun x : GridNode × GridNode ↦ x.2.2.val) hp
      simp only [fU, fD, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  have hcard : ∀ (f : Fin 3 × Fin 4 → GridNode × GridNode),
      Function.Injective f → (Finset.univ.image f).card = 12 := by
    intro f hf
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  change ((Finset.univ.image fR ∪ Finset.univ.image fL ∪ Finset.univ.image fU) ∪
    Finset.univ.image fD).card = 48
  rw [Finset.card_union_of_disjoint hHUD, Finset.card_union_of_disjoint hHU,
    Finset.card_union_of_disjoint hRL, hcard fR hfR, hcard fL hfL, hcard fU hfU, hcard fD hfD]

/-- The $4 \times 4$ grid network has $12$ perimeter nodes. -/
theorem card_perimeterNodes : perimeterNodes.card = 12 := by
  let fInt : Fin 2 × Fin 2 → GridNode := fun p ↦ (p.1.succ.castSucc, p.2.succ.castSucc)
  have hfInt : Function.Injective fInt := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [fInt, Prod.mk.injEq] at h
    exact Prod.ext
      (Fin.succ_injective 2 (Fin.castSucc_injective 3 h.1))
      (Fin.succ_injective 2 (Fin.castSucc_injective 3 h.2))
  have hcompl : Finset.univ.filter (fun u : GridNode ↦ ¬ isPerimeterNode u) =
      Finset.univ.image fInt := by
    ext ⟨u1, u2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPerimeterNode_iff,
      Finset.mem_image, fInt]
    push Not
    constructor
    · rintro ⟨h10, h13, h20, h23⟩
      have hu1 : u1.val ≠ 0 ∧ u1.val ≠ 3 :=
        ⟨fun h ↦ h10 (Fin.ext h), fun h ↦ h13 (Fin.ext h)⟩
      have hu2 : u2.val ≠ 0 ∧ u2.val ≠ 3 :=
        ⟨fun h ↦ h20 (Fin.ext h), fun h ↦ h23 (Fin.ext h)⟩
      refine ⟨(⟨u1.val - 1, by omega⟩, ⟨u2.val - 1, by omega⟩), ?_⟩
      ext <;> simp <;> omega
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
        have hv := congrArg Fin.val heq <;>
        simp at hv <;> omega
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset GridNode))
    isPerimeterNode
  rw [← perimeterNodes_def, hcompl, Finset.card_image_of_injective _ hfInt, Finset.card_univ,
    Finset.card_univ, card_gridNode, Fintype.card_prod, Fintype.card_fin] at hsum
  omega

/-- The $12$ perimeter nodes determine $12 \times 12 - 12 = 132$ distinct ordered OD pairs. -/
theorem card_gridODPairs : gridODPairs.card = 132 := by
  have hEq : gridODPairs = (perimeterNodes ×ˢ perimeterNodes) \ perimeterNodes.diag := by
    ext ⟨u, v⟩
    simp only [gridODPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_diag]
    constructor
    · rintro ⟨⟨hu, hv⟩, hne⟩
      exact ⟨⟨hu, hv⟩, fun h ↦ hne h.2⟩
    · rintro ⟨⟨hu, hv⟩, hnd⟩
      exact ⟨⟨hu, hv⟩, fun h ↦ hnd ⟨hu, h⟩⟩
  have hsub : perimeterNodes.diag ⊆ perimeterNodes ×ˢ perimeterNodes := by
    intro w hw
    rw [Finset.mem_diag] at hw
    rw [Finset.mem_product]
    exact ⟨hw.1, hw.2 ▸ hw.1⟩
  have hdiag : perimeterNodes.diag = perimeterNodes.image (fun u ↦ (u, u)) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_diag, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨u, hu, rfl, rfl⟩
    · rintro ⟨w, hw, rfl, rfl⟩
      exact ⟨hw, rfl⟩
  have hdiagCard : perimeterNodes.diag.card = perimeterNodes.card := by
    rw [hdiag, Finset.card_image_of_injective]
    intro a b h
    exact (Prod.mk.inj h).1
  rw [hEq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product,
    hdiagCard, card_perimeterNodes]

/-- Discretizing the analysis period into $4$ time intervals yields $132 \times 4 = 528$ demand
variables. -/
theorem card_demandVars : gridODPairs.card * 4 = 528 := by
  rw [card_gridODPairs]

/-- Discretizing the analysis period into $4$ time intervals yields $48 \times 4 = 192$ arc count
variables. -/
theorem card_countVars : gridArcs.card * 4 = 192 := by
  rw [card_gridArcs]

/-- Dividing the $3600$-second ($1$-hour) analysis period into $4$ equal time intervals gives
$900$ seconds ($15$ minutes) per interval. -/
theorem analysisIntervalDuration : (3600 : ℝ) / 4 = 900 := by
  norm_num

/-! ### Ground-Truth Demand Box Bounds and LD/HD Prior Seed Scenarios -/

/-- Lower box bound $\mathbf{x}_l = \mathbf{0}$ on estimated demand vectors. -/
def demandLowerBound {ι : Type*} : ι → ℝ :=
  0

/-- Definitional unfolding of `demandLowerBound`. -/
theorem demandLowerBound_def {ι : Type*} : (demandLowerBound : ι → ℝ) = 0 :=
  rfl

@[simp, grind =]
theorem demandLowerBound_apply {ι : Type*} (i : ι) : demandLowerBound i = 0 :=
  rfl

/-- Upper box bound $\mathbf{x}_u = 1.5 \cdot \max(\mathbf{x}^{\mathrm{True}}) \cdot \mathbf{1}$
on estimated demand vectors. -/
noncomputable def demandUpperBound {ι : Type*} [Fintype ι] [Nonempty ι] (xTrue : ι → ℝ) :
    ι → ℝ :=
  fun _ ↦ (3 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty xTrue

/-- Definitional unfolding of `demandUpperBound`. -/
theorem demandUpperBound_def {ι : Type*} [Fintype ι] [Nonempty ι] (xTrue : ι → ℝ) :
    demandUpperBound xTrue = fun _ ↦ (3 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty xTrue :=
  rfl

@[simp, grind =]
theorem demandUpperBound_apply {ι : Type*} [Fintype ι] [Nonempty ι] (xTrue : ι → ℝ) (i : ι) :
    demandUpperBound xTrue i = (3 / 2 : ℝ) * Finset.univ.sup' Finset.univ_nonempty xTrue :=
  rfl

/-- Any nonnegative coordinate of the ground-truth demand vector lies inside the box
`[demandLowerBound, demandUpperBound xTrue]`. -/
theorem groundTruth_mem_box {ι : Type*} [Fintype ι] [Nonempty ι] {xTrue : ι → ℝ}
    (i : ι) (hx : 0 ≤ xTrue i) :
    demandLowerBound i ≤ xTrue i ∧ xTrue i ≤ demandUpperBound xTrue i := by
  have hle : xTrue i ≤ Finset.univ.sup' Finset.univ_nonempty xTrue :=
    Finset.le_sup' xTrue (Finset.mem_univ i)
  refine ⟨by simpa using hx, ?_⟩
  rw [demandUpperBound_apply]
  linarith

/-- If at least one ground-truth demand coordinate is at least $1$, then the all-ones initial
iterate $\mathbf{x}_{\tau = 0} = \mathbf{1}$ lies inside the demand box
`[demandLowerBound, demandUpperBound xTrue]`. -/
theorem ones_mem_box {ι : Type*} [Fintype ι] [Nonempty ι] {xTrue : ι → ℝ}
    (h1 : ∃ i, 1 ≤ xTrue i) (i : ι) :
    demandLowerBound i ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ demandUpperBound xTrue i := by
  rcases h1 with ⟨j, hj⟩
  have hle : xTrue j ≤ Finset.univ.sup' Finset.univ_nonempty xTrue :=
    Finset.le_sup' xTrue (Finset.mem_univ j)
  refine ⟨by norm_num [demandLowerBound_apply], ?_⟩
  rw [demandUpperBound_apply]
  linarith

/-- Prior low-demand (LD) seed vector
$\tilde{x}_{ws} = x_{ws}^{\mathrm{True}} \cdot (0.7 + 0.3 \cdot u_{ws})$. -/
noncomputable def ldSeed {ι : Type*} (xTrue u : ι → ℝ) : ι → ℝ :=
  fun i ↦ xTrue i * (7 / 10 + 3 / 10 * u i)

/-- Definitional unfolding of `ldSeed`. -/
theorem ldSeed_def {ι : Type*} (xTrue u : ι → ℝ) :
    ldSeed xTrue u = fun i ↦ xTrue i * (7 / 10 + 3 / 10 * u i) :=
  rfl

@[simp, grind =]
theorem ldSeed_apply {ι : Type*} (xTrue u : ι → ℝ) (i : ι) :
    ldSeed xTrue u i = xTrue i * (7 / 10 + 3 / 10 * u i) :=
  rfl

/-- Prior high-demand (HD) seed vector
$\tilde{x}_{ws} = x_{ws}^{\mathrm{True}} \cdot (0.9 + 0.3 \cdot u_{ws})$. -/
noncomputable def hdSeed {ι : Type*} (xTrue u : ι → ℝ) : ι → ℝ :=
  fun i ↦ xTrue i * (9 / 10 + 3 / 10 * u i)

/-- Definitional unfolding of `hdSeed`. -/
theorem hdSeed_def {ι : Type*} (xTrue u : ι → ℝ) :
    hdSeed xTrue u = fun i ↦ xTrue i * (9 / 10 + 3 / 10 * u i) :=
  rfl

@[simp, grind =]
theorem hdSeed_apply {ι : Type*} (xTrue u : ι → ℝ) (i : ι) :
    hdSeed xTrue u i = xTrue i * (9 / 10 + 3 / 10 * u i) :=
  rfl

/-- For nonnegative `xTrue i` and `u i ∈ [0, 1]`, the LD seed coordinate lies in
`[(7 / 10) * xTrue i, xTrue i]`. -/
theorem ldSeed_mem_Icc {ι : Type*} {xTrue u : ι → ℝ} (i : ι)
    (hx : 0 ≤ xTrue i) (hu : u i ∈ Set.Icc (0 : ℝ) 1) :
    ldSeed xTrue u i ∈ Set.Icc ((7 / 10 : ℝ) * xTrue i) (xTrue i) := by
  rcases hu with ⟨hu0, hu1⟩
  rw [Set.mem_Icc, ldSeed_apply]
  constructor <;> nlinarith

/-- For nonnegative `xTrue i` and `u i ∈ [0, 1]`, the HD seed coordinate lies in
`[(9 / 10) * xTrue i, (6 / 5) * xTrue i]`. -/
theorem hdSeed_mem_Icc {ι : Type*} {xTrue u : ι → ℝ} (i : ι)
    (hx : 0 ≤ xTrue i) (hu : u i ∈ Set.Icc (0 : ℝ) 1) :
    hdSeed xTrue u i ∈ Set.Icc ((9 / 10 : ℝ) * xTrue i) ((6 / 5 : ℝ) * xTrue i) := by
  rcases hu with ⟨hu0, hu1⟩
  rw [Set.mem_Icc, hdSeed_apply]
  constructor <;> nlinarith

/-- For any perturbation vector `u` and nonnegative `xTrue i`, the LD seed coordinate is at most
the HD seed coordinate. -/
theorem ldSeed_le_hdSeed {ι : Type*} {xTrue : ι → ℝ} (u : ι → ℝ) (i : ι) (hx : 0 ≤ xTrue i) :
    ldSeed xTrue u i ≤ hdSeed xTrue u i := by
  rw [ldSeed_apply, hdSeed_apply]
  nlinarith

/-- For nonnegative `xTrue i` and `u i ∈ [0, 1]`, the LD seed coordinate lies inside the demand
box `[demandLowerBound, demandUpperBound xTrue]`. -/
theorem ldSeed_mem_box {ι : Type*} [Fintype ι] [Nonempty ι] {xTrue u : ι → ℝ}
    (i : ι) (hx : 0 ≤ xTrue i) (hu : u i ∈ Set.Icc (0 : ℝ) 1) :
    demandLowerBound i ≤ ldSeed xTrue u i ∧ ldSeed xTrue u i ≤ demandUpperBound xTrue i := by
  have hIcc := ldSeed_mem_Icc i hx hu
  have hbox := groundTruth_mem_box i hx
  rw [Set.mem_Icc] at hIcc
  refine ⟨?_, le_trans hIcc.2 hbox.2⟩
  rw [demandLowerBound_apply]
  linarith

/-- For nonnegative `xTrue i` and `u i ∈ [0, 1]`, the HD seed coordinate lies inside the demand
box `[demandLowerBound, demandUpperBound xTrue]`. -/
theorem hdSeed_mem_box {ι : Type*} [Fintype ι] [Nonempty ι] {xTrue u : ι → ℝ}
    (i : ι) (hx : 0 ≤ xTrue i) (hu : u i ∈ Set.Icc (0 : ℝ) 1) :
    demandLowerBound i ≤ hdSeed xTrue u i ∧ hdSeed xTrue u i ≤ demandUpperBound xTrue i := by
  have hIcc := hdSeed_mem_Icc i hx hu
  have hsup : xTrue i ≤ Finset.univ.sup' Finset.univ_nonempty xTrue :=
    Finset.le_sup' xTrue (Finset.mem_univ i)
  rw [Set.mem_Icc] at hIcc
  refine ⟨?_, ?_⟩
  · rw [demandLowerBound_apply]
    linarith
  · rw [demandUpperBound_apply]
    linarith

private lemma integral_affine_unit (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t) = a + b / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ a * s + (b / 2) * s ^ 2) (a + b * t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
      simpa using (hasDerivAt_id t).const_mul a
    have h2 : HasDerivAt (fun s : ℝ ↦ (b / 2) * s ^ 2) (b * t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hsq.const_mul (b / 2) using 1
      ring
    exact h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ a + b * t) MeasureTheory.volume 0 1 := by
    exact (by fun_prop : Continuous (fun t : ℝ ↦ a + b * t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- The uniform expectation on $[0, 1]$ of the LD scaling factor $0.7 + 0.3\,t$ is $17 / 20 = 0.85$.
-/
theorem integral_ldFactor :
    ∫ t in (0 : ℝ)..1, ((7 / 10 : ℝ) + (3 / 10) * t) = 17 / 20 := by
  rw [integral_affine_unit]
  norm_num

/-- The uniform expectation on $[0, 1]$ of the HD scaling factor $0.9 + 0.3\,t$ is $21 / 20 = 1.05$.
-/
theorem integral_hdFactor :
    ∫ t in (0 : ℝ)..1, ((9 / 10 : ℝ) + (3 / 10) * t) = 21 / 20 := by
  rw [integral_affine_unit]
  norm_num

/-- The coordinate-wise uniform expectation on $[0, 1]$ of the LD seed value
$x \cdot (0.7 + 0.3\,t)$ is $(17 / 20) x$. -/
theorem integral_ldSeed_coord (x : ℝ) :
    ∫ t in (0 : ℝ)..1, x * ((7 / 10 : ℝ) + (3 / 10) * t) = (17 / 20) * x := by
  rw [intervalIntegral.integral_const_mul, integral_ldFactor, mul_comm]

/-- The coordinate-wise uniform expectation on $[0, 1]$ of the HD seed value
$x \cdot (0.9 + 0.3\,t)$ is $(21 / 20) x$. -/
theorem integral_hdSeed_coord (x : ℝ) :
    ∫ t in (0 : ℝ)..1, x * ((9 / 10 : ℝ) + (3 / 10) * t) = (21 / 20) * x := by
  rw [intervalIntegral.integral_const_mul, integral_hdFactor, mul_comm]

/-! ### Congestion Delay Ratio Arithmetic -/

/-- Exact rational value of the congestion delay ratio $52 / 338 = 2 / 13$. -/
theorem delay_ratio_eq_two_div_thirteen : (52 : ℝ) / 338 = 2 / 13 := by
  norm_num

/-- The congestion delay ratio $52 / 338$ strictly exceeds $15\% = 15 / 100$. -/
theorem delay_ratio_gt_fifteen_percent : (15 : ℝ) / 100 < (52 : ℝ) / 338 := by
  norm_num

/-- The congestion delay ratio $52 / 338$ is strictly below $16\% = 16 / 100$. -/
theorem delay_ratio_lt_sixteen_percent : (52 : ℝ) / 338 < (16 : ℝ) / 100 := by
  norm_num

/-- The congestion delay ratio $52 / 338 \approx 15.38\%$ is distinct from $0.15\% = 15 / 10000$.
-/
theorem delay_ratio_ne_zero_point_fifteen_percent : (52 : ℝ) / 338 ≠ (15 : ℝ) / 10000 := by
  norm_num

/-! ### Hyperparameter Search Space and Evaluation Budgets -/

/-- Hidden-layer widths for the three 3-layer FNN architectures parameterized by the demand
dimension `dim`: `(3*dim/4, dim/2, dim/2)`, `(3*dim/4, dim/4, dim/4)`, and
`(3*dim/4, dim/8, dim/8)`. -/
def fnnHiddenWidths (dim : ℕ) : Fin 3 → Fin 3 → ℕ :=
  ![![3 * dim / 4, dim / 2, dim / 2],
    ![3 * dim / 4, dim / 4, dim / 4],
    ![3 * dim / 4, dim / 8, dim / 8]]

/-- Definitional unfolding of `fnnHiddenWidths`. -/
theorem fnnHiddenWidths_def (dim : ℕ) :
    fnnHiddenWidths dim =
      ![![3 * dim / 4, dim / 2, dim / 2],
        ![3 * dim / 4, dim / 4, dim / 4],
        ![3 * dim / 4, dim / 8, dim / 8]] :=
  rfl

@[simp, grind =]
theorem fnnHiddenWidths_zero (dim : ℕ) :
    fnnHiddenWidths dim 0 = ![3 * dim / 4, dim / 2, dim / 2] :=
  rfl

@[simp, grind =]
theorem fnnHiddenWidths_one (dim : ℕ) :
    fnnHiddenWidths dim 1 = ![3 * dim / 4, dim / 4, dim / 4] :=
  rfl

@[simp, grind =]
theorem fnnHiddenWidths_two (dim : ℕ) :
    fnnHiddenWidths dim 2 = ![3 * dim / 4, dim / 8, dim / 8] :=
  rfl

/-- For `dim = 528`, the first FNN hidden architecture has layer widths `(396, 264, 264)`. -/
theorem fnnHiddenWidths_528_zero : fnnHiddenWidths 528 0 = ![396, 264, 264] := by
  funext l
  fin_cases l <;> rfl

/-- For `dim = 528`, the second FNN hidden architecture has layer widths `(396, 132, 132)`. -/
theorem fnnHiddenWidths_528_one : fnnHiddenWidths 528 1 = ![396, 132, 132] := by
  funext l
  fin_cases l <;> rfl

/-- For `dim = 528`, the third FNN hidden architecture has layer widths `(396, 66, 66)`. -/
theorem fnnHiddenWidths_528_two : fnnHiddenWidths 528 2 = ![396, 66, 66] := by
  funext l
  fin_cases l <;> rfl

/-- Logarithmic $15$-point $k$-NN neighbor grid
$k_i = \lfloor 2^{2 + i \cdot 4 / 14} \rfloor$ for $i \in \{0, \dots, 14\}$. -/
noncomputable def knnNeighborGrid (i : Fin 15) : ℕ :=
  Nat.floor ((2 : ℝ) ^ (2 + (i : ℝ) * (4 / 14)))

/-- Definitional unfolding of `knnNeighborGrid`. -/
theorem knnNeighborGrid_def (i : Fin 15) :
    knnNeighborGrid i = Nat.floor ((2 : ℝ) ^ (2 + (i : ℝ) * (4 / 14))) :=
  rfl

/-- The first $k$-NN neighbor grid point ($i = 0$) is $k = 4$. -/
theorem knnNeighborGrid_zero : knnNeighborGrid 0 = 4 := by
  rw [knnNeighborGrid_def]
  have hpow : (2 : ℝ) ^ (2 + ((0 : Fin 15) : ℝ) * (4 / 14)) = (4 : ℕ) := by
    have hexp : (2 : ℝ) + ((0 : Fin 15) : ℝ) * (4 / 14) = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  rw [hpow, Nat.floor_natCast]

/-- The last $k$-NN neighbor grid point ($i = 14$) is $k = 64$. -/
theorem knnNeighborGrid_last : knnNeighborGrid ⟨14, by decide⟩ = 64 := by
  rw [knnNeighborGrid_def]
  have hpow : (2 : ℝ) ^ (2 + ((⟨14, by decide⟩ : Fin 15) : ℝ) * (4 / 14)) = (64 : ℕ) := by
    have hexp : (2 : ℝ) + ((⟨14, by decide⟩ : Fin 15) : ℝ) * (4 / 14) = (6 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast]
    norm_num
  rw [hpow, Nat.floor_natCast]

/-- The $k$-NN neighbor grid point at index $i = 12$ is $k = 43$. -/
theorem knnNeighborGrid_twelve : knnNeighborGrid ⟨12, by decide⟩ = 43 := by
  rw [knnNeighborGrid_def, Nat.floor_eq_iff (by positivity)]
  set x : ℝ := (2 : ℝ) ^ (2 + ((⟨12, by decide⟩ : Fin 15) : ℝ) * (4 / 14))
  have hx0 : 0 ≤ x := by positivity
  have hx7 : x ^ (7 : ℕ) = (2 : ℝ) ^ (38 : ℕ) := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (2 + ((⟨12, by decide⟩ : Fin 15) : ℝ) * (4 / 14)) * (7 : ℕ) = (38 : ℕ) := by
      norm_num
    rw [hexp, Real.rpow_natCast]
  constructor
  · rw [← pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ (43 : ℕ)) hx0 (by norm_num : 7 ≠ 0), hx7]
    norm_num
  · rw [← pow_lt_pow_iff_left₀ hx0 (by norm_num : (0 : ℝ) ≤ (43 : ℕ) + 1)
      (by norm_num : 7 ≠ 0), hx7]
    norm_num

/-- The $k$-NN neighbor grid `knnNeighborGrid` is monotonically nondecreasing in the grid index. -/
theorem monotone_knnNeighborGrid : Monotone knnNeighborGrid := by
  intro i j hij
  rw [knnNeighborGrid_def, knnNeighborGrid_def]
  apply Nat.floor_mono
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcast : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  linarith

/-- Number of DTA evaluations required by `iters` iterations of the AM-based gradient method
($2$ DTAs per iteration). -/
def amBasedEvals (iters : ℕ) : ℕ :=
  2 * iters

/-- Definitional unfolding of `amBasedEvals`. -/
theorem amBasedEvals_def : amBasedEvals = fun iters ↦ 2 * iters :=
  rfl

@[simp, grind =]
theorem amBasedEvals_apply (iters : ℕ) : amBasedEvals iters = 2 * iters :=
  rfl

/-- Maximum number of DTA evaluations required by `iters` iterations of the AM-free gradient
method ($4$ DTAs per iteration). -/
def amFreeEvals (iters : ℕ) : ℕ :=
  4 * iters

/-- Definitional unfolding of `amFreeEvals`. -/
theorem amFreeEvals_def : amFreeEvals = fun iters ↦ 4 * iters :=
  rfl

@[simp, grind =]
theorem amFreeEvals_apply (iters : ℕ) : amFreeEvals iters = 4 * iters :=
  rfl

/-- Total number of DTA evaluations required by an ML surrogate approach using `nTrain` training
DTAs plus $1$ final evaluation DTA. -/
def mlTotalEvals (nTrain : ℕ) : ℕ :=
  nTrain + 1

/-- Definitional unfolding of `mlTotalEvals`. -/
theorem mlTotalEvals_def : mlTotalEvals = fun nTrain ↦ nTrain + 1 :=
  rfl

@[simp, grind =]
theorem mlTotalEvals_apply (nTrain : ℕ) : mlTotalEvals nTrain = nTrain + 1 :=
  rfl

/-- For any iteration count, the AM-based approach requires at most as many DTA evaluations as
the AM-free approach. -/
theorem amBasedEvals_le_amFreeEvals (iters : ℕ) : amBasedEvals iters ≤ amFreeEvals iters := by
  rw [amBasedEvals_apply, amFreeEvals_apply]
  omega

/-- The per-iteration worst-case DTA evaluation count of the AM-free method is twice that of the
AM-based method. -/
theorem amFreeEvals_eq_two_mul_amBasedEvals (iters : ℕ) :
    amFreeEvals iters = 2 * amBasedEvals iters := by
  rw [amBasedEvals_apply, amFreeEvals_apply]
  omega

/-- Training an ML surrogate on $200$ DTA samples plus $1$ final evaluation uses $201$ DTAs. -/
theorem mlTotalEvals_200 : mlTotalEvals 200 = 201 :=
  rfl

end Papers.arxiv_2202_00099.TrafficDODE
