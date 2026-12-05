module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Lebedeva, Anton Petrunin, "Graph
   comparison meets Alexandrov", arXiv:2212.08016, https://arxiv.org/abs/2212.08016, DOI:
   https://doi.org/10.1134/S0037446623030102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08016.TrivialModel
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Topology.MetricSpace.GraphComparison.Alexandrov

/-!
# Implicit Adjacency Hypothesis in One-Step Vertex Fusion (`arXiv:2212.08016`)

This module records a statement discrepancy in the prose definition of one-step vertex fusion and
its comparison monotonicity claim in Nina Lebedeva and Anton Petrunin, *Graph comparison meets
Alexandrov* (`arXiv:2212.08016v1`, `graph-alexandrov-en.tex`,
lines 208–222), supplies an explicit counterexample on genuine finite connected graphs and a
complete geodesic metric space when the implicit adjacency hypothesis `v₁ ~ v₂` is omitted, and
records the sharp repaired statement:

1. **Unrestricted one-step vertex fusion
(`Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`)**: formalizes
   the verbatim prose construction of `Γ'` from `Γ` on lines 208–215—removing two distinct vertices
   `v₁ ≠ v₂` from `G` and adding a fused vertex satisfying the three neighborhood rules
   (`Papers.arxiv_2212_08016.IsValidFusionPred`)—without requiring `G.Adj v₁ v₂`, together
   with its unfolding
   lemmas and graph-isomorphism invariance.
2. **Counterexample without adjacency (`Papers.arxiv_2212_08016.pathGraphFiveFusePred`,
   `Papers.arxiv_2212_08016.cycleGraphFourIsoFusePathGraphFive`,
   `Papers.arxiv_2212_08016.isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five`,
   `Papers.arxiv_2212_08016.connected_pathGraph_five`,
   `Papers.arxiv_2212_08016.meetsComparison_pathGraph_five_real_prod`,
   `Papers.arxiv_2212_08016.exists_unrestricted_vertexFusion_counterexample`,
   `Papers.arxiv_2212_08016.not_forall_meetsComparison_of_isUnrestrictedVertexFusion`)**:
   fusing the distinct
   non-adjacent endpoints `0` and `4` of the connected 5-vertex path graph `pathGraph 5` (`P₄`)
   under the valid neighborhood choice `{1, 3}` produces a graph isomorphic in one step to the
   4-cycle `cycleGraph 4` (`C₄`). Every metric space meets `(pathGraph 5)`-comparison, whereas the
   complete geodesic normed plane `ℝ × ℝ` (equipped with the supremum norm) fails
   `(cycleGraph 4)`-comparison.
3. **Sharp repaired statement
(`Papers.arxiv_2212_08016.meetsComparison_of_adjacent_vertexFusion`)**: adding the
   implicit adjacency hypothesis `G.Adj v₁ v₂` (which holds at every application of vertex fusion in
   `arXiv:2212.08016v1`, including lines 229, 279, 311, and 384) restores comparison monotonicity
   for all pseudometric spaces.

## Main declarations

* `Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`,
  `Papers.arxiv_2212_08016.isUnrestrictedVertexFusion_def`,
  `Papers.arxiv_2212_08016.isUnrestrictedVertexFusion_iff`,
  `Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion.of_adj`,
  `Papers.arxiv_2212_08016.Iso.isUnrestrictedVertexFusion_iff_left`,
  `Papers.arxiv_2212_08016.Iso.isUnrestrictedVertexFusion_iff_right`
* `Papers.arxiv_2212_08016.pathGraphFiveFusePred`,
  `Papers.arxiv_2212_08016.isValidFusionPred_pathGraphFiveFusePred`,
  `Papers.arxiv_2212_08016.cycleGraphFourIsoFusePathGraphFive`,
  `Papers.arxiv_2212_08016.isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five`
* `Papers.arxiv_2212_08016.connected_pathGraph_five`,
  `Papers.arxiv_2212_08016.meetsComparison_pathGraph_five_real_prod`,
  `Papers.arxiv_2212_08016.exists_unrestricted_vertexFusion_counterexample`,
  `Papers.arxiv_2212_08016.not_forall_meetsComparison_of_isUnrestrictedVertexFusion`
* `Papers.arxiv_2212_08016.meetsComparison_of_adjacent_vertexFusion`

## Source correspondence

* Prose vertex-fusion construction (`Γ'` from `Γ` by removing `v₁, v₂` and adding `w`) —
  `graph-alexandrov-en.tex` (`arXiv:2212.08016v1`), lines 208–215:
  `Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`.
* One-step comparison Claim (`Γ`-comparison in `X` implies `Γ'`-comparison in `X`) —
  `graph-alexandrov-en.tex` (`arXiv:2212.08016v1`), lines 217–222:
  refuted without `v₁ ~ v₂` by
  `Papers.arxiv_2212_08016.exists_unrestricted_vertexFusion_counterexample` and
  `Papers.arxiv_2212_08016.not_forall_meetsComparison_of_isUnrestrictedVertexFusion`, and
  proved under
  `G.Adj v₁ v₂` by `Papers.arxiv_2212_08016.meetsComparison_of_adjacent_vertexFusion`.

## Formalization Notes

* **Implicit adjacency hypothesis in vertex fusion (`arXiv:2212.08016v1`,
  `graph-alexandrov-en.tex`, lines 208–222)**: The prose construction of `Γ'` removes two distinct
  vertices `v₁` and `v₂` from `Γ` and adds a new vertex `w` obeying the three neighborhood rules on
  lines 211–213 without stating `v₁ ~ v₂`. In the proof sketch of the Claim (line 217), setting
  `v₁ = v₂` in `X` forces the Hilbert comparison model points `ṽ₁` and `ṽ₂` to coincide only when
  `v₁ ~ v₂` provides the upper bound `|ṽ₁ - ṽ₂|_ℍ ≤ |v₁ - v₂|_X = 0` (for `v₁ ≁ v₂`, the
  comparison inequality runs in the opposite direction `|ṽ₁ - ṽ₂|_ℍ ≥ 0`). Without `v₁ ~ v₂`,
  fusing the endpoints of `P₄` (`pathGraph 5`) yields `C₄` (`cycleGraph 4`), which would make
  `C₄`-comparison trivial and contradict its failure in `(ℝ × ℝ, ‖·‖_∞)`. Requiring `G.Adj v₁ v₂`
  matches all downstream applications in the paper (lines 229, 279, 311, and 384) and leaves the
  main Theorem, Corollary, Reformulation, Lemma, and Proposition unaffected.
-/

public section

namespace Papers.arxiv_2212_08016

open SimpleGraph

/-! ### Section 1: Unrestricted (Non-Adjacent) One-Step Vertex Fusion -/

section UnrestrictedFusion

/-- One-step unrestricted vertex fusion relation: `G'` is isomorphic to a graph obtained from `G`
by removing two distinct vertices `v₁ ≠ v₂` (without requiring `G.Adj v₁ v₂`) and adding a fused
vertex whose neighborhood predicate `S` on the remaining vertices satisfies
`(IsValidFusionPred G) v₁ v₂ S`. -/
def IsUnrestrictedVertexFusion {V W : Type*} (G' : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (v₁ v₂ : V) (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop),
    v₁ ≠ v₂ ∧ (IsValidFusionPred G) v₁ v₂ S ∧ Nonempty (G' ≃g (fuseVertices G) v₁ v₂ S)

/-- Definitional unfolding of `Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`. -/
theorem isUnrestrictedVertexFusion_def {V W : Type*} (G' : SimpleGraph W) (G : SimpleGraph V) :
    IsUnrestrictedVertexFusion G' G =
      ∃ (v₁ v₂ : V) (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop),
        v₁ ≠ v₂ ∧ (IsValidFusionPred G) v₁ v₂ S ∧ Nonempty (G' ≃g (fuseVertices G) v₁ v₂ S) := by
  rfl

@[simp, grind =]
theorem isUnrestrictedVertexFusion_iff {V W : Type*} {G' : SimpleGraph W} {G : SimpleGraph V} :
    IsUnrestrictedVertexFusion G' G ↔
      ∃ (v₁ v₂ : V) (S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop),
        v₁ ≠ v₂ ∧ (IsValidFusionPred G) v₁ v₂ S ∧ Nonempty (G' ≃g (fuseVertices G) v₁ v₂ S) := by
  rfl

/-- Every one-step adjacent vertex fusion is in particular an unrestricted vertex fusion, since
looplessness of `G` ensures `v₁ ≠ v₂` whenever `G.Adj v₁ v₂`. -/
theorem IsUnrestrictedVertexFusion.of_adj {V W : Type*} {G' : SimpleGraph W} {G : SimpleGraph V}
    {v₁ v₂ : V} {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop}
    (hadj : G.Adj v₁ v₂) (hS : (IsValidFusionPred G) v₁ v₂ S)
    (e : G' ≃g (fuseVertices G) v₁ v₂ S) :
    IsUnrestrictedVertexFusion G' G :=
  ⟨v₁, v₂, S, hadj.ne, hS, ⟨e⟩⟩

/-- Left graph-isomorphism invariance of
`Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`. -/
theorem Iso.isUnrestrictedVertexFusion_iff_left {W₁ W₂ V : Type*}
    {G₁' : SimpleGraph W₁} {G₂' : SimpleGraph W₂} {G : SimpleGraph V} (e : G₁' ≃g G₂') :
    IsUnrestrictedVertexFusion G₁' G ↔ IsUnrestrictedVertexFusion G₂' G := by
  constructor
  · rintro ⟨v₁, v₂, S, hne, hS, ⟨e'⟩⟩
    exact ⟨v₁, v₂, S, hne, hS, ⟨e'.comp e.symm⟩⟩
  · rintro ⟨v₁, v₂, S, hne, hS, ⟨e'⟩⟩
    exact ⟨v₁, v₂, S, hne, hS, ⟨e'.comp e⟩⟩

/-- Right graph-isomorphism invariance of
`Papers.arxiv_2212_08016.IsUnrestrictedVertexFusion`. -/
theorem Iso.isUnrestrictedVertexFusion_iff_right {W V₁ V₂ : Type*}
    {G' : SimpleGraph W} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    IsUnrestrictedVertexFusion G' G₁ ↔ IsUnrestrictedVertexFusion G' G₂ := by
  constructor
  · rintro ⟨v₁, v₂, S, hne, hS, ⟨e'⟩⟩
    exact ⟨e v₁, e v₂, (Iso.fusePred e) v₁ v₂ S, e.injective.ne hne,
      ((Iso.isValidFusionPred_fusePred e) v₁ v₂ S).mpr hS, ⟨((fuseVertices e) v₁ v₂ S).comp e'⟩⟩
  · rintro ⟨v₁, v₂, S, hne, hS, ⟨e'⟩⟩
    exact ⟨e.symm v₁, e.symm v₂, Iso.fusePred (e.symm : G₂ ≃g G₁) v₁ v₂ S,
      e.symm.injective.ne hne,
      (Iso.isValidFusionPred_fusePred (e.symm : G₂ ≃g G₁) v₁ v₂ S).mpr hS,
      ⟨(Iso.fuseVertices (e.symm : G₂ ≃g G₁) v₁ v₂ S).comp e'⟩⟩

end UnrestrictedFusion

/-! ### Section 2: Explicit Counterexample (`pathGraph 5`, `cycleGraph 4`, `ℝ × ℝ`) -/

section Counterexample

/-- Neighborhood choice on the interior vertices `{1, 2, 3}` of `pathGraph 5` when fusing the
distinct non-adjacent endpoints `0` and `4`: the mixed neighbors `1` (`1 ~ 0`, `1 ≁ 4`) and `3`
(`3 ≁ 0`, `3 ~ 4`) are chosen adjacent to the fused vertex, while the common non-neighbor `2`
(`2 ≁ 0`, `2 ≁ 4`) is non-adjacent to it. -/
def pathGraphFiveFusePred (u : {u : Fin 5 // u ≠ 0 ∧ u ≠ 4}) : Prop :=
  u.1 = 1 ∨ u.1 = 3

/-- Definitional unfolding of `Papers.arxiv_2212_08016.pathGraphFiveFusePred`. -/
theorem pathGraphFiveFusePred_def (u : {u : Fin 5 // u ≠ 0 ∧ u ≠ 4}) :
    pathGraphFiveFusePred u = (u.1 = 1 ∨ u.1 = 3) := by
  rfl

@[simp, grind =]
theorem pathGraphFiveFusePred_iff {u : {u : Fin 5 // u ≠ 0 ∧ u ≠ 4}} :
    pathGraphFiveFusePred u ↔ u.1 = 1 ∨ u.1 = 3 := by
  rfl

/-- Decidability of `Papers.arxiv_2212_08016.pathGraphFiveFusePred`. -/
instance instDecidablePredPathGraphFiveFusePred : DecidablePred pathGraphFiveFusePred :=
  fun u ↦ decidable_of_iff (u.1 = 1 ∨ u.1 = 3) pathGraphFiveFusePred_iff.symm

/-- `pathGraphFiveFusePred` satisfies the vertex-fusion neighborhood rules on `pathGraph 5` for the
endpoints `v₁ = 0` and `v₂ = 4`. -/
theorem isValidFusionPred_pathGraphFiveFusePred :
    (IsValidFusionPred (pathGraph 5)) 0 4 pathGraphFiveFusePred := by
  rw [isValidFusionPred_iff]
  rintro ⟨u, hu0, hu4⟩
  simp only [pathGraphFiveFusePred_iff]
  fin_cases u
  · exact False.elim (hu0 rfl)
  · decide
  · decide
  · decide
  · exact False.elim (hu4 rfl)

/-- Explicit graph isomorphism between `cycleGraph 4` and the one-step fusion of the endpoints `0`
and `4` of `pathGraph 5` under `pathGraphFiveFusePred`, sending `0` to the fused vertex `none` and
`1, 2, 3` to the interior vertices `1, 2, 3`. -/
def cycleGraphFourIsoFusePathGraphFive :
    cycleGraph 4 ≃g (fuseVertices (pathGraph 5)) 0 4 pathGraphFiveFusePred where
  toFun
    | 0 => none
    | 1 => some ⟨1, by decide, by decide⟩
    | 2 => some ⟨2, by decide, by decide⟩
    | 3 => some ⟨3, by decide, by decide⟩
  invFun
    | none => 0
    | some u => ⟨u.1.val, by
        have hlt := u.1.isLt
        have hne4 : u.1.val ≠ 4 := fun h ↦ u.2.2 (Fin.ext h)
        omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv
    | none => rfl
    | some ⟨u, hu0, hu4⟩ => by
        fin_cases u
        · exact False.elim (hu0 rfl)
        · rfl
        · rfl
        · rfl
        · exact False.elim (hu4 rfl)
  map_rel_iff' {a b} := by
    fin_cases a <;> fin_cases b <;>
      simp only [Equiv.coe_fn_mk, fuseVertices_adj_none_none, fuseVertices_adj_none_some,
        fuseVertices_adj_some_none, fuseVertices_adj_some_some, pathGraphFiveFusePred_iff] <;>
      decide

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_zero :
    cycleGraphFourIsoFusePathGraphFive 0 = none := by
  rfl

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_one :
    cycleGraphFourIsoFusePathGraphFive 1 = some ⟨1, by decide, by decide⟩ := by
  rfl

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_two :
    cycleGraphFourIsoFusePathGraphFive 2 = some ⟨2, by decide, by decide⟩ := by
  rfl

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_three :
    cycleGraphFourIsoFusePathGraphFive 3 = some ⟨3, by decide, by decide⟩ := by
  rfl

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_symm_none :
    cycleGraphFourIsoFusePathGraphFive.symm none = 0 := by
  rfl

@[simp, grind =]
theorem cycleGraphFourIsoFusePathGraphFive_symm_some (u : {u : Fin 5 // u ≠ 0 ∧ u ≠ 4}) :
    cycleGraphFourIsoFusePathGraphFive.symm (some u) =
      ⟨u.1.val, by
        have hlt := u.1.isLt
        have hne4 : u.1.val ≠ 4 := fun h ↦ u.2.2 (Fin.ext h)
        omega⟩ := by
  rfl

/-- The 4-cycle `cycleGraph 4` is obtained in a single unrestricted vertex fusion step from the
5-vertex path graph `pathGraph 5` by fusing its distinct non-adjacent endpoints `0` and `4`. -/
theorem isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five :
    IsUnrestrictedVertexFusion (cycleGraph 4) (pathGraph 5) :=
  ⟨0, 4, pathGraphFiveFusePred, by decide, isValidFusionPred_pathGraphFiveFusePred,
    ⟨cycleGraphFourIsoFusePathGraphFive⟩⟩

/-- The 5-vertex path graph `pathGraph 5` is connected. -/
theorem connected_pathGraph_five : (pathGraph 5).Connected :=
  connected_pathGraph_add_one 4

/-- The plane `ℝ × ℝ` equipped with its supremum metric meets `(pathGraph 5)`-comparison. -/
theorem meetsComparison_pathGraph_five_real_prod :
    (pathGraph 5).MeetsComparison (ℝ × ℝ) :=
  meetsComparison_pathGraph

/-- **Counterexample to unrestricted one-step vertex-fusion comparison monotonicity.**
There exist finite connected simple graphs `G = pathGraph 5` (on `Fin 5`) and `G' = cycleGraph 4`
(on `Fin 4`) and a complete geodesic metric space `X = ℝ × ℝ` such that `G'` is obtained from `G`
by a single unrestricted vertex fusion (`IsUnrestrictedVertexFusion G' G`), `G`-comparison holds in
every metric space (and in particular in `X`), yet `G'`-comparison fails in `X`. -/
theorem exists_unrestricted_vertexFusion_counterexample :
    ∃ (m n : ℕ) (G : SimpleGraph (Fin m)) (G' : SimpleGraph (Fin n))
      (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (_ : TauCeti.IsGeodesicSpace X),
      G.Connected ∧ G'.Connected ∧ IsUnrestrictedVertexFusion G' G ∧
        (∀ (Y : Type) [MetricSpace Y], G.MeetsComparison Y) ∧
        G.MeetsComparison X ∧ ¬ G'.MeetsComparison X :=
  ⟨5, 4, pathGraph 5, cycleGraph 4, ℝ × ℝ, inferInstance, inferInstance, inferInstance,
    connected_pathGraph_five, connected_cycleGraph_add_one,
    isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five,
    fun _ _ ↦ meetsComparison_pathGraph,
    meetsComparison_pathGraph_five_real_prod,
    not_meetsComparison_cycleGraph_four_real_prod⟩

/-- Unrestricted one-step vertex fusion on connected graphs does not in general preserve metric
graph comparison. -/
theorem not_forall_meetsComparison_of_isUnrestrictedVertexFusion :
    ¬ (∀ {V W X : Type} [MetricSpace X] (G : SimpleGraph V) (G' : SimpleGraph W),
      G.Connected → IsUnrestrictedVertexFusion G' G →
        G.MeetsComparison X → G'.MeetsComparison X) := by
  intro h
  exact not_meetsComparison_cycleGraph_four_real_prod
    (h (pathGraph 5) (cycleGraph 4) connected_pathGraph_five
      isUnrestrictedVertexFusion_cycleGraph_four_pathGraph_five
      meetsComparison_pathGraph_five_real_prod)

end Counterexample

/-! ### Section 3: Sharp Repaired Statement Under Adjacency -/

section RepairedClaim

/-- **Repaired one-step vertex-fusion comparison monotonicity.**
If `v₁` and `v₂` are adjacent in `G`, `S` is a valid vertex-fusion neighborhood predicate on the
remaining vertices, and `G'` is isomorphic to `(fuseVertices G) v₁ v₂ S`, then `G.MeetsComparison X`
implies `G'.MeetsComparison X` in every pseudometric space `X`. -/
theorem meetsComparison_of_adjacent_vertexFusion {V W X : Type*} [PseudoMetricSpace X]
    {G : SimpleGraph V} {G' : SimpleGraph W} {v₁ v₂ : V}
    {S : {u : V // u ≠ v₁ ∧ u ≠ v₂} → Prop}
    (hadj : G.Adj v₁ v₂) (hS : (IsValidFusionPred G) v₁ v₂ S)
    (e : G' ≃g (fuseVertices G) v₁ v₂ S) (hG : G.MeetsComparison X) :
    G'.MeetsComparison X :=
  (MeetsComparison.fuseVertices hadj hS hG).of_iso e

end RepairedClaim

end Papers.arxiv_2212_08016
