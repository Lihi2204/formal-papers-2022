module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.AlternatingSign
public import Papers.arxiv_2205_03200.Reduction

import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Section 3: Knot Diagrams Are Always Solvable

This module formalizes Section 3 of Ahmet Batal and Neslihan Gügümcü,
*K-color region select game* (`arXiv:2205.03200v1`), under standard Lean axioms.

## Main declarations

* `PlanarLinkDiagram.vertexIncidentRegions`, `PlanarLinkDiagram.IsBalancedVertex`,
  `isBalancedVertex_of_isNullPattern`: balanced crossings with respect to push patterns and
  balance of every irreducible crossing under any null pattern.
* `edgePushNumber`, `edgePushNumber_eq_neg_of_not_common_region`,
  `edgePushNumber_eq_or_neg_of_edge`, `exists_edgePushNumber_eq_or_neg`: edge push numbers
  $\sigma_{\mathbf{p}}(e)$ and sign alternation along reduced knot diagrams.
* `nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing`,
  `exists_nonAdj_incident_eq_of_isIrreducibleCrossing`: equality of push multiplicities on a pair
  of opposite non-adjacent corners at every irreducible crossing of a knot diagram.
* `eq_zero_of_isNullPattern_of_regionAdj`: triviality of any null pattern on a knot diagram
  vanishing on two adjacent regions.
* `unique_solvingPattern_without_pushing_pair`, `isAlwaysSolvable_of_isKnotDiagram`,
  `existsUnique_solvingPattern_of_regionAdj`: always-solvability of every knot diagram for all
  `2 ≤ k ≤ ∞` and unique solvability avoiding any pair of adjacent regions.
* `card_ker_gameMatrix_of_isKnotDiagram`, `card_solvingPatterns_of_isKnotDiagram`:
  `|\mathrm{Ker}_k(M)| = k^2` and `k^2` solving patterns per initial color configuration for
  finite `2 ≤ k`.
* `existsUnique_solvingPattern_of_regionAdj_values`,
  `existsUnique_nullPattern_of_regionAdj_values`, `nullPattern_eq_of_eq_on_regionAdj`: unique
  determination of solving patterns and null patterns by prescribed values on two adjacent regions.

## Source correspondence

* Section 3 (, lines 304–532):
  * Definition (lines 308–311): `PlanarLinkDiagram.IsBalancedVertex`.
  * Lemma 3.1: `isBalancedVertex_of_isNullPattern`.
  * Definition (lines 321–322): `edgePushNumber`.
  * Lemma 3.2: `exists_edgePushNumber_eq_or_neg`,
    `edgePushNumber_eq_or_neg_of_edge`.
  * Lemma 3.3: `nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing`,
    `exists_nonAdj_incident_eq_of_isIrreducibleCrossing`.
  * Proposition 3.4: `eq_zero_of_isNullPattern_of_regionAdj`.
  * Theorem 3.5: `isAlwaysSolvable_of_isKnotDiagram`,
    `existsUnique_solvingPattern_of_regionAdj`.
  * Theorem 3.6: `card_ker_gameMatrix_of_isKnotDiagram`.
  * Proposition 3.7: `card_solvingPatterns_of_isKnotDiagram`.
  * Proposition 3.8: `existsUnique_solvingPattern_of_regionAdj_values`,
    `existsUnique_nullPattern_of_regionAdj_values`, `nullPattern_eq_of_eq_on_regionAdj`.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset Matrix TauCeti

/-! ### Balanced vertices and Lemma 3.1 -/

section BalancedVertices

/-- The finite set of regions incident to crossing `v` in a planar link diagram `L`. -/
noncomputable def PlanarLinkDiagram.vertexIncidentRegions {n : ℕ} (L : PlanarLinkDiagram n)
    (v : Fin n) : Finset L.Region :=
  @Finset.filter L.Region (fun r ↦ L.VertexIncidentRegion v r)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

theorem PlanarLinkDiagram.vertexIncidentRegions_def {n : ℕ} (L : PlanarLinkDiagram n)
    (v : Fin n) :
    L.vertexIncidentRegions v =
      @Finset.filter L.Region (fun r ↦ L.VertexIncidentRegion v r)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by rfl

@[simp, grind =]
theorem PlanarLinkDiagram.mem_vertexIncidentRegions {n : ℕ} {L : PlanarLinkDiagram n}
    {v : Fin n} {r : L.Region} :
    r ∈ L.vertexIncidentRegions v ↔ L.VertexIncidentRegion v r := by
  simp [PlanarLinkDiagram.vertexIncidentRegions_def]

/-- The set of regions incident to crossing `v` is the image of `L.cornerRegion v`. -/
theorem PlanarLinkDiagram.vertexIncidentRegions_eq_image_cornerRegion {n : ℕ}
    (L : PlanarLinkDiagram n) (v : Fin n) :
    L.vertexIncidentRegions v = Finset.univ.image (L.cornerRegion v) := by
  ext r
  simp [PlanarLinkDiagram.vertexIncidentRegion_iff]

/-- Crossing `v` of `L` is **balanced** with respect to push pattern `p` when the sum of `p r`
over the regions incident to `v` is `0` in `GameRing k`. -/
def PlanarLinkDiagram.IsBalancedVertex {n : ℕ} (L : PlanarLinkDiagram n) {k : ℕ∞}
    (p : PushPattern L k) (v : Fin n) : Prop :=
  ∑ r ∈ L.vertexIncidentRegions v, p r = 0

theorem PlanarLinkDiagram.isBalancedVertex_def {n : ℕ} (L : PlanarLinkDiagram n) {k : ℕ∞}
    (p : PushPattern L k) (v : Fin n) :
    L.IsBalancedVertex p v = (∑ r ∈ L.vertexIncidentRegions v, p r = 0) := by rfl

@[simp, grind =]
theorem PlanarLinkDiagram.isBalancedVertex_iff {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    {p : PushPattern L k} {v : Fin n} :
    L.IsBalancedVertex p v ↔ ∑ r ∈ L.vertexIncidentRegions v, p r = 0 := by
  rw [PlanarLinkDiagram.isBalancedVertex_def]

/-- At an irreducible crossing `v`, the four corner regions are distinct, so balance is equivalent
to `∑ s : Fin 4, p (L.cornerRegion v s) = 0`. -/
theorem PlanarLinkDiagram.isBalancedVertex_iff_sum_cornerRegion {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} {p : PushPattern L k} {v : Fin n} (hirr : L.IsIrreducibleCrossing v) :
    L.IsBalancedVertex p v ↔ ∑ s : Fin 4, p (L.cornerRegion v s) = 0 := by
  rw [PlanarLinkDiagram.isBalancedVertex_iff, L.vertexIncidentRegions_eq_image_cornerRegion,
    Finset.sum_image fun _ _ _ _ h ↦ L.injective_cornerRegion_of_isIrreducibleCrossing hirr h]

/-- Every irreducible crossing of a planar link diagram is balanced with respect to any null
pattern of any game matrix over `GameRing k`. -/
theorem isBalancedVertex_of_isNullPattern {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) {p : PushPattern L k} (hp : IsNullPattern (gameMatrix G) p)
    {v : Fin n} (hv : L.IsIrreducibleCrossing v) :
    L.IsBalancedVertex p v := by
  obtain ⟨a, ha, _, hinc⟩ := G.irreducible_spec v hv
  have hrow : ∑ r : L.Region, G.increment v r * p r = 0 := by
    simpa [Matrix.mulVec, dotProduct, gameMatrix_apply] using
      congrFun (isNullPattern_iff.mp hp) v
  have hsum : ∑ r : L.Region, G.increment v r * p r =
      a * ∑ r ∈ L.vertexIncidentRegions v, p r := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (L.vertexIncidentRegions v))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hinc r (L.mem_vertexIncidentRegions.mp hr)]
    · intro r _ hr
      rw [G.zero_of_not_incident v r (mt L.mem_vertexIncidentRegions.mpr hr), zero_mul]
  rw [hsum] at hrow
  exact L.isBalancedVertex_iff.mpr ((mem_nonZeroDivisors_iff.mp ha).1 _ hrow)

end BalancedVertices

/-! ### Edge push numbers, Lemma 3.2, and Lemma 3.3 -/

section EdgePushNumbers

/-- The **push number** $\sigma_{\mathbf{p}}(e)$ of an edge `e` with respect to push pattern `p`:
the sum of `p` on the two regions separated by `e`. -/
def edgePushNumber {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (p : PushPattern L k) (e : DiagramEdge L.code) : GameRing k :=
  Sym2.lift ⟨fun r₁ r₂ ↦ p r₁ + p r₂, fun r₁ r₂ ↦ add_comm (p r₁) (p r₂)⟩ (L.edgeRegions e)

theorem edgePushNumber_def {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (p : PushPattern L k) (e : DiagramEdge L.code) :
    edgePushNumber p e =
      Sym2.lift ⟨fun r₁ r₂ ↦ p r₁ + p r₂, fun r₁ r₂ ↦ add_comm (p r₁) (p r₂)⟩
        (L.edgeRegions e) := by rfl

/-- If `L.edgeRegions e = s(r₁, r₂)`, then `edgePushNumber p e = p r₁ + p r₂`. -/
theorem edgePushNumber_of_edgeRegions {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (p : PushPattern L k) {e : DiagramEdge L.code} {r₁ r₂ : L.Region}
    (he : L.edgeRegions e = s(r₁, r₂)) :
    edgePushNumber p e = p r₁ + p r₂ := by
  rw [edgePushNumber_def, he]
  rfl

/-- Because the two regions separated by `e` are distinct, `edgePushNumber p e` equals the sum of
`p r` over all regions incident to `e`. -/
theorem edgePushNumber_eq_sum_incident {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (p : PushPattern L k) (e : DiagramEdge L.code) :
    edgePushNumber p e =
      ∑ r ∈ @Finset.filter L.Region (L.EdgeIncidentRegion e)
        (fun _ ↦ Classical.propDecidable _) Finset.univ, p r := by
  classical
  have hnd := L.edgeRegions_not_isDiag e
  have hex : ∃ r₁ r₂ : L.Region, L.edgeRegions e = s(r₁, r₂) :=
    Sym2.ind (fun r₁ r₂ ↦ ⟨r₁, r₂, rfl⟩) (L.edgeRegions e)
  obtain ⟨r₁, r₂, he⟩ := hex
  rw [he, Sym2.mk_isDiag_iff] at hnd
  rw [edgePushNumber_of_edgeRegions p he]
  have hset : Finset.univ.filter (L.EdgeIncidentRegion e) = {r₁, r₂} := by
    ext r
    simp [PlanarLinkDiagram.edgeIncidentRegion_def, he, Sym2.mem_iff]
  rw [hset, Finset.sum_pair hnd]

/-- The unordered pair of regions bounding the arc at slot `s` of crossing `v` is
`s(L.cornerRegion v s, L.cornerRegion v (s - 1))`. -/
theorem PlanarLinkDiagram.edgeRegions_crossing {n : ℕ} (L : PlanarLinkDiagram n)
    (v : Fin n) (s : Fin 4) :
    L.edgeRegions (.inl (L.code.edge (L.code.crossing v s))) =
      s(L.cornerRegion v s, L.cornerRegion v (s - 1)) := by
  rw [PlanarLinkDiagram.edgeRegions_inl_edge]
  have hs : s - 1 + 1 = s := sub_add_cancel s 1
  have hfp : L.code.face (L.code.edgePair.val (L.code.crossing v s)) =
      L.code.face (L.code.crossing v (s - 1)) := by
    conv_lhs => rw [← hs]
    rw [← L.code.face_facePerm (L.code.crossing v (s - 1)), PDCode.facePerm_apply,
      L.code.crossingRotation_apply_crossing]
  rw [hfp, PlanarLinkDiagram.cornerRegion_def, PlanarLinkDiagram.cornerRegion_def]

/-- At crossing `v` and slot `s`, the push number of the incident arc equals
`p (L.cornerRegion v s) + p (L.cornerRegion v (s - 1))`. -/
theorem edgePushNumber_crossing {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (p : PushPattern L k) (v : Fin n) (s : Fin 4) :
    edgePushNumber p (.inl (L.code.edge (L.code.crossing v s))) =
      p (L.cornerRegion v s) + p (L.cornerRegion v (s - 1)) :=
  edgePushNumber_of_edgeRegions p (L.edgeRegions_crossing v s)

private theorem fin4_add_two_sub_one (t : Fin 4) : t + 2 - 1 = t + 1 := by
  fin_cases t <;> decide

private theorem sum_fin4_corner_pair {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) (s : Fin 4) :
    (f s + f (s - 1)) + (f (s + 2) + f (s + 1)) = ∑ t : Fin 4, f t := by
  rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
  · rw [Fin.sum_univ_four, show (0 : Fin 4) - 1 = 3 from rfl,
      show (0 : Fin 4) + 2 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl]; abel
  · rw [Fin.sum_univ_four, show (1 : Fin 4) - 1 = 0 from rfl,
      show (1 : Fin 4) + 2 = 3 from rfl, show (1 : Fin 4) + 1 = 2 from rfl]; abel
  · rw [Fin.sum_univ_four, show (2 : Fin 4) - 1 = 1 from rfl,
      show (2 : Fin 4) + 2 = 0 from rfl, show (2 : Fin 4) + 1 = 3 from rfl]; abel
  · rw [Fin.sum_univ_four, show (3 : Fin 4) - 1 = 2 from rfl,
      show (3 : Fin 4) + 2 = 1 from rfl, show (3 : Fin 4) + 1 = 0 from rfl]; abel

/-- If two edges meet at an irreducible balanced crossing and share no common incident region,
their push numbers sum to zero. -/
theorem edgePushNumber_eq_neg_of_not_common_region {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    {p : PushPattern L k} {v : Fin n} (hv : L.IsIrreducibleCrossing v)
    (hbal : L.IsBalancedVertex p v) {e₁ e₂ : DiagramEdge L.code}
    (he₁ : L.EdgeIncidentVertex e₁ v) (he₂ : L.EdgeIncidentVertex e₂ v)
    (hdisj : ∀ r : L.Region, ¬ (L.EdgeIncidentRegion e₁ r ∧ L.EdgeIncidentRegion e₂ r)) :
    edgePushNumber p e₂ = -edgePushNumber p e₁ := by
  obtain ⟨s₁, rfl⟩ := he₁
  obtain ⟨s₂, rfl⟩ := he₂
  have hs₂ : s₂ = s₁ + 2 := by
    have hmem (s : Fin 4) :
        L.EdgeIncidentRegion (.inl (L.code.edge (L.code.crossing v s))) (L.cornerRegion v s) ∧
        L.EdgeIncidentRegion (.inl (L.code.edge (L.code.crossing v s)))
          (L.cornerRegion v (s - 1)) := by
      simp only [PlanarLinkDiagram.edgeIncidentRegion_def, L.edgeRegions_crossing]
      exact ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
    have hn0 : s₂ ≠ s₁ := fun h ↦ by
      subst h; exact hdisj _ ⟨(hmem s₂).1, (hmem s₂).1⟩
    have hn1 : s₂ ≠ s₁ + 1 := fun h ↦ by
      subst h
      have h2 := (hmem (s₁ + 1)).2
      rw [add_sub_cancel_right] at h2
      exact hdisj (L.cornerRegion v s₁) ⟨(hmem s₁).1, h2⟩
    have hn3 : s₂ ≠ s₁ - 1 := fun h ↦ by
      subst h
      exact hdisj (L.cornerRegion v (s₁ - 1)) ⟨(hmem s₁).2, (hmem (s₁ - 1)).1⟩
    revert hn0 hn1 hn3
    fin_cases s₁ <;> fin_cases s₂ <;> decide
  subst hs₂
  have hsum0 := (L.isBalancedVertex_iff_sum_cornerRegion hv).mp hbal
  have hpair : edgePushNumber p (.inl (L.code.edge (L.code.crossing v s₁))) +
      edgePushNumber p (.inl (L.code.edge (L.code.crossing v (s₁ + 2)))) = 0 := by
    rw [edgePushNumber_crossing, edgePushNumber_crossing]
    have hsub : s₁ + 2 - 1 = s₁ + 1 := by fin_cases s₁ <;> decide
    rw [hsub, sum_fin4_corner_pair (fun t ↦ p (L.cornerRegion v t)) s₁, hsum0]
  exact eq_neg_of_add_eq_zero_right hpair

private theorem pretransitive_turn_edgePair_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n}
    (hKnot : L.IsKnotDiagram) (hn : 1 ≤ n) (x y : Fin (4 * n)) :
    y ∈ MulAction.orbit
      (Subgroup.closure ({L.code.crossingTurn, L.code.edgePair.val} : Set (Perm (Fin (4 * n)))))
      x := by
  have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
  have h1 : L.code.crossingTurn * L.code.crossingTurn = 1 := by
    ext z; simp [Perm.mul_apply, L.code.crossingTurn_apply_apply]
  have h2 : L.code.edgePair.val * L.code.edgePair.val = 1 := by
    ext z; simp [Perm.mul_apply, L.code.edgePair.apply_apply]
  have horb := orbitCount_mul_eq_two_mul_card_quotient h1 h2
    L.code.isPerfectMatching_crossingTurn.apply_ne L.code.edgePair.apply_ne
  rw [← PDCode.componentPerm_def, ← L.code.two_mul_crossingComponentCount, hcc.1] at horb
  have hcard : Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({L.code.crossingTurn, L.code.edgePair.val} : Set (Perm (Fin (4 * n)))))
      (Fin (4 * n))) ≤ 1 := by omega
  have hsub : Subsingleton (MulAction.orbitRel.Quotient
      (Subgroup.closure ({L.code.crossingTurn, L.code.edgePair.val} : Set (Perm (Fin (4 * n)))))
      (Fin (4 * n))) := Finite.card_le_one_iff_subsingleton.mp hcard
  exact Quotient.exact (hsub.elim (Quotient.mk _ y) (Quotient.mk _ x))

/-- On a reduced knot diagram, for any null pattern `ℓ` and reference edge `e₀`, every edge `e`
has push number equal to either `edgePushNumber ℓ e₀` or `-edgePushNumber ℓ e₀`, and opposite
non-region-sharing adjacent edges negate push numbers. -/
theorem edgePushNumber_eq_or_neg_of_edge {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    (e₀ : DiagramEdge L.code) :
    (∀ e : DiagramEdge L.code,
      edgePushNumber ℓ e = edgePushNumber ℓ e₀ ∨ edgePushNumber ℓ e = -edgePushNumber ℓ e₀) ∧
    (∀ e₁ e₂ : DiagramEdge L.code, L.EdgeAdj e₁ e₂ →
      (∀ r : L.Region, ¬ (L.EdgeIncidentRegion e₁ r ∧ L.EdgeIncidentRegion e₂ r)) →
      (edgePushNumber ℓ e₁ = edgePushNumber ℓ e₀ ↔
        edgePushNumber ℓ e₂ = -edgePushNumber ℓ e₀)) := by
  let s := edgePushNumber ℓ e₀
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : L.code.crossinglessComponentCount = 1 := by
        simpa [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq] using hKnot
      intro e
      rcases e₀ with e₀' | l₀
      · exact ((L.code.edge_surjective e₀').choose).elim0
      · rcases e with e' | l
        · exact ((L.code.edge_surjective e').choose).elim0
        · have hl : l = l₀ := Fin.ext (by omega)
          subst hl
          exact Or.inl rfl
    · have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
      rcases e₀ with e₀' | l₀
      · obtain ⟨h₀, rfl⟩ := L.code.edge_surjective e₀'
        intro e
        rcases e with e' | l
        · obtain ⟨h, rfl⟩ := L.code.edge_surjective e'
          let H := Subgroup.closure
            ({L.code.crossingTurn, L.code.edgePair.val} : Set (Perm (Fin (4 * n))))
          let P (z : Fin (4 * n)) : Prop :=
            edgePushNumber ℓ (.inl (L.code.edge z)) = s ∨
              edgePushNumber ℓ (.inl (L.code.edge z)) = -s
          have hstep (g : Perm (Fin (4 * n))) (hg : g ∈ H) : ∀ z : Fin (4 * n), P (g z) ↔ P z := by
            induction hg using Subgroup.closure_induction with
            | mem u hu =>
              intro z
              rcases hu with rfl | rfl
              · let v := L.code.crossingIndex z
                let t := L.code.slotIndex z
                have hz_eq : L.code.crossing v t = z := L.code.crossing_crossingIndex_slotIndex z
                have hturn : L.code.crossingTurn z = L.code.crossing v (t + 2) := by
                  rw [← hz_eq, L.code.crossingTurn_apply_crossing]
                have hirr : L.IsIrreducibleCrossing v := L.isReduced_iff.mp hRed v
                have hbal : L.IsBalancedVertex ℓ v := isBalancedVertex_of_isNullPattern G hℓ hirr
                have hneg : edgePushNumber ℓ (.inl (L.code.edge (L.code.crossingTurn z))) =
                    -edgePushNumber ℓ (.inl (L.code.edge z)) := by
                  rw [hturn, ← hz_eq, edgePushNumber_crossing, edgePushNumber_crossing,
                    fin4_add_two_sub_one t]
                  have hsum0 := (L.isBalancedVertex_iff_sum_cornerRegion hirr).mp hbal
                  have hp := sum_fin4_corner_pair (fun j ↦ ℓ (L.cornerRegion v j)) t
                  rw [hsum0] at hp
                  exact eq_neg_of_add_eq_zero_right hp
                dsimp only [P]
                rw [hneg]
                refine ⟨fun hz' ↦ ?_, fun hz' ↦ ?_⟩
                · rcases hz' with hz' | hz'
                  · exact Or.inr (by rw [← neg_inj, neg_neg, hz'])
                  · exact Or.inl (neg_inj.mp hz')
                · rcases hz' with hz' | hz'
                  · exact Or.inr (congrArg Neg.neg hz')
                  · exact Or.inl (by rw [hz', neg_neg])
              · dsimp only [P]
                rw [PDCode.edge_edgePair]
            | one => intro _; exact Iff.rfl
            | mul a b _ _ iha ihb => intro z; exact (iha (b z)).trans (ihb z)
            | inv a _ iha => intro z; simpa using (iha (a⁻¹ z)).symm
          obtain ⟨⟨g, hg⟩, rfl⟩ := pretransitive_turn_edgePair_of_isKnotDiagram hKnot hn h₀ h
          exact (hstep g hg h₀).mpr (Or.inl rfl)
        · exact Fin.elim0 (hcc.2 ▸ l)
      · exact Fin.elim0 (hcc.2 ▸ l₀)
  · rintro e₁ e₂ ⟨v, he₁, he₂⟩ hdisj
    have hirr : L.IsIrreducibleCrossing v := L.isReduced_iff.mp hRed v
    have hbal : L.IsBalancedVertex ℓ v := isBalancedVertex_of_isNullPattern G hℓ hirr
    have hneg := edgePushNumber_eq_neg_of_not_common_region hirr hbal he₁ he₂ hdisj
    rw [hneg]
    exact ⟨fun h ↦ by rw [h], fun h ↦ neg_inj.mp h⟩

/-- For any null pattern `ℓ` on a reduced knot diagram, there exists `s : GameRing k` such that
every edge has push number `s` or `-s`, and any pair of adjacent edges without a common incident
region satisfies `edgePushNumber ℓ e₁ = s ↔ edgePushNumber ℓ e₂ = -s`. -/
theorem exists_edgePushNumber_eq_or_neg {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) :
    ∃ s : GameRing k,
      (∀ e : DiagramEdge L.code, edgePushNumber ℓ e = s ∨ edgePushNumber ℓ e = -s) ∧
      (∀ e₁ e₂ : DiagramEdge L.code, L.EdgeAdj e₁ e₂ →
        (∀ r : L.Region, ¬ (L.EdgeIncidentRegion e₁ r ∧ L.EdgeIncidentRegion e₂ r)) →
        (edgePushNumber ℓ e₁ = s ↔ edgePushNumber ℓ e₂ = -s)) := by
  have hne : Nonempty (DiagramEdge L.code) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : L.code.crossinglessComponentCount = 1 := by
        simpa [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq] using hKnot
      exact ⟨.inr ⟨0, by omega⟩⟩
    · exact ⟨.inl (L.code.edge ⟨0, by omega⟩)⟩
  obtain ⟨e₀⟩ := hne
  exact ⟨edgePushNumber ℓ e₀, edgePushNumber_eq_or_neg_of_edge hKnot hRed G hℓ e₀⟩

private theorem nullPattern_cornerRegion_eq_or_of_isReduced {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (hKnot : L.IsKnotDiagram) (hRed : L.IsReduced) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) (v : Fin n) :
    ℓ (L.cornerRegion v 0) = ℓ (L.cornerRegion v 2) ∨
      ℓ (L.cornerRegion v 1) = ℓ (L.cornerRegion v 3) := by
  let e : Fin 4 → DiagramEdge L.code := fun t ↦ .inl (L.code.edge (L.code.crossing v t))
  have h0 := (edgePushNumber_eq_or_neg_of_edge hKnot hRed G hℓ (e 0)).1
  have hirr : L.IsIrreducibleCrossing v := L.isReduced_iff.mp hRed v
  have hbal : L.IsBalancedVertex ℓ v := isBalancedVertex_of_isNullPattern G hℓ hirr
  have hsum0 := (L.isBalancedVertex_iff_sum_cornerRegion hirr).mp hbal
  have he2 : edgePushNumber ℓ (e 2) = -edgePushNumber ℓ (e 0) := by
    have hp := sum_fin4_corner_pair (fun t ↦ ℓ (L.cornerRegion v t)) 0
    rw [hsum0] at hp
    dsimp only [e]
    rw [edgePushNumber_crossing, edgePushNumber_crossing]
    simpa only [show (2 : Fin 4) - 1 = 1 from rfl, show (0 : Fin 4) - 1 = 3 from rfl,
      show (0 : Fin 4) + 2 = 2 from rfl, show (0 : Fin 4) + 1 = 1 from rfl] using
      eq_neg_of_add_eq_zero_right hp
  rcases h0 (e 1) with h10 | h12
  · right
    dsimp only [e] at h10
    rw [edgePushNumber_crossing, edgePushNumber_crossing] at h10
    have heq : ℓ (L.cornerRegion v 0) + ℓ (L.cornerRegion v 1) =
        ℓ (L.cornerRegion v 0) + ℓ (L.cornerRegion v 3) := by
      simpa only [show (1 : Fin 4) - 1 = 0 from rfl, show (0 : Fin 4) - 1 = 3 from rfl,
        add_comm] using h10
    exact add_left_cancel heq
  · left
    rw [← he2] at h12
    dsimp only [e] at h12
    rw [edgePushNumber_crossing, edgePushNumber_crossing] at h12
    have heq : ℓ (L.cornerRegion v 1) + ℓ (L.cornerRegion v 0) =
        ℓ (L.cornerRegion v 1) + ℓ (L.cornerRegion v 2) := by
      simpa only [show (1 : Fin 4) - 1 = 0 from rfl, show (2 : Fin 4) - 1 = 1 from rfl,
        add_comm (ℓ (L.cornerRegion v 2))] using h12
    exact add_left_cancel heq

/-- At any irreducible crossing `v` of a knot diagram `L`, every null pattern `ℓ` of any game
matrix assigns equal push multiplicity to at least one of the two opposite corner pairs `(0, 2)` or
`(1, 3)`. -/
theorem nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {v : Fin n} (hv : L.IsIrreducibleCrossing v) :
    ℓ (L.cornerRegion v 0) = ℓ (L.cornerRegion v 2) ∨
      ℓ (L.cornerRegion v 1) = ℓ (L.cornerRegion v 3) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact v.elim0
  have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
  have hconn := L.code.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc.1
  have := hconn.isPretransitive
  have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
  have heq₀ : L.code.crossingComponentCount =
      Nat.card L.code.toPermutationTriple.MonodromyOrbit := by
    rw [hcc.1, TauCeti.MulAction.card_orbitRelQuotient_eq_one]
  let R := reduceToReduced L
  obtain ⟨i₀, hi₀⟩ := R.surj_irreducible v hv
  have heq_R := R.crossingComponentCount_eq_of_eq heq₀
  let o : R.diagram.code.toPermutationTriple.MonodromyOrbit :=
    Quotient.mk _ (R.diagram.code.crossing i₀ 0)
  let D'' := componentKnotDiagram R.diagram o
  have hKnot'' : D''.IsKnotDiagram := componentKnotDiagram_isKnotDiagram_of_eq heq_R o
  have hRed'' : D''.IsReduced := componentKnotDiagram_isReduced R.isReduced o
  let j₀ : Fin (orbitCrossingCount R.diagram.code o) :=
    orbitCrossingEquiv R.diagram.code o ⟨i₀, rfl⟩
  have hj₀ : orbitCrossingEmb R.diagram.code o j₀ = i₀ := by
    change ((orbitCrossingEquiv R.diagram.code o).symm j₀).1 = i₀
    simp only [j₀, Equiv.symm_apply_apply]
  let G_R := G.reduceRestrict R
  have hℓ_R : IsNullPattern (gameMatrix G_R) (ℓ ∘ R.regionEquiv) :=
    isNullPattern_reduceRestrict G R hℓ
  let G'' := G_R.componentRestrict o
  have hℓ'' : IsNullPattern (gameMatrix G'')
      ((ℓ ∘ R.regionEquiv) ∘ componentRegionEmb R.diagram o) :=
    isNullPattern_componentRestrict G_R o hℓ_R
  have hcor (s : Fin 4) :
      ((ℓ ∘ R.regionEquiv) ∘ componentRegionEmb R.diagram o) (D''.cornerRegion j₀ s) =
        ℓ (L.cornerRegion v s) := by
    dsimp only [Function.comp_apply, D'']
    rw [componentRegionEmb_cornerRegion, hj₀, R.cornerRegion_eq, hi₀]
  rcases nullPattern_cornerRegion_eq_or_of_isReduced hKnot'' hRed'' G'' hℓ'' j₀ with h02 | h13
  · left; rwa [hcor 0, hcor 2] at h02
  · right; rwa [hcor 1, hcor 3] at h13

/-- At any irreducible crossing `v` of a knot diagram `L`, every null pattern `ℓ` of any game
matrix assigns equal push multiplicity to two distinct non-adjacent regions incident to `v`. -/
theorem exists_nonAdj_incident_eq_of_isIrreducibleCrossing {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {v : Fin n} (hv : L.IsIrreducibleCrossing v) :
    ∃ r₁ r₂ : L.Region,
      L.VertexIncidentRegion v r₁ ∧ L.VertexIncidentRegion v r₂ ∧
        r₁ ≠ r₂ ∧ ¬ L.RegionAdj r₁ r₂ ∧ ℓ r₁ = ℓ r₂ := by
  obtain ⟨shaded, hSh⟩ := L.exists_isCheckerboardShading
  have hinj := L.injective_cornerRegion_of_isIrreducibleCrossing hv
  rcases nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing hKnot G hℓ hv with h02 | h13
  · exact ⟨L.cornerRegion v 0, L.cornerRegion v 2, ⟨0, rfl⟩, ⟨2, rfl⟩,
      fun h ↦ absurd (hinj h) (by decide), hSh.not_regionAdj_cornerRegion_add_two v 0, h02⟩
  · exact ⟨L.cornerRegion v 1, L.cornerRegion v 3, ⟨1, rfl⟩, ⟨3, rfl⟩,
      fun h ↦ absurd (hinj h) (by decide), hSh.not_regionAdj_cornerRegion_add_two v 1, h13⟩

end EdgePushNumbers

/-! ### Proposition 3.4: Triviality of null patterns vanishing on two adjacent regions -/

section AdjacentZeroNullPattern

private theorem nullPattern_all_corners_zero_of_succ_zero {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    (v : Fin n) (s : Fin 4)
    (hs0 : ℓ (L.cornerRegion v s) = 0) (hs1 : ℓ (L.cornerRegion v (s + 1)) = 0) :
    ∀ t : Fin 4, ℓ (L.cornerRegion v t) = 0 := by
  by_cases hirr : L.IsIrreducibleCrossing v
  · have hbal := (L.isBalancedVertex_iff_sum_cornerRegion hirr).mp
      (isBalancedVertex_of_isNullPattern G hℓ hirr)
    have hopp := nullPattern_cornerRegion_eq_or_of_isIrreducibleCrossing hKnot G hℓ hirr
    rcases (by fin_cases s <;> simp : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl
    · have hs1' : ℓ (L.cornerRegion v 1) = 0 := hs1
      rcases hopp with h02 | h13
      · have h2 : ℓ (L.cornerRegion v 2) = 0 := h02.symm.trans hs0
        have h3 : ℓ (L.cornerRegion v 3) = 0 := by
          rw [Fin.sum_univ_four, hs0, hs1', h2] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
      · have h3 : ℓ (L.cornerRegion v 3) = 0 := h13.symm.trans hs1'
        have h2 : ℓ (L.cornerRegion v 2) = 0 := by
          rw [Fin.sum_univ_four, hs0, hs1', h3] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
    · have hs1' : ℓ (L.cornerRegion v 2) = 0 := hs1
      rcases hopp with h02 | h13
      · have h0 : ℓ (L.cornerRegion v 0) = 0 := h02.trans hs1'
        have h3 : ℓ (L.cornerRegion v 3) = 0 := by
          rw [Fin.sum_univ_four, h0, hs0, hs1'] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
      · have h3 : ℓ (L.cornerRegion v 3) = 0 := h13.symm.trans hs0
        have h0 : ℓ (L.cornerRegion v 0) = 0 := by
          rw [Fin.sum_univ_four, hs0, hs1', h3] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
    · have hs1' : ℓ (L.cornerRegion v 3) = 0 := hs1
      rcases hopp with h02 | h13
      · have h0 : ℓ (L.cornerRegion v 0) = 0 := h02.trans hs0
        have h1 : ℓ (L.cornerRegion v 1) = 0 := by
          rw [Fin.sum_univ_four, h0, hs0, hs1'] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
      · have h1 : ℓ (L.cornerRegion v 1) = 0 := h13.trans hs1'
        have h0 : ℓ (L.cornerRegion v 0) = 0 := by
          rw [Fin.sum_univ_four, h1, hs0, hs1'] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
    · have hs1' : ℓ (L.cornerRegion v 0) = 0 := hs1
      rcases hopp with h02 | h13
      · have h2 : ℓ (L.cornerRegion v 2) = 0 := h02.symm.trans hs1'
        have h1 : ℓ (L.cornerRegion v 1) = 0 := by
          rw [Fin.sum_univ_four, hs1', h2, hs0] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
      · have h1 : ℓ (L.cornerRegion v 1) = 0 := h13.trans hs0
        have h2 : ℓ (L.cornerRegion v 2) = 0 := by
          rw [Fin.sum_univ_four, hs1', h1, hs0] at hbal
          simpa using hbal
        intro t; fin_cases t <;> assumption
  · have hred : L.IsReducibleCrossing v := by
      rw [PlanarLinkDiagram.isIrreducibleCrossing_def, not_not] at hirr
      exact hirr
    obtain ⟨s₀, hdr0, hdr2, hne1, hne3, hne13⟩ := L.exists_slot_doubleRegion hred
    have hdr_zero : ℓ (L.doubleRegion v) = 0 := by
      have hmem : s₀ = s ∨ s₀ + 2 = s ∨ s₀ = s + 1 ∨ s₀ + 2 = s + 1 := by
        fin_cases s₀ <;> fin_cases s <;> decide
      rcases hmem with h | h | h | h
      · rw [← hdr0, h, hs0]
      · rw [← hdr2, h, hs0]
      · rw [← hdr0, h, hs1]
      · rw [← hdr2, h, hs1]
    have hone_zero : ℓ (L.cornerRegion v (s₀ + 1)) = 0 ∨ ℓ (L.cornerRegion v (s₀ + 3)) = 0 := by
      have hmem : s₀ + 1 = s ∨ s₀ + 1 = s + 1 ∨ s₀ + 3 = s ∨ s₀ + 3 = s + 1 := by
        fin_cases s₀ <;> fin_cases s <;> decide
      rcases hmem with h | h | h | h
      · exact Or.inl (h ▸ hs0)
      · exact Or.inl (h ▸ hs1)
      · exact Or.inr (h ▸ hs0)
      · exact Or.inr (h ▸ hs1)
    have hrow : ∑ r : L.Region, G.increment v r * ℓ r = 0 := by
      simpa [Matrix.mulVec, dotProduct, gameMatrix_apply] using
        congrFun (isNullPattern_iff.mp hℓ) v
    have hset : L.vertexIncidentRegions v =
        {L.doubleRegion v, L.cornerRegion v (s₀ + 1), L.cornerRegion v (s₀ + 3)} := by
      ext r
      rw [L.mem_vertexIncidentRegions, L.vertexIncidentRegion_iff, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        have ht : t = s₀ ∨ t = s₀ + 2 ∨ t = s₀ + 1 ∨ t = s₀ + 3 := by
          fin_cases s₀ <;> fin_cases t <;> decide
        rcases ht with rfl | rfl | rfl | rfl
        · exact Or.inl hdr0
        · exact Or.inl hdr2
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨s₀, hdr0⟩
        · exact ⟨s₀ + 1, rfl⟩
        · exact ⟨s₀ + 3, rfl⟩
    have hsum3 : ∑ r : L.Region, G.increment v r * ℓ r =
        G.increment v (L.doubleRegion v) * ℓ (L.doubleRegion v) +
        G.increment v (L.cornerRegion v (s₀ + 1)) * ℓ (L.cornerRegion v (s₀ + 1)) +
        G.increment v (L.cornerRegion v (s₀ + 3)) * ℓ (L.cornerRegion v (s₀ + 3)) := by
      rw [← Finset.sum_subset (Finset.subset_univ (L.vertexIncidentRegions v))]
      · rw [hset, Finset.sum_insert (by simp [hne1.symm, hne3.symm]),
          Finset.sum_pair hne13, add_assoc]
      · intro r _ hr
        rw [G.zero_of_not_incident v r (mt L.mem_vertexIncidentRegions.mpr hr), zero_mul]
    rw [hsum3, hdr_zero, mul_zero, zero_add] at hrow
    have hboth : ℓ (L.cornerRegion v (s₀ + 1)) = 0 ∧ ℓ (L.cornerRegion v (s₀ + 3)) = 0 := by
      rcases hone_zero with h1 | h3
      · rw [h1, mul_zero, zero_add] at hrow
        have hnz := (G.reducible_oneSide_spec v hred _ ⟨s₀ + 3, rfl⟩ hne3).1
        exact ⟨h1, (mem_nonZeroDivisors_iff.mp hnz).1 _ hrow⟩
      · rw [h3, mul_zero, add_zero] at hrow
        have hnz := (G.reducible_oneSide_spec v hred _ ⟨s₀ + 1, rfl⟩ hne1).1
        exact ⟨(mem_nonZeroDivisors_iff.mp hnz).1 _ hrow, h3⟩
    intro t
    have ht : t = s₀ ∨ t = s₀ + 2 ∨ t = s₀ + 1 ∨ t = s₀ + 3 := by
      fin_cases s₀ <;> fin_cases t <;> decide
    rcases ht with rfl | rfl | rfl | rfl
    · rw [hdr0, hdr_zero]
    · rw [hdr2, hdr_zero]
    · exact hboth.1
    · exact hboth.2

/-- On any knot diagram `L`, the only null pattern of any game matrix over `GameRing k` that
vanishes on two adjacent regions is the zero pattern `0`. -/
theorem eq_zero_of_isNullPattern_of_regionAdj {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ)
    {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂)
    (hr₁ : ℓ r₁ = 0) (hr₂ : ℓ r₂ = 0) :
    ℓ = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard : Fintype.card L.Region = 2 := L.card_region_of_isKnotDiagram hKnot
    have hne : r₁ ≠ r₂ := fun h ↦ L.regionAdj_irrefl r₁ (h ▸ hadj)
    have huniv : ({r₁, r₂} : Finset L.Region) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hne, hcard])
    ext r
    have hmem : r ∈ ({r₁, r₂} : Finset L.Region) := huniv ▸ Finset.mem_univ r
    rcases Finset.mem_insert.mp hmem with rfl | hr
    · exact hr₁
    · rw [Finset.mem_singleton.mp hr]
      exact hr₂
  · have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
    have hconn := L.code.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one hcc.1
    have := hconn.isPretransitive
    obtain ⟨e₀, he₀⟩ := hadj
    rcases e₀ with e₀' | l₀
    · obtain ⟨h₀, rfl⟩ := L.code.edge_surjective e₀'
      let ZeroHalf (h : Fin (4 * n)) : Prop :=
        ℓ (L.regionOfLocal (.inl (L.code.face h))) = 0 ∧
        ℓ (L.regionOfLocal (.inl (L.code.face (L.code.edgePair.val h)))) = 0
      have hz₀ : ZeroHalf h₀ := by
        rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.eq_iff] at he₀
        rcases he₀ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact ⟨ha.symm ▸ hr₁, hb.symm ▸ hr₂⟩
        · exact ⟨ha.symm ▸ hr₂, hb.symm ▸ hr₁⟩
      have hstep (g : Perm (Fin (4 * n))) (hg : g ∈ L.code.toPermutationTriple.monodromyGroup) :
          ∀ h : Fin (4 * n), ZeroHalf h → ZeroHalf (g h) := by
        rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
          PDCode.toPermutationTriple_σ1] at hg
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          intro h hh
          rcases hu with rfl | rfl
          · let v := L.code.crossingIndex h
            let s := L.code.slotIndex h
            have hh_eq : L.code.crossing v s = h := L.code.crossing_crossingIndex_slotIndex h
            have hs_sub : s - 1 + 1 = s := sub_add_cancel s 1
            have hcor_s : L.cornerRegion v s = L.regionOfLocal (.inl (L.code.face h)) := by
              rw [PlanarLinkDiagram.cornerRegion_def, hh_eq]
            have hcor_pred : L.cornerRegion v (s - 1) =
                L.regionOfLocal (.inl (L.code.face (L.code.edgePair.val h))) := by
              have hfp : L.code.face (L.code.edgePair.val h) =
                  L.code.face (L.code.crossing v (s - 1)) := by
                rw [← hh_eq]
                conv_lhs => rw [← hs_sub]
                rw [← L.code.face_facePerm (L.code.crossing v (s - 1)), PDCode.facePerm_apply,
                  L.code.crossingRotation_apply_crossing]
              rw [hfp, PlanarLinkDiagram.cornerRegion_def]
            have hall := nullPattern_all_corners_zero_of_succ_zero hKnot G hℓ v (s - 1)
              (hcor_pred.symm ▸ hh.2) (hs_sub.symm ▸ hcor_s.symm ▸ hh.1)
            have hrot : L.code.crossingRotation h = L.code.crossing v (s + 1) := by
              rw [← hh_eq, L.code.crossingRotation_apply_crossing]
            have hfp_next : L.code.face (L.code.edgePair.val (L.code.crossing v (s + 1))) =
                L.code.face (L.code.crossing v s) := by
              rw [← L.code.face_facePerm (L.code.crossing v s), PDCode.facePerm_apply,
                L.code.crossingRotation_apply_crossing]
            refine ⟨?_, ?_⟩
            · rw [hrot, ← PlanarLinkDiagram.cornerRegion_def]
              exact hall (s + 1)
            · rw [hrot, hfp_next, ← PlanarLinkDiagram.cornerRegion_def]
              exact hall s
          · exact ⟨hh.2, by rw [L.code.edgePair.apply_apply]; exact hh.1⟩
        | one => intro _ hh; exact hh
        | mul a b _ _ iha ihb => intro h hh; exact iha (b h) (ihb h hh)
        | inv a _ iha =>
          -- Alternatively use existence of natural power in finite group!
          intro h hh
          have hfin : IsOfFinOrder a := isOfFinOrder_of_finite a
          obtain ⟨m, hm_pos, hm⟩ := hfin.exists_pow_eq_one
          have hinv : a⁻¹ = a ^ (m - 1) := by
            apply mul_left_cancel (a := a)
            rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hm_pos, hm]
          rw [hinv]
          have hpow : ∀ t : ℕ, ZeroHalf ((a ^ t) h) := fun t ↦ by
            induction t with
            | zero => simpa using hh
            | succ t ih => rw [pow_succ', Perm.mul_apply]; exact iha _ ih
          exact hpow (m - 1)
      let eFR := L.faceEquivRegion_of_isKnotDiagram hKnot (by omega)
      ext r
      obtain ⟨f, rfl⟩ := eFR.surjective r
      obtain ⟨h, rfl⟩ := L.code.face_surjective f
      obtain ⟨⟨g, hg⟩, rfl⟩ := MulAction.exists_smul_eq
        L.code.toPermutationTriple.monodromyGroup h₀ h
      exact (hstep g hg h₀ hz₀).1
    · exact Fin.elim0 (hcc.2 ▸ l₀)

end AdjacentZeroNullPattern

/-! ### Theorem 3.5, Theorem 3.6, Proposition 3.7, and Proposition 3.8 -/

section MainSolvabilityResults

private theorem det_ne_zero_of_mulVec_injective_int {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hinj : ∀ x : Fin n → ℤ, A *ᵥ x = 0 → x = 0) :
    A.det ≠ 0 := by
  intro hdet
  let A_Q : Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix A
  have hdet_Q : A_Q.det = 0 := by
    dsimp only [A_Q]
    rw [← RingHom.map_det (Int.castRingHom ℚ) A, hdet, map_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_Q
  let D : ℕ := ∏ j : Fin n, (v j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (v j).den_pos
  let x : Fin n → ℤ := fun j ↦ (v j).num * ((D / (v j).den : ℕ) : ℤ)
  have hx_cast (j : Fin n) : (x j : ℚ) = (D : ℚ) * v j := by
    have hdvd : (v j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((v j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v j).den_nz
    have hd : ((D / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    apply mul_right_cancel₀ hden_ne
    calc
      (x j : ℚ) * ((v j).den : ℚ)
          = ((v j).num : ℚ) * (((D / (v j).den : ℕ) : ℚ) * ((v j).den : ℚ)) := by
            dsimp only [x]
            rw [Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((v j).num : ℚ) * (D : ℚ) := by rw [hd]
      _ = (D : ℚ) * (v j * ((v j).den : ℚ)) := by rw [Rat.mul_den_eq_num, mul_comm]
      _ = ((D : ℚ) * v j) * ((v j).den : ℚ) := by ring
  have hAx : A *ᵥ x = 0 := by
    ext i
    apply Int.cast_injective (α := ℚ)
    have hrow : ((A *ᵥ x) i : ℚ) = (D : ℚ) * (A_Q *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, A_Q, RingHom.mapMatrix_apply, Matrix.map_apply,
        Int.coe_castRingHom, Int.cast_sum, Int.cast_mul, hx_cast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hv0_i : (A_Q *ᵥ v) i = 0 := congrFun hv0 i
    rw [Pi.zero_apply, Int.cast_zero, hrow, hv0_i, mul_zero]
  have hx0 := hinj x hAx
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, v j ≠ 0 := Function.ne_iff.mp hv_ne
  have hx_j₀ : (x j₀ : ℚ) ≠ 0 := by
    rw [hx_cast j₀]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') hj₀
  have hx0_j₀ : x j₀ = 0 := congrFun hx0 j₀
  exact hx_j₀ (by rw [hx0_j₀, Int.cast_zero])

/-- General pair-unpushed unique solver on a knot diagram for any `2 ≤ k ≤ ∞`: if a `2`-element
region set `S` admits no nonzero null pattern (and over `ℤ`, the same holds modulo every `q ≥ 2`),
then every initial color configuration has a unique solving pattern vanishing on `S`. -/
theorem unique_solvingPattern_without_pushing_pair {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {S : Finset L.Region} (hS : S.card = 2)
    (htriv : ∀ p : PushPattern L k,
      IsNullPattern (gameMatrix G) p → (∀ r ∈ S, p r = 0) → p = 0)
    (htriv_mod : ∀ (h_top : k = ⊤) (q : ℕ), 2 ≤ q →
      ∀ p : PushPattern L (q : ℕ∞),
        IsNullPattern (gameMatrix ((h_top ▸ G : GameVersion L ⊤).modCast q)) p →
          (∀ r ∈ S, p r = 0) → p = 0) :
    ∀ c : ColorConfig L k,
      ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ ∀ r ∈ S, p r = 0 := by
  classical
  cases k with
  | coe m =>
    have hm : 2 ≤ m := by exact_mod_cast hk
    have hcard_S : S.card = Fintype.card L.Region - n := by
      rw [L.card_region_of_isKnotDiagram hKnot, hS]
      omega
    exact (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker hm G S hcard_S htriv).2
  | top =>
    have hcard_compl : Fintype.card {r : L.Region // r ∉ S} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, L.card_region_of_isKnotDiagram hKnot, hS]
      omega
    let eCol : Fin n ≃ {r : L.Region // r ∉ S} := (Fintype.equivFinOfCardEq hcard_compl).symm
    let extVec (x : Fin n → GameRing ⊤) : PushPattern L ⊤ := fun r ↦
      if hr : r ∈ S then 0 else x (eCol.symm ⟨r, hr⟩)
    let A₀ : Matrix (Fin n) (Fin n) (GameRing ⊤) := Matrix.of fun i j ↦ G.increment i (eCol j).1
    have hmul_ext (x : Fin n → GameRing ⊤) : gameMatrix G *ᵥ extVec x = A₀ *ᵥ x := by
      ext i
      simp only [Matrix.mulVec, dotProduct, gameMatrix_apply, A₀]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : L.Region ↦ r ∈ S)]
      have hzero : ∑ r ∈ Finset.univ.filter (fun r : L.Region ↦ r ∈ S),
          G.increment i r * extVec x r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          have hrS : r ∈ S := (Finset.mem_filter.mp hr).2
          simp [extVec, hrS]
      rw [hzero, zero_add]
      have hsub_sum : ∑ r ∈ Finset.univ.filter (fun r : L.Region ↦ r ∉ S),
          G.increment i r * extVec x r =
          ∑ u : {r : L.Region // r ∉ S}, G.increment i u.1 * x (eCol.symm u) := by
        refine (Finset.sum_bij (fun (u : {r : L.Region // r ∉ S}) _ ↦ u.1)
          (fun u _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun r hr ↦ ⟨⟨r, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩)
          (fun u _ ↦ ?_)).symm
        simp [extVec, u.2]
      rw [hsub_sum]
      exact (Equiv.sum_comp eCol (fun u ↦ G.increment i u.1 * x (eCol.symm u))).symm.trans
        (Finset.sum_congr rfl fun j _ ↦ by simp)
    let incZ (i : Fin n) (r : L.Region) : ℤ := G.increment i r
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j ↦ incZ i (eCol j).1
    have hinj : ∀ x : Fin n → ℤ, A *ᵥ x = 0 → x = 0 := fun x hx ↦ by
      let x₀ : Fin n → GameRing ⊤ := x
      have hx₀ : A₀ *ᵥ x₀ = 0 := hx
      have hp0 : extVec x₀ = 0 := htriv (extVec x₀)
        (isNullPattern_iff.mpr ((hmul_ext x₀).trans hx₀))
        (fun r hr ↦ by simp [extVec, hr])
      ext j
      have hj : extVec x₀ (eCol j).1 = 0 := congrFun hp0 (eCol j).1
      have hj₀ : x₀ j = 0 := by simpa [extVec, (eCol j).2] using hj
      exact hj₀
    have hdet_ne : A.det ≠ 0 := det_ne_zero_of_mulVec_injective_int hinj
    let q : ℕ := A.det.natAbs
    have hq_pos : 0 < q := Int.natAbs_pos.mpr hdet_ne
    intro c
    let c_Z : Fin n → ℤ := c
    let q_vec : Fin n → ℤ := if 0 ≤ A.det then -(A.adjugate *ᵥ c_Z) else A.adjugate *ᵥ c_Z
    have hAq : A *ᵥ q_vec = -((q : ℤ) • c_Z) := by
      have hadj_c : A *ᵥ (A.adjugate *ᵥ c_Z) = A.det • c_Z := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      dsimp only [q_vec, q]
      split_ifs with hnonneg
      · rw [Matrix.mulVec_neg, hadj_c, Int.natAbs_of_nonneg hnonneg]
      · have hle : A.det ≤ 0 := le_of_not_ge hnonneg
        rw [hadj_c, Int.ofNat_natAbs_of_nonpos hle, neg_smul, neg_neg]
    let q_vec₀ : Fin n → GameRing ⊤ := q_vec
    let P_int : PushPattern L ⊤ := extVec q_vec₀
    let P_Z : L.Region → ℤ := P_int
    have hMP_row (i : Fin n) : ∑ r : L.Region, incZ i r * P_Z r = -((q : ℤ) * c_Z i) := by
      have h1 : (gameMatrix G *ᵥ P_int) i = (A₀ *ᵥ q_vec₀) i := congrFun (hmul_ext q_vec₀) i
      have h2 : ∑ r : L.Region, incZ i r * P_Z r = (A *ᵥ q_vec) i := h1
      rw [h2, congrFun hAq i]
      rfl
    have hPS : ∀ r ∈ S, P_Z r = 0 := fun r hr ↦ by
      have h0 : P_int r = 0 := by simp [P_int, extVec, hr]
      exact h0
    have hdvd : ∀ r : L.Region, (q : ℤ) ∣ P_Z r := by
      by_cases hq1 : q = 1
      · intro r; rw [hq1]; exact one_dvd _
      · have hq2 : 2 ≤ q := by omega
        let p_mod : PushPattern L (q : ℕ∞) := fun r ↦ Int.cast (R := ZMod q) (P_Z r)
        have hp_null : IsNullPattern (gameMatrix (G.modCast q)) p_mod := by
          rw [isNullPattern_iff]
          ext i
          have hcast : ((gameMatrix (G.modCast q) *ᵥ p_mod) i : ZMod q) =
              Int.cast (R := ZMod q) (∑ r : L.Region, incZ i r * P_Z r) := by
            change ∑ r : L.Region,
                Int.cast (R := ZMod q) (incZ i r) * Int.cast (R := ZMod q) (P_Z r) =
              Int.cast (R := ZMod q) (∑ r : L.Region, incZ i r * P_Z r)
            rw [Int.cast_sum]
            exact Finset.sum_congr rfl fun r _ ↦ (Int.cast_mul _ _).symm
          rw [hcast, hMP_row i]
          simp
        have hp_mod_0 := htriv_mod rfl q hq2 p_mod hp_null fun r hr ↦ by
          change Int.cast (R := ZMod q) (P_Z r) = (0 : ZMod q)
          rw [hPS r hr, Int.cast_zero]
        intro r
        have hr0 : Int.cast (R := ZMod q) (P_Z r) = (0 : ZMod q) := congrFun hp_mod_0 r
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P_Z r) q).mp hr0
    choose p_Z hp_Z using hdvd
    let p : PushPattern L ⊤ := p_Z
    have hp_sol : IsSolvingPattern G c p := by
      rw [isSolvingPattern_iff_mulVec_eq_neg]
      ext i
      have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have hmul_eq : (q : ℤ) * (∑ r : L.Region, incZ i r * p_Z r) = (q : ℤ) * (-c_Z i) := by
        have hlhs : (q : ℤ) * (∑ r : L.Region, incZ i r * p_Z r) =
            ∑ r : L.Region, incZ i r * P_Z r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hp_Z r]
          ring
        rw [hlhs, hMP_row i]
        ring
      have hi_Z : ∑ r : L.Region, incZ i r * p_Z r = -c_Z i := mul_left_cancel₀ hq_ne hmul_eq
      exact hi_Z
    have hpS : ∀ r ∈ S, p r = 0 := fun r hr ↦ by
      have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
      have h0 : (q : ℤ) * p_Z r = (q : ℤ) * 0 := by
        rw [mul_zero, ← hp_Z r, hPS r hr]
      have hp0_Z : p_Z r = 0 := mul_left_cancel₀ hq_ne h0
      exact hp0_Z
    refine ⟨p, ⟨hp_sol, hpS⟩, ?_⟩
    rintro p' ⟨hp'_sol, hp'S⟩
    have hdiff_null : IsNullPattern (gameMatrix G) (p' - p) := by
      rw [isNullPattern_iff, Matrix.mulVec_sub,
        (isSolvingPattern_iff_mulVec_eq_neg G c p').mp hp'_sol,
        (isSolvingPattern_iff_mulVec_eq_neg G c p).mp hp_sol, sub_self]
    have hdiff_S : ∀ r ∈ S, (p' - p) r = 0 := fun r hr ↦ by
      simp [hp'S r hr, hpS r hr]
    exact sub_eq_zero.mp (htriv (p' - p) hdiff_null hdiff_S)

/-- On any knot diagram `L`, for every `2 ≤ k ≤ ∞`, any game version `G`, any two adjacent regions
`r₁` and `r₂`, and any initial color configuration `c`, there is a unique solving push pattern for
`c` in which neither `r₁` nor `r₂` is pushed. -/
theorem existsUnique_solvingPattern_of_regionAdj {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂) (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  classical
  have hne : r₁ ≠ r₂ := fun h ↦ L.regionAdj_irrefl r₁ (h ▸ hadj)
  let S : Finset L.Region := {r₁, r₂}
  have hS : S.card = 2 := Finset.card_pair hne
  have hmem_iff (p : PushPattern L k) : (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 := by
    simp [S]
  have hu := unique_solvingPattern_without_pushing_pair hk hKnot G hS
    (fun p hp hpS ↦ eq_zero_of_isNullPattern_of_regionAdj hKnot G hp hadj
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))
    (fun htop q _ p hp hpS ↦ eq_zero_of_isNullPattern_of_regionAdj hKnot
      ((htop ▸ G : GameVersion L ⊤).modCast q) hp hadj
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S]))) c
  simpa only [hmem_iff] using hu

/-- Every knot diagram is always solvable in any version of the `k`-color region select game for
all `2 ≤ k ≤ ∞`. -/
theorem isAlwaysSolvable_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L k) :
    IsAlwaysSolvable G := by
  have hex_adj : ∃ r₁ r₂ : L.Region, L.RegionAdj r₁ r₂ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc0 : L.code.crossinglessComponentCount = 1 := by
        simpa [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq] using hKnot
      let l₀ : Fin L.code.crossinglessComponentCount := ⟨0, by omega⟩
      exact ⟨L.regionOfLocal (.inr (l₀, false)), L.regionOfLocal (.inr (l₀, true)),
        .inr l₀, L.edgeRegions_inr l₀⟩
    · exact ⟨L.cornerRegion ⟨0, hn⟩ 0, L.cornerRegion ⟨0, hn⟩ 1,
        L.regionAdj_cornerRegion_succ ⟨0, hn⟩ 0⟩
  obtain ⟨r₁, r₂, hadj⟩ := hex_adj
  intro c
  obtain ⟨p, hp, _⟩ := existsUnique_solvingPattern_of_regionAdj hk hKnot G hadj c
  exact ⟨p, hp.1⟩

/-- For any knot diagram `L` and finite `2 ≤ k`, the kernel of any game matrix over `GameRing k`
has cardinality `k ^ 2`. -/
theorem card_ker_gameMatrix_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L (k : ℕ∞)) :
    Nat.card (matrixKer (gameMatrix G)) = k ^ 2 := by
  have hsol := isAlwaysSolvable_of_isKnotDiagram (by exact_mod_cast hk) hKnot G
  rw [(isAlwaysSolvable_iff_card_ker_eq hk G).mp hsol, L.card_region_of_isKnotDiagram hKnot]
  simp

/-- For any knot diagram `L` and finite `2 ≤ k`, every initial color configuration has exactly
`k ^ 2` solving push patterns in any version of the `k`-color region select game. -/
theorem card_solvingPatterns_of_isKnotDiagram {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L (k : ℕ∞))
    (c : ColorConfig L (k : ℕ∞)) :
    Nat.card {p : PushPattern L (k : ℕ∞) // IsSolvingPattern G c p} = k ^ 2 := by
  have hc := isAlwaysSolvable_of_isKnotDiagram (by exact_mod_cast hk) hKnot G c
  rw [card_solvingPatterns_eq_card_ker hk G hc, card_ker_gameMatrix_of_isKnotDiagram hk hKnot G]

/-- On any knot diagram `L`, for any `2 ≤ k ≤ ∞`, any two adjacent regions `r₁` and `r₂`, any
prescribed push values `a b : GameRing k`, and any initial color configuration `c`, there exists a
unique solving push pattern `p` for `c` with `p r₁ = a` and `p r₂ = b`. -/
theorem existsUnique_solvingPattern_of_regionAdj_values {n : ℕ} {L : PlanarLinkDiagram n}
    {k : ℕ∞} (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂) (a b : GameRing k)
    (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = a ∧ p r₂ = b := by
  have hne : r₁ ≠ r₂ := fun h ↦ L.regionAdj_irrefl r₁ (h ▸ hadj)
  let p₀ : PushPattern L k := fun r ↦ if r = r₁ then a else if r = r₂ then b else 0
  have hp₀1 : p₀ r₁ = a := by simp [p₀]
  have hp₀2 : p₀ r₂ = b := by simp [p₀, hne.symm]
  let c' : ColorConfig L k := c + gameMatrix G *ᵥ p₀
  obtain ⟨q, ⟨hq_sol, hq1, hq2⟩, hq_uniq⟩ :=
    existsUnique_solvingPattern_of_regionAdj hk hKnot G hadj c'
  refine ⟨q + p₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isSolvingPattern_iff_mulVec_eq_neg] at hq_sol ⊢
    rw [Matrix.mulVec_add, hq_sol]
    dsimp only [c']
    abel
  · simp [hq1, hp₀1]
  · simp [hq2, hp₀2]
  · rintro p' ⟨hp'_sol, hp'1, hp'2⟩
    have hsub_eq : p' - p₀ = q := hq_uniq (p' - p₀) ⟨by
        rw [isSolvingPattern_iff_mulVec_eq_neg, Matrix.mulVec_sub,
          (isSolvingPattern_iff_mulVec_eq_neg G c p').mp hp'_sol]
        dsimp only [c']
        abel,
      by simp [hp'1, hp₀1],
      by simp [hp'2, hp₀2]⟩
    calc
      p' = p' - p₀ + p₀ := (sub_add_cancel p' p₀).symm
      _ = q + p₀ := by rw [hsub_eq]

/-- Any two null patterns of any game matrix on a knot diagram that agree on two adjacent regions
are equal. -/
theorem nullPattern_eq_of_eq_on_regionAdj {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {ℓ₁ ℓ₂ : PushPattern L k}
    (hℓ₁ : IsNullPattern (gameMatrix G) ℓ₁) (hℓ₂ : IsNullPattern (gameMatrix G) ℓ₂)
    {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂)
    (h₁ : ℓ₁ r₁ = ℓ₂ r₁) (h₂ : ℓ₁ r₂ = ℓ₂ r₂) :
    ℓ₁ = ℓ₂ := by
  have hdiff : IsNullPattern (gameMatrix G) (ℓ₁ - ℓ₂) := by
    rw [isNullPattern_iff, Matrix.mulVec_sub, isNullPattern_iff.mp hℓ₁,
      isNullPattern_iff.mp hℓ₂, sub_self]
  have h0 := eq_zero_of_isNullPattern_of_regionAdj hKnot G hdiff hadj
    (by simp [h₁]) (by simp [h₂])
  exact sub_eq_zero.mp h0

/-- On any knot diagram `L`, for any `2 ≤ k ≤ ∞`, any two adjacent regions `r₁` and `r₂`, and any
`a b : GameRing k`, there exists a unique null pattern `ℓ` of `gameMatrix G` with `ℓ r₁ = a` and
`ℓ r₂ = b`. -/
theorem existsUnique_nullPattern_of_regionAdj_values {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram) (G : GameVersion L k)
    {r₁ r₂ : L.Region} (hadj : L.RegionAdj r₁ r₂) (a b : GameRing k) :
    ∃! ℓ : PushPattern L k, IsNullPattern (gameMatrix G) ℓ ∧ ℓ r₁ = a ∧ ℓ r₂ = b := by
  have hiff (ℓ : PushPattern L k) :
      IsNullPattern (gameMatrix G) ℓ ↔ IsSolvingPattern G 0 ℓ := by
    rw [isNullPattern_iff, isSolvingPattern_iff_mulVec_eq_neg, neg_zero]
  simpa only [hiff] using existsUnique_solvingPattern_of_regionAdj_values hk hKnot G hadj a b 0

end MainSolvabilityResults

end Papers.arxiv_2205_03200
