module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.MatrixTreeTheorems
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Case-1 Counterexamples for Incidence Orientations and Walk-Distance Counts (Errata 1–2)

Formalizes finite connected counterexamples proving Errata 1 and 2 documented in
`README.md#formalization-notes`:

1. **Erratum 1 (lines 181–184, 201–202)**: swapping the head/tail assignments of directed arcs in
   the special-case definitions of `S(M_G)` and `T(M_G)` violates the general recurrences and
   causes `S Sᴴ ≠ L` and `T Tᴴ ≠ Q` on the single arc `0 → 1`.
2. **Erratum 2 (line 400 vs Lemma 2.9)**: defining forward/backward edges along a walk via
   shortest-path distances `d(v₁, ·)` in the underlying graph of the walk fails Lemma 2.9 on the
   connected `SP` 5-cycle `0 ↔ 1 → 2 → 3 ← 4 ← 0`.

## Main declarations

- **Erratum 1**: `arc2Graph`, `arc2Graph_connected`, `litIncidenceS`, `litIncidenceT`,
  `erratum1_litIncidenceS_not_isIncidenceS`, `erratum1_litIncidenceS_mul_conjTranspose_ne`,
  `erratum1_litIncidenceT_not_isIncidenceT`, `erratum1_litIncidenceT_mul_conjTranspose_ne`
- **Erratum 2**: `spC5`, `spC5_connected`, `spC5_isSP`, `spC5Walk`, `spC5Walk_walkSubModSix`,
  `distArcCount`, `distStepCount`, `erratum2_litDist_ne_zero_mod_six`,
  `erratum2_stepDist_ne_zero_mod_six`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 2 (lines 181–184, 201–202, 206): Erratum 1 counterexamples on `arc2Graph`.
  - Section 2 (line 400, Lemma 2.9 lines 402–404): Erratum 2 counterexamples on `spC5`.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Local Complex Helper -/

section Helpers

private lemma omega2_ne_star_omega2 : omega2 ≠ star omega2 := by
  intro h
  have him := congrArg Complex.im h
  simp only [omega2_im, star_omega2_im] at him
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end Helpers

/-! ### 2. Erratum 1: Special-Case Head/Tail Incidence Matrices (Lines 181–184, 201–202) -/

section Erratum1

/-- Connected 2-vertex directed arc `0 → 1`. -/
@[expose] def arc2Graph : MixedGraph (Fin 2) where
  digon :=
    { Adj := fun _ _ ↦ False
      symm := ⟨fun _ _ h ↦ h.elim⟩
      loopless := ⟨fun _ h ↦ h⟩ }
  arc u v := (u == 0 && v == 1) = true
  arc_asymm := by decide
  disjoint_digon_arc := fun _ _ h _ ↦ h

/-- Decidable digon adjacency for `arc2Graph`. -/
local instance instDecArc2Dig : DecidableRel arc2Graph.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable False)

/-- Decidable arc relation for `arc2Graph`. -/
local instance instDecArc2Arc : DecidableRel arc2Graph.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

theorem arc2Graph_connected : arc2Graph.underlyingGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : arc2Graph.underlyingGraph.Adj 0 1 := Or.inr (Or.inl (by decide))
  fin_cases u <;> fin_cases v
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl 1

/-- Literal `S` entry from Section 2 (lines 183–184), assigning `-star omega2` to the tail `0`
and `1` to the head `1` of the arc `0 → 1`. -/
noncomputable def litIncidenceS : Matrix (Fin 2) arc2Graph.underlyingGraph.edgeFinset ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then -star omega2 else 1

/-- Literal `T` entry from Section 2 (lines 201–202), assigning `star omega2` to the tail `0`
and `1` to the head `1` of the arc `0 → 1`. -/
noncomputable def litIncidenceT : Matrix (Fin 2) arc2Graph.underlyingGraph.edgeFinset ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then star omega2 else 1

private lemma arc2Graph_edge_mem : s((0 : Fin 2), 1) ∈ arc2Graph.underlyingGraph.edgeFinset :=
  SimpleGraph.mem_edgeFinset.mpr (Or.inr (Or.inl (by decide)))

private lemma arc2Graph_edge_eq (e : arc2Graph.underlyingGraph.edgeFinset) :
    e = ⟨s(0, 1), arc2Graph_edge_mem⟩ := by
  apply Subtype.ext
  have h := SimpleGraph.mem_edgeFinset.mp e.2
  induction e_val : e.1 using Sym2.ind with
  | _ u v =>
    rw [e_val] at h
    fin_cases u <;> fin_cases v
    · exact absurd rfl (arc2Graph.underlyingGraph.ne_of_adj h)
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl (arc2Graph.underlyingGraph.ne_of_adj h)

private local instance instUniqueArc2Edge : Unique arc2Graph.underlyingGraph.edgeFinset :=
  ⟨⟨⟨s(0, 1), arc2Graph_edge_mem⟩⟩, arc2Graph_edge_eq⟩

/-- **Erratum 1a (lines 183–184)**: literal head/tail `S` violates `IsIncidenceS`. -/
theorem erratum1_litIncidenceS_not_isIncidenceS : ¬ IsIncidenceS arc2Graph litIncidenceS := by
  intro hS
  have heq := hS.arc_eq (e := ⟨s(0, 1), arc2Graph_edge_mem⟩) rfl (by decide)
  simp only [litIncidenceS, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, mul_one] at heq
  exact omega2_ne_star_omega2 (neg_inj.mp heq).symm

/-- **Erratum 1b (lines 183–184, 206)**: literal head/tail `S` violates `S * Sᴴ = L`. -/
theorem erratum1_litIncidenceS_mul_conjTranspose_ne :
    litIncidenceS * litIncidenceSᴴ ≠ hermitianLapSecond arc2Graph := by
  intro heq
  have hent := congrFun (congrFun heq 0) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    litIncidenceS, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
    star_one, mul_one, hermitianLapSecond_apply, hermitianAdjSecond_apply] at hent
  have harc : arc2Graph.arc 0 1 := by decide
  have hndig : ¬ arc2Graph.digon.Adj 0 1 := arc2Graph.not_digon_of_arc harc
  simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_sub, hndig, harc] at hent
  exact omega2_ne_star_omega2 (neg_inj.mp hent).symm

/-- **Erratum 1c (lines 201–202)**: literal head/tail `T` violates `IsIncidenceT`. -/
theorem erratum1_litIncidenceT_not_isIncidenceT : ¬ IsIncidenceT arc2Graph litIncidenceT := by
  intro hT
  have heq := hT.arc_eq (e := ⟨s(0, 1), arc2Graph_edge_mem⟩) rfl (by decide)
  simp only [litIncidenceT, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    Nat.succ_ne_self, mul_one] at heq
  exact omega2_ne_star_omega2 heq.symm

/-- **Erratum 1d (lines 201–202, 206)**: literal head/tail `T` violates `T * Tᴴ = Q`. -/
theorem erratum1_litIncidenceT_mul_conjTranspose_ne :
    litIncidenceT * litIncidenceTᴴ ≠ hermitianQuasiLapSecond arc2Graph := by
  intro heq
  have hent := congrFun (congrFun heq 0) 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
    litIncidenceT, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
    star_one, mul_one, hermitianQuasiLapSecond_apply, hermitianAdjSecond_apply] at hent
  have harc : arc2Graph.arc 0 1 := by decide
  have hndig : ¬ arc2Graph.digon.Adj 0 1 := arc2Graph.not_digon_of_arc harc
  simp only [Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte, zero_add, hndig, harc] at hent
  exact omega2_ne_star_omega2 hent.symm

end Erratum1

/-! ### 3. Erratum 2: Walk-Distance Forward/Backward Definition (Line 400 vs Lemma 2.9) -/

section Erratum2

/-- Connected `SP` 5-cycle `0 ↔ 1 → 2 → 3 ← 4 ← 0` for Erratum 2 (line 400 vs Lemma 2.9). -/
@[expose] def spC5 : MixedGraph (Fin 5) where
  digon :=
    { Adj := fun u v ↦ ((u == 0 && v == 1) || (u == 1 && v == 0)) = true
      symm := ⟨by decide⟩
      loopless := ⟨by decide⟩ }
  arc u v :=
    ((u == 1 && v == 2) || (u == 2 && v == 3) ||
     (u == 4 && v == 3) || (u == 0 && v == 4)) = true
  arc_asymm := by decide
  disjoint_digon_arc := by decide

/-- Decidable digon adjacency for `spC5`. -/
local instance instDecSpC5Dig : DecidableRel spC5.digon.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Decidable arc relation for `spC5`. -/
local instance instDecSpC5Arc : DecidableRel spC5.arc :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private lemma spC5_digon_iff (u v : Fin 5) :
    spC5.digon.Adj u v ↔ ((u == 0 && v == 1) || (u == 1 && v == 0)) = true := Iff.rfl

private lemma spC5_arc_iff (u v : Fin 5) :
    spC5.arc u v ↔
      ((u == 1 && v == 2) || (u == 2 && v == 3) ||
       (u == 4 && v == 3) || (u == 0 && v == 4)) = true := Iff.rfl

theorem spC5_connected : spC5.underlyingGraph.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h01 : spC5.underlyingGraph.Adj 0 1 := Or.inl (by decide)
  have h12 : spC5.underlyingGraph.Adj 1 2 := Or.inr (Or.inl (by decide))
  have h23 : spC5.underlyingGraph.Adj 2 3 := Or.inr (Or.inl (by decide))
  have h04 : spC5.underlyingGraph.Adj 0 4 := Or.inr (Or.inl (by decide))
  have h0 : ∀ w : Fin 5, spC5.underlyingGraph.Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.reachable.trans (h12.reachable.trans h23.reachable)
    · exact h04.reachable
  exact (h0 u).symm.trans (h0 v)

theorem spC5_isSP : IsSP spC5 := by
  refine (isSP_iff spC5).mpr ⟨![0, 0, 1, 2, 1], ?_, ?_⟩
  · intro u v h
    fin_cases u <;> fin_cases v <;> (try exact absurd h (by decide)) <;> decide
  · intro u v h
    fin_cases u <;> fin_cases v <;> (try exact absurd h (by decide)) <;> decide

private lemma spC5_adj01 : spC5.underlyingGraph.Adj 0 1 :=
  Or.inl ((spC5_digon_iff 0 1).mpr rfl)

private lemma spC5_adj12 : spC5.underlyingGraph.Adj 1 2 :=
  Or.inr (Or.inl ((spC5_arc_iff 1 2).mpr rfl))

private lemma spC5_adj23 : spC5.underlyingGraph.Adj 2 3 :=
  Or.inr (Or.inl ((spC5_arc_iff 2 3).mpr rfl))

private lemma spC5_adj34 : spC5.underlyingGraph.Adj 3 4 :=
  Or.inr (Or.inr ((spC5_arc_iff 4 3).mpr rfl))

private lemma spC5_adj40 : spC5.underlyingGraph.Adj 4 0 :=
  Or.inr (Or.inr ((spC5_arc_iff 0 4).mpr rfl))

/-- Closed walk `0 → 1 → 2 → 3 → 4 → 0` on `spC5`. -/
def spC5Walk : spC5.underlyingGraph.Walk 0 0 :=
  .cons spC5_adj01
    (.cons spC5_adj12 (.cons spC5_adj23 (.cons spC5_adj34 (.cons spC5_adj40 .nil))))

private lemma spC5Walk_eq :
    spC5Walk =
      .cons spC5_adj01
        (.cons spC5_adj12 (.cons spC5_adj23 (.cons spC5_adj34 (.cons spC5_adj40 .nil)))) := rfl

private lemma spC5Walk_support : spC5Walk.support = [0, 1, 2, 3, 4, 0] := rfl

private lemma spC5Walk_length : spC5Walk.length = 5 := rfl

private lemma spC5Walk_getVert :
    spC5Walk.getVert 0 = 0 ∧ spC5Walk.getVert 1 = 1 ∧ spC5Walk.getVert 2 = 2 ∧
    spC5Walk.getVert 3 = 3 ∧ spC5Walk.getVert 4 = 4 ∧ spC5Walk.getVert 5 = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem spC5Walk_walkSubModSix :
    ((walkForwardCount spC5 spC5Walk : ℤ) - (walkBackwardCount spC5 spC5Walk : ℤ)) % 6 = 0 := by
  have hf : walkForwardCount spC5 spC5Walk = 2 := by
    rw [spC5Walk_eq, walkForwardCount_cons, walkForwardCount_cons, walkForwardCount_cons,
      walkForwardCount_cons, walkForwardCount_cons, walkForwardCount_nil]
    simp only [spC5_arc_iff]
    decide
  have hb : walkBackwardCount spC5 spC5Walk = 2 := by
    rw [spC5Walk_eq, walkBackwardCount_cons, walkBackwardCount_cons, walkBackwardCount_cons,
      walkBackwardCount_cons, walkBackwardCount_cons, walkBackwardCount_nil]
    simp only [spC5_arc_iff]
    decide
  rw [hf, hb]
  norm_num

private noncomputable def distArcAux (X : MixedGraph (Fin 5)) [DecidableRel X.arc]
    {u v : Fin 5} (p : X.underlyingGraph.Walk u v) (forward : Bool) :
    ∀ {a b : Fin 5}, X.underlyingGraph.Walk a b → ℕ
  | _, _, .nil => 0
  | x, _, @Walk.cons _ _ _ y _ _ q => by
    classical
    let H := p.toSubgraph.coe
    let u₀ : p.toSubgraph.verts := ⟨u, Walk.start_mem_verts_toSubgraph p⟩
    exact (if hx : x ∈ p.toSubgraph.verts then
      if hy : y ∈ p.toSubgraph.verts then
        let dx := H.dist u₀ ⟨x, hx⟩
        let dy := H.dist u₀ ⟨y, hy⟩
        if X.arc x y then
          (if (if forward then dy = dx + 1 else dx = dy + 1) then 1 else 0)
        else if X.arc y x then
          (if (if forward then dx = dy + 1 else dy = dx + 1) then 1 else 0)
        else 0
      else 0
    else 0) + distArcAux X p forward q

/-- Literal shortest-path distance forward/backward count along directed edges in a walk `p`
(line 400: a directed edge `t → h` is forward if `d(v₁, h) = d(v₁, t) + 1` in the underlying
graph of `p`, and backward if `d(v₁, h) + 1 = d(v₁, t)`). -/
noncomputable def distArcCount (X : MixedGraph (Fin 5)) [DecidableRel X.arc]
    (forward : Bool) {u v : Fin 5} (p : X.underlyingGraph.Walk u v) : ℕ :=
  distArcAux X p forward p

private noncomputable def distStepAux (X : MixedGraph (Fin 5)) [DecidableRel X.arc]
    {u v : Fin 5} (p : X.underlyingGraph.Walk u v) (forward : Bool) :
    ∀ {a b : Fin 5}, X.underlyingGraph.Walk a b → ℕ
  | _, _, .nil => 0
  | x, _, @Walk.cons _ _ _ y _ _ q => by
    classical
    let H := p.toSubgraph.coe
    let u₀ : p.toSubgraph.verts := ⟨u, Walk.start_mem_verts_toSubgraph p⟩
    exact (if hx : x ∈ p.toSubgraph.verts then
      if hy : y ∈ p.toSubgraph.verts then
        let dx := H.dist u₀ ⟨x, hx⟩
        let dy := H.dist u₀ ⟨y, hy⟩
        if forward then (if X.arc x y ∧ dy = dx + 1 then 1 else 0)
        else (if X.arc y x ∧ dy + 1 = dx then 1 else 0)
      else 0
    else 0) + distStepAux X p forward q

/-- Step-oriented distance count along a walk `p`: a directed step along `p` from `x` to `y` is
counted forward when `X.arc x y` and `d(v₁, y) = d(v₁, x) + 1`, and backward when `X.arc y x`
and `d(v₁, y) + 1 = d(v₁, x)`. -/
noncomputable def distStepCount (X : MixedGraph (Fin 5)) [DecidableRel X.arc]
    (forward : Bool) {u v : Fin 5} (p : X.underlyingGraph.Walk u v) : ℕ :=
  distStepAux X p forward p

private lemma spC5Walk_mem0 : (0 : Fin 5) ∈ spC5Walk.toSubgraph.verts :=
  Walk.start_mem_verts_toSubgraph spC5Walk

private lemma spC5Walk_mem1 : (1 : Fin 5) ∈ spC5Walk.toSubgraph.verts :=
  (spC5Walk.mem_verts_toSubgraph).mpr (by rw [spC5Walk_support]; simp)

private lemma spC5Walk_mem2 : (2 : Fin 5) ∈ spC5Walk.toSubgraph.verts :=
  (spC5Walk.mem_verts_toSubgraph).mpr (by rw [spC5Walk_support]; simp)

private lemma spC5Walk_mem3 : (3 : Fin 5) ∈ spC5Walk.toSubgraph.verts :=
  (spC5Walk.mem_verts_toSubgraph).mpr (by rw [spC5Walk_support]; simp)

private lemma spC5Walk_mem4 : (4 : Fin 5) ∈ spC5Walk.toSubgraph.verts :=
  (spC5Walk.mem_verts_toSubgraph).mpr (by rw [spC5Walk_support]; simp)

private lemma spC5Walk_toSubgraph_dist :
    let H := spC5Walk.toSubgraph.coe
    let u₀ : spC5Walk.toSubgraph.verts := ⟨0, spC5Walk_mem0⟩
    (∀ w : spC5Walk.toSubgraph.verts, w.1 = 0 → H.dist u₀ w = 0) ∧
    (∀ w : spC5Walk.toSubgraph.verts, w.1 = 1 → H.dist u₀ w = 1) ∧
    (∀ w : spC5Walk.toSubgraph.verts, w.1 = 2 → H.dist u₀ w = 2) ∧
    (∀ w : spC5Walk.toSubgraph.verts, w.1 = 3 → H.dist u₀ w = 2) ∧
    (∀ w : spC5Walk.toSubgraph.verts, w.1 = 4 → H.dist u₀ w = 1) := by
  intro H u₀
  have hsub_le : spC5Walk.toSubgraph.spanningCoe ≤ spC5.underlyingGraph :=
    fun _ _ h ↦ spC5Walk.toSubgraph.adj_sub h
  have hadj01 : H.Adj u₀ ⟨1, spC5Walk_mem1⟩ := by
    have h := spC5Walk.toSubgraph_adj_getVert (i := 0) (by rw [spC5Walk_length]; decide)
    simp only [Nat.zero_add, spC5Walk_getVert] at h
    exact h
  have hadj12 : H.Adj ⟨1, spC5Walk_mem1⟩ ⟨2, spC5Walk_mem2⟩ := by
    have h := spC5Walk.toSubgraph_adj_getVert (i := 1) (by rw [spC5Walk_length]; decide)
    simp only [show (1 : ℕ) + 1 = 2 from rfl, spC5Walk_getVert] at h
    exact h
  have hadj04 : H.Adj u₀ ⟨4, spC5Walk_mem4⟩ := by
    have h := spC5Walk.toSubgraph_adj_getVert (i := 4) (by rw [spC5Walk_length]; decide)
    simp only [show (4 : ℕ) + 1 = 5 from rfl, spC5Walk_getVert] at h
    exact h.symm
  have hadj43 : H.Adj ⟨4, spC5Walk_mem4⟩ ⟨3, spC5Walk_mem3⟩ := by
    have h := spC5Walk.toSubgraph_adj_getVert (i := 3) (by rw [spC5Walk_length]; decide)
    simp only [show (3 : ℕ) + 1 = 4 from rfl, spC5Walk_getVert] at h
    exact h.symm
  have h1lt02 : 1 < spC5.underlyingGraph.dist 0 2 :=
    (spC5_connected 0 2).one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
  have h1lt03 : 1 < spC5.underlyingGraph.dist 0 3 :=
    (spC5_connected 0 3).one_lt_dist_of_ne_of_not_adj (by decide) (by decide)
  have hdist_le : ∀ w : spC5Walk.toSubgraph.verts,
      spC5.underlyingGraph.dist 0 w.1 ≤ H.dist u₀ w := by
    intro w
    let fHom : H →g spC5.underlyingGraph :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab ↦ hsub_le hab }
    have hreach : H.Reachable u₀ w := by
      have hw : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := fun x ↦ by
        fin_cases x <;> simp
      rcases hw w.1 with h | h | h | h | h
      · obtain rfl : w = u₀ := Subtype.ext h; exact Reachable.refl u₀
      · obtain rfl : w = ⟨1, spC5Walk_mem1⟩ := Subtype.ext h; exact hadj01.reachable
      · obtain rfl : w = ⟨2, spC5Walk_mem2⟩ := Subtype.ext h
        exact hadj01.reachable.trans hadj12.reachable
      · obtain rfl : w = ⟨3, spC5Walk_mem3⟩ := Subtype.ext h
        exact hadj04.reachable.trans hadj43.reachable
      · obtain rfl : w = ⟨4, spC5Walk_mem4⟩ := Subtype.ext h; exact hadj04.reachable
    exact fHom.dist_le hreach
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; obtain rfl : w = u₀ := Subtype.ext hw; simp
  · intro w hw
    obtain rfl : w = ⟨1, spC5Walk_mem1⟩ := Subtype.ext hw
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj01
  · intro w hw
    obtain rfl : w = ⟨2, spC5Walk_mem2⟩ := Subtype.ext hw
    have hle1 : H.dist u₀ ⟨2, spC5Walk_mem2⟩ ≤ 2 :=
      SimpleGraph.dist_le (Walk.cons hadj01 (Walk.cons hadj12 .nil))
    have hle2 : spC5.underlyingGraph.dist 0 2 ≤ H.dist u₀ ⟨2, spC5Walk_mem2⟩ :=
      hdist_le ⟨2, spC5Walk_mem2⟩
    omega
  · intro w hw
    obtain rfl : w = ⟨3, spC5Walk_mem3⟩ := Subtype.ext hw
    have hle1 : H.dist u₀ ⟨3, spC5Walk_mem3⟩ ≤ 2 :=
      SimpleGraph.dist_le (Walk.cons hadj04 (Walk.cons hadj43 .nil))
    have hle2 : spC5.underlyingGraph.dist 0 3 ≤ H.dist u₀ ⟨3, spC5Walk_mem3⟩ :=
      hdist_le ⟨3, spC5Walk_mem3⟩
    omega
  · intro w hw
    obtain rfl : w = ⟨4, spC5Walk_mem4⟩ := Subtype.ext hw
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj04

/-- **Erratum 2a (line 400 vs Lemma 2.9)**: literal endpoint-distance forward/backward counts
fail Lemma 2.9 on the `SP` 5-cycle `spC5Walk` (`3 - 0 = 3 ≢ 0 mod 6`). -/
theorem erratum2_litDist_ne_zero_mod_six :
    ((distArcCount spC5 true spC5Walk : ℤ) - (distArcCount spC5 false spC5Walk : ℤ)) % 6 ≠ 0 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := spC5Walk_toSubgraph_dist
  have hf : distArcCount spC5 true spC5Walk = 3 := by
    rw [distArcCount]
    conv_lhs => rhs; rw [spC5Walk_eq]
    simp only [distArcAux, spC5Walk_mem0, spC5Walk_mem1, spC5Walk_mem2, spC5Walk_mem3,
      spC5Walk_mem4, ↓reduceDIte]
    rw [hd0 ⟨0, spC5Walk_mem0⟩ rfl, hd1 ⟨1, spC5Walk_mem1⟩ rfl, hd2 ⟨2, spC5Walk_mem2⟩ rfl,
      hd3 ⟨3, spC5Walk_mem3⟩ rfl, hd4 ⟨4, spC5Walk_mem4⟩ rfl]
    simp [spC5_arc_iff]
  have hb : distArcCount spC5 false spC5Walk = 0 := by
    rw [distArcCount]
    conv_lhs => rhs; rw [spC5Walk_eq]
    simp only [distArcAux, spC5Walk_mem0, spC5Walk_mem1, spC5Walk_mem2, spC5Walk_mem3,
      spC5Walk_mem4, ↓reduceDIte]
    rw [hd0 ⟨0, spC5Walk_mem0⟩ rfl, hd1 ⟨1, spC5Walk_mem1⟩ rfl, hd2 ⟨2, spC5Walk_mem2⟩ rfl,
      hd3 ⟨3, spC5Walk_mem3⟩ rfl, hd4 ⟨4, spC5Walk_mem4⟩ rfl]
    simp [spC5_arc_iff]
  rw [hf, hb]
  norm_num

/-- **Erratum 2b (line 400 vs Lemma 2.9)**: step-oriented distance counts also fail Lemma 2.9
on `spC5Walk` (`1 - 2 = -1 ≢ 0 mod 6`). -/
theorem erratum2_stepDist_ne_zero_mod_six :
    ((distStepCount spC5 true spC5Walk : ℤ) -
      (distStepCount spC5 false spC5Walk : ℤ)) % 6 ≠ 0 := by
  obtain ⟨hd0, hd1, hd2, hd3, hd4⟩ := spC5Walk_toSubgraph_dist
  have hf : distStepCount spC5 true spC5Walk = 1 := by
    rw [distStepCount]
    conv_lhs => rhs; rw [spC5Walk_eq]
    simp only [distStepAux, spC5Walk_mem0, spC5Walk_mem1, spC5Walk_mem2, spC5Walk_mem3,
      spC5Walk_mem4, ↓reduceDIte]
    rw [hd0 ⟨0, spC5Walk_mem0⟩ rfl, hd1 ⟨1, spC5Walk_mem1⟩ rfl, hd2 ⟨2, spC5Walk_mem2⟩ rfl,
      hd3 ⟨3, spC5Walk_mem3⟩ rfl, hd4 ⟨4, spC5Walk_mem4⟩ rfl]
    simp [spC5_arc_iff]
  have hb : distStepCount spC5 false spC5Walk = 2 := by
    rw [distStepCount]
    conv_lhs => rhs; rw [spC5Walk_eq]
    simp only [distStepAux, spC5Walk_mem0, spC5Walk_mem1, spC5Walk_mem2, spC5Walk_mem3,
      spC5Walk_mem4, ↓reduceDIte]
    rw [hd0 ⟨0, spC5Walk_mem0⟩ rfl, hd1 ⟨1, spC5Walk_mem1⟩ rfl, hd2 ⟨2, spC5Walk_mem2⟩ rfl,
      hd3 ⟨3, spC5Walk_mem3⟩ rfl, hd4 ⟨4, spC5Walk_mem4⟩ rfl]
    simp [spC5_arc_iff]
  rw [hf, hb]
  norm_num

end Erratum2

end Papers.arxiv_2207_07214
