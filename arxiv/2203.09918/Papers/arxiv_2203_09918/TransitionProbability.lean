module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.InputProbability

import Mathlib.Data.Fintype.BigOperators

/-!
# Deflection Model, Next-Hop Map, and Transition Probabilities (`Theorem p_ij` & `Theorem p_iD`)

This module formalizes the deflection routing probability model from Sections 2.3, 4.3, and 4.4 of
the paper under standard Lean axioms, using `ProbabilityTheory.uniformOn` on the canonical network
digraphs `networkDigraph kind α D`.

## Main declarations

- `shortestWalk`, `nextHop`, `seq_nextHop_of_dist_eq`,
  `nextHop_mem_walkLayer_one_and_distLayer_pred`, `eq_nextHop_iff_mem_distLayer_pred`,
  `nextHop_mapEquiv`: canonical shortest walk, first hop `w'_{v,z} ∈ S_1(v)`, characterization
  `w = w'_{v,z} ↔ z ∈ S_{i-1}^⋆(w)`, and alphabet-permutation equivariance.
- `condDestProb`, `condEdgeTransProb`, `condDeflectStepProb`, `deflectStepProb`,
  `deflectStepProb_eq_one_sub`: uniform destination measure `P(z | v)` on `S_i^⋆(v)`, per-arc
  factor `P_t(i, j | v, w) = |S_i^⋆(v) ∩ S_j^⋆(w)| / |S_i^⋆(v)|`, uniform deflection choice
  `P(w | v, z)` on `S_1(v) \ {w'_{v,z}}`, and marginalized deflection probability
  `P(w | v) = (1 / (d - 1)) * (1 - |S_i^⋆(v) ∩ S_{i-1}^⋆(w)| / |S_i^⋆(v)|)`.
- `vertexTransProb`, `transProb`, `vertexTransProb_eq_candidate`, `vertexTransProb_dim_eq_sum`:
  conditional and network-wide transition probabilities `P_t(i, j | v)` and `P_t(i, j)` matching
  Equations `(dfl-1)`, `(cind)`, and `(cind-2)`.
- `transPolyCoeffP`, `transIndK`, `transIndKappa`, `transFracP`, `transFracQ`,
  `transProb_eq_sum_classes`, `transProb_remark_coeffs`, `transProb_dim_eq_sum_classes`:
  `Theorem p_ij`, its coefficient Remark `(a)`–`(d)` with class-representative independence, and
  `Theorem p_iD`.
- `transProb_eq_of_equiv`, `transProb_eq_of_card_eq`: invariance under alphabet bijections.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Sections 2.3,
4.3, and 4.4:
- Eq. `(dfl-1)` and `Theorem p_ij` + Remark (lines 436–469, proof lines 1308–1377):
  `vertexTransProb_eq_candidate`, `transProb_eq_sum_classes`, `transProb_remark_coeffs`.
- `Theorem p_iD` (lines 472–488, proof lines 1383–1422):
  `vertexTransProb_dim_eq_sum`, `transProb_dim_eq_sum_classes`.

## Formalization Notes

- In `main.tex` lines 461–467, the candidate out-neighbor `w^{(r)} = v_2^{(r)} ⋯ v_D^{(r)}
  v_{i+(D-j)}^{(r)}` depends on `j` as well as `(r, i)`; hence `κ`, `b_l`, `α_l`, and `q` depend
  on `(v^{(r)}, i, j)`.
- See `TransitionNormalization.lean` for the Bayes-normalized transition probability satisfying
  `∑_{j=i}^D = 1`, `P_t(D, D) = 1`, and `P_t(i, D) = 1 - ∑_{j<D} P_t(i, j)`, together with
  compiling counterexamples witnessing the `(1 - q)` normalization discrepancy against `main.tex`
  line 471 and Corollary 1(2).
-/

public section

namespace Papers.arxiv_2203_09918

open Finset

section NextHopAndShortestWalk

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- The canonical shortest directed walk from `v` to `z` in `networkDigraph kind α D` (`1 ≤ D`),
defaulting to an arbitrary shortest path when `D = 0`. -/
noncomputable def shortestWalk (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v z : NetworkVertex kind α D) :
    TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z := by
  classical
  exact if hD : 1 ≤ D then (existsUnique_arrowWalk_length_eq_dist hD v z).choose
    else ((isStronglyConnected_networkDigraph kind α D).exists_isPath_length_eq_dist v z).choose

lemma shortestWalk_length (hD : 1 ≤ D) (v z : NetworkVertex kind α D) :
    (shortestWalk kind D v z).length = (networkDigraph kind α D).dist v z := by
  classical
  simp only [shortestWalk, hD, ↓reduceDIte]
  exact (existsUnique_arrowWalk_length_eq_dist hD v z).choose_spec.1

lemma eq_shortestWalk_of_length_eq_dist (hD : 1 ≤ D) {v z : NetworkVertex kind α D}
    (p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z)
    (hp : p.length = (networkDigraph kind α D).dist v z) :
    p = shortestWalk kind D v z := by
  classical
  simp only [shortestWalk, hD, ↓reduceDIte]
  exact (existsUnique_arrowWalk_length_eq_dist hD v z).choose_spec.2 p hp

/-- The unique first out-neighbor `w'_{v,z}` along the shortest path from `v` to `z` when
`v ≠ z` (`1 ≤ D`), defaulting to `v` when `v = z` or `D = 0`. -/
noncomputable def nextHop (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v z : NetworkVertex kind α D) : NetworkVertex kind α D :=
  ((shortestWalk kind D v z).vertices)[1]?.getD v

lemma nextHop_def (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v z : NetworkVertex kind α D) :
    nextHop kind D v z = ((shortestWalk kind D v z).vertices)[1]?.getD v := by
  rw [nextHop]

private lemma vertices_head_and_chain {V : Type*} (G : Digraph V) {s t : V}
    (p : TauCeti.ArrowWalk G.AdjHom s t) :
    p.vertices.IsChain G.Adj ∧ p.vertices.head? = some s ∧ p.vertices.getLast? = some t := by
  have heq : (Digraph.arrowWalkEquiv G s t p : List V) = p.vertices :=
    Digraph.arrowWalkEquiv_apply_coe p
  rw [← heq]
  exact (Digraph.arrowWalkEquiv G s t p).2

/-- When `1 ≤ D` and `dist v z = i` with `1 ≤ i`, `nextHop kind D v z` has sequence
`(v.seq.drop 1).take (i - 1) ++ z.seq.take (D - i + 1)`. -/
theorem seq_nextHop_of_dist_eq (hD : 1 ≤ D) {v z : NetworkVertex kind α D} {i : ℕ}
    (hi1 : 1 ≤ i) (hdist : (networkDigraph kind α D).dist v z = i) :
    (nextHop kind D v z).seq = (v.seq.drop 1).take (i - 1) ++ z.seq.take (D - i + 1) := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  have hiD : i ≤ D := by
    rw [← hdist, ← Nat.cast_le (α := ℕ∞), hsc.natCast_dist_eq_edist]
    exact Digraph.edist_le_ediam.trans (ediam_networkDigraph_le kind α D)
  let p := shortestWalk kind D v z
  have hp : p.length = i := (shortestWalk_length hD v z).trans hdist
  have hp' : @Quiver.Path.length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p = i := hp
  have hlen : 1 < p.vertices.length := by
    rw [@Quiver.Path.vertices_length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p, hp']
    omega
  have hget : nextHop kind D v z = p.vertices[1]'hlen := by
    simp [nextHop_def, p, List.getElem?_eq_getElem hlen]
  rw [hget]
  exact seq_getElem_arrowWalk_of_le hD hiD p hp hi1

/-- When `1 ≤ D` and `z ∈ S_i^⋆(v)` with `1 ≤ i`, `w'_{v,z}` is an out-neighbor of `v` and
`z ∈ S_{i-1}^⋆(w'_{v,z})`. -/
theorem nextHop_mem_walkLayer_one_and_distLayer_pred (hD : 1 ≤ D)
    {v z : NetworkVertex kind α D} {i : ℕ} (hi1 : 1 ≤ i)
    (hz : z ∈ (networkDigraph kind α D).distLayer v i) :
    nextHop kind D v z ∈ walkLayer kind D v 1 ∧
      z ∈ (networkDigraph kind α D).distLayer (nextHop kind D v z) (i - 1) := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  have hdist : (networkDigraph kind α D).dist v z = i :=
    (hsc.mem_distLayer_iff_dist).mp hz
  let p := shortestWalk kind D v z
  have hp : p.length = i := (shortestWalk_length hD v z).trans hdist
  have hp' : @Quiver.Path.length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p = i := hp
  have hlen : p.vertices.length = i + 1 := by
    rw [@Quiver.Path.vertices_length _ ⟨(networkDigraph kind α D).AdjHom⟩ v z p, hp']
  obtain ⟨hchain, hhead, hlast⟩ := vertices_head_and_chain (networkDigraph kind α D) p
  rcases hvs : p.vertices with _ | ⟨u₀, rest⟩
  · rw [hvs, List.length_nil] at hlen; omega
  · rcases hrest : rest with _ | ⟨u₁, tail⟩
    · rw [hvs, hrest, List.length_singleton] at hlen; omega
    · rw [hvs, hrest] at hchain hhead hlast hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hadj : (networkDigraph kind α D).Adj u₀ u₁ := (List.isChain_cons_cons.mp hchain).1
      have hchain_tail : (u₁ :: tail).IsChain (networkDigraph kind α D).Adj :=
        (List.isChain_cons_cons.mp hchain).2
      have hlast_tail : (u₁ :: tail).getLast? = some z := by
        rw [List.getLast?_cons_cons] at hlast; exact hlast
      have hnh : nextHop kind D u₀ z = u₁ := by
        simp [nextHop_def, p, hvs, hrest]
      rw [hnh, walkLayer_one, Digraph.mem_outNeighborSet_iff]
      refine ⟨hadj, ?_⟩
      let q := (Digraph.arrowWalkEquiv (networkDigraph kind α D) u₁ z).symm
        ⟨u₁ :: tail, hchain_tail, rfl, hlast_tail⟩
      have hqv : q.vertices = u₁ :: tail :=
        Digraph.vertices_arrowWalkEquiv_symm_apply _
      have hqlen : q.length = i - 1 := by
        have hql := @Quiver.Path.vertices_length _
          ⟨(networkDigraph kind α D).AdjHom⟩ u₁ z q
        have hql' : q.vertices.length = q.length + 1 := hql
        rw [hqv] at hql'
        simp only [List.length_cons] at hlen hql'
        omega
      rw [hsc.mem_distLayer_iff_dist]
      have hle : (networkDigraph kind α D).dist u₁ z ≤ i - 1 :=
        hqlen ▸ hsc.dist_le_length q
      have htri := hsc.dist_triangle u₀ u₁ z
      have hle1 : (networkDigraph kind α D).dist u₀ u₁ ≤ 1 := hsc.dist_le_of_adj hadj
      omega

/-- **Uniqueness of first hop (`main.tex` line 1324)**: For `1 ≤ D`, `1 ≤ i`, `w ∈ S_1(v)`, and
`z ∈ S_i^⋆(v)`, we have `w = w'_{v,z}` if and only if `z ∈ S_{i-1}^⋆(w)`. -/
theorem eq_nextHop_iff_mem_distLayer_pred (hD : 1 ≤ D)
    {v w z : NetworkVertex kind α D} {i : ℕ} (hi1 : 1 ≤ i)
    (hw : w ∈ walkLayer kind D v 1)
    (hz : z ∈ (networkDigraph kind α D).distLayer v i) :
    w = nextHop kind D v z ↔
      z ∈ (networkDigraph kind α D).distLayer w (i - 1) := by
  have hsc := isStronglyConnected_networkDigraph kind α D
  constructor
  · rintro rfl
    exact (nextHop_mem_walkLayer_one_and_distLayer_pred hD hi1 hz).2
  · intro hzw
    have hdist_vz : (networkDigraph kind α D).dist v z = i :=
      (hsc.mem_distLayer_iff_dist).mp hz
    have hdist_wz : (networkDigraph kind α D).dist w z = i - 1 :=
      (hsc.mem_distLayer_iff_dist).mp hzw
    obtain ⟨q, _, hq⟩ := hsc.exists_isPath_length_eq_dist w z
    rw [walkLayer_one, Digraph.mem_outNeighborSet_iff] at hw
    let p₀ : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v w :=
      (TauCeti.ArrowWalk.nil v).cons ⟨hw⟩
    let p : TauCeti.ArrowWalk (networkDigraph kind α D).AdjHom v z := p₀.comp q
    have hp_len : p.length = (networkDigraph kind α D).dist v z := by
      have hlen_p₀ : p₀.length = 1 := rfl
      have hcomp : p.length = p₀.length + q.length := by simp [p]
      rw [hcomp, hlen_p₀, hq, hdist_wz, hdist_vz]
      omega
    have hp_eq := eq_shortestWalk_of_length_eq_dist hD p hp_len
    obtain ⟨_, hhead_q, _⟩ := vertices_head_and_chain (networkDigraph kind α D) q
    have hp_vert : p.vertices = v :: q.vertices := by
      have hcomp_v : p.vertices = p₀.vertices.dropLast ++ q.vertices :=
        @Quiver.Path.vertices_comp _ ⟨(networkDigraph kind α D).AdjHom⟩ v w z p₀ q
      have hp0_v : p₀.vertices = [v, w] := rfl
      rw [hcomp_v, hp0_v]
      rfl
    have hq0 : q.vertices[0]? = some w := by
      rcases hqv : q.vertices with _ | ⟨u, rest⟩
      · rw [hqv, List.head?_nil] at hhead_q; cases hhead_q
      · rw [hqv, List.head?_cons] at hhead_q
        simpa using hhead_q
    rw [nextHop_def, ← hp_eq, hp_vert]
    change w = q.vertices[0]?.getD v
    rw [hq0]; rfl

/-- Alphabet permutations commute with `nextHop`: `σ(w'_{v,z}) = w'_{σ(v), σ(z)}`. -/
theorem nextHop_mapEquiv (hD : 1 ≤ D) (σ : Equiv.Perm α)
    {v z : NetworkVertex kind α D} {i : ℕ} (hi1 : 1 ≤ i)
    (hz : z ∈ (networkDigraph kind α D).distLayer v i) :
    nextHop kind D (NetworkVertex.mapEquiv σ kind D v) (NetworkVertex.mapEquiv σ kind D z) =
      NetworkVertex.mapEquiv σ kind D (nextHop kind D v z) := by
  obtain ⟨hw1, hzw⟩ := nextHop_mem_walkLayer_one_and_distLayer_pred hD hi1 hz
  have hz' : NetworkVertex.mapEquiv σ kind D z ∈
      (networkDigraph kind α D).distLayer (NetworkVertex.mapEquiv σ kind D v) i :=
    (mem_distLayer_mapEquiv σ v z i).mpr hz
  have hw1' : NetworkVertex.mapEquiv σ kind D (nextHop kind D v z) ∈
      walkLayer kind D (NetworkVertex.mapEquiv σ kind D v) 1 :=
    (mem_walkLayer_mapEquiv σ v _ 1).mpr hw1
  have hzw' : NetworkVertex.mapEquiv σ kind D z ∈
      (networkDigraph kind α D).distLayer
        (NetworkVertex.mapEquiv σ kind D (nextHop kind D v z)) (i - 1) :=
    (mem_distLayer_mapEquiv σ _ z (i - 1)).mpr hzw
  exact ((eq_nextHop_iff_mem_distLayer_pred hD hi1 hw1' hz').mpr hzw').symm

end NextHopAndShortestWalk

section DeflectionMeasureModel

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Every distance layer `S_i^⋆(v)` (`i ≤ D`) in `B(d, D)` and `K(d, D)` (`2 ≤ d`, `1 ≤ D`) is
nonempty. -/
theorem distLayerFinset_card_pos [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hiD : i ≤ D) :
    0 < (distLayerFinset kind D v i).card := by
  have hadd := card_distLayerFinset_add_sum hcard hD v hiD
  have hsum_le : ∑ k ∈ Finset.range i, distLayerCoeff kind D v i k * d ^ k ≤
      ∑ k ∈ Finset.range i, d ^ k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle := distLayerCoeff_le_one v i k
    calc distLayerCoeff kind D v i k * d ^ k ≤ 1 * d ^ k := Nat.mul_le_mul_right _ hle
      _ = d ^ k := one_mul _
  have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, d ^ k < d ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hmul : d ^ m * 2 ≤ d ^ m * d := Nat.mul_le_mul_left _ hd
      omega
  have hlt := hgeom i
  omega

/-- Uniform destination probability `P(z | v)` on `S_i^⋆(v)` (`main.tex` line 1327). -/
noncomputable def condDestProb (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) (z : NetworkVertex kind α D) : ℝ :=
  (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
    ((networkDigraph kind α D).distLayer v i) {z}).toReal

lemma condDestProb_def (v : NetworkVertex kind α D) (i : ℕ)
    (z : NetworkVertex kind α D) :
    condDestProb kind D v i z =
      (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
        ((networkDigraph kind α D).distLayer v i) {z}).toReal := by
  rw [condDestProb]

/-- Evaluation of `P(z | v)` on `z ∈ S_i^⋆(v)`: `1 / |S_i^⋆(v)|`. -/
theorem condDestProb_of_mem [Fintype α] {v z : NetworkVertex kind α D} {i : ℕ}
    (hz : z ∈ (networkDigraph kind α D).distLayer v i) :
    condDestProb kind D v i z = ((distLayerFinset kind D v i).card : ℝ)⁻¹ := by
  classical
  let m : MeasurableSpace (NetworkVertex kind α D) := ⊤
  have hcoe : (distLayerFinset kind D v i : Set (NetworkVertex kind α D)) =
      (networkDigraph kind α D).distLayer v i := coe_distLayerFinset v i
  have hsing : (({z} : Finset (NetworkVertex kind α D)) : Set (NetworkVertex kind α D)) = {z} := by
    simp
  have hinter : distLayerFinset kind D v i ∩ {z} = {z} := by
    rw [Finset.inter_singleton_of_mem (mem_distLayerFinset.mpr hz)]
  rw [condDestProb_def, ← hcoe, ← hsing,
    @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m
      (distLayerFinset kind D v i) {z} trivial trivial,
    hinter, Finset.card_singleton, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_one, one_div]

/-- Per-arc distance transition factor `P_t(i, j | v, w) = |S_i^⋆(v) ∩ S_j^⋆(w)| / |S_i^⋆(v)|`
defined via `ProbabilityTheory.uniformOn` (`main.tex` lines 1315 and 1390). -/
noncomputable def condEdgeTransProb (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v w : NetworkVertex kind α D) (i j : ℕ) : ℝ :=
  (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
    ((networkDigraph kind α D).distLayer v i)
    ((networkDigraph kind α D).distLayer w j)).toReal

lemma condEdgeTransProb_def (v w : NetworkVertex kind α D) (i j : ℕ) :
    condEdgeTransProb kind D v w i j =
      (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
        ((networkDigraph kind α D).distLayer v i)
        ((networkDigraph kind α D).distLayer w j)).toReal := by
  rw [condEdgeTransProb]

/-- Cardinality ratio form of `condEdgeTransProb`:
`P_t(i, j | v, w) = |S_i^⋆(v) ∩ S_j^⋆(w)| / |S_i^⋆(v)|`. -/
theorem condEdgeTransProb_eq_card_div [Fintype α] [DecidableEq α]
    (v w : NetworkVertex kind α D) (i j : ℕ) :
    condEdgeTransProb kind D v w i j =
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) := by
  let m : MeasurableSpace (NetworkVertex kind α D) := ⊤
  have hcoe1 : (distLayerFinset kind D v i : Set (NetworkVertex kind α D)) =
      (networkDigraph kind α D).distLayer v i := coe_distLayerFinset v i
  have hcoe2 : (distLayerFinset kind D w j : Set (NetworkVertex kind α D)) =
      (networkDigraph kind α D).distLayer w j := coe_distLayerFinset w j
  rw [condEdgeTransProb_def, ← hcoe1, ← hcoe2,
    @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m
      (distLayerFinset kind D v i) (distLayerFinset kind D w j) trivial trivial,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- Uniform deflection choice `P(w | v, z)` on `S_1(v) \ {w'_{v,z}}` (`main.tex` line 1320). -/
noncomputable def condDeflectStepProb (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v z w : NetworkVertex kind α D) : ℝ :=
  (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
    (walkLayer kind D v 1 \ {nextHop kind D v z}) {w}).toReal

lemma condDeflectStepProb_def (v z w : NetworkVertex kind α D) :
    condDeflectStepProb kind D v z w =
      (@ProbabilityTheory.uniformOn (NetworkVertex kind α D) ⊤
        (walkLayer kind D v 1 \ {nextHop kind D v z}) {w}).toReal := by
  rw [condDeflectStepProb]

/-- Evaluation of `P(w | v, z)` (`main.tex` line 1324): for `w ∈ S_1(v)` and `z ∈ S_i^⋆(v)`
(`1 ≤ i`, `2 ≤ d`), `P(w | v, z) = 0` if `w = w'_{v,z}` (equivalently `z ∈ S_{i-1}^⋆(w)`) and
`1 / (d - 1)` otherwise. -/
theorem condDeflectStepProb_eval [Fintype α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v z w : NetworkVertex kind α D} {i : ℕ} (hi1 : 1 ≤ i)
    (hw : w ∈ walkLayer kind D v 1)
    (hz : z ∈ (networkDigraph kind α D).distLayer v i) :
    (z ∈ (networkDigraph kind α D).distLayer w (i - 1) →
        condDeflectStepProb kind D v z w = 0) ∧
      (z ∉ (networkDigraph kind α D).distLayer w (i - 1) →
        condDeflectStepProb kind D v z w = ((d : ℝ) - 1)⁻¹) := by
  classical
  let m : MeasurableSpace (NetworkVertex kind α D) := ⊤
  let s : Finset (NetworkVertex kind α D) :=
    (walkLayerFinset kind D v 1).erase (nextHop kind D v z)
  have hs_coe : (s : Set (NetworkVertex kind α D)) =
      walkLayer kind D v 1 \ {nextHop kind D v z} := by
    ext u
    simp [s]
  have hsing : (({w} : Finset (NetworkVertex kind α D)) : Set (NetworkVertex kind α D)) = {w} := by
    simp
  have hnh_mem : nextHop kind D v z ∈ walkLayerFinset kind D v 1 :=
    mem_walkLayerFinset.mpr (nextHop_mem_walkLayer_one_and_distLayer_pred hD hi1 hz).1
  have hs_card : s.card = d - 1 := by
    rw [Finset.card_erase_of_mem hnh_mem, card_walkLayerFinset hcard v hD, pow_one]
  have hiff := eq_nextHop_iff_mem_distLayer_pred hD hi1 hw hz
  refine ⟨fun hzw ↦ ?_, fun hzw ↦ ?_⟩
  · have heq : w = nextHop kind D v z := hiff.mpr hzw
    subst heq
    have hinter : s ∩ {nextHop kind D v z} = ∅ := by ext u; simp [s]
    rw [condDeflectStepProb_def, ← hs_coe, ← hsing,
      @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m s _ trivial trivial,
      hinter]
    simp
  · have hne : w ≠ nextHop kind D v z := fun h ↦ hzw (hiff.mp h)
    have hw_mem : w ∈ s := Finset.mem_erase.mpr ⟨hne, mem_walkLayerFinset.mpr hw⟩
    have hinter : s ∩ {w} = {w} := Finset.inter_singleton_of_mem hw_mem
    rw [condDeflectStepProb_def, ← hs_coe, ← hsing,
      @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) m s _ trivial trivial,
      hinter, Finset.card_singleton, hs_card, ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_one, one_div]

/-- Marginalized deflection step probability `P(w | v) = ∑_{z ∈ S_i^⋆(v)} P(w | v, z) P(z | v)`
(`main.tex` line 1322). -/
noncomputable def deflectStepProb (kind : NetworkKind) {α : Type*} [Fintype α] (D : ℕ)
    (v : NetworkVertex kind α D) (i : ℕ) (w : NetworkVertex kind α D) : ℝ :=
  ∑ z ∈ distLayerFinset kind D v i,
    condDeflectStepProb kind D v z w * condDestProb kind D v i z

lemma deflectStepProb_def [Fintype α] (v : NetworkVertex kind α D) (i : ℕ)
    (w : NetworkVertex kind α D) :
    deflectStepProb kind D v i w =
      ∑ z ∈ distLayerFinset kind D v i,
        condDeflectStepProb kind D v z w * condDestProb kind D v i z := by
  rw [deflectStepProb]

/-- **Deflection out-neighbor probability formula (`main.tex` line 1332)**: For `2 ≤ d`, `1 ≤ D`,
`1 ≤ i ≤ D`, and `w ∈ S_1(v)`,
`P(w | v) = (1 / (d - 1)) * (1 - |S_i^⋆(v) ∩ S_{i-1}^⋆(w)| / |S_i^⋆(v)|)`. -/
theorem deflectStepProb_eq_one_sub [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} {i : ℕ} (hi1 : 1 ≤ i) (hiD : i ≤ D)
    (hw : w ∈ walkLayer kind D v 1) :
    deflectStepProb kind D v i w =
      ((d : ℝ) - 1)⁻¹ *
        (1 - ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)) := by
  classical
  have hcard_pos : 0 < (distLayerFinset kind D v i).card :=
    distLayerFinset_card_pos hd hcard hD v hiD
  have hterm : ∀ z ∈ distLayerFinset kind D v i,
      condDeflectStepProb kind D v z w * condDestProb kind D v i z =
        (if z ∉ distLayerFinset kind D w (i - 1) then ((d : ℝ) - 1)⁻¹ else 0) *
          ((distLayerFinset kind D v i).card : ℝ)⁻¹ := by
    intro z hz
    have hz' := mem_distLayerFinset.mp hz
    have hev := condDeflectStepProb_eval hd hcard hD hi1 hw hz'
    rw [condDestProb_of_mem hz']
    congr 1
    by_cases hzw : z ∈ (networkDigraph kind α D).distLayer w (i - 1)
    · rw [hev.1 hzw, ite_eq_right_iff.mpr (fun h ↦ absurd (mem_distLayerFinset.mpr hzw) h)]
    · rw [hev.2 hzw, ite_eq_left_iff.mpr (fun h ↦ absurd (mt mem_distLayerFinset.mp hzw) h)]
  rw [deflectStepProb_def, Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  have hf_eq : (distLayerFinset kind D v i).filter (fun z ↦ z ∉ distLayerFinset kind D w (i - 1)) =
      distLayerFinset kind D v i \ distLayerFinset kind D w (i - 1) := by
    ext z; simp [Finset.mem_sdiff]
  have hcard_sdiff :
      ((distLayerFinset kind D v i \ distLayerFinset kind D w (i - 1)).card : ℝ) =
        ((distLayerFinset kind D v i).card : ℝ) -
          ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) := by
    have hnat := Finset.card_sdiff_add_card_inter
      (distLayerFinset kind D v i) (distLayerFinset kind D w (i - 1))
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hnat
    push_cast at hcast
    linarith
  have hne : ((distLayerFinset kind D v i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [hf_eq, hcard_sdiff]
  field_simp [hne]

/-- Conditional transition probability `P_t(i, j | v) = ∑_{w ∈ S_1(v)} P_t(i, j | v, w) P(w | v)`
at vertex `v` matching Equations `(dfl-1)`, `(cind)`, and `(cind-2)` (`main.tex` lines 439, 1346,
and 1397). -/
noncomputable def vertexTransProb (kind : NetworkKind) {α : Type*} [Fintype α] (D : ℕ)
    (v : NetworkVertex kind α D) (i j : ℕ) : ℝ :=
  ∑ w ∈ walkLayerFinset kind D v 1,
    condEdgeTransProb kind D v w i j * deflectStepProb kind D v i w

lemma vertexTransProb_def [Fintype α] (v : NetworkVertex kind α D) (i j : ℕ) :
    vertexTransProb kind D v i j =
      ∑ w ∈ walkLayerFinset kind D v 1,
        condEdgeTransProb kind D v w i j * deflectStepProb kind D v i w := by
  rw [vertexTransProb]

/-- Network-wide transition probability `P_t(i, j) = (1 / |V|) ∑_{v ∈ V} P_t(i, j | v)` matching
`Theorem p_ij` and `Theorem p_iD` (`main.tex` lines 447 and 477). -/
noncomputable def transProb (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) : ℝ :=
  ((Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
    ∑ v : NetworkVertex kind α D, vertexTransProb kind D v i j

lemma transProb_def (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) :
    transProb kind α D i j =
      ((Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
        ∑ v : NetworkVertex kind α D, vertexTransProb kind D v i j := by
  rw [transProb]

lemma condEdgeTransProb_nonneg (v w : NetworkVertex kind α D) (i j : ℕ) :
    0 ≤ condEdgeTransProb kind D v w i j :=
  ENNReal.toReal_nonneg

lemma deflectStepProb_nonneg [Fintype α] (v : NetworkVertex kind α D) (i : ℕ)
    (w : NetworkVertex kind α D) :
    0 ≤ deflectStepProb kind D v i w :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

lemma vertexTransProb_nonneg [Fintype α] (v : NetworkVertex kind α D) (i j : ℕ) :
    0 ≤ vertexTransProb kind D v i j :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (condEdgeTransProb_nonneg _ _ _ _) (deflectStepProb_nonneg _ _ _)

lemma transProb_nonneg (kind : NetworkKind) (α : Type*) [Fintype α] (D i j : ℕ) :
    0 ≤ transProb kind α D i j :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ vertexTransProb_nonneg _ _ _)

end DeflectionMeasureModel

section TransPolyDefs

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

/-- Polynomial coefficient `α_l` in `|S_i^⋆(v) ∩ S_j^⋆(w)| = d^i - ∑_{l=0}^{i-1} α_l d^l` from
`Theorem propo 2.9-v2-cas 1` and `Theorem propo 2.9-v2-cas 2` (`main.tex` lines 451 and 481). -/
noncomputable def transPolyCoeffP (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v w : NetworkVertex kind α D) (i l : ℕ) : ℕ := by
  classical
  exact if ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1)).Nonempty then
    if l = i - 1 then distLayerCoeff kind D v i (i - 1) + 1
    else distLayerCoeff kind D v i l - interPredCoeff kind D v w i l
  else distLayerCoeff kind D v i l

lemma transPolyCoeffP_bounds (v w : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) :
    transPolyCoeffP kind D v w i (i - 1) ∈ ({0, 1, 2} : Set ℕ) ∧
      ∀ l, l + 1 < i → transPolyCoeffP kind D v w i l ∈ ({0, 1} : Set ℕ) := by
  classical
  refine ⟨?_, fun l hl ↦ ?_⟩
  · simp only [transPolyCoeffP, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
    have ha := distLayerCoeff_le_one v i (i - 1)
    split_ifs <;> omega
  · have hne : l ≠ i - 1 := by omega
    simp only [transPolyCoeffP, hne, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff]
    have ha := distLayerCoeff_le_one v i l
    have hb := distLayerCoeff_sub_interPredCoeff_mem v w i l
    split_ifs
    · exact hb
    · omega

/-- Indicator `k ∈ {0, 1}` for `w ∈ S_1(v) ∧ S_i^⋆(v) ∩ S_j^⋆(w) ≠ ∅`, i.e. `w ∈ Γ_{i,j}^⋆(v)`
(`main.tex` lines 451, 463, and 481). -/
noncomputable def transIndK (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v w : NetworkVertex kind α D) (i j : ℕ) : ℕ := by
  classical
  exact if w ∈ walkLayer kind D v 1 ∧ ((networkDigraph kind α D).distLayer v i ∩
    (networkDigraph kind α D).distLayer w j).Nonempty then 1 else 0

lemma transIndK_eq_one_iff {v w : NetworkVertex kind α D} {i j : ℕ} :
    transIndK kind D v w i j = 1 ↔ w ∈ interDistNeighbors kind D v i j := by
  classical
  simp only [transIndK, mem_interDistNeighbors, walkLayer_one, Digraph.mem_outNeighborSet_iff]
  split_ifs with h
  · simp [h]
  · simp [h]

lemma transIndK_mem_zero_one (v w : NetworkVertex kind α D) (i j : ℕ) :
    transIndK kind D v w i j ∈ ({0, 1} : Set ℕ) := by
  classical
  simp only [transIndK, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> simp

/-- Indicator `κ ∈ {0, 1}` for `S_i^⋆(v) ∩ S_{i-1}^⋆(w) ≠ ∅` (`main.tex` lines 455, 464, and 485).
-/
noncomputable def transIndKappa (kind : NetworkKind) {α : Type*} (D : ℕ)
    (v w : NetworkVertex kind α D) (i : ℕ) : ℕ := by
  classical
  exact if ((networkDigraph kind α D).distLayer v i ∩
    (networkDigraph kind α D).distLayer w (i - 1)).Nonempty then 1 else 0

lemma transIndKappa_eq_one_iff {v w : NetworkVertex kind α D} {i : ℕ} :
    transIndKappa kind D v w i = 1 ↔
      ((networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w (i - 1)).Nonempty := by
  classical
  simp only [transIndKappa]
  split_ifs with h <;> simp [h]

lemma transIndKappa_mem_zero_one (v w : NetworkVertex kind α D) (i : ℕ) :
    transIndKappa kind D v w i ∈ ({0, 1} : Set ℕ) := by
  classical
  simp only [transIndKappa, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs <;> simp

/-- Rational fraction `p(v, w, i, j)` in degree `d` from `Theorem p_ij` and `Theorem p_iD`
(`main.tex` lines 451 and 481). -/
noncomputable def transFracP (kind : NetworkKind) {α : Type*} (d D : ℕ)
    (v w : NetworkVertex kind α D) (i j : ℕ) : ℝ :=
  (transIndK kind D v w i j : ℝ) *
    (((d : ℝ) ^ i - ∑ l ∈ Finset.range i, (transPolyCoeffP kind D v w i l : ℝ) * (d : ℝ) ^ l) /
      ((d : ℝ) ^ i - ∑ l ∈ Finset.range i, (distLayerCoeff kind D v i l : ℝ) * (d : ℝ) ^ l))

lemma transFracP_def (d : ℕ) (v w : NetworkVertex kind α D) (i j : ℕ) :
    transFracP kind d D v w i j =
      (transIndK kind D v w i j : ℝ) *
        (((d : ℝ) ^ i -
            ∑ l ∈ Finset.range i, (transPolyCoeffP kind D v w i l : ℝ) * (d : ℝ) ^ l) /
          ((d : ℝ) ^ i -
            ∑ l ∈ Finset.range i, (distLayerCoeff kind D v i l : ℝ) * (d : ℝ) ^ l)) := by
  rw [transFracP]

/-- Rational fraction `q(v, w, i)` in degree `d` from `Theorem p_ij` and `Theorem p_iD`
(`main.tex` lines 455 and 485). -/
noncomputable def transFracQ (kind : NetworkKind) {α : Type*} (d D : ℕ)
    (v w : NetworkVertex kind α D) (i : ℕ) : ℝ :=
  (transIndKappa kind D v w i : ℝ) *
    (((d : ℝ) ^ (i - 1) -
        ∑ l ∈ Finset.range (i - 1), (interPredCoeff kind D v w i l : ℝ) * (d : ℝ) ^ l) /
      ((d : ℝ) ^ i - ∑ l ∈ Finset.range i, (distLayerCoeff kind D v i l : ℝ) * (d : ℝ) ^ l))

lemma transFracQ_def (d : ℕ) (v w : NetworkVertex kind α D) (i : ℕ) :
    transFracQ kind d D v w i =
      (transIndKappa kind D v w i : ℝ) *
        (((d : ℝ) ^ (i - 1) -
            ∑ l ∈ Finset.range (i - 1), (interPredCoeff kind D v w i l : ℝ) * (d : ℝ) ^ l) /
          ((d : ℝ) ^ i -
            ∑ l ∈ Finset.range i, (distLayerCoeff kind D v i l : ℝ) * (d : ℝ) ^ l)) := by
  rw [transFracQ]

end TransPolyDefs

section TheoremPIjAndPID

variable {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}

/-- **Equations `(dfl-1)` and `(cind)` (`main.tex` lines 439 and 1346)**: For `2 ≤ d`, `1 ≤ D`, and
`1 ≤ i ≤ j < D`, `vertexTransProb kind D v i j` equals
`(1 / (d - 1)) * (|S_i^⋆(v) ∩ S_j^⋆(w_v)| / |S_i^⋆(v)|) * (1 - |S_i^⋆(v) ∩ S_{i-1}^⋆(w_v)| /
|S_i^⋆(v)|)` when `Γ_{i,j}^⋆(v) ≠ ∅` (where `w_v = deflectionCandidate kind D v i j`), and `0` when
`Γ_{i,j}^⋆(v) = ∅`. -/
theorem vertexTransProb_eq_candidate [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D) :
    let w_v := deflectionCandidate kind D v i j
    ((interDistNeighbors kind D v i j).Nonempty →
        vertexTransProb kind D v i j =
          ((d : ℝ) - 1)⁻¹ *
            (((distLayerFinset kind D v i ∩ distLayerFinset kind D w_v j).card : ℝ) /
              ((distLayerFinset kind D v i).card : ℝ)) *
            (1 - ((distLayerFinset kind D v i ∩ distLayerFinset kind D w_v (i - 1)).card : ℝ) /
              ((distLayerFinset kind D v i).card : ℝ))) ∧
      (¬ (interDistNeighbors kind D v i j).Nonempty →
        vertexTransProb kind D v i j = 0) := by
  intro w_v
  have hzero_off : ∀ w ∈ walkLayerFinset kind D v 1,
      w ∉ interDistNeighborsFinset kind D v i j →
        condEdgeTransProb kind D v w i j * deflectStepProb kind D v i w = 0 := by
    intro w hw hnot
    rw [mem_walkLayerFinset] at hw
    rw [mem_interDistNeighborsFinset, mem_interDistNeighbors] at hnot
    have hempty : (networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w j = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hnot ⟨hw, hne⟩
    have hf_empty : distLayerFinset kind D v i ∩ distLayerFinset kind D w j = ∅ := by
      ext z
      simp only [Finset.mem_inter, mem_distLayerFinset, Finset.notMem_empty, iff_false]
      intro hz
      have hbad : z ∈ (∅ : Set (NetworkVertex kind α D)) := hempty ▸ hz
      exact hbad
    rw [condEdgeTransProb_eq_card_div, hf_empty, Finset.card_empty, Nat.cast_zero, zero_div,
      zero_mul]
  have hsub_fin : interDistNeighborsFinset kind D v i j ⊆ walkLayerFinset kind D v 1 := by
    intro w hw
    exact mem_walkLayerFinset.mpr (mem_interDistNeighborsFinset.mp hw).1
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [vertexTransProb_def, ← Finset.sum_subset hsub_fin hzero_off]
    have hne_walk : (interWalkNeighbors kind D v i j).Nonempty :=
      let ⟨w, hw⟩ := hne; ⟨w, interDistNeighbors_subset_interWalkNeighbors hw⟩
    have hsing_walk := interWalkNeighbors_eq_singleton_deflectionCandidate hd hcard hD hij hj
      hne_walk
    obtain ⟨_, h_eq_walk, _⟩ :=
      ((interDistNeighbors_nonempty_iff hd hcard hD v hij hj).2.mp hne)
    have hsing_dist : interDistNeighbors kind D v i j = {w_v} := by
      rw [h_eq_walk, hsing_walk]
    have hfin_sing : interDistNeighborsFinset kind D v i j = {w_v} := by
      ext u; simp [hsing_dist]
    have hw_v_mem : w_v ∈ walkLayer kind D v 1 :=
      (deflectionCandidate_mem_of_nonempty hne_walk).1
    rw [hfin_sing, Finset.sum_singleton, condEdgeTransProb_eq_card_div,
      deflectStepProb_eq_one_sub hd hcard hD hi1 (hij.trans hj.le) hw_v_mem]
    ring
  · rw [vertexTransProb_def, ← Finset.sum_subset hsub_fin hzero_off]
    have hfin_empty : interDistNeighborsFinset kind D v i j = ∅ := by
      ext u
      simp only [mem_interDistNeighborsFinset, Finset.notMem_empty, iff_false]
      exact fun hu ↦ hne ⟨u, hu⟩
    rw [hfin_empty, Finset.sum_empty]

/-- Evaluating `vertexTransProb kind D v i j` (`1 ≤ i ≤ j < D`) at any out-neighbor `w ∈ S_1(v)`
that agrees with `deflectionCandidate kind D v i j` whenever `Γ_{i,j}^⋆(v) ≠ ∅`. -/
theorem vertexTransProb_eq_of_mem_walkLayer_one [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D)
    (hw : w ∈ walkLayer kind D v 1)
    (hw_cand : (interDistNeighbors kind D v i j).Nonempty →
      w = deflectionCandidate kind D v i j) :
    vertexTransProb kind D v i j =
      ((d : ℝ) - 1)⁻¹ *
        (((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)) *
        (1 - ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
          ((distLayerFinset kind D v i).card : ℝ)) := by
  have hcand := vertexTransProb_eq_candidate hd hcard hD v hi1 hij hj
  by_cases hne : (interDistNeighbors kind D v i j).Nonempty
  · rw [hcand.1 hne, ← hw_cand hne]
  · rw [hcand.2 hne]
    have hempty : distLayerFinset kind D v i ∩ distLayerFinset kind D w j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
      exact hne ⟨w, hw, z, hz⟩
    simp [hempty]

/-- **Equation `(cind-2)` (`main.tex` line 1397)**: For `2 ≤ d`, `1 ≤ D`, and `1 ≤ i < D`,
`vertexTransProb kind D v i D` equals the sum over `w ∈ Γ_{i,D}^+(v)` of
`(1 / (d - 1)) * (|S_i^⋆(v) ∩ S_D^⋆(w)| / |S_i^⋆(v)|) * (1 - |S_i^⋆(v) ∩ S_{i-1}^⋆(w)| /
|S_i^⋆(v)|)`. -/
theorem vertexTransProb_dim_eq_sum [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i < D) :
    vertexTransProb kind D v i D =
      ((d : ℝ) - 1)⁻¹ *
        ∑ w ∈ interWalkNeighborsFinset kind D v i D,
          (((distLayerFinset kind D v i ∩ distLayerFinset kind D w D).card : ℝ) /
            ((distLayerFinset kind D v i).card : ℝ)) *
          (1 - ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
            ((distLayerFinset kind D v i).card : ℝ)) := by
  have hsub : interWalkNeighborsFinset kind D v i D ⊆ walkLayerFinset kind D v 1 := by
    intro w hw
    exact mem_walkLayerFinset.mpr (mem_interWalkNeighborsFinset.mp hw).1
  have hzero_off : ∀ w ∈ walkLayerFinset kind D v 1,
      w ∉ interWalkNeighborsFinset kind D v i D →
        condEdgeTransProb kind D v w i D * deflectStepProb kind D v i w = 0 := by
    intro w hw hnot
    rw [mem_walkLayerFinset] at hw
    rw [mem_interWalkNeighborsFinset, mem_interWalkNeighbors] at hnot
    have hempty : distLayerFinset kind D v i ∩ distLayerFinset kind D w D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset,
        distLayer_eq_walkLayer_sdiff, distLayer_eq_walkLayer_sdiff] at hz
      exact hnot ⟨hw, z, hz.1.1, hz.2.1⟩
    rw [condEdgeTransProb_eq_card_div, hempty, Finset.card_empty, Nat.cast_zero, zero_div,
      zero_mul]
  rw [vertexTransProb_def, ← Finset.sum_subset hsub hzero_off, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw1 : w ∈ walkLayer kind D v 1 := (mem_interWalkNeighborsFinset.mp hw).1
  rw [condEdgeTransProb_eq_card_div, deflectStepProb_eq_one_sub hd hcard hD hi1 hi_lt.le hw1]
  ring

private lemma distLayerFinset_card_eq_real_poly {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i : ℕ} (hiD : i ≤ D) :
    ((distLayerFinset kind D v i).card : ℝ) =
      (d : ℝ) ^ i - ∑ l ∈ Finset.range i, (distLayerCoeff kind D v i l : ℝ) * (d : ℝ) ^ l := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (card_distLayerFinset_add_sum hcard hD v hiD)
  push_cast at h
  linarith

private lemma transFracP_eq_card_ratio [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjD : j ≤ D) :
    transFracP kind d D v w i j =
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) := by
  classical
  have hiD : i ≤ D := hij.trans hjD
  rw [transFracP_def, ← distLayerFinset_card_eq_real_poly hcard hD v hiD]
  by_cases hne_j : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty
  · have hk1 : transIndK kind D v w i j = 1 :=
      transIndK_eq_one_iff.mpr ⟨hw, hne_j⟩
    rw [hk1, Nat.cast_one, one_mul]
    congr 1
    by_cases hne_pred : ((networkDigraph kind α D).distLayer v i ∩
        (networkDigraph kind α D).distLayer w (i - 1)).Nonempty
    · have hcas1 := (distLayer_inter_card_cas1 hd hcard hD hw hi1 hij hjD hne_pred hne_j).2.2.2.1
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hcas1
      push_cast at hcast
      have hsum_eq :
          ∑ l ∈ Finset.range i, (transPolyCoeffP kind D v w i l : ℝ) * (d : ℝ) ^ l =
            ((distLayerCoeff kind D v i (i - 1) : ℝ) + 1) * (d : ℝ) ^ (i - 1) +
              ∑ l ∈ Finset.range (i - 1),
                ((distLayerCoeff kind D v i l - interPredCoeff kind D v w i l : ℕ) : ℝ) *
                  (d : ℝ) ^ l := by
        have hr : Finset.range i = insert (i - 1) (Finset.range (i - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hi1, Finset.range_add_one]
        rw [hr, Finset.sum_insert Finset.notMem_range_self]
        congr 1
        · simp [transPolyCoeffP, hne_pred]
        · refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.mem_range] at hl
          have hne_l : l ≠ i - 1 := by omega
          simp [transPolyCoeffP, hne_pred, hne_l]
      linarith
    · have hempty_pred : (networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w (i - 1) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hne_pred
      have hne_self := distLayer_inter_self_nonempty_of_inter_pred_empty hd hcard hD hw hi1 hiD
        hempty_pred
      have hj_eq : j = i := distLayer_inter_unique_ge hD v w hij (le_refl i) hjD hiD hne_j hne_self
      subst hj_eq
      have hcas2 := (distLayer_inter_card_cas2 hd hcard hD hw hi1 hiD hempty_pred).2.2.1
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hcas2
      push_cast at hcast
      have hsum_eq :
          ∑ l ∈ Finset.range j, (transPolyCoeffP kind D v w j l : ℝ) * (d : ℝ) ^ l =
            ∑ l ∈ Finset.range j, (distLayerCoeff kind D v j l : ℝ) * (d : ℝ) ^ l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [transPolyCoeffP, hne_pred]
      linarith
  · have hk0 : transIndK kind D v w i j = 0 := by simp [transIndK, hne_j]
    have hf_empty : distLayerFinset kind D v i ∩ distLayerFinset kind D w j = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
      exact hne_j ⟨z, hz⟩
    simp [hk0, hf_empty]

private lemma transFracQ_eq_card_ratio_of_nonempty_ge [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    {v w : NetworkVertex kind α D} (hw : w ∈ walkLayer kind D v 1)
    {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hjD : j ≤ D)
    (hne_j : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w j).Nonempty) :
    transFracQ kind d D v w i =
      ((distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1)).card : ℝ) /
        ((distLayerFinset kind D v i).card : ℝ) := by
  classical
  have hiD : i ≤ D := hij.trans hjD
  rw [transFracQ_def, ← distLayerFinset_card_eq_real_poly hcard hD v hiD]
  by_cases hne_pred : ((networkDigraph kind α D).distLayer v i ∩
      (networkDigraph kind α D).distLayer w (i - 1)).Nonempty
  · have hkap1 : transIndKappa kind D v w i = 1 :=
      transIndKappa_eq_one_iff.mpr hne_pred
    rw [hkap1, Nat.cast_one, one_mul]
    congr 1
    have hcas1 := (distLayer_inter_card_cas1 hd hcard hD hw hi1 hij hjD hne_pred hne_j).2.2.1.1
    have hcast := congrArg (Nat.cast : ℕ → ℝ) hcas1
    push_cast at hcast
    linarith
  · have hkap0 : transIndKappa kind D v w i = 0 := by simp [transIndKappa, hne_pred]
    have hf_empty : distLayerFinset kind D v i ∩ distLayerFinset kind D w (i - 1) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
      exact hne_pred ⟨z, hz⟩
    simp [hkap0, hf_empty]

private def networkDigraphMapEquivIso (kind : NetworkKind) {α β : Type*} (e : α ≃ β) (D : ℕ) :
    (networkDigraph kind α D).Iso (networkDigraph kind β D) :=
  match kind with
  | .deBruijn =>
      { toEquiv := NetworkVertex.mapEquiv e .deBruijn D
        map_rel_iff' := by
          intro (u : DeBruijnVertex α D) (v : DeBruijnVertex α D)
          constructor
          · rintro ⟨x, a, b, hu, hv⟩
            have hu' : u.val.map e = a :: x := hu
            have hv' : v.val.map e = x ++ [b] := hv
            refine ⟨x.map e.symm, e.symm a, e.symm b, ?_, ?_⟩
            · simpa using congrArg (List.map e.symm) hu'
            · simpa using congrArg (List.map e.symm) hv'
          · rintro ⟨x, a, b, hu, hv⟩
            refine ⟨x.map e, e a, e b, ?_, ?_⟩
            · change u.val.map e = e a :: x.map e
              simpa using congrArg (List.map e) hu
            · change v.val.map e = x.map e ++ [e b]
              simpa using congrArg (List.map e) hv }
  | .kautz => Digraph.kautzDigraphMapEquivIso e D

private lemma networkDigraphMapEquivIso_apply (kind : NetworkKind) {α β : Type*} (e : α ≃ β)
    (D : ℕ) (u : NetworkVertex kind α D) :
    networkDigraphMapEquivIso kind e D u = NetworkVertex.mapEquiv e kind D u := by
  cases kind <;> rfl

omit [Fintype α] in
lemma mem_distLayer_mapEquiv_gen {β : Type*} (e : α ≃ β)
    (v u : NetworkVertex kind α D) (i : ℕ) :
    NetworkVertex.mapEquiv e kind D u ∈
        (networkDigraph kind β D).distLayer (NetworkVertex.mapEquiv e kind D v) i ↔
      u ∈ (networkDigraph kind α D).distLayer v i := by
  simp only [Digraph.mem_distLayer_iff, ← networkDigraphMapEquivIso_apply,
    (networkDigraphMapEquivIso kind e D).edist_eq]

omit [Fintype α] in
lemma mem_walkLayer_one_mapEquiv_gen {β : Type*} (e : α ≃ β)
    (v w : NetworkVertex kind α D) :
    NetworkVertex.mapEquiv e kind D w ∈
        walkLayer kind D (NetworkVertex.mapEquiv e kind D v) 1 ↔
      w ∈ walkLayer kind D v 1 := by
  simp only [walkLayer_one, Digraph.mem_outNeighborSet_iff, ← networkDigraphMapEquivIso_apply,
    (networkDigraphMapEquivIso kind e D).map_rel_iff]

lemma card_distLayerFinset_mapEquiv_gen {β : Type*} [Fintype β] (e : α ≃ β)
    (v : NetworkVertex kind α D) (i : ℕ) :
    (distLayerFinset kind D (NetworkVertex.mapEquiv e kind D v) i).card =
      (distLayerFinset kind D v i).card := by
  classical
  refine Finset.card_bij (fun z _ ↦ NetworkVertex.mapEquiv e.symm kind D z) ?_ ?_ ?_
  · intro z hz
    rw [mem_distLayerFinset] at hz ⊢
    have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D z) = z := by
      apply NetworkVertex.ext; simp
    rw [← mem_distLayer_mapEquiv_gen e, heq]; exact hz
  · intro z₁ _ z₂ _ h
    exact (NetworkVertex.mapEquiv e.symm kind D).injective h
  · intro z hz
    refine ⟨NetworkVertex.mapEquiv e kind D z, ?_, by apply NetworkVertex.ext; simp⟩
    rw [mem_distLayerFinset] at hz ⊢
    exact (mem_distLayer_mapEquiv_gen e v z i).mpr hz

private lemma card_distLayerFinset_inter_mapEquiv_gen {β : Type*} [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (v w : NetworkVertex kind α D) (i j : ℕ) :
    (distLayerFinset kind D (NetworkVertex.mapEquiv e kind D v) i ∩
        distLayerFinset kind D (NetworkVertex.mapEquiv e kind D w) j).card =
      (distLayerFinset kind D v i ∩ distLayerFinset kind D w j).card := by
  classical
  refine Finset.card_bij (fun z _ ↦ NetworkVertex.mapEquiv e.symm kind D z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
    have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D z) = z := by
      apply NetworkVertex.ext; simp
    rw [← heq] at hz
    exact ⟨(mem_distLayer_mapEquiv_gen e v _ i).mp hz.1,
      (mem_distLayer_mapEquiv_gen e w _ j).mp hz.2⟩
  · intro z₁ _ z₂ _ h
    exact (NetworkVertex.mapEquiv e.symm kind D).injective h
  · intro z hz
    simp only [Finset.mem_inter, mem_distLayerFinset] at hz ⊢
    exact ⟨NetworkVertex.mapEquiv e kind D z,
      ⟨(mem_distLayer_mapEquiv_gen e v z i).mpr hz.1,
        (mem_distLayer_mapEquiv_gen e w z j).mpr hz.2⟩,
      by apply NetworkVertex.ext; simp⟩

omit [Fintype α] in
private lemma nextHop_mapEquiv_gen {β : Type*} (e : α ≃ β) (hD : 1 ≤ D)
    (v z : NetworkVertex kind α D) :
    nextHop kind D (NetworkVertex.mapEquiv e kind D v) (NetworkVertex.mapEquiv e kind D z) =
      NetworkVertex.mapEquiv e kind D (nextHop kind D v z) := by
  by_cases hvz : v = z
  · subst hvz
    have hself_α : nextHop kind D v v = v := by
      have h0 : (networkDigraph kind α D).dist v v = 0 := Digraph.dist_self _ _
      have hp0 : TauCeti.ArrowWalk.nil v = shortestWalk kind D v v :=
        eq_shortestWalk_of_length_eq_dist hD (TauCeti.ArrowWalk.nil v) h0.symm
      rw [nextHop_def, ← hp0]; rfl
    have hself_β : nextHop kind D (NetworkVertex.mapEquiv e kind D v)
        (NetworkVertex.mapEquiv e kind D v) = NetworkVertex.mapEquiv e kind D v := by
      have h0 : (networkDigraph kind β D).dist (NetworkVertex.mapEquiv e kind D v)
          (NetworkVertex.mapEquiv e kind D v) = 0 := Digraph.dist_self _ _
      have hp0 : TauCeti.ArrowWalk.nil (NetworkVertex.mapEquiv e kind D v) =
          shortestWalk kind D (NetworkVertex.mapEquiv e kind D v)
            (NetworkVertex.mapEquiv e kind D v) :=
        eq_shortestWalk_of_length_eq_dist hD _ h0.symm
      rw [nextHop_def, ← hp0]; rfl
    rw [hself_α, hself_β]
  · have hsc := isStronglyConnected_networkDigraph kind α D
    let i := (networkDigraph kind α D).dist v z
    have hi1 : 1 ≤ i := by
      by_contra h0
      exact hvz (hsc.dist_eq_zero_iff.mp (by omega))
    have hz : z ∈ (networkDigraph kind α D).distLayer v i := (hsc.mem_distLayer_iff_dist).mpr rfl
    obtain ⟨hw1, hzw⟩ := nextHop_mem_walkLayer_one_and_distLayer_pred hD hi1 hz
    have hz' := (mem_distLayer_mapEquiv_gen e v z i).mpr hz
    have hw1' := (mem_walkLayer_one_mapEquiv_gen e v _).mpr hw1
    have hzw' := (mem_distLayer_mapEquiv_gen e _ z (i - 1)).mpr hzw
    exact ((eq_nextHop_iff_mem_distLayer_pred hD hi1 hw1' hz').mpr hzw').symm

omit [Fintype α] in
lemma condDeflectStepProb_mapEquiv_gen [Finite α] {β : Type*} [Finite β] (e : α ≃ β)
    (v z w : NetworkVertex kind α D) :
    condDeflectStepProb kind D (NetworkVertex.mapEquiv e kind D v)
        (NetworkVertex.mapEquiv e kind D z) (NetworkVertex.mapEquiv e kind D w) =
      condDeflectStepProb kind D v z w := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · have hsing_β : ∀ x y : NetworkVertex kind β 0, x = y := fun x y ↦
      NetworkVertex.ext ((List.eq_nil_of_length_eq_zero x.length_seq).trans
        (List.eq_nil_of_length_eq_zero y.length_seq).symm)
    have hsing_α : ∀ x y : NetworkVertex kind α 0, x = y := fun x y ↦
      NetworkVertex.ext ((List.eq_nil_of_length_eq_zero x.length_seq).trans
        (List.eq_nil_of_length_eq_zero y.length_seq).symm)
    have hempty_β : walkLayer kind 0 (NetworkVertex.mapEquiv e kind 0 v) 1 \
        {nextHop kind 0 (NetworkVertex.mapEquiv e kind 0 v)
          (NetworkVertex.mapEquiv e kind 0 z)} = ∅ := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro _; exact hsing_β u _
    have hempty_α : walkLayer kind 0 v 1 \ {nextHop kind 0 v z} = ∅ := by
      ext u
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and,
        not_not]
      intro _; exact hsing_α u _
    rw [condDeflectStepProb_def, condDeflectStepProb_def, hempty_β, hempty_α]
    simp
  · have hnh_eq := nextHop_mapEquiv_gen e hD v z
    let mβ : MeasurableSpace (NetworkVertex kind β D) := ⊤
    let mα : MeasurableSpace (NetworkVertex kind α D) := ⊤
    let s₁ := (walkLayerFinset kind D (NetworkVertex.mapEquiv e kind D v) 1).erase
      (nextHop kind D (NetworkVertex.mapEquiv e kind D v) (NetworkVertex.mapEquiv e kind D z))
    let s₂ := (walkLayerFinset kind D v 1).erase (nextHop kind D v z)
    have hs1 : (s₁ : Set (NetworkVertex kind β D)) =
        walkLayer kind D (NetworkVertex.mapEquiv e kind D v) 1 \
          {nextHop kind D (NetworkVertex.mapEquiv e kind D v)
            (NetworkVertex.mapEquiv e kind D z)} := by
      ext u; simp [s₁]
    have hs2 : (s₂ : Set (NetworkVertex kind α D)) =
        walkLayer kind D v 1 \ {nextHop kind D v z} := by
      ext u; simp [s₂]
    have hsing1 : (({NetworkVertex.mapEquiv e kind D w} :
        Finset (NetworkVertex kind β D)) : Set (NetworkVertex kind β D)) =
        {NetworkVertex.mapEquiv e kind D w} := by simp
    have hsing2 : (({w} : Finset (NetworkVertex kind α D)) :
        Set (NetworkVertex kind α D)) = {w} := by simp
    rw [condDeflectStepProb_def, condDeflectStepProb_def, ← hs1, ← hs2, ← hsing1, ← hsing2,
      @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) mβ _ _ trivial trivial,
      @ProbabilityTheory.uniformOn_apply_finset' _ (inferInstance) mα _ _ trivial trivial]
    have hs_card : s₁.card = s₂.card := by
      refine Finset.card_bij (fun x _ ↦ NetworkVertex.mapEquiv e.symm kind D x) ?_ ?_ ?_
      · intro x hx
        simp only [s₁, s₂, Finset.mem_erase, mem_walkLayerFinset, hnh_eq] at hx ⊢
        refine ⟨fun h ↦ hx.1 ?_, ?_⟩
        · rw [← h]; apply NetworkVertex.ext; simp
        · have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D x) =
              x := by apply NetworkVertex.ext; simp
          rw [← mem_walkLayer_one_mapEquiv_gen e, heq]; exact hx.2
      · intro x₁ _ x₂ _ h
        exact (NetworkVertex.mapEquiv e.symm kind D).injective h
      · intro x hx
        simp only [s₂, Finset.mem_erase, mem_walkLayerFinset] at hx
        refine ⟨NetworkVertex.mapEquiv e kind D x, ?_, by apply NetworkVertex.ext; simp⟩
        simp only [s₁, Finset.mem_erase, mem_walkLayerFinset, hnh_eq]
        exact ⟨(NetworkVertex.mapEquiv e kind D).injective.ne hx.1,
          (mem_walkLayer_one_mapEquiv_gen e v x).mpr hx.2⟩
    have hinter_card : (s₁ ∩ {NetworkVertex.mapEquiv e kind D w}).card = (s₂ ∩ {w}).card := by
      by_cases hm : w ∈ s₂
      · have hm' : NetworkVertex.mapEquiv e kind D w ∈ s₁ := by
          simp only [s₁, s₂, Finset.mem_erase, mem_walkLayerFinset, hnh_eq] at hm ⊢
          exact ⟨(NetworkVertex.mapEquiv e kind D).injective.ne hm.1,
            (mem_walkLayer_one_mapEquiv_gen e v w).mpr hm.2⟩
        simp [Finset.inter_singleton_of_mem hm, Finset.inter_singleton_of_mem hm']
      · have hm' : NetworkVertex.mapEquiv e kind D w ∉ s₁ := by
          intro h1; apply hm
          simp only [s₁, s₂, Finset.mem_erase, mem_walkLayerFinset, hnh_eq] at h1 ⊢
          exact ⟨fun h ↦ h1.1 (congrArg _ h), (mem_walkLayer_one_mapEquiv_gen e v w).mp h1.2⟩
        simp [Finset.inter_singleton_of_notMem hm, Finset.inter_singleton_of_notMem hm']
    rw [hs_card, hinter_card]

lemma vertexTransProb_mapEquiv_gen {β : Type*} [Fintype β] (e : α ≃ β)
    (v : NetworkVertex kind α D) (i j : ℕ) :
    vertexTransProb kind D (NetworkVertex.mapEquiv e kind D v) i j =
      vertexTransProb kind D v i j := by
  classical
  have hstep : ∀ w, deflectStepProb kind D (NetworkVertex.mapEquiv e kind D v) i
        (NetworkVertex.mapEquiv e kind D w) =
      deflectStepProb kind D v i w := by
    intro w
    rw [deflectStepProb_def, deflectStepProb_def]
    refine Finset.sum_bij (fun z _ ↦ NetworkVertex.mapEquiv e.symm kind D z) ?_ ?_ ?_ ?_
    · intro z hz
      rw [mem_distLayerFinset] at hz ⊢
      have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D z) = z := by
        apply NetworkVertex.ext; simp
      rw [← mem_distLayer_mapEquiv_gen e, heq]; exact hz
    · intro z₁ _ z₂ _ h; exact (NetworkVertex.mapEquiv e.symm kind D).injective h
    · intro z hz
      refine ⟨NetworkVertex.mapEquiv e kind D z, ?_, by apply NetworkVertex.ext; simp⟩
      rw [mem_distLayerFinset] at hz ⊢
      exact (mem_distLayer_mapEquiv_gen e v z i).mpr hz
    · intro z hz
      have hz_eq : z = NetworkVertex.mapEquiv e kind D
          (NetworkVertex.mapEquiv e.symm kind D z) := by
        apply NetworkVertex.ext; simp
      have hz_orig : NetworkVertex.mapEquiv e.symm kind D z ∈
          (networkDigraph kind α D).distLayer v i := by
        rw [← mem_distLayer_mapEquiv_gen e, ← hz_eq]
        exact mem_distLayerFinset.mp hz
      congr 1
      · conv_lhs => rw [hz_eq]
        exact condDeflectStepProb_mapEquiv_gen e v (NetworkVertex.mapEquiv e.symm kind D z) w
      · rw [condDestProb_of_mem (mem_distLayerFinset.mp hz), condDestProb_of_mem hz_orig,
          card_distLayerFinset_mapEquiv_gen]
  rw [vertexTransProb_def, vertexTransProb_def]
  refine Finset.sum_bij (fun w _ ↦ NetworkVertex.mapEquiv e.symm kind D w) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_walkLayerFinset] at hw ⊢
    have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D w) = w := by
      apply NetworkVertex.ext; simp
    rw [← mem_walkLayer_one_mapEquiv_gen e, heq]; exact hw
  · intro w₁ _ w₂ _ h; exact (NetworkVertex.mapEquiv e.symm kind D).injective h
  · intro w hw
    refine ⟨NetworkVertex.mapEquiv e kind D w, ?_, by apply NetworkVertex.ext; simp⟩
    rw [mem_walkLayerFinset] at hw ⊢
    exact (mem_walkLayer_one_mapEquiv_gen e v w).mpr hw
  · intro w _
    have heq : NetworkVertex.mapEquiv e kind D (NetworkVertex.mapEquiv e.symm kind D w) = w := by
      apply NetworkVertex.ext; simp
    conv_lhs => rw [← heq]
    rw [condEdgeTransProb_eq_card_div, condEdgeTransProb_eq_card_div,
      card_distLayerFinset_inter_mapEquiv_gen, card_distLayerFinset_mapEquiv_gen, hstep]

/-- Alphabet permutations preserve `vertexTransProb`. -/
lemma vertexTransProb_mapEquiv (σ : Equiv.Perm α) (v : NetworkVertex kind α D) (i j : ℕ) :
    vertexTransProb kind D (NetworkVertex.mapEquiv σ kind D v) i j =
      vertexTransProb kind D v i j :=
  vertexTransProb_mapEquiv_gen σ v i j

end TheoremPIjAndPID

/-- Alphabet bijections preserve `transProb`. -/
theorem transProb_eq_of_equiv (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (D i j : ℕ) : transProb kind α D i j = transProb kind β D i j := by
  rw [transProb_def, transProb_def, Fintype.card_congr (NetworkVertex.mapEquiv e kind D)]
  congr 1
  rw [← (NetworkVertex.mapEquiv e kind D).sum_comp (fun u ↦ vertexTransProb kind D u i j)]
  exact Finset.sum_congr rfl fun v _ ↦ (vertexTransProb_mapEquiv_gen e v i j).symm

/-- Two finite alphabets of the same cardinality have identical `transProb`. -/
theorem transProb_eq_of_card_eq (kind : NetworkKind) {α β : Type*} [Fintype α] [Fintype β]
    (h : Fintype.card α = Fintype.card β) (D i j : ℕ) :
    transProb kind α D i j = transProb kind β D i j :=
  transProb_eq_of_equiv kind (Fintype.equivOfCardEq h) D i j

section TheoremPIjAndPIDClasses

variable {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}

/-- **Theorem `p_ij` (`main.tex` lines 443–458, proof lines 1308–1377)**: For `2 ≤ d`,
`Fintype.card α = alphabetCard kind d`, `1 ≤ i ≤ j < D`, and any choice of representatives
`rep C ∈ C` across `C ∈ vertexClassesFinset kind α D`, the transition probability `P_t(i, j)`
equals `(1 / ((d - 1) |V|)) ∑_C |C| * p^{(C,i,j)} * (1 - q^{(C,i,j)})`, where
`w_C = deflectionCandidate kind D (rep C) i j` and all polynomial coefficients satisfy the stated
`{0, 1}` / `{0, 1, 2}` bounds. -/
theorem transProb_eq_sum_classes {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) {i j : ℕ}
    (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D)
    (rep : Finset (NetworkVertex kind α D) → NetworkVertex kind α D)
    (hrep : ∀ C ∈ vertexClassesFinset kind α D, rep C ∈ C) :
    let wRep := fun C ↦ deflectionCandidate kind D (rep C) i j
    transProb kind α D i j =
      (((d : ℝ) - 1) * (Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
        ∑ C ∈ vertexClassesFinset kind α D,
          (C.card : ℝ) * transFracP kind d D (rep C) (wRep C) i j *
            (1 - transFracQ kind d D (rep C) (wRep C) i) ∧
      (∀ C ∈ vertexClassesFinset kind α D,
        transIndK kind D (rep C) (wRep C) i j ∈ ({0, 1} : Set ℕ) ∧
        transIndKappa kind D (rep C) (wRep C) i ∈ ({0, 1} : Set ℕ) ∧
        transPolyCoeffP kind D (rep C) (wRep C) i (i - 1) ∈ ({0, 1, 2} : Set ℕ) ∧
        distLayerCoeff kind D (rep C) i (i - 1) ∈ ({0, 1} : Set ℕ) ∧
        ∀ l, l + 1 < i →
          transPolyCoeffP kind D (rep C) (wRep C) i l ∈ ({0, 1} : Set ℕ) ∧
          distLayerCoeff kind D (rep C) i l ∈ ({0, 1} : Set ℕ) ∧
          interPredCoeff kind D (rep C) (wRep C) i l ∈ ({0, 1} : Set ℕ)) := by
  classical
  have hD : 1 ≤ D := by omega
  intro wRep
  refine ⟨?_, fun C _ ↦ ?_⟩
  · rw [transProb_def, ← sum_vertexClassesFinset_eq_univ (fun v ↦ vertexTransProb kind D v i j)]
    have hclass : ∀ C ∈ vertexClassesFinset kind α D,
        (∑ v ∈ C, vertexTransProb kind D v i j) =
          ((d : ℝ) - 1)⁻¹ *
            ((C.card : ℝ) * transFracP kind d D (rep C) (wRep C) i j *
              (1 - transFracQ kind d D (rep C) (wRep C) i)) := by
      intro C hC
      have hconst : ∀ v ∈ C, vertexTransProb kind D v i j = vertexTransProb kind D (rep C) i j := by
        intro v hv
        obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
        have heqv := equivalence_vertexPermEquiv kind α D
        obtain ⟨σ, hσ⟩ := heqv.trans (heqv.symm (mem_vertexClass.mp (hrep _ hC)))
          (mem_vertexClass.mp hv)
        rw [← hσ, vertexTransProb_mapEquiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcand := vertexTransProb_eq_candidate hd hcard hD (rep C) hi1 hij hj
      by_cases hne : (interDistNeighbors kind D (rep C) i j).Nonempty
      · rw [hcand.1 hne]
        have hne_w : (interWalkNeighbors kind D (rep C) i j).Nonempty :=
          let ⟨w, hw⟩ := hne; ⟨w, interDistNeighbors_subset_interWalkNeighbors hw⟩
        have hw_mem : wRep C ∈ walkLayer kind D (rep C) 1 :=
          (deflectionCandidate_mem_of_nonempty hne_w).1
        have hsing : interDistNeighbors kind D (rep C) i j = {wRep C} := by
          obtain ⟨_, heq1, _⟩ := (interDistNeighbors_nonempty_iff hd hcard hD (rep C) hij hj).2.mp
            hne
          rw [heq1, interWalkNeighbors_eq_singleton_deflectionCandidate hd hcard hD hij hj hne_w]
        have hne_j : ((networkDigraph kind α D).distLayer (rep C) i ∩
            (networkDigraph kind α D).distLayer (wRep C) j).Nonempty := by
          have hm : wRep C ∈ interDistNeighbors kind D (rep C) i j := by simp [hsing]
          exact hm.2
        rw [transFracP_eq_card_ratio hd hcard hD hw_mem hi1 hij hj.le,
          transFracQ_eq_card_ratio_of_nonempty_ge hd hcard hD hw_mem hi1 hij hj.le hne_j]
        ring
      · rw [hcand.2 hne, mul_zero]
        have hk0 : transIndK kind D (rep C) (wRep C) i j = 0 := by
          simp only [transIndK, ite_eq_right_iff]
          intro hbad
          exact False.elim (hne ⟨wRep C, hbad⟩)
        rw [transFracP_def, hk0, Nat.cast_zero, zero_mul]
        ring
    rw [Finset.sum_congr rfl hclass, ← Finset.mul_sum, mul_inv]
    ring
  · have hpb := transPolyCoeffP_bounds (rep C) (wRep C) hi1
    refine ⟨transIndK_mem_zero_one _ _ _ _, transIndKappa_mem_zero_one _ _ _, hpb.1,
      by simpa using distLayerCoeff_mem_zero_one (rep C) i (i - 1), fun l hl ↦
      ⟨hpb.2 l hl, by simpa using distLayerCoeff_mem_zero_one (rep C) i l,
        by simpa using interPredCoeff_mem_zero_one (rep C) (wRep C) i l⟩⟩

/-- **Remark after `Theorem p_ij` (`main.tex` lines 460–469)**: Alphabet permutations preserve
all coefficients `k`, `κ`, `a_l`, `b_l`, `α_l` (hence they are independent of the representative
chosen in an equivalence class `V_r`), and when `Γ_{i,j}^+(v) ≠ ∅`, `w_v` has sequence
`v_2 ⋯ v_D v_{i+(D-j)}`, `k = 1` iff `S_i^⋆(v) ∩ S_j^⋆(w_v) ≠ ∅` (characterized via statement (2)
of `Proposition v2-second` / `v2-second-cas 2`), and `κ = 1` iff `S_i^⋆(v) ∩ S_{i-1}^⋆(w_v) ≠ ∅`
(characterized via statement (3)). -/
theorem transProb_remark_coeffs {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j) (hj : j < D)
    (σ : Equiv.Perm α) :
    let v' := NetworkVertex.mapEquiv σ kind D v
    let w := deflectionCandidate kind D v i j
    let w' := deflectionCandidate kind D v' i j
    ((interWalkNeighbors kind D v i j).Nonempty →
      w.seq = v.seq.drop 1 ++ [v.seq[i + (D - j) - 1]'(by rw [v.length_seq]; omega)] ∧
      (transIndK kind D v w i j = 1 ↔
        ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w j).Nonempty) ∧
      (transIndK kind D v w i j = 1 ↔
        ∀ t, i ≤ t → t < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w t j)) ∧
      (transIndKappa kind D v w i = 1 ↔
        ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w (i - 1)).Nonempty) ∧
      (transIndKappa kind D v w i = 1 ↔
        ¬ (kind = .deBruijn ∧
          (∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
            v.seq[m]'(by rw [v.length_seq]; exact hm2) =
              v.seq[D - 1]'(by rw [v.length_seq]; omega)) ∧
          w.seq[D - 1]'(by rw [w.length_seq]; omega) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega)))) ∧
    transIndK kind D v' w' i j = transIndK kind D v w i j ∧
    (∀ l, distLayerCoeff kind D v' i l = distLayerCoeff kind D v i l) ∧
    ((interWalkNeighbors kind D v i j).Nonempty →
      transIndKappa kind D v' w' i = transIndKappa kind D v w i ∧
      (∀ l, l + 1 < i → interPredCoeff kind D v' w' i l = interPredCoeff kind D v w i l) ∧
      (∀ l, l < i → transPolyCoeffP kind D v' w' i l = transPolyCoeffP kind D v w i l)) := by
  classical
  intro v' w w'
  have hmin_map : ∀ l, (minimalWalkLayer kind D v' l i).Nonempty ↔
      (minimalWalkLayer kind D v l i).Nonempty := by
    intro l
    have hsub_map : ∀ a b, walkLayer kind D v' a ⊆ walkLayer kind D v' b ↔
        walkLayer kind D v a ⊆ walkLayer kind D v b := by
      intro a b
      constructor
      · intro h u hu
        exact (mem_walkLayer_mapEquiv σ v u b).mp (h ((mem_walkLayer_mapEquiv σ v u a).mpr hu))
      · intro h u hu
        have heq : NetworkVertex.mapEquiv σ kind D
            (NetworkVertex.mapEquiv σ.symm kind D u) = u := by
          apply NetworkVertex.ext; simp
        rw [← heq] at hu ⊢
        exact (mem_walkLayer_mapEquiv σ v _ b).mpr (h ((mem_walkLayer_mapEquiv σ v _ a).mp hu))
    constructor
    · rintro ⟨u, hli, hiD, hu, hsub, hmin⟩
      have hu' : NetworkVertex.mapEquiv σ.symm kind D u ∈ walkLayer kind D v l := by
        have heq : NetworkVertex.mapEquiv σ kind D
            (NetworkVertex.mapEquiv σ.symm kind D u) = u := by
          apply NetworkVertex.ext; simp
        rw [← heq] at hu
        exact (mem_walkLayer_mapEquiv σ v _ l).mp hu
      exact ⟨_, hli, hiD, hu', (hsub_map l i).mp hsub,
        fun m h1 h2 hm ↦ mt (hsub_map l m).mpr (hmin m h1 h2 ((hsub_map m i).mpr hm))⟩
    · rintro ⟨u, hli, hiD, hu, hsub, hmin⟩
      exact ⟨NetworkVertex.mapEquiv σ kind D u, hli, hiD, (mem_walkLayer_mapEquiv σ v u l).mpr hu,
        (hsub_map l i).mpr hsub,
        fun m h1 h2 hm ↦ mt (hsub_map l m).mp (hmin m h1 h2 ((hsub_map m i).mp hm))⟩
  have hcoeff_a : ∀ l, distLayerCoeff kind D v' i l = distLayerCoeff kind D v i l := by
    intro l
    rcases distLayerCoeff_mem_zero_one v' i l with h0 | h1 <;>
      rcases distLayerCoeff_mem_zero_one v i l with h0' | h1'
    · rw [h0, h0']
    · exfalso
      have hne := (hmin_map l).mpr (distLayerCoeff_eq_one_iff.mp h1')
      have := distLayerCoeff_eq_one_iff.mpr hne
      omega
    · exfalso
      have hne := (hmin_map l).mp (distLayerCoeff_eq_one_iff.mp h1)
      have := distLayerCoeff_eq_one_iff.mpr hne
      omega
    · rw [h1, h1']
  have hinter_map : ∀ (u : NetworkVertex kind α D) (r : ℕ),
      ((networkDigraph kind α D).distLayer v' i ∩
          (networkDigraph kind α D).distLayer (NetworkVertex.mapEquiv σ kind D u) r).Nonempty ↔
        ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer u r).Nonempty := by
    intro u r
    constructor
    · rintro ⟨z, hzv, hzu⟩
      have heq : NetworkVertex.mapEquiv σ kind D
          (NetworkVertex.mapEquiv σ.symm kind D z) = z := by
        apply NetworkVertex.ext; simp
      rw [← heq] at hzv hzu
      exact ⟨_, (mem_distLayer_mapEquiv σ v _ i).mp hzv, (mem_distLayer_mapEquiv σ u _ r).mp hzu⟩
    · rintro ⟨z, hzv, hzu⟩
      exact ⟨NetworkVertex.mapEquiv σ kind D z,
        (mem_distLayer_mapEquiv σ v z i).mpr hzv, (mem_distLayer_mapEquiv σ u z r).mpr hzu⟩
  refine ⟨fun hne ↦ ?_, ?_, hcoeff_a, fun hne ↦ ?_⟩
  · have hw_mem : w ∈ interWalkNeighbors kind D v i j := deflectionCandidate_mem_of_nonempty hne
    have hw1 : w ∈ walkLayer kind D v 1 := hw_mem.1
    have hnw : (walkLayer kind D v i ∩ walkLayer kind D w j).Nonempty := hw_mem.2
    have hi_lt : i < D := lt_of_le_of_lt hij hj
    have hk_dist : transIndK kind D v w i j = 1 ↔
        ((networkDigraph kind α D).distLayer v i ∩
          (networkDigraph kind α D).distLayer w j).Nonempty := by
      rw [transIndK_eq_one_iff, mem_interDistNeighbors]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hw1, h⟩⟩
    have hk_nsub : transIndK kind D v w i j = 1 ↔
        ∀ t, i ≤ t → t < j → ¬ (walkLayer kind D v i ⊆ minimalWalkLayer kind D w t j) := by
      rw [hk_dist]
      rcases lt_or_eq_of_le hd with hd3 | rfl
      · rw [distLayer_inter_nonempty_iff_of_three_le hd3 hcard hD hw1 hij hi_lt hj.le]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hnw, h⟩⟩
      · rw [distLayer_inter_nonempty_iff_of_two hcard hD hw1 hi1 hij hi_lt hj.le]
        exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨hnw, h, Or.inl hj⟩⟩
    have hkap_crit : transIndKappa kind D v w i = 1 ↔
        ¬ (kind = .deBruijn ∧
          (∀ m, i - 1 ≤ m → ∀ (hm2 : m < D),
            v.seq[m]'(by rw [v.length_seq]; exact hm2) =
              v.seq[D - 1]'(by rw [v.length_seq]; omega)) ∧
          w.seq[D - 1]'(by rw [w.length_seq]; omega) =
            v.seq[D - 1]'(by rw [v.length_seq]; omega)) := by
      rw [transIndKappa_eq_one_iff, Set.nonempty_iff_ne_empty, ne_eq,
        distLayer_inter_pred_eq_empty_iff hd hcard hD hw1 hi1 hi_lt.le]
    exact ⟨deflectionCandidate_seq_of_nonempty hd hcard hD hij hj hne, hk_dist, hk_nsub,
      transIndKappa_eq_one_iff, hkap_crit⟩
  · by_cases hne : (interWalkNeighbors kind D v i j).Nonempty
    · have hw' : w' = NetworkVertex.mapEquiv σ kind D w :=
        deflectionCandidate_mapEquiv hd hcard hD σ v hij hj hne
      have hw1_iff : NetworkVertex.mapEquiv σ kind D w ∈ walkLayer kind D v' 1 ↔
          w ∈ walkLayer kind D v 1 := mem_walkLayer_mapEquiv σ v w 1
      simp only [transIndK, hw', hw1_iff, hinter_map]
    · have hne' : ¬ (interWalkNeighbors kind D v' i j).Nonempty :=
        fun h ↦ hne ((interWalkNeighbors_nonempty_mapEquiv σ v i j).mp h)
      have h0 : transIndK kind D v w i j = 0 := by
        simp only [transIndK, ite_eq_right_iff]
        intro hbad
        exact False.elim (hne ⟨w, interDistNeighbors_subset_interWalkNeighbors hbad⟩)
      have h0' : transIndK kind D v' w' i j = 0 := by
        simp only [transIndK, ite_eq_right_iff]
        intro hbad
        exact False.elim (hne' ⟨w', interDistNeighbors_subset_interWalkNeighbors hbad⟩)
      rw [h0, h0']
  · have hw' : w' = NetworkVertex.mapEquiv σ kind D w :=
      deflectionCandidate_mapEquiv hd hcard hD σ v hij hj hne
    have hkap : transIndKappa kind D v' w' i = transIndKappa kind D v w i := by
      simp only [transIndKappa, hw', hinter_map]
    have hiD : i ≤ D := by omega
    have hb : ∀ l, l + 1 < i →
        interPredCoeff kind D v' w' i l = interPredCoeff kind D v w i l := by
      intro l hl
      have hiff1 := interPredCoeff_eq_one_iff hD v' w' hiD hl
      have hiff2 := interPredCoeff_eq_one_iff hD v w hiD hl
      have hseq_iff :
          v'.seq[D - i + l]'(by rw [v'.length_seq]; omega) =
            w'.seq[D - 1]'(by rw [w'.length_seq]; omega) ↔
          v.seq[D - i + l]'(by rw [v.length_seq]; omega) =
            w.seq[D - 1]'(by rw [w.length_seq]; omega) := by
        simp only [v', hw', NetworkVertex.seq_mapEquiv, List.getElem_map, σ.injective.eq_iff]
      rcases interPredCoeff_mem_zero_one v' w' i l with h0 | h1 <;>
        rcases interPredCoeff_mem_zero_one v w i l with h0' | h1'
      · rw [h0, h0']
      · exfalso
        have ⟨ha, hs⟩ := hiff2.mp h1'
        have := hiff1.mpr ⟨(hcoeff_a l).trans ha, hseq_iff.mpr hs⟩
        omega
      · exfalso
        have ⟨ha, hs⟩ := hiff1.mp h1
        have := hiff2.mpr ⟨(hcoeff_a l).symm.trans ha, hseq_iff.mp hs⟩
        omega
      · rw [h1, h1']
    refine ⟨hkap, hb, fun l hl ↦ ?_⟩
    by_cases hlast : l = i - 1
    · subst hlast
      simp only [transPolyCoeffP, hw', hinter_map, hcoeff_a, ↓reduceIte]
    · have hl' : l + 1 < i := by omega
      have hb_l : interPredCoeff kind D v' (NetworkVertex.mapEquiv σ kind D w) i l =
          interPredCoeff kind D v w i l := by
        rw [← hw']; exact hb l hl'
      simp only [transPolyCoeffP, hw', hinter_map, hcoeff_a, hb_l]

/-- **Theorem `p_iD` (`main.tex` lines 472–488, proof lines 1383–1422)**: For `2 ≤ d`,
`Fintype.card α = alphabetCard kind d`, `1 ≤ i < D`, and any choice of representatives `rep C ∈ C`
across `C ∈ vertexClassesFinset kind α D`, the transition probability `P_t(i, D)` is given by
`(1 / ((d - 1) |V|)) ∑_C ∑_{w ∈ Γ_{i,D}^+(rep C)} |C| * p(rep C, w, i, D) * (1 - q(rep C, w, i))`,
where `m_C = |Γ_{i,D}^+(rep C)| ∈ {d - 1, d}` (equal to `d` when `kind = .deBruijn`) and all
polynomial coefficients satisfy the stated `{0, 1}` / `{0, 1, 2}` bounds. -/
theorem transProb_dim_eq_sum_classes {d : ℕ} (hd : 2 ≤ d)
    (hcard : Fintype.card α = alphabetCard kind d) {i : ℕ}
    (hi1 : 1 ≤ i) (hi_lt : i < D)
    (rep : Finset (NetworkVertex kind α D) → NetworkVertex kind α D)
    (hrep : ∀ C ∈ vertexClassesFinset kind α D, rep C ∈ C) :
    transProb kind α D i D =
      (((d : ℝ) - 1) * (Fintype.card (NetworkVertex kind α D) : ℝ))⁻¹ *
        ∑ C ∈ vertexClassesFinset kind α D,
          ∑ w ∈ interWalkNeighborsFinset kind D (rep C) i D,
            (C.card : ℝ) * transFracP kind d D (rep C) w i D *
              (1 - transFracQ kind d D (rep C) w i) ∧
      (∀ C ∈ vertexClassesFinset kind α D,
        (kind = .deBruijn → (interWalkNeighborsFinset kind D (rep C) i D).card = d) ∧
        (kind = .kautz →
          (interWalkNeighborsFinset kind D (rep C) i D).card = d - 1 ∨
            (interWalkNeighborsFinset kind D (rep C) i D).card = d) ∧
        ∀ w ∈ interWalkNeighborsFinset kind D (rep C) i D,
          transIndK kind D (rep C) w i D ∈ ({0, 1} : Set ℕ) ∧
          transIndKappa kind D (rep C) w i ∈ ({0, 1} : Set ℕ) ∧
          transPolyCoeffP kind D (rep C) w i (i - 1) ∈ ({0, 1, 2} : Set ℕ) ∧
          distLayerCoeff kind D (rep C) i (i - 1) ∈ ({0, 1} : Set ℕ) ∧
          ∀ l, l + 1 < i →
            transPolyCoeffP kind D (rep C) w i l ∈ ({0, 1} : Set ℕ) ∧
            distLayerCoeff kind D (rep C) i l ∈ ({0, 1} : Set ℕ) ∧
            interPredCoeff kind D (rep C) w i l ∈ ({0, 1} : Set ℕ)) := by
  classical
  have hD : 1 ≤ D := by omega
  refine ⟨?_, fun C _ ↦ ?_⟩
  · rw [transProb_def, ← sum_vertexClassesFinset_eq_univ (fun v ↦ vertexTransProb kind D v i D)]
    have hclass : ∀ C ∈ vertexClassesFinset kind α D,
        (∑ v ∈ C, vertexTransProb kind D v i D) =
          ((d : ℝ) - 1)⁻¹ *
            ∑ w ∈ interWalkNeighborsFinset kind D (rep C) i D,
              (C.card : ℝ) * transFracP kind d D (rep C) w i D *
                (1 - transFracQ kind d D (rep C) w i) := by
      intro C hC
      have hconst : ∀ v ∈ C, vertexTransProb kind D v i D = vertexTransProb kind D (rep C) i D := by
        intro v hv
        obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
        have heqv := equivalence_vertexPermEquiv kind α D
        obtain ⟨σ, hσ⟩ := heqv.trans (heqv.symm (mem_vertexClass.mp (hrep _ hC)))
          (mem_vertexClass.mp hv)
        rw [← hσ, vertexTransProb_mapEquiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        vertexTransProb_dim_eq_sum hd hcard hD (rep C) hi1 hi_lt,
        mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hw1 : w ∈ walkLayer kind D (rep C) 1 := (mem_interWalkNeighborsFinset.mp hw).1
      by_cases hne_D : ((networkDigraph kind α D).distLayer (rep C) i ∩
          (networkDigraph kind α D).distLayer w D).Nonempty
      · rw [transFracP_eq_card_ratio hd hcard hD hw1 hi1 hi_lt.le (le_refl D),
          transFracQ_eq_card_ratio_of_nonempty_ge hd hcard hD hw1 hi1 hi_lt.le (le_refl D) hne_D]
        ring
      · have hk0 : transIndK kind D (rep C) w i D = 0 := by simp [transIndK, hne_D]
        have hf_empty : distLayerFinset kind D (rep C) i ∩ distLayerFinset kind D w D = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          rw [Finset.mem_inter, mem_distLayerFinset, mem_distLayerFinset] at hz
          exact hne_D ⟨z, hz⟩
        simp [transFracP_def, hk0, hf_empty]
    rw [Finset.sum_congr rfl hclass, ← Finset.mul_sum, mul_inv]
    ring
  · refine ⟨fun hdb ↦ ?_, fun hk ↦ ?_, fun w _ ↦ ?_⟩
    · exact (interWalkNeighbors_dim_eq_walkLayer hd hcard hD (rep C) hi_lt (Or.inl hdb)).2
    · subst hk
      by_cases heq : (rep C).seq[i]'(by rw [(rep C).length_seq]; exact hi_lt) =
          (rep C).seq[D - 1]'(by rw [(rep C).length_seq]; omega)
      · exact Or.inr
          (interWalkNeighbors_dim_eq_walkLayer hd hcard hD (rep C) hi_lt (Or.inr heq)).2
      · exact Or.inl (interWalkNeighbors_dim_kautz_ne hd hcard hD (rep C) hi_lt heq).2.1
    · have hpb := transPolyCoeffP_bounds (rep C) w hi1
      refine ⟨transIndK_mem_zero_one _ _ _ _, transIndKappa_mem_zero_one _ _ _, hpb.1,
        by simpa using distLayerCoeff_mem_zero_one (rep C) i (i - 1), fun l hl ↦
        ⟨hpb.2 l hl, by simpa using distLayerCoeff_mem_zero_one (rep C) i l,
          by simpa using interPredCoeff_mem_zero_one (rep C) w i l⟩⟩

end TheoremPIjAndPIDClasses

end Papers.arxiv_2203_09918
