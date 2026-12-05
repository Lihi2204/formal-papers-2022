module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marin Bougeret, Jérémy Omer, Michael Poss,
   "Approximating optimization problems in graphs with locational uncertainty",
   arXiv:2206.08187, https://arxiv.org/abs/2206.08187, DOI:
   https://doi.org/10.46298/dmtcs.11175. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2206_08187.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Trees with Closed-Ball Uncertainty Sets in Euclidean Space (Section 2.3.5)

This module formalizes Proposition 10 (`prop:tree_eucl`, `main.tex:891-948`) of
Marin Bougeret, Jérémy Omer, and Michael Poss,
*Approximating optimization problems in graphs with locational uncertainty* (`arXiv:2206.08187`):

- For any finite-dimensional real inner product space `E` (and in particular
  `EuclideanSpace ℝ (Fin ℓ)` for every dimension `ℓ : ℕ`), any finite tree `G`, and closed-ball
  uncertainty sets `U i = Metric.closedBall (center i) (radius i)` (`0 ≤ radius i`),
  `setCostMax U G ≤ 2 * √2 * setRobustCost U G`.
- Dimensions `0` and `1` are handled directly (giving the sharper ratio `2 ≤ 2 √2` in dimension
  `1` via tree bipartition), while dimensions `≥ 2` follow the paper's orthogonal-diameter
  induction on the height of the rooted tree, reusing
  `PaperLib.Combinatorics.SimpleGraph.RootedTree`.
-/

public section

namespace Papers.arxiv_2206_08187

section EuclideanBallTrees

variable {V E : Type*}

private theorem setDmax_closedBall_le [NormedAddCommGroup E] (center : V → E) (radius : V → ℝ)
    (hr : ∀ v, 0 ≤ radius v) (i j : V) :
    setDmax (fun v ↦ Metric.closedBall (center v) (radius v)) i j ≤
      dist (center i) (center j) + radius i + radius j := by
  refine setDmax_le (U := fun v ↦ Metric.closedBall (center v) (radius v))
    ⟨center i, Metric.mem_closedBall_self (hr i)⟩
    ⟨center j, Metric.mem_closedBall_self (hr j)⟩ ?_
  intro x hx y hy
  rw [Metric.mem_closedBall] at hx hy
  have h1 := dist_triangle x (center i) y
  have h2 := dist_triangle (center i) (center j) y
  rw [dist_comm (center j) y] at h2
  linarith

private theorem bddAbove_graphCost_closedBall [Fintype V] [NormedAddCommGroup E]
    (center : V → E) (radius : V → ℝ) (G : SimpleGraph V) :
    BddAbove {r : ℝ | ∃ u,
      IsSetRealization (fun v ↦ Metric.closedBall (center v) (radius v)) u ∧
      graphCost u G = r} := by
  classical
  refine ⟨∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun i j ↦ dist (center i) (center j) + radius i + radius j,
      fun i j ↦ by dsimp only; rw [dist_comm]; ring⟩ e, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [graphCost_eq_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hi : dist (u i) (center i) ≤ radius i :=
      Metric.mem_closedBall.mp ((isSetRealization_iff _ _).mp hu i)
    have hj : dist (u j) (center j) ≤ radius j :=
      Metric.mem_closedBall.mp ((isSetRealization_iff _ _).mp hu j)
    simp only [sym2Weight_mk, Sym2.lift_mk]
    have h1 := dist_triangle (u i) (center i) (u j)
    have h2 := dist_triangle (center i) (center j) (u j)
    rw [dist_comm (center j) (u j)] at h2
    linarith

private theorem mem_closedBall_add_smul_unit [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c w : E} {r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    c + r • w ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr,
    hw, mul_one]

private theorem mem_closedBall_sub_smul_unit [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c w : E} {r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) :
    c - r • w ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hr, hw, mul_one]

private theorem exists_unit_orthogonal [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) (v : E) :
    ∃ w : E, ‖w‖ = 1 ∧ inner ℝ v w = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v} : Set E))
  have hle1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set E)) ≤ 1 := by
    by_cases hv : v = 0
    · rw [hv, Submodule.span_zero_singleton, finrank_bot]
      exact Nat.zero_le 1
    · rw [finrank_span_singleton hv]
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ ({v} : Set E))ᗮ := by omega
  have hne : (Submodule.span ℝ ({v} : Set E))ᗮ ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hpos; omega
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnorm_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · have horth : inner ℝ v w₀ = 0 :=
      (Submodule.mem_orthogonal _ w₀).mp hw₀_mem v (Submodule.mem_span_singleton_self v)
    rw [inner_smul_right, horth, mul_zero]

private theorem pythagoras_ball_diameter [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p c w : E} {r : ℝ} (hr : 0 ≤ r) (hw : ‖w‖ = 1) (horth : inner ℝ (p - c) w = 0) :
    dist p (c + r • w) = dist p (c - r • w) ∧
      dist p c + r ≤ Real.sqrt 2 * dist p (c + r • w) := by
  have hsq_plus : dist p (c + r • w) ^ 2 = dist p c ^ 2 + r ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show p - (c + r • w) = (p - c) - r • w by abel,
      norm_sub_sq_real, inner_smul_right, horth, mul_zero, norm_smul, Real.norm_of_nonneg hr,
      hw, mul_one]
    ring
  have hsq_minus : dist p (c - r • w) ^ 2 = dist p c ^ 2 + r ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, show p - (c - r • w) = (p - c) + r • w by abel,
      norm_add_sq_real, inner_smul_right, horth, mul_zero, norm_smul, Real.norm_of_nonneg hr,
      hw, mul_one]
    ring
  have heq : dist p (c + r • w) = dist p (c - r • w) := by
    have hsq : dist p (c + r • w) ^ 2 = dist p (c - r • w) ^ 2 := hsq_plus.trans hsq_minus.symm
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hle : dist p c + r ≤ Real.sqrt 2 * dist p (c + r • w) := by
    have hsq_le : (dist p c + r) ^ 2 ≤ (Real.sqrt 2 * dist p (c + r • w)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hsq_plus]
      nlinarith [sq_nonneg (dist p c - r)]
    have h1 : 0 ≤ dist p c + r := add_nonneg dist_nonneg hr
    have h2 : 0 ≤ Real.sqrt 2 * dist p (c + r • w) :=
      mul_nonneg (Real.sqrt_nonneg 2) dist_nonneg
    nlinarith [sq_nonneg (Real.sqrt 2 * dist p (c + r • w) - (dist p c + r))]
  exact ⟨heq, hle⟩

/-- Two endpoints of a diameter `c ± r • w` satisfy
`(dist (c + r • w) c' + r') + (dist (c - r • w) c' + r') ≥ dist c c' + r + r'`. -/
private theorem diameter_pair_ball_bound [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c c' w : E} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (hw : ‖w‖ = 1) :
    dist c c' + r + r' ≤
      (dist (c + r • w) c' + r') + (dist (c - r • w) c' + r') := by
  have htri1 : 2 * r ≤ dist (c + r • w) c' + dist (c - r • w) c' := by
    have h := dist_triangle (c + r • w) c' (c - r • w)
    rw [dist_comm c' (c - r • w)] at h
    have hdiam : dist (c + r • w) (c - r • w) = 2 * r := by
      rw [dist_eq_norm, show (c + r • w) - (c - r • w) = (2 * r) • w by
            rw [mul_smul, two_smul]; abel,
        norm_smul, Real.norm_of_nonneg (by linarith), hw, mul_one]
    linarith
  have htri2 : 2 * dist c c' ≤ dist (c + r • w) c' + dist (c - r • w) c' := by
    have hadd : (2 : ℝ) • (c - c') = (c + r • w - c') + (c - r • w - c') := by
      rw [two_smul]; abel
    have hn : ‖(2 : ℝ) • (c - c')‖ ≤ ‖c + r • w - c'‖ + ‖c - r • w - c'‖ := by
      rw [hadd]; exact norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hn
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    exact hn
  linarith

/-- Depth-truncated subtree `G_≤ h`: all edges of `G` with both endpoints at distance `≤ h` from
root `o`. -/
private def treeUpToLevel (G : SimpleGraph V) (o : V) (h : ℕ) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.vertexLength o u ≤ h ∧ G.vertexLength o v ≤ h
  symm := ⟨fun _ _ ⟨hadj, hu, hv⟩ ↦ ⟨hadj.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hadj, _, _⟩ ↦ hadj.ne rfl⟩

/-- Level-`h` child-edge layer of a rooted tree: edges between level `h` and level `h + 1`. -/
private def treeLayerEdges {G : SimpleGraph V} (hG : G.IsTree) (o : V) (h : ℕ) : SimpleGraph V where
  Adj u v :=
    (G.vertexLength o u = h ∧ hG.IsChild o u v) ∨ (G.vertexLength o v = h ∧ hG.IsChild o v u)
  symm := ⟨fun _ _ h' ↦ h'.symm⟩
  loopless := ⟨fun _ h' ↦ by rcases h' with ⟨_, hc⟩ | ⟨_, hc⟩ <;> exact hc.ne rfl⟩

private theorem treeUpToLevel_zero {G : SimpleGraph V} (hG : G.IsTree) (o : V) :
    treeUpToLevel G o 0 = ⊥ := by
  ext u v
  simp only [treeUpToLevel, SimpleGraph.bot_adj, iff_false, not_and]
  intro hadj hu hv
  have huo : u = o := hG.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
  have hvo : v = o := hG.vertexLength_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
  exact hadj.ne (huo.trans hvo.symm)

private theorem treeUpToLevel_succ {G : SimpleGraph V} (hG : G.IsTree) (o : V) (h : ℕ) :
    treeUpToLevel G o (h + 1) = treeUpToLevel G o h ⊔ treeLayerEdges hG o h := by
  ext u v
  simp only [treeUpToLevel, treeLayerEdges, SimpleGraph.sup_adj]
  constructor
  · rintro ⟨hadj, hu, hv⟩
    rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
    · have hlen := hc.vertexLength_eq
      by_cases hle : G.vertexLength o v ≤ h
      · exact Or.inl ⟨hadj, by omega, hle⟩
      · exact Or.inr (Or.inl ⟨by omega, hc⟩)
    · have hlen := hc.vertexLength_eq
      by_cases hle : G.vertexLength o u ≤ h
      · exact Or.inl ⟨hadj, hle, by omega⟩
      · exact Or.inr (Or.inr ⟨by omega, hc⟩)
  · rintro (⟨hadj, hu, hv⟩ | ⟨hu, hc⟩ | ⟨hv, hc⟩)
    · exact ⟨hadj, by omega, by omega⟩
    · have hlen := hc.vertexLength_eq
      exact ⟨hc.adj, by omega, by omega⟩
    · have hlen := hc.vertexLength_eq
      exact ⟨hc.adj.symm, by omega, by omega⟩

private theorem disjoint_treeUpToLevel_layer {G : SimpleGraph V} (hG : G.IsTree) (o : V) (h : ℕ) :
    Disjoint (treeUpToLevel G o h).edgeSet (treeLayerEdges hG o h).edgeSet := by
  rw [Set.disjoint_left]
  intro e he1 he2
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨_, hu, hv⟩ := he1
    rcases he2 with ⟨hu', hc⟩ | ⟨hv', hc⟩
    · have hlen := hc.vertexLength_eq; omega
    · have hlen := hc.vertexLength_eq; omega

/-- Induction step in dimension `≥ 2` (`main.tex:896-948`). -/
private theorem tree_euclidean_balls_ge_two [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    (center : V → E) (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    {G : SimpleGraph V} (hG : G.IsTree) :
    let U := fun v ↦ Metric.closedBall (center v) (radius v)
    setCostMax U G ≤ 2 * Real.sqrt 2 * setRobustCost U G := by
  classical
  dsimp only
  set U : V → Set E := fun v ↦ Metric.closedBall (center v) (radius v)
  obtain ⟨o⟩ := hG.connected.nonempty
  obtain ⟨w₀, hw₀, _⟩ := exists_unit_orthogonal hdim (0 : E)
  -- Strengthened height induction invariant `P h`.
  have hInd : ∀ h : ℕ, ∃ u₁ u₂ : V → E,
      IsSetRealization U u₁ ∧ IsSetRealization U u₂ ∧
      (∀ v, G.vertexLength o v < h → u₁ v = u₂ v) ∧
      (∀ v, G.vertexLength o v = h →
        ∃ w : E, ‖w‖ = 1 ∧ u₁ v = center v + radius v • w ∧ u₂ v = center v - radius v • w) ∧
      (∀ p v, hG.IsChild o p v → G.vertexLength o v = h →
        dist (u₁ p) (u₁ v) = dist (u₁ p) (u₂ v)) ∧
      setCostMax U (treeUpToLevel G o h) ≤
        2 * Real.sqrt 2 * graphCost u₁ (treeUpToLevel G o h) := by
    intro h
    induction h with
    | zero =>
      refine ⟨fun v ↦ center v + radius v • w₀, fun v ↦ center v - radius v • w₀, ?_, ?_, ?_, ?_,
        ?_, ?_⟩
      · exact (isSetRealization_iff U _).mpr fun v ↦ mem_closedBall_add_smul_unit (hr v) hw₀
      · exact (isSetRealization_iff U _).mpr fun v ↦ mem_closedBall_sub_smul_unit (hr v) hw₀
      · intro v hv; omega
      · intro v _; exact ⟨w₀, hw₀, rfl, rfl⟩
      · intro p v hc hv
        have hlen := hc.vertexLength_eq; omega
      · rw [treeUpToLevel_zero hG o, graphCost_bot, mul_zero]
        rw [setCostMax_eq_sum]
        have hempty : (⊥ : SimpleGraph V).edgeFinset = ∅ := by
          ext e; simp
        rw [hempty, Finset.sum_empty]
    | succ h ih =>
      obtain ⟨u₁, u₂, hu₁, hu₂, hlt_eq, hdiam_h, hpar_eq, hcost_h⟩ := ih
      -- For each vertex `i` at level `h`, pick whichever of `u₁ i` or `u₂ i` maximizes the
      -- sum of distances to children's balls.
      let childSum (x : E) (i : V) : ℝ :=
        ∑ j ∈ hG.childrenFinset o i, (dist x (center j) + radius j)
      let bestPt (i : V) : E :=
        if childSum (u₂ i) i ≤ childSum (u₁ i) i then u₁ i else u₂ i
      have hbest_mem : ∀ i, bestPt i ∈ U i := fun i ↦ by
        dsimp [bestPt]
        split_ifs
        · exact (isSetRealization_iff U u₁).mp hu₁ i
        · exact (isSetRealization_iff U u₂).mp hu₂ i
      have hbest_parent_dist : ∀ p i, hG.IsChild o p i → G.vertexLength o i = h →
          dist (u₁ p) (bestPt i) = dist (u₁ p) (u₁ i) := by
        intro p i hc hi
        dsimp [bestPt]
        split_ifs
        · rfl
        · exact (hpar_eq p i hc hi).symm
      have hbest_star_bound : ∀ i, G.vertexLength o i = h →
          ∑ j ∈ hG.childrenFinset o i, setDmax U i j ≤ 2 * childSum (bestPt i) i := by
        intro i hi
        obtain ⟨wi, hwi, hu₁i, hu₂i⟩ := hdiam_h i hi
        have hsum_pair :
            ∑ j ∈ hG.childrenFinset o i, setDmax U i j ≤
              childSum (u₁ i) i + childSum (u₂ i) i := by
          rw [show childSum (u₁ i) i + childSum (u₂ i) i =
              ∑ j ∈ hG.childrenFinset o i,
                ((dist (u₁ i) (center j) + radius j) + (dist (u₂ i) (center j) + radius j)) from
            (Finset.sum_add_distrib).symm]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 := setDmax_closedBall_le center radius hr i j
          have h2 := diameter_pair_ball_bound (hr i) (hr j) hwi (c := center i) (c' := center j)
          rw [hu₁i, hu₂i]
          exact h1.trans h2
        dsimp [bestPt]
        split_ifs with hcmp
        · linarith
        · linarith
      -- For each vertex `j` at level `h + 1`, choose a unit vector orthogonal to
      -- `bestPt (parent j) - center j`.
      let orthDir (j : V) : E :=
        (exists_unit_orthogonal hdim (bestPt (hG.treeParent o j) - center j)).choose
      have horth_spec : ∀ j : V,
          ‖orthDir j‖ = 1 ∧ inner ℝ (bestPt (hG.treeParent o j) - center j) (orthDir j) = 0 :=
        fun j ↦ (exists_unit_orthogonal hdim (bestPt (hG.treeParent o j) - center j)).choose_spec
      let v₁ : V → E := fun v ↦
        if G.vertexLength o v < h then u₁ v
        else if G.vertexLength o v = h then bestPt v
        else if G.vertexLength o v = h + 1 then center v + radius v • orthDir v
        else center v
      let v₂ : V → E := fun v ↦
        if G.vertexLength o v < h then u₁ v
        else if G.vertexLength o v = h then bestPt v
        else if G.vertexLength o v = h + 1 then center v - radius v • orthDir v
        else center v
      have hv₁ : IsSetRealization U v₁ := (isSetRealization_iff U v₁).mpr fun v ↦ by
        dsimp [v₁]
        split_ifs
        · exact (isSetRealization_iff U u₁).mp hu₁ v
        · exact hbest_mem v
        · exact mem_closedBall_add_smul_unit (hr v) (horth_spec v).1
        · exact Metric.mem_closedBall_self (hr v)
      have hv₂ : IsSetRealization U v₂ := (isSetRealization_iff U v₂).mpr fun v ↦ by
        dsimp [v₂]
        split_ifs
        · exact (isSetRealization_iff U u₁).mp hu₁ v
        · exact hbest_mem v
        · exact mem_closedBall_sub_smul_unit (hr v) (horth_spec v).1
        · exact Metric.mem_closedBall_self (hr v)
      have hv_lt : ∀ v, G.vertexLength o v < h + 1 → v₁ v = v₂ v := by
        intro v hv
        dsimp [v₁, v₂]
        by_cases h1 : G.vertexLength o v < h
        · simp [h1]
        · have h2 : G.vertexLength o v = h := by omega
          simp [h2]
      have hv_diam : ∀ v, G.vertexLength o v = h + 1 →
          ∃ w : E, ‖w‖ = 1 ∧ v₁ v = center v + radius v • w ∧ v₂ v = center v - radius v • w := by
        intro v hv
        exact ⟨orthDir v, (horth_spec v).1, by simp [v₁, hv], by simp [v₂, hv]⟩
      have hv_par : ∀ p j, hG.IsChild o p j → G.vertexLength o j = h + 1 →
          dist (v₁ p) (v₁ j) = dist (v₁ p) (v₂ j) ∧
            dist (bestPt p) (center j) + radius j ≤ Real.sqrt 2 * dist (v₁ p) (v₁ j) := by
        intro p j hc hj
        have hp_len : G.vertexLength o p = h := by have := hc.vertexLength_eq; omega
        have hp_eq : hG.treeParent o j = p := hG.isAncestor_treeParent_of_isChild hc
        have hv₁p : v₁ p = bestPt p := by
          dsimp [v₁]; rw [ite_eq_right (by omega), ite_eq_left hp_len]
        have hv₁j : v₁ j = center j + radius j • orthDir j := by
          dsimp [v₁]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]
        have hv₂j : v₂ j = center j - radius j • orthDir j := by
          dsimp [v₂]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj]
        rw [hv₁p, hv₁j, hv₂j]
        have horth := (horth_spec j).2
        rw [hp_eq] at horth
        exact pythagoras_ball_diameter (hr j) (horth_spec j).1 horth
      -- Step A: `graphCost v₁ (G_≤ h) = graphCost u₁ (G_≤ h)`.
      have hcost_prev :
          graphCost v₁ (treeUpToLevel G o h) = graphCost u₁ (treeUpToLevel G o h) := by
        rw [graphCost_eq_sum, graphCost_eq_sum]
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ a b =>
          obtain ⟨hadj, ha, hb⟩ := SimpleGraph.mem_edgeFinset.mp he
          change G.Adj a b at hadj
          change G.vertexLength o a ≤ h at ha
          change G.vertexLength o b ≤ h at hb
          simp only [sym2Weight_mk]
          rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
          · have hlen := hc.vertexLength_eq
            have ha_lt : G.vertexLength o a < h := by omega
            have hva : v₁ a = u₁ a := by dsimp [v₁]; rw [ite_eq_left ha_lt]
            rw [hva]
            by_cases hb_lt : G.vertexLength o b < h
            · have hvb : v₁ b = u₁ b := by dsimp [v₁]; rw [ite_eq_left hb_lt]
              rw [hvb]
            · have hbh : G.vertexLength o b = h := by omega
              have hvb : v₁ b = bestPt b := by
                dsimp [v₁]; rw [ite_eq_right hb_lt, ite_eq_left hbh]
              rw [hvb]
              exact hbest_parent_dist a b hc hbh
          · have hlen := hc.vertexLength_eq
            have hb_lt : G.vertexLength o b < h := by omega
            have hvb : v₁ b = u₁ b := by dsimp [v₁]; rw [ite_eq_left hb_lt]
            rw [hvb, dist_comm, dist_comm (u₁ a) (u₁ b)]
            by_cases ha_lt : G.vertexLength o a < h
            · have hva : v₁ a = u₁ a := by dsimp [v₁]; rw [ite_eq_left ha_lt]
              rw [hva]
            · have hah : G.vertexLength o a = h := by omega
              have hva : v₁ a = bestPt a := by
                dsimp [v₁]; rw [ite_eq_right ha_lt, ite_eq_left hah]
              rw [hva]
              exact hbest_parent_dist b a hc hah
      -- Step B: `setCostMax U (treeLayerEdges h) ≤ 2 √2 * graphCost v₁ (treeLayerEdges h)`.
      have hlayer_sum :
          ∀ f : Sym2 V → ℝ,
            ∑ e ∈ (treeLayerEdges hG o h).edgeFinset, f e =
              ∑ i ∈ Finset.univ.filter (fun v ↦ G.vertexLength o v = h),
                ∑ j ∈ hG.childrenFinset o i, f s(i, j) := by
        intro f
        let pairs : Finset (V × V) :=
          (Finset.univ.filter (fun v ↦ G.vertexLength o v = h)).biUnion
            (fun i ↦ (hG.childrenFinset o i).image (fun j ↦ (i, j)))
        have hpairs_sum :
            ∑ p ∈ pairs, f s(p.1, p.2) =
              ∑ i ∈ Finset.univ.filter (fun v ↦ G.vertexLength o v = h),
                ∑ j ∈ hG.childrenFinset o i, f s(i, j) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_image]
            intro a _ b _ hEq; exact (Prod.mk.inj hEq).2
          · intro i₁ _ i₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
            obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
            exact hne (Prod.mk.inj hEq).1.symm
        rw [← hpairs_sum]
        symm
        refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro p hp
          obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp'
          rw [SimpleGraph.mem_edgeFinset]
          exact Or.inl ⟨(Finset.mem_filter.mp hi).2, (hG.mem_childrenFinset_iff).mp hj⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          obtain ⟨i₁, hi₁, hp₁'⟩ := Finset.mem_biUnion.mp hp₁
          obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hp₁'
          obtain ⟨i₂, hi₂, hp₂'⟩ := Finset.mem_biUnion.mp hp₂
          obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hp₂'
          have hi₁h : G.vertexLength o i₁ = h := (Finset.mem_filter.mp hi₁).2
          have hi₂h : G.vertexLength o i₂ = h := (Finset.mem_filter.mp hi₂).2
          have hc₁ : hG.IsChild o i₁ j₁ := (hG.mem_childrenFinset_iff).mp hj₁
          have hc₂ : hG.IsChild o i₂ j₂ := (hG.mem_childrenFinset_iff).mp hj₂
          rcases Sym2.eq_iff.mp hEq with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · dsimp only at hi hj; rw [hi, hj]
          · dsimp only at hi hj
            have h1 := hc₁.vertexLength_eq
            rw [hi, hj] at h1
            have h2 := hc₂.vertexLength_eq
            omega
        · intro e he
          induction e using Sym2.ind with
          | _ a b =>
            rcases SimpleGraph.mem_edgeFinset.mp he with ⟨ha, hc⟩ | ⟨hb, hc⟩
            · refine ⟨(a, b), ?_, rfl⟩
              exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
                Finset.mem_image.mpr ⟨b, (hG.mem_childrenFinset_iff).mpr hc, rfl⟩⟩
            · refine ⟨(b, a), ?_, Sym2.eq_swap⟩
              exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
                Finset.mem_image.mpr ⟨a, (hG.mem_childrenFinset_iff).mpr hc, rfl⟩⟩
      have hcost_layer :
          setCostMax U (treeLayerEdges hG o h) ≤
            2 * Real.sqrt 2 * graphCost v₁ (treeLayerEdges hG o h) := by
        rw [setCostMax_eq_sum, graphCost_eq_sum, hlayer_sum, hlayer_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hih : G.vertexLength o i = h := (Finset.mem_filter.mp hi).2
        have h1 := hbest_star_bound i hih
        have h2 : childSum (bestPt i) i ≤
            Real.sqrt 2 * ∑ j ∈ hG.childrenFinset o i, sym2Weight dist dist_comm v₁ s(i, j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hcj : hG.IsChild o i j := (hG.mem_childrenFinset_iff).mp hj
          have hjlen : G.vertexLength o j = h + 1 := by rw [hcj.vertexLength_eq, hih]
          simpa [sym2Weight_mk] using (hv_par i j hcj hjlen).2
        simp only [Sym2.lift_mk]
        linarith
      -- Combine `treeUpToLevel G o h` and `treeLayerEdges hG o h`.
      have hcost_succ :
          setCostMax U (treeUpToLevel G o (h + 1)) ≤
            2 * Real.sqrt 2 * graphCost v₁ (treeUpToLevel G o (h + 1)) := by
        have hdisj := disjoint_treeUpToLevel_layer hG o h
        have hedge_union : (treeUpToLevel G o (h + 1)).edgeFinset =
            (treeUpToLevel G o h).edgeFinset ∪ (treeLayerEdges hG o h).edgeFinset := by
          rw [treeUpToLevel_succ hG o h]
          ext e; simp [SimpleGraph.mem_edgeFinset]
        have hdisjF : Disjoint (treeUpToLevel G o h).edgeFinset
            (treeLayerEdges hG o h).edgeFinset := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact Set.disjoint_left.mp hdisj
            (SimpleGraph.mem_edgeFinset.mp he1) (SimpleGraph.mem_edgeFinset.mp he2)
        have hsetMax_add :
            setCostMax U (treeUpToLevel G o (h + 1)) =
              setCostMax U (treeUpToLevel G o h) + setCostMax U (treeLayerEdges hG o h) := by
          rw [setCostMax_eq_sum, setCostMax_eq_sum, setCostMax_eq_sum, hedge_union,
            Finset.sum_union hdisjF]
        have hgraph_add :
            graphCost v₁ (treeUpToLevel G o (h + 1)) =
              graphCost v₁ (treeUpToLevel G o h) + graphCost v₁ (treeLayerEdges hG o h) := by
          rw [graphCost_eq_sum, graphCost_eq_sum, graphCost_eq_sum, hedge_union,
            Finset.sum_union hdisjF]
        rw [hsetMax_add, hgraph_add, hcost_prev]
        linarith
      exact ⟨v₁, v₂, hv₁, hv₂, hv_lt, hv_diam,
        fun p j hc hj ↦ (hv_par p j hc hj).1, hcost_succ⟩
  -- Apply `hInd` at `H = max_v vertexLength o v`, where `treeUpToLevel G o H = G`.
  let H : ℕ := Finset.univ.sup (fun v : V ↦ G.vertexLength o v)
  have hfull : treeUpToLevel G o H = G := by
    ext u v
    simp only [treeUpToLevel, and_iff_left_iff_imp]
    intro _
    exact ⟨Finset.le_sup (f := fun x : V ↦ G.vertexLength o x) (Finset.mem_univ u),
      Finset.le_sup (f := fun x : V ↦ G.vertexLength o x) (Finset.mem_univ v)⟩
  obtain ⟨u₁, _, hu₁, _, _, _, _, hcost⟩ := hInd H
  rw [hfull] at hcost
  have hle_sup := graphCost_le_setRobustCost (bddAbove_graphCost_closedBall center radius G) hu₁
  have hc2 : 0 ≤ 2 * Real.sqrt 2 := mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)
  exact hcost.trans (mul_le_mul_of_nonneg_left hle_sup hc2)

/-- Dimension `≤ 1` case of Proposition 10 (sharper ratio `2 ≤ 2 √2` in dimension `1`, trivial
`0 ≤ 0` in dimension `0`). -/
private theorem tree_euclidean_balls_le_one [Fintype V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E ≤ 1)
    (center : V → E) (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    {G : SimpleGraph V} (hG : G.IsTree) :
    let U := fun v ↦ Metric.closedBall (center v) (radius v)
    setCostMax U G ≤ 2 * Real.sqrt 2 * setRobustCost U G := by
  classical
  dsimp only
  set U : V → Set E := fun v ↦ Metric.closedBall (center v) (radius v)
  obtain ⟨o⟩ := hG.connected.nonempty
  have hrobust_nonneg : 0 ≤ setRobustCost U G := by
    have hc_real : IsSetRealization U center :=
      (isSetRealization_iff U center).mpr fun v ↦ Metric.mem_closedBall_self (hr v)
    exact (graphCost_nonneg center G).trans
      (graphCost_le_setRobustCost (bddAbove_graphCost_closedBall center radius G) hc_real)
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | h1
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp h0
    have hzero : setCostMax U G = 0 := by
      rw [setCostMax_eq_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ i j =>
        simp only [Sym2.lift_mk]
        apply le_antisymm
        · refine setDmax_le (U := U) ⟨center i, Metric.mem_closedBall_self (hr i)⟩
            ⟨center j, Metric.mem_closedBall_self (hr j)⟩ fun x _ y _ ↦ ?_
          rw [Subsingleton.elim x y, dist_self]
        · have hbdd : BddAbove {r : ℝ | ∃ x ∈ U i, ∃ y ∈ U j, dist x y = r} := by
            refine ⟨0, ?_⟩
            rintro _ ⟨x, _, y, _, rfl⟩
            rw [Subsingleton.elim x y, dist_self]
          exact le_trans dist_nonneg
            (dist_le_setDmax (U := U) hbdd (Metric.mem_closedBall_self (hr i))
              (Metric.mem_closedBall_self (hr j)))
    rw [hzero]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2)) hrobust_nonneg
  · have hdim1 : Module.finrank ℝ E = 1 := by omega
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hdim1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
    let e₀ : E := ‖x₀‖⁻¹ • x₀
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)]
    have hspan_top : Submodule.span ℝ ({e₀} : Set E) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he₀]; norm_num)), hdim1]
    have hcoord : ∀ x : E, inner ℝ e₀ x • e₀ = x := by
      intro x
      have hx : x ∈ Submodule.span ℝ ({e₀} : Set E) := by rw [hspan_top]; trivial
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [inner_smul_right, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
    have hdist_1d : ∀ x y : E, dist x y = |inner ℝ e₀ x - inner ℝ e₀ y| := by
      intro x y
      conv_lhs => rw [dist_eq_norm, ← hcoord x, ← hcoord y, ← sub_smul, norm_smul, Real.norm_eq_abs,
        he₀, mul_one]
    let u₁ : V → E := fun v ↦
      if G.vertexLength o v % 2 = 0 then center v + radius v • e₀ else center v - radius v • e₀
    let u₂ : V → E := fun v ↦
      if G.vertexLength o v % 2 = 0 then center v - radius v • e₀ else center v + radius v • e₀
    have hu₁ : IsSetRealization U u₁ := (isSetRealization_iff U u₁).mpr fun v ↦ by
      dsimp [u₁]; split_ifs
      · exact mem_closedBall_add_smul_unit (hr v) he₀
      · exact mem_closedBall_sub_smul_unit (hr v) he₀
    have hu₂ : IsSetRealization U u₂ := (isSetRealization_iff U u₂).mpr fun v ↦ by
      dsimp [u₂]; split_ifs
      · exact mem_closedBall_sub_smul_unit (hr v) he₀
      · exact mem_closedBall_add_smul_unit (hr v) he₀
    have hedge : ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨setDmax U, setDmax_comm U⟩ e ≤
          sym2Weight dist dist_comm u₁ e + sym2Weight dist dist_comm u₂ e := by
      intro e he
      induction e using Sym2.ind with
      | _ i j =>
        have hadj : G.Adj i j := SimpleGraph.mem_edgeFinset.mp he
        have hpar : G.vertexLength o i % 2 ≠ G.vertexLength o j % 2 := by
          rcases (hG.adj_iff_isChild_or_isChild (o := o)).mp hadj with hc | hc
          · have := hc.vertexLength_eq; omega
          · have := hc.vertexLength_eq; omega
        have h1d : ∀ (a b : ℝ), 0 ≤ b → |a| + b ≤ |a + b| + |a - b| := by
          intro a b hb
          rcases le_or_gt 0 a with ha | ha
          · rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
            linarith [abs_nonneg (a - b)]
          · rw [abs_of_neg ha, abs_of_neg (by linarith : a - b < 0)]
            linarith [abs_nonneg (a + b)]
        have hle1 := setDmax_closedBall_le center radius hr i j
        simp only [Sym2.lift_mk, sym2Weight_mk]
        rw [hdist_1d (center i) (center j)] at hle1
        rw [hdist_1d (u₁ i) (u₁ j), hdist_1d (u₂ i) (u₂ j)]
        have hinner_e : inner ℝ e₀ e₀ = 1 := by
          rw [real_inner_self_eq_norm_sq, he₀, one_pow]
        rcases Nat.mod_two_eq_zero_or_one (G.vertexLength o i) with hi0 | hi1
        · have hj1 : G.vertexLength o j % 2 ≠ 0 := by omega
          have hsub1 : inner ℝ e₀ (u₁ i) - inner ℝ e₀ (u₁ j) =
              (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) + (radius i + radius j) := by
            simp only [u₁, hi0, hj1, ↓reduceIte, inner_add_right, inner_sub_right, inner_smul_right,
              hinner_e, mul_one]
            ring
          have hsub2 : inner ℝ e₀ (u₂ i) - inner ℝ e₀ (u₂ j) =
              (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) - (radius i + radius j) := by
            simp only [u₂, hi0, hj1, ↓reduceIte, inner_add_right, inner_sub_right, inner_smul_right,
              hinner_e, mul_one]
            ring
          rw [hsub1, hsub2]
          have h := h1d (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) (radius i + radius j)
            (add_nonneg (hr i) (hr j))
          linarith
        · have hi0 : G.vertexLength o i % 2 ≠ 0 := by omega
          have hj0 : G.vertexLength o j % 2 = 0 := by
            rcases Nat.mod_two_eq_zero_or_one (G.vertexLength o j) with h | h <;> omega
          have hsub1 : inner ℝ e₀ (u₁ i) - inner ℝ e₀ (u₁ j) =
              (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) - (radius i + radius j) := by
            simp only [u₁, hi0, hj0, ↓reduceIte, inner_add_right, inner_sub_right, inner_smul_right,
              hinner_e, mul_one]
            ring
          have hsub2 : inner ℝ e₀ (u₂ i) - inner ℝ e₀ (u₂ j) =
              (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) + (radius i + radius j) := by
            simp only [u₂, hi0, hj0, ↓reduceIte, inner_add_right, inner_sub_right, inner_smul_right,
              hinner_e, mul_one]
            ring
          rw [hsub1, hsub2]
          have h := h1d (inner ℝ e₀ (center i) - inner ℝ e₀ (center j)) (radius i + radius j)
            (add_nonneg (hr i) (hr j))
          linarith
    have h2le : setCostMax U G ≤ 2 * setRobustCost U G := by
      calc setCostMax U G
          = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨setDmax U, setDmax_comm U⟩ e := setCostMax_eq_sum U G
        _ ≤ ∑ e ∈ G.edgeFinset,
              (sym2Weight dist dist_comm u₁ e + sym2Weight dist dist_comm u₂ e) :=
            Finset.sum_le_sum hedge
        _ = graphCost u₁ G + graphCost u₂ G := by
            rw [Finset.sum_add_distrib, ← graphCost_eq_sum, ← graphCost_eq_sum]
        _ ≤ setRobustCost U G + setRobustCost U G :=
            add_le_add
              (graphCost_le_setRobustCost (bddAbove_graphCost_closedBall center radius G) hu₁)
              (graphCost_le_setRobustCost (bddAbove_graphCost_closedBall center radius G) hu₂)
        _ = 2 * setRobustCost U G := by ring
    have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith

/-- **Proposition 10 (`prop:tree_eucl`, `main.tex:891-948`)**: For any finite-dimensional real
inner product space `E`, any finite tree `G`, and closed-ball uncertainty sets
`U i = Metric.closedBall (center i) (radius i)` (`0 ≤ radius i`),
`c^{max}(G) ≤ 2 √2 * c(G)`. -/
theorem prop_tree_euclidean_balls [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (center : V → E) (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    {G : SimpleGraph V} (hG : G.IsTree) :
    setCostMax (fun v ↦ Metric.closedBall (center v) (radius v)) G ≤
      2 * Real.sqrt 2 * setRobustCost (fun v ↦ Metric.closedBall (center v) (radius v)) G := by
  by_cases hdim : 2 ≤ Module.finrank ℝ E
  · exact tree_euclidean_balls_ge_two hdim center radius hr hG
  · exact tree_euclidean_balls_le_one (by omega) center radius hr hG

/-- Specialization of Proposition 10 (`prop:tree_eucl`, `main.tex:891-948`) to `EuclideanSpace ℝ
(Fin ℓ)` of arbitrary dimension `ℓ : ℕ` (Remark 2, `main.tex:950-952`). -/
theorem prop_tree_euclidean_space_balls [Fintype V] {ℓ : ℕ}
    (center : V → EuclideanSpace ℝ (Fin ℓ)) (radius : V → ℝ) (hr : ∀ v, 0 ≤ radius v)
    {G : SimpleGraph V} (hG : G.IsTree) :
    setCostMax (fun v ↦ Metric.closedBall (center v) (radius v)) G ≤
      2 * Real.sqrt 2 * setRobustCost (fun v ↦ Metric.closedBall (center v) (radius v)) G :=
  prop_tree_euclidean_balls center radius hr hG

end EuclideanBallTrees

end Papers.arxiv_2206_08187
