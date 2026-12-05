module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klimm, "Topological data analysis
   of truncated contagion maps", arXiv:2203.01720 (v1), https://arxiv.org/abs/2203.01720, DOI:
   https://doi.org/10.1063/5.0090114. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

/-!
# Noisy Geometric Networks and Noisy Ring Lattices

Formalizes the network-theoretic and geometric foundations of noisy geometric networks and noisy
ring lattices $\mathrm{NRL}(N, d^{(G)}, d^{(NG)})$ from Florian Klimm, *Topological data analysis
of truncated contagion maps*, `arXiv:2203.01720v1`, Section II.A, under standard Lean axioms.

A noisy geometric network on a vertex set $V$ embedded into a metric ambient space $X$ via
$w : V \to X$ is the graph union `SimpleGraph.geometricGraph w r ⊔ G_NG`. For $N$ uniformly spaced
nodes $\mathbf{w}^{(i)} = (\cos(2\pi i / N), \sin(2\pi i / N))$ on the planar unit circle manifold
$\mathcal{M} = \{(a, b) \in \mathbb{R}^2 \mid a^2 + b^2 = 1\}$, we prove the Euclidean chord-length
identity $\|\mathbf{w}^{(i)} - \mathbf{w}^{(j)}\|_2 = 2 \sin(\pi \, d_{\mathrm{cyc}}(i, j) / N)$,
show that `ringLattice N k` agrees with a circulant graph, with `SimpleGraph.cycleGraph N` at
$k = 1$, and with `SimpleGraph.geometricGraph` at threshold $2 \sin(\pi k / N)$ when $2k < N$, and
formalize `IsNoisyRingLattice`, stub multisets, handshaking edge counts, chord-jump realizations
for $(N, d^{(G)}, d^{(NG)}) = (50, 2, 2)$ and $(400, 6, 2)$, and $\alpha = d^{(NG)} / d^{(G)}$.

## Main declarations

- **General noisy geometric networks**: `noisyGeometricGraph`, `noisyGeometricGraph_adj`,
  `edgeSet_noisyGeometricGraph`, `degree_noisyGeometricGraph_of_disjoint`.
- **Unit circle manifold and embeddings**: `unitCircleManifold`, `unitCircleManifold_eq_sphere`,
  `circleNodeLocation`, `circleNodeLocation_mem_unitCircleManifold`, `circleNodeLocation_injective`.
- **Cyclic distance and geometric ring lattices**: `cyclicDist`, `two_mul_cyclicDist_le`,
  `cyclicDist_triangle`, `dist_circleNodeLocation`, `ringLattice`, `ringLattice_one_eq_cycleGraph`,
  `ringLattice_eq_circulantGraph`, `ringLattice_eq_geometricGraph`, `degree_ringLattice`.
- **Noisy ring lattices, stub matching, handshaking, and noisiness**:
  `forall_ncard_neighborSet_eq_iff_isRegularOfDegree`, `IsNoisyRingLattice`, `stubMultiset`,
  `card_edgeFinset_of_isRegularOfDegree`, `not_exists_regular_card_edgeFinset_eq_mul`,
  `not_exists_regular_card_edgeFinset_fin_fifty_two`, `chordJumpGraph`,
  `isNoisyRingLattice_chordJumpGraph`, `noisyRingLatticeFifty`, `noisyRingLatticeFourHundred`,
  `noisiness`, `total_degree_eq_mul_one_add_noisiness`.

## Source correspondence

- `topologicalAnalysisTruncated.tex`, Section II.A (lines 136–148)
  and Figure 2:
  - Manifold-embedded nodes and $G = (V, E^{(G)} \cup E^{(NG)})$: `noisyGeometricGraph`,
    `edgeSet_noisyGeometricGraph`, `degree_noisyGeometricGraph_of_disjoint`.
  - Unit circle $\mathcal{M}$ and uniform nodes $\mathbf{w}^{(i)}$: `unitCircleManifold`,
    `unitCircleManifold_eq_sphere`, `circleNodeLocation`.
  - Nearest-neighbor geometric ring lattice of degree $d^{(G)} = 2k$: `cyclicDist`,
    `dist_circleNodeLocation`, `ringLattice`, `ringLattice_eq_geometricGraph`, `degree_ringLattice`.
  - $\mathrm{NRL}(N, d^{(G)}, d^{(NG)})$, stub list, and $(50, 2, 2)$ / $(400, 6, 2)$ networks:
    `IsNoisyRingLattice`, `stubMultiset`, `chordJumpGraph`, `noisyRingLatticeFifty`,
    `noisyRingLatticeFourHundred`.
  - Noisiness ratio $\alpha = d^{(NG)} / d^{(G)}$: `noisiness`, `noisiness_eq_zero_iff`,
    `noisiness_eq_one_iff`, `noisiness_fifty_two_two`, `noisiness_six_two`,
    `total_degree_eq_mul_one_add_noisiness`.

## Formalization Notes

- **Section II.A, line 140 (`arXiv:2203.01720v1`)**: The text states *"we construct
  $N \times d^{(NG)}$ non-geometric edges uniformly at random such that each node is has [sic]
  exactly $d^{(NG)}$ non-geometric edges."* Since each undirected edge pairs two stubs from the
  stub list of size $N d^{(NG)}$, the handshaking formula gives $|E^{(NG)}| = (N d^{(NG)}) / 2$
  rather than $N d^{(NG)}$ whenever $N > 0$ and $d^{(NG)} > 0$; see
  `card_edgeFinset_of_isRegularOfDegree`, `not_exists_regular_card_edgeFinset_eq_mul`, and
  `not_exists_regular_card_edgeFinset_fin_fifty_two`.
-/

public section

namespace Papers.arxiv_2203_01720

/-! ### 1. General noisy geometric networks -/

section NoisyGeometricGraph

variable {V X : Type*} [PseudoMetricSpace X]

/-- A **noisy geometric network** `SimpleGraph.geometricGraph w r ⊔ G_NG` on vertices `V` with
metric node embedding `w : V → X`, threshold `r : ℝ`, and non-geometric graph `G_NG`. -/
def noisyGeometricGraph (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) : SimpleGraph V :=
  SimpleGraph.geometricGraph w r ⊔ G_NG

/-- Definitional unfolding of `noisyGeometricGraph`. -/
theorem noisyGeometricGraph_def (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) :
    noisyGeometricGraph w r G_NG = SimpleGraph.geometricGraph w r ⊔ G_NG := by rfl

/-- Classical decidability of adjacency in `noisyGeometricGraph`. -/
noncomputable instance instDecidableRelNoisyGeometricGraphAdj (w : V → X) (r : ℝ)
    (G_NG : SimpleGraph V) :
    DecidableRel (noisyGeometricGraph w r G_NG).Adj := Classical.decRel _

/-- Adjacency in `noisyGeometricGraph w r G_NG` holds iff vertices are distinct within distance `r`
under `w`, or adjacent in `G_NG`. -/
@[simp, grind =]
theorem noisyGeometricGraph_adj (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) (u v : V) :
    (noisyGeometricGraph w r G_NG).Adj u v ↔
      (u ≠ v ∧ dist (w u) (w v) ≤ r) ∨ G_NG.Adj u v := by simp [noisyGeometricGraph]

/-- The geometric subgraph embeds into `noisyGeometricGraph w r G_NG`. -/
theorem le_noisyGeometricGraph_left (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) :
    SimpleGraph.geometricGraph w r ≤ noisyGeometricGraph w r G_NG := by exact le_sup_left

/-- The non-geometric subgraph embeds into `noisyGeometricGraph w r G_NG`. -/
theorem le_noisyGeometricGraph_right (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) :
    G_NG ≤ noisyGeometricGraph w r G_NG := by exact le_sup_right

/-- With `G_NG = ⊥`, `noisyGeometricGraph` reduces to `SimpleGraph.geometricGraph w r`. -/
@[simp, grind =]
theorem noisyGeometricGraph_bot_right (w : V → X) (r : ℝ) :
    noisyGeometricGraph w r ⊥ = SimpleGraph.geometricGraph w r := by exact sup_bot_eq _

/-- Monotonicity of `noisyGeometricGraph` in the threshold and the non-geometric subgraph. -/
theorem noisyGeometricGraph_mono (w : V → X) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {G₁ G₂ : SimpleGraph V} (hG : G₁ ≤ G₂) :
    noisyGeometricGraph w r₁ G₁ ≤ noisyGeometricGraph w r₂ G₂ := by
  exact sup_le_sup (SimpleGraph.geometricGraph_mono w hr) hG

/-- Edge-set union formula for `noisyGeometricGraph w r G_NG`. -/
theorem edgeSet_noisyGeometricGraph (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) :
    (noisyGeometricGraph w r G_NG).edgeSet =
      (SimpleGraph.geometricGraph w r).edgeSet ∪ G_NG.edgeSet := by
  rw [noisyGeometricGraph_def, SimpleGraph.edgeSet_sup]

/-- Neighbor-set decomposition of `noisyGeometricGraph w r G_NG`. -/
theorem neighborSet_noisyGeometricGraph (w : V → X) (r : ℝ) (G_NG : SimpleGraph V) (i : V) :
    (noisyGeometricGraph w r G_NG).neighborSet i =
      (SimpleGraph.geometricGraph w r).neighborSet i ∪ G_NG.neighborSet i := by
  rw [noisyGeometricGraph_def, SimpleGraph.neighborSet_sup]

/-- Degree additivity on edge-disjoint geometric and non-geometric subgraphs. -/
theorem degree_noisyGeometricGraph_of_disjoint [Fintype V] (w : V → X) (r : ℝ)
    (G_NG : SimpleGraph V) [DecidableRel G_NG.Adj]
    (hdisj : Disjoint (SimpleGraph.geometricGraph w r) G_NG) (i : V) :
    (noisyGeometricGraph w r G_NG).degree i =
      (SimpleGraph.geometricGraph w r).degree i + G_NG.degree i := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ← SimpleGraph.ncard_neighborSet, neighborSet_noisyGeometricGraph]
  exact Set.ncard_union_eq (SimpleGraph.disjoint_neighborSet.mpr hdisj i)
    (Set.toFinite _) (Set.toFinite _)

end NoisyGeometricGraph

/-! ### 2. Unit circle manifold and uniform node embeddings -/

/-- The **unit circle manifold** $\mathcal{M} = \{(a, b) \in \mathbb{R}^2 \mid a^2 + b^2 = 1\}$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def unitCircleManifold : Set (EuclideanSpace ℝ (Fin 2)) := { p | (p 0) ^ 2 + (p 1) ^ 2 = 1 }

/-- Definitional unfolding of `unitCircleManifold`. -/
theorem unitCircleManifold_def :
    unitCircleManifold = { p : EuclideanSpace ℝ (Fin 2) | (p 0) ^ 2 + (p 1) ^ 2 = 1 } := by rfl

/-- Coordinate characterization of membership in `unitCircleManifold`. -/
@[simp, grind =]
theorem mem_unitCircleManifold_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitCircleManifold ↔ (p 0) ^ 2 + (p 1) ^ 2 = 1 := by rfl

/-- `unitCircleManifold` coincides with `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem unitCircleManifold_eq_sphere :
    unitCircleManifold = Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p; rw [mem_unitCircleManifold_iff, Metric.mem_sphere, dist_zero_right]
  have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun hp ↦ (sq_eq_sq₀ (norm_nonneg p) zero_le_one).mp (by rw [hsq, hp, one_pow]),
    fun hp ↦ by rw [← hsq, hp, one_pow]⟩

/-- Uniformly spaced node embedding $\mathbf{w}^{(i)} = (\cos(2\pi i / N), \sin(2\pi i / N))$. -/
noncomputable def circleNodeLocation (N : ℕ) (i : Fin N) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / (N : ℝ)),
    Real.sin (2 * Real.pi * (i.val : ℝ) / (N : ℝ))]

/-- Definitional unfolding of `circleNodeLocation`. -/
theorem circleNodeLocation_def (N : ℕ) (i : Fin N) :
    circleNodeLocation N i =
      !₂[Real.cos (2 * Real.pi * (i.val : ℝ) / (N : ℝ)),
        Real.sin (2 * Real.pi * (i.val : ℝ) / (N : ℝ))] := by rfl

/-- First coordinate of `circleNodeLocation N i`. -/
@[simp, grind =]
theorem circleNodeLocation_apply_zero (N : ℕ) (i : Fin N) :
    circleNodeLocation N i 0 = Real.cos (2 * Real.pi * (i.val : ℝ) / (N : ℝ)) := by rfl

/-- Second coordinate of `circleNodeLocation N i`. -/
@[simp, grind =]
theorem circleNodeLocation_apply_one (N : ℕ) (i : Fin N) :
    circleNodeLocation N i 1 = Real.sin (2 * Real.pi * (i.val : ℝ) / (N : ℝ)) := by rfl

/-- Every embedded node `circleNodeLocation N i` lies on `unitCircleManifold`. -/
theorem circleNodeLocation_mem_unitCircleManifold (N : ℕ) (i : Fin N) :
    circleNodeLocation N i ∈ unitCircleManifold := by
  rw [mem_unitCircleManifold_iff, circleNodeLocation_apply_zero, circleNodeLocation_apply_one]
  exact Real.cos_sq_add_sin_sq _

/-- Norm of every embedded node `circleNodeLocation N i` equals `1`. -/
@[simp, grind =]
theorem norm_circleNodeLocation (N : ℕ) (i : Fin N) : ‖circleNodeLocation N i‖ = 1 := by
  have hmem := circleNodeLocation_mem_unitCircleManifold N i
  rwa [unitCircleManifold_eq_sphere, Metric.mem_sphere, dist_zero_right] at hmem

private lemma circleNodeLocation_eq_imp_of_le {N : ℕ} {i j : Fin N} (hle : i.val ≤ j.val)
    (h : circleNodeLocation N i = circleNodeLocation N j) : i = j := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
  have hs := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h
  simp only [circleNodeLocation_apply_zero, circleNodeLocation_apply_one] at hc hs
  let γ : ℝ := Real.pi * ((j.val : ℝ) - (i.val : ℝ)) / (N : ℝ)
  have hdiff : 2 * Real.pi * (j.val : ℝ) / (N : ℝ) - 2 * Real.pi * (i.val : ℝ) / (N : ℝ) =
      2 * γ := by dsimp [γ]; ring
  have hcos : Real.cos (2 * γ) = 1 := by
    rw [← hdiff, Real.cos_sub, hc, hs]
    have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * (j.val : ℝ) / (N : ℝ))
    linarith [sq (Real.cos (2 * Real.pi * (j.val : ℝ) / (N : ℝ))),
      sq (Real.sin (2 * Real.pi * (j.val : ℝ) / (N : ℝ)))]
  have hsin : Real.sin γ = 0 :=
    sq_eq_zero_iff.mp (by linarith [Real.cos_two_mul' γ, Real.cos_sq_add_sin_sq γ])
  have hγ_nonneg : 0 ≤ γ := by
    dsimp [γ]
    have hij : (0 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hle)
    positivity
  have hγ_lt_pi : γ < Real.pi := by
    dsimp [γ]; rw [div_lt_iff₀ hN]
    have hj : (j.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
    nlinarith [Real.pi_pos, (Nat.cast_nonneg i.val : (0 : ℝ) ≤ (i.val : ℝ))]
  have hγ_zero : γ = 0 := by
    rcases hγ_nonneg.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exact absurd hsin (Real.sin_pos_of_pos_of_lt_pi hpos hγ_lt_pi).ne'
  have hij_eq : (j.val : ℝ) - (i.val : ℝ) = 0 := by
    dsimp [γ] at hγ_zero
    rcases div_eq_zero_iff.mp hγ_zero with hmul | hN0
    · exact (mul_eq_zero.mp hmul).resolve_left Real.pi_ne_zero
    · exact absurd hN0 hN.ne'
  exact Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp hij_eq).symm)

/-- The uniform circular node embedding `circleNodeLocation N` is injective for every `N : ℕ`. -/
theorem circleNodeLocation_injective (N : ℕ) : Function.Injective (circleNodeLocation N) := by
  intro i j h
  rcases le_total i.val j.val with hij | hji
  · exact circleNodeLocation_eq_imp_of_le hij h
  · exact (circleNodeLocation_eq_imp_of_le hji h.symm).symm

/-! ### 3. Cyclic distance and geometric ring lattices -/

/-- The **cyclic step distance** `min (i - j).val (j - i).val` on `Fin N`. -/
def cyclicDist {N : ℕ} (i j : Fin N) : ℕ := min (i - j).val (j - i).val

/-- Definitional unfolding of `cyclicDist`. -/
theorem cyclicDist_def {N : ℕ} (i j : Fin N) :
    cyclicDist i j = min (i - j).val (j - i).val := by rfl

/-- `cyclicDist` from a vertex to itself is `0`. -/
@[simp, grind =]
theorem cyclicDist_self {N : ℕ} (i : Fin N) : cyclicDist i i = 0 := by
  have : NeZero N := ⟨i.pos.ne'⟩; simp [cyclicDist]

/-- Symmetry of `cyclicDist`. -/
theorem cyclicDist_comm {N : ℕ} (i j : Fin N) : cyclicDist i j = cyclicDist j i := by
  exact min_comm _ _

/-- `cyclicDist i j = 0` iff `i = j`. -/
@[simp, grind =]
theorem cyclicDist_eq_zero_iff {N : ℕ} (i j : Fin N) : cyclicDist i j = 0 ↔ i = j := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rw [cyclicDist_def, Nat.min_eq_zero_iff, Fin.val_eq_zero_iff, Fin.val_eq_zero_iff,
    sub_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

/-- Right translation invariance of `cyclicDist` under modular addition on `Fin N`. -/
@[simp, grind =]
theorem cyclicDist_add_right {N : ℕ} (i j d : Fin N) :
    cyclicDist (i + d) (j + d) = cyclicDist i j := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rw [cyclicDist_def, cyclicDist_def, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

/-- Left translation invariance of `cyclicDist` under modular addition on `Fin N`. -/
@[simp, grind =]
theorem cyclicDist_add_left {N : ℕ} (d i j : Fin N) :
    cyclicDist (d + i) (d + j) = cyclicDist i j := by
  have : NeZero N := ⟨d.pos.ne'⟩
  rw [cyclicDist_def, cyclicDist_def, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

/-- Reduction of `cyclicDist i j` to distance from `0` of the difference `i - j`. -/
theorem cyclicDist_eq_cyclicDist_sub_zero {N : ℕ} [NeZero N] (i j : Fin N) :
    cyclicDist i j = cyclicDist (i - j) 0 := by simp [cyclicDist]

private lemma val_neg_of_ne_zero {N : ℕ} [NeZero N] {x : Fin N} (hx : x ≠ 0) :
    (-x).val = N - x.val := by
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext (by simpa using h))
  have hsum : (⟨N - x.val, by omega⟩ : Fin N) + x = 0 :=
    Fin.ext (by rw [Fin.val_add, Nat.sub_add_cancel x.isLt.le, Nat.mod_self, Fin.val_zero])
  rw [(eq_neg_of_add_eq_zero_left hsum).symm]

private lemma val_sub_add_val_sub_eq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (i - j).val + (j - i).val = N := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rw [(neg_sub i j).symm, val_neg_of_ne_zero (sub_ne_zero.mpr hij)]
  have := (i - j).isLt; omega

/-- Sharp upper bound `2 * cyclicDist i j ≤ N` for all `i, j : Fin N`. -/
theorem two_mul_cyclicDist_le {N : ℕ} (i j : Fin N) : 2 * cyclicDist i j ≤ N := by
  by_cases hij : i = j
  · subst hij; simp
  · have := val_sub_add_val_sub_eq hij
    have := min_le_left (i - j).val (j - i).val; have := min_le_right (i - j).val (j - i).val
    rw [cyclicDist_def]; omega

private lemma fin_val_add_le {N : ℕ} (a b : Fin N) : (a + b).val ≤ a.val + b.val := by
  rw [Fin.val_add]; exact Nat.mod_le _ _

private lemma cyclicDist_le_val_sub_diff {N : ℕ} (a b : Fin N) :
    min (a - b).val (b - a).val ≤ a.val + b.val := by
  rcases le_total b.val a.val with h | h
  · have := Fin.sub_val_of_le h; exact (min_le_left _ _).trans (by omega)
  · have := Fin.sub_val_of_le h; exact (min_le_right _ _).trans (by omega)

/-- Triangle inequality for `cyclicDist` on `Fin N`. -/
theorem cyclicDist_triangle {N : ℕ} (i j k : Fin N) :
    cyclicDist i k ≤ cyclicDist i j + cyclicDist j k := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rcases le_total (i - j).val (j - i).val with hij | hji <;>
    rcases le_total (j - k).val (k - j).val with hjk | hkj
  · rw [cyclicDist_def i j, min_eq_left hij, cyclicDist_def j k, min_eq_left hjk]
    calc cyclicDist i k ≤ (i - k).val := min_le_left _ _
      _ = ((i - j) + (j - k)).val := congrArg Fin.val (sub_add_sub_cancel i j k).symm
      _ ≤ (i - j).val + (j - k).val := fin_val_add_le _ _
  · rw [cyclicDist_def i j, min_eq_left hij, cyclicDist_def j k, min_eq_right hkj]
    have h := cyclicDist_le_val_sub_diff (i - j) (k - j)
    rwa [sub_sub_sub_cancel_right i k j, sub_sub_sub_cancel_right k i j, ← cyclicDist_def i k] at h
  · rw [cyclicDist_def i j, min_eq_right hji, cyclicDist_def j k, min_eq_left hjk]
    have h := cyclicDist_le_val_sub_diff (j - k) (j - i)
    rw [sub_sub_sub_cancel_left k i j, sub_sub_sub_cancel_left i k j, ← cyclicDist_def i k] at h
    omega
  · rw [cyclicDist_def i j, min_eq_right hji, cyclicDist_def j k, min_eq_right hkj]
    calc cyclicDist i k ≤ (k - i).val := min_le_right _ _
      _ = ((k - j) + (j - i)).val := congrArg Fin.val (sub_add_sub_cancel k j i).symm
      _ ≤ (k - j).val + (j - i).val := fin_val_add_le _ _
      _ = (j - i).val + (k - j).val := add_comm _ _

/-- **Exact Euclidean chord-length identity**: for uniformly spaced nodes on the unit circle,
`dist (circleNodeLocation N i) (circleNodeLocation N j) = 2 * sin(π * cyclicDist i j / N)`. -/
theorem dist_circleNodeLocation (N : ℕ) (i j : Fin N) :
    dist (circleNodeLocation N i) (circleNodeLocation N j) =
      2 * Real.sin (Real.pi * (cyclicDist i j : ℝ) / (N : ℝ)) := by
  have : NeZero N := ⟨i.pos.ne'⟩
  by_cases hij : i = j
  · subst hij; simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let α : ℝ := 2 * Real.pi * (i.val : ℝ) / (N : ℝ)
  let β : ℝ := 2 * Real.pi * (j.val : ℝ) / (N : ℝ)
  let γ : ℝ := Real.pi * ((i.val : ℝ) - (j.val : ℝ)) / (N : ℝ)
  have hαβ : α - β = 2 * γ := by dsimp [α, β, γ]; ring
  have hchord_sq :
      (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 = (2 * Real.sin γ) ^ 2 := by
    have hcsub := Real.cos_sub α β
    have hc2γ : Real.cos (2 * γ) = 1 - 2 * Real.sin γ ^ 2 := by
      linarith [Real.cos_two_mul' γ, Real.cos_sq_add_sin_sq γ]
    rw [hαβ] at hcsub
    nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]
  let m : ℕ := (i - j).val
  have hm_sin_sq : Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 = Real.sin γ ^ 2 := by
    rcases le_or_gt j.val i.val with hle | hlt
    · have hmR : (m : ℝ) = (i.val : ℝ) - (j.val : ℝ) := by
        rw [show m = i.val - j.val from Fin.sub_val_of_le hle, Nat.cast_sub hle]
      dsimp [γ]; rw [hmR]
    · have hm : m = N + i.val - j.val := by
        have hadd : (⟨N + i.val - j.val, by omega⟩ : Fin N) + j = i := by
          apply Fin.ext
          rw [Fin.val_add, Nat.sub_add_cancel (by omega : j.val ≤ N + i.val),
            Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
        exact congrArg Fin.val (eq_sub_of_add_eq hadd).symm
      have hmR : (m : ℝ) = (N : ℝ) + (i.val : ℝ) - (j.val : ℝ) := by
        rw [hm, Nat.cast_sub (by omega : j.val ≤ N + i.val), Nat.cast_add]
      have harg : Real.pi * (m : ℝ) / (N : ℝ) = γ + Real.pi := by
        dsimp [γ]; rw [hmR]; field_simp [hN_ne]; ring
      rw [harg, Real.sin_add_pi, neg_sq]
  have hcyc_sin_sq :
      Real.sin (Real.pi * (cyclicDist i j : ℝ) / (N : ℝ)) ^ 2 =
        Real.sin (Real.pi * (m : ℝ) / (N : ℝ)) ^ 2 := by
    have hji : (j - i).val = N - m := by
      have hsum := val_sub_add_val_sub_eq hij; dsimp [m] at *; omega
    rw [cyclicDist_def, hji]
    rcases le_total m (N - m) with hm_le | hm_ge
    · rw [min_eq_left hm_le]
    · rw [min_eq_right hm_ge]
      have harg : Real.pi * ((N - m : ℕ) : ℝ) / (N : ℝ) =
          Real.pi - Real.pi * (m : ℝ) / (N : ℝ) := by
        rw [Nat.cast_sub (i - j).isLt.le]; field_simp [hN_ne]; ring
      rw [harg, Real.sin_pi_sub]
  let θ : ℝ := Real.pi * (cyclicDist i j : ℝ) / (N : ℝ)
  have hθ_nonneg : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ_le_pi : θ ≤ Real.pi := by
    dsimp [θ]; rw [div_le_iff₀ hN_pos]
    have h2 : (2 : ℝ) * (cyclicDist i j : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast two_mul_cyclicDist_le i j
    nlinarith [Real.pi_pos, (Nat.cast_nonneg (cyclicDist i j) : (0 : ℝ) ≤ (cyclicDist i j : ℝ))]
  have hsin_nonneg : 0 ≤ 2 * Real.sin θ := by
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ_nonneg hθ_le_pi]
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [circleNodeLocation_apply_zero, circleNodeLocation_apply_one, Real.dist_eq, sq_abs]
  change √((Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2) = 2 * Real.sin θ
  have htotal : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      (2 * Real.sin θ) ^ 2 := by dsimp [θ]; rw [hchord_sq]; nlinarith [hm_sin_sq, hcyc_sin_sq]
  rw [htotal, Real.sqrt_sq hsin_nonneg]

private lemma pi_mul_cyclicDist_div_mem_Icc {N : ℕ} (i j : Fin N) :
    Real.pi * (cyclicDist i j : ℝ) / (N : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i.pos
  refine ⟨by linarith [Real.pi_pos,
    (by positivity : 0 ≤ Real.pi * (cyclicDist i j : ℝ) / (N : ℝ))], ?_⟩
  rw [div_le_iff₀ hN]
  have h2 : (2 : ℝ) * (cyclicDist i j : ℝ) ≤ (N : ℝ) := by exact_mod_cast two_mul_cyclicDist_le i j
  nlinarith [Real.pi_pos]

/-- Euclidean chord distance between circular node locations is monotone-equivalent to
`cyclicDist`. -/
theorem dist_circleNodeLocation_le_iff {N : ℕ} (i₁ j₁ i₂ j₂ : Fin N) :
    dist (circleNodeLocation N i₁) (circleNodeLocation N j₁) ≤
      dist (circleNodeLocation N i₂) (circleNodeLocation N j₂) ↔
      cyclicDist i₁ j₁ ≤ cyclicDist i₂ j₂ := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr i₁.pos
  rw [dist_circleNodeLocation, dist_circleNodeLocation,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    Real.strictMonoOn_sin.le_iff_le (pi_mul_cyclicDist_div_mem_Icc i₁ j₁)
      (pi_mul_cyclicDist_div_mem_Icc i₂ j₂),
    div_le_div_iff_of_pos_right hN, mul_le_mul_iff_right₀ Real.pi_pos, Nat.cast_le]

/-- Euclidean chord distances between circular node locations agree iff `cyclicDist` values
agree. -/
theorem dist_circleNodeLocation_eq_iff {N : ℕ} (i₁ j₁ i₂ j₂ : Fin N) :
    dist (circleNodeLocation N i₁) (circleNodeLocation N j₁) =
      dist (circleNodeLocation N i₂) (circleNodeLocation N j₂) ↔
      cyclicDist i₁ j₁ = cyclicDist i₂ j₂ := by
  rw [le_antisymm_iff, dist_circleNodeLocation_le_iff, dist_circleNodeLocation_le_iff,
    ← le_antisymm_iff]

/-- The **$2k$-nearest-neighbor ring lattice** on `Fin N`: distinct vertices `i` and `j` are
adjacent iff `cyclicDist i j ≤ k`. -/
def ringLattice (N k : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ cyclicDist i j ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [cyclicDist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `ringLattice`. -/
theorem ringLattice_def (N k : ℕ) :
    ringLattice N k =
      { Adj := fun i j ↦ i ≠ j ∧ cyclicDist i j ≤ k
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [cyclicDist_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Computable decidability of adjacency in `ringLattice N k`. -/
instance instDecidableRelRingLatticeAdj (N k : ℕ) : DecidableRel (ringLattice N k).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ cyclicDist i j ≤ k))

/-- Adjacency criterion in `ringLattice N k`. -/
@[simp, grind =]
theorem ringLattice_adj (N k : ℕ) (i j : Fin N) :
    (ringLattice N k).Adj i j ↔ i ≠ j ∧ cyclicDist i j ≤ k := by rfl

/-- At range `k = 0`, `ringLattice N 0` is the edgeless graph `⊥`. -/
theorem ringLattice_zero (N : ℕ) : ringLattice N 0 = ⊥ := by ext i j; simp [ringLattice_adj]

/-- Monotonicity of `ringLattice N k` in the neighborhood radius `k`. -/
theorem ringLattice_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    ringLattice N k₁ ≤ ringLattice N k₂ := by exact fun _ _ h ↦ ⟨h.1, h.2.trans hk⟩

/-- At `k = 1`, `ringLattice N 1` coincides with `SimpleGraph.cycleGraph N` for every `N : ℕ`. -/
theorem ringLattice_one_eq_cycleGraph (N : ℕ) :
    ringLattice N 1 = SimpleGraph.cycleGraph N := by
  ext i j; have : NeZero N := ⟨i.pos.ne'⟩
  rw [ringLattice_adj, SimpleGraph.cycleGraph_adj', cyclicDist_def]
  by_cases hij : i = j
  · subst hij; simp
  · have := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
    have := Fin.val_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hij))
    exact ⟨fun ⟨_, _⟩ ↦ by omega, fun _ ↦ ⟨hij, by omega⟩⟩

/-- `ringLattice N k` is the circulant graph on `Fin N` with jump set
`{ d : Fin N | d ≠ 0 ∧ cyclicDist d 0 ≤ k }`. -/
theorem ringLattice_eq_circulantGraph (N k : ℕ) [NeZero N] :
    ringLattice N k = SimpleGraph.circulantGraph { d : Fin N | d ≠ 0 ∧ cyclicDist d 0 ≤ k } := by
  ext i j; rw [ringLattice_adj, SimpleGraph.circulantGraph_adj]
  simp only [Set.mem_ofPred_eq, sub_ne_zero, ← cyclicDist_eq_cyclicDist_sub_zero]
  rw [cyclicDist_comm j i]
  exact ⟨fun ⟨hne, hle⟩ ↦ ⟨hne, Or.inl ⟨hne, hle⟩⟩,
    fun ⟨hne, hor⟩ ↦ ⟨hne, hor.elim And.right And.right⟩⟩

/-- **Geometric realization of the ring lattice**: for `2 * k < N`, `ringLattice N k` is the metric
geometric graph of `circleNodeLocation N` at Euclidean threshold `2 * sin(π k / N)`. -/
theorem ringLattice_eq_geometricGraph {N k : ℕ} (hk : 2 * k < N) :
    ringLattice N k =
      SimpleGraph.geometricGraph (circleNodeLocation N)
        (2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_mem : Real.pi * (k : ℝ) / (N : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    refine ⟨by linarith [Real.pi_pos, (by positivity : 0 ≤ Real.pi * (k : ℝ) / (N : ℝ))], ?_⟩
    rw [div_le_iff₀ hN]
    have : (2 : ℝ) * (k : ℝ) < (N : ℝ) := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  ext i j; rw [ringLattice_adj, SimpleGraph.geometricGraph_adj]
  change (i ≠ j ∧ cyclicDist i j ≤ k) ↔
    i ≠ j ∧ dist (circleNodeLocation N i) (circleNodeLocation N j) ≤
      2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ))
  rw [dist_circleNodeLocation, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2),
    Real.strictMonoOn_sin.le_iff_le (pi_mul_cyclicDist_div_mem_Icc i j) hk_mem,
    div_le_div_iff_of_pos_right hN, mul_le_mul_iff_right₀ Real.pi_pos, Nat.cast_le]

/-! ### 4. Chord-jump graphs, ring-lattice degrees, and noisy ring lattices -/

/-- The **chord-jump graph** on `Fin N` with inner gap `k` and shell width `r`: distinct vertices
`i` and `j` are adjacent iff `k < cyclicDist i j ≤ k + r`. -/
def chordJumpGraph (N k r : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ k < cyclicDist i j ∧ cyclicDist i j ≤ k + r
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, by rw [cyclicDist_comm]; exact h.2.1, by rw [cyclicDist_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `chordJumpGraph`. -/
theorem chordJumpGraph_def (N k r : ℕ) :
    chordJumpGraph N k r =
      { Adj := fun i j ↦ i ≠ j ∧ k < cyclicDist i j ∧ cyclicDist i j ≤ k + r
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [cyclicDist_comm]; exact h.2.1,
          by rw [cyclicDist_comm]; exact h.2.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Computable decidability of adjacency in `chordJumpGraph N k r`. -/
instance instDecidableRelChordJumpGraphAdj (N k r : ℕ) :
    DecidableRel (chordJumpGraph N k r).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ k < cyclicDist i j ∧ cyclicDist i j ≤ k + r))

/-- Adjacency criterion in `chordJumpGraph N k r`. -/
@[simp, grind =]
theorem chordJumpGraph_adj (N k r : ℕ) (i j : Fin N) :
    (chordJumpGraph N k r).Adj i j ↔ i ≠ j ∧ k < cyclicDist i j ∧ cyclicDist i j ≤ k + r := by rfl

/-- At inner gap `k = 0`, `chordJumpGraph N 0 r` coincides with `ringLattice N r`. -/
theorem chordJumpGraph_zero_left (N r : ℕ) : chordJumpGraph N 0 r = ringLattice N r := by
  ext i j; rw [chordJumpGraph_adj, ringLattice_adj, zero_add]
  exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun ⟨hne, hle⟩ ↦
    ⟨hne, Nat.pos_of_ne_zero fun h0 ↦ hne ((cyclicDist_eq_zero_iff i j).mp h0), hle⟩⟩

/-- At shell width `r = 0`, `chordJumpGraph N k 0` is the edgeless graph `⊥`. -/
theorem chordJumpGraph_zero_right (N k : ℕ) : chordJumpGraph N k 0 = ⊥ := by
  ext i j; simp only [chordJumpGraph_adj, add_zero, SimpleGraph.bot_adj, iff_false]
  rintro ⟨_, h1, h2⟩; omega

/-- `ringLattice N k` and `chordJumpGraph N k r` are edge-disjoint for all `N, k, r`. -/
theorem disjoint_ringLattice_chordJumpGraph (N k r : ℕ) :
    Disjoint (ringLattice N k) (chordJumpGraph N k r) := by
  rw [SimpleGraph.disjoint_left]
  intro i j hring hchord
  rw [ringLattice_adj] at hring; rw [chordJumpGraph_adj] at hchord; omega

private def signedChordStep {N k r : ℕ} (h : 2 * (k + r) < N) (i : Fin N) :
    Bool × Fin r → Fin N
  | (true, t) => i + ⟨k + 1 + t.val, by omega⟩
  | (false, t) => i - ⟨k + 1 + t.val, by omega⟩

private lemma cyclicDist_signedChordStep {N k r : ℕ} (h : 2 * (k + r) < N) (i : Fin N)
    (b : Bool) (t : Fin r) :
    cyclicDist i (signedChordStep h i (b, t)) = k + 1 + t.val := by
  have : NeZero N := ⟨i.pos.ne'⟩
  let δ : Fin N := ⟨k + 1 + t.val, by omega⟩
  have hδ_ne : δ ≠ 0 := fun h0 ↦ by
    have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp [δ] at hv; omega
  have hneg : (-δ).val = N - (k + 1 + t.val) := val_neg_of_ne_zero hδ_ne
  cases b
  · simp only [signedChordStep]
    have hsub2 : i - δ - i = -δ := by rw [sub_right_comm, sub_self, zero_sub]
    rw [cyclicDist_def, sub_sub_cancel i δ, hsub2, hneg]; dsimp [δ]; omega
  · simp only [signedChordStep]
    rw [cyclicDist_def, sub_add_cancel_left i δ, add_sub_cancel_left i δ, hneg]; dsimp [δ]; omega

/-- Every vertex in `chordJumpGraph N k r` has exact degree `2 * r` whenever `2 * (k + r) < N`. -/
theorem degree_chordJumpGraph {N k r : ℕ} (h : 2 * (k + r) < N) (i : Fin N) :
    (chordJumpGraph N k r).degree i = 2 * r := by
  have : NeZero N := ⟨i.pos.ne'⟩
  rw [SimpleGraph.degree, ← (show (Finset.univ : Finset (Bool × Fin r)).card = 2 * r by
    simp [mul_comm])]
  symm; refine Finset.card_bij (fun bt _ ↦ signedChordStep h i bt) ?_ ?_ ?_
  · rintro ⟨b, t⟩ _; rw [SimpleGraph.mem_neighborFinset, chordJumpGraph_adj]
    have hcd := cyclicDist_signedChordStep h i b t
    exact ⟨fun heq ↦ by rw [← heq, cyclicDist_self] at hcd; omega, by omega, by omega⟩
  · rintro ⟨b₁, t₁⟩ _ ⟨b₂, t₂⟩ _ heq
    have hcd1 := cyclicDist_signedChordStep h i b₁ t₁
    have hcd2 := cyclicDist_signedChordStep h i b₂ t₂
    rw [heq] at hcd1
    have ht : t₁ = t₂ := Fin.ext (by omega)
    subst ht
    let δ : Fin N := ⟨k + 1 + t₁.val, by omega⟩
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by
      have hv := congrArg Fin.val h0; rw [Fin.val_zero] at hv; dsimp [δ] at hv; omega
    cases b₁ <;> cases b₂
    · rfl
    · exfalso; simp only [signedChordStep] at heq
      have h1 : (i - δ) - i = (i + δ) - i := congrArg (· - i) heq
      rw [sub_right_comm, sub_self, zero_sub, add_sub_cancel_left] at h1
      have hv := congrArg Fin.val h1; rw [val_neg_of_ne_zero hδ_ne] at hv; dsimp [δ] at hv; omega
    · exfalso; simp only [signedChordStep] at heq
      have h1 : (i + δ) - i = (i - δ) - i := congrArg (· - i) heq
      rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub] at h1
      have hv := congrArg Fin.val h1; rw [val_neg_of_ne_zero hδ_ne] at hv; dsimp [δ] at hv; omega
    · rfl
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset, chordJumpGraph_adj] at hj
    rcases hj with ⟨_, hgt, hle⟩
    let d : ℕ := cyclicDist i j
    let t : Fin r := ⟨d - (k + 1), by omega⟩
    have ht_eq : k + 1 + t.val = d := by dsimp [t]; omega
    rcases le_total (i - j).val (j - i).val with hij_le | hji_le
    · refine ⟨(false, t), Finset.mem_univ _, ?_⟩; simp only [signedChordStep]
      have hδ : (⟨k + 1 + t.val, by omega⟩ : Fin N) = i - j := by
        apply Fin.ext; dsimp only; rw [ht_eq, show d = (i - j).val from min_eq_left hij_le]
      rw [hδ, sub_sub_cancel]
    · refine ⟨(true, t), Finset.mem_univ _, ?_⟩; simp only [signedChordStep]
      have hδ : (⟨k + 1 + t.val, by omega⟩ : Fin N) = j - i := by
        apply Fin.ext; dsimp only; rw [ht_eq, show d = (j - i).val from min_eq_right hji_le]
      rw [hδ, add_sub_cancel]

/-- Regularity of `chordJumpGraph N k r` of degree `2 * r` when `2 * (k + r) < N`. -/
theorem isRegularOfDegree_chordJumpGraph {N k r : ℕ} (h : 2 * (k + r) < N) :
    (chordJumpGraph N k r).IsRegularOfDegree (2 * r) := by exact fun i ↦ degree_chordJumpGraph h i

/-- Every vertex in `ringLattice N k` has exact geometric degree `2 * k` whenever `2 * k < N`. -/
theorem degree_ringLattice {N k : ℕ} (hk : 2 * k < N) (i : Fin N) :
    (ringLattice N k).degree i = 2 * k := by
  have hdeg := degree_chordJumpGraph (N := N) (k := 0) (r := k) (by omega) i
  have heq : (chordJumpGraph N 0 k).degree i = (ringLattice N k).degree i := by
    rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet, chordJumpGraph_zero_left]
  omega

/-- `ringLattice N k` is regular of degree `2 * k` whenever `2 * k < N`. -/
theorem isRegularOfDegree_ringLattice {N k : ℕ} (hk : 2 * k < N) :
    (ringLattice N k).IsRegularOfDegree (2 * k) := by exact fun i ↦ degree_ringLattice hk i

/-! ### 5. Noisy ring lattices, stub matching, handshaking, and noisiness -/

/-- Decidability-free regularity characterization via `Set.ncard` on finite vertex sets. -/
theorem forall_ncard_neighborSet_eq_iff_isRegularOfDegree {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) :
    (∀ v : V, (H.neighborSet v).ncard = d) ↔ H.IsRegularOfDegree d := by
  simp [SimpleGraph.IsRegularOfDegree]

/-- **Noisy ring lattice predicate** $\mathrm{NRL}(N, 2k, d^{(NG)})$: `G` is formed on `Fin N`
with `2 * k < N` as `ringLattice N k ⊔ G_NG` for an edge-disjoint graph `G_NG` in which every
vertex has `d_NG` non-geometric neighbors. -/
def IsNoisyRingLattice {N : ℕ} (k d_NG : ℕ) (G_NG G : SimpleGraph (Fin N)) : Prop :=
  2 * k < N ∧ (∀ v : Fin N, (G_NG.neighborSet v).ncard = d_NG) ∧
    Disjoint (ringLattice N k) G_NG ∧ G = ringLattice N k ⊔ G_NG

/-- Definitional unfolding of `IsNoisyRingLattice`. -/
theorem isNoisyRingLattice_def {N : ℕ} (k d_NG : ℕ) (G_NG G : SimpleGraph (Fin N)) :
    IsNoisyRingLattice k d_NG G_NG G =
      (2 * k < N ∧ (∀ v : Fin N, (G_NG.neighborSet v).ncard = d_NG) ∧
        Disjoint (ringLattice N k) G_NG ∧ G = ringLattice N k ⊔ G_NG) := by rfl

/-- Logical unfolding of `IsNoisyRingLattice`. -/
@[simp, grind =]
theorem isNoisyRingLattice_iff {N : ℕ} (k d_NG : ℕ) (G_NG G : SimpleGraph (Fin N)) :
    IsNoisyRingLattice k d_NG G_NG G ↔
      2 * k < N ∧ (∀ v : Fin N, (G_NG.neighborSet v).ncard = d_NG) ∧
        Disjoint (ringLattice N k) G_NG ∧ G = ringLattice N k ⊔ G_NG := by rfl

/-- Equivalence of `IsNoisyRingLattice` with `G_NG.IsRegularOfDegree d_NG` under decidability. -/
theorem isNoisyRingLattice_iff_isRegularOfDegree {N : ℕ} (k d_NG : ℕ)
    (G_NG G : SimpleGraph (Fin N)) [DecidableRel G_NG.Adj] :
    IsNoisyRingLattice k d_NG G_NG G ↔
      2 * k < N ∧ G_NG.IsRegularOfDegree d_NG ∧
        Disjoint (ringLattice N k) G_NG ∧ G = ringLattice N k ⊔ G_NG := by
  rw [isNoisyRingLattice_iff, forall_ncard_neighborSet_eq_iff_isRegularOfDegree]

/-- Every noisy ring lattice is a `noisyGeometricGraph` over `circleNodeLocation N`. -/
theorem IsNoisyRingLattice.eq_noisyGeometricGraph {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} (h : IsNoisyRingLattice k d_NG G_NG G) :
    G = noisyGeometricGraph (circleNodeLocation N)
      (2 * Real.sin (Real.pi * (k : ℝ) / (N : ℝ))) G_NG := by
  rw [h.2.2.2, noisyGeometricGraph_def, ringLattice_eq_geometricGraph h.1]

/-- In a noisy ring lattice, `G_NG` is regular of degree `d_NG`. -/
theorem IsNoisyRingLattice.isRegularOfDegree_nonGeometric {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} [DecidableRel G_NG.Adj]
    (h : IsNoisyRingLattice k d_NG G_NG G) : G_NG.IsRegularOfDegree d_NG := by
  exact (forall_ncard_neighborSet_eq_iff_isRegularOfDegree G_NG d_NG).mp h.2.1

/-- Decidability-free total neighbor count `(G.neighborSet v).ncard = 2 * k + d_NG`. -/
theorem IsNoisyRingLattice.ncard_neighborSet_eq {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} (h : IsNoisyRingLattice k d_NG G_NG G) (v : Fin N) :
    (G.neighborSet v).ncard = 2 * k + d_NG := by
  rcases h with ⟨hk, hreg, hdisj, rfl⟩
  rw [SimpleGraph.neighborSet_sup, Set.ncard_union_eq
    (SimpleGraph.disjoint_neighborSet.mpr hdisj v) (Set.toFinite _) (Set.toFinite _),
    SimpleGraph.ncard_neighborSet, degree_ringLattice hk v, hreg v]

/-- Every node in a noisy ring lattice `G` has total degree `2 * k + d_NG`. -/
theorem IsNoisyRingLattice.degree_eq {N k d_NG : ℕ} {G_NG G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (h : IsNoisyRingLattice k d_NG G_NG G) (v : Fin N) :
    G.degree v = 2 * k + d_NG := by rw [← SimpleGraph.ncard_neighborSet, h.ncard_neighborSet_eq v]

/-- Every noisy ring lattice `G` is regular of degree `2 * k + d_NG`. -/
theorem IsNoisyRingLattice.isRegularOfDegree {N k d_NG : ℕ} {G_NG G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (h : IsNoisyRingLattice k d_NG G_NG G) :
    G.IsRegularOfDegree (2 * k + d_NG) := by exact fun v ↦ h.degree_eq v

/-- At `d_NG = 0` with `G_NG = ⊥`, `ringLattice N k` is a noisy ring lattice when `2 * k < N`. -/
theorem isNoisyRingLattice_bot {N k : ℕ} (hk : 2 * k < N) :
    IsNoisyRingLattice k 0 ⊥ (ringLattice N k) := by
  exact ⟨hk, fun _ ↦ by simp, disjoint_bot_right, (sup_bot_eq _).symm⟩

/-- **Stub-list multiset** containing each vertex `i : Fin N` with multiplicity `d_NG`. -/
def stubMultiset (N d_NG : ℕ) : Multiset (Fin N) := d_NG • (Finset.univ : Finset (Fin N)).val

/-- Definitional unfolding of `stubMultiset`. -/
theorem stubMultiset_def (N d_NG : ℕ) :
    stubMultiset N d_NG = d_NG • (Finset.univ : Finset (Fin N)).val := by rfl

/-- Total number of half-edges (stubs) in `stubMultiset N d_NG` equals `d_NG * N`. -/
@[simp, grind =]
theorem card_stubMultiset (N d_NG : ℕ) : (stubMultiset N d_NG).card = d_NG * N := by
  simp [stubMultiset]

/-- Commuted form `(stubMultiset N d_NG).card = N * d_NG`. -/
theorem card_stubMultiset_eq_mul (N d_NG : ℕ) : (stubMultiset N d_NG).card = N * d_NG := by
  rw [card_stubMultiset, mul_comm]

/-- Each vertex `i : Fin N` occurs with multiplicity `d_NG` in `stubMultiset N d_NG`. -/
@[simp, grind =]
theorem count_stubMultiset {N : ℕ} (d_NG : ℕ) (i : Fin N) :
    Multiset.count i (stubMultiset N d_NG) = d_NG := by
  rw [stubMultiset, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem (Finset.univ : Finset (Fin N)).nodup (Finset.mem_univ i), mul_one]

/-- **Handshaking identity**: for `d_NG`-regular `G_NG` on `Fin N`, `2 * #E(G_NG) = N * d_NG`. -/
theorem two_mul_card_edgeFinset_of_isRegularOfDegree {N d_NG : ℕ}
    {G_NG : SimpleGraph (Fin N)} [DecidableRel G_NG.Adj] (hreg : G_NG.IsRegularOfDegree d_NG) :
    2 * G_NG.edgeFinset.card = N * d_NG := by
  rw [← G_NG.sum_degrees_eq_twice_card_edges]
  calc ∑ v : Fin N, G_NG.degree v = ∑ _v : Fin N, d_NG := Finset.sum_congr rfl fun v _ ↦ hreg v
    _ = N * d_NG := by simp

/-- **Exact edge count of a `d_NG`-regular simple graph on `Fin N`**: `(N * d_NG) / 2`. -/
theorem card_edgeFinset_of_isRegularOfDegree {N d_NG : ℕ}
    {G_NG : SimpleGraph (Fin N)} [DecidableRel G_NG.Adj] (hreg : G_NG.IsRegularOfDegree d_NG) :
    G_NG.edgeFinset.card = (N * d_NG) / 2 := by
  have h2 := two_mul_card_edgeFinset_of_isRegularOfDegree hreg; omega

/-- For `0 < N` and `0 < d_NG`, no `d_NG`-regular simple graph on `Fin N` has `N * d_NG` edges. -/
theorem not_exists_regular_card_edgeFinset_eq_mul {N d_NG : ℕ} (hN : 0 < N) (hd : 0 < d_NG) :
    ¬ ∃ (G_NG : SimpleGraph (Fin N)) (_ : DecidableRel G_NG.Adj),
      G_NG.IsRegularOfDegree d_NG ∧ G_NG.edgeFinset.card = N * d_NG := by
  rintro ⟨G_NG, hdec, hreg, hcard⟩
  have h2 := @two_mul_card_edgeFinset_of_isRegularOfDegree N d_NG G_NG hdec hreg
  have hsame : G_NG.edgeFinset =
      @SimpleGraph.edgeFinset _ G_NG (@SimpleGraph.fintypeEdgeSet _ G_NG _ hdec) := by ext; simp
  rw [hsame] at hcard; have hpos : 0 < N * d_NG := Nat.mul_pos hN hd; omega

/-- At $(N, d^{(NG)}) = (50, 2)$, no $2$-regular simple graph on `Fin 50` has $50 \times 2$
edges. -/
theorem not_exists_regular_card_edgeFinset_fin_fifty_two :
    ¬ ∃ (G_NG : SimpleGraph (Fin 50)) (_ : DecidableRel G_NG.Adj),
      G_NG.IsRegularOfDegree 2 ∧ G_NG.edgeFinset.card = 50 * 2 := by
  exact not_exists_regular_card_edgeFinset_eq_mul (by decide) (by decide)

/-- Edge count of `ringLattice N k` equals `N * k` whenever `2 * k < N`. -/
theorem card_edgeFinset_ringLattice {N k : ℕ} (hk : 2 * k < N) :
    (ringLattice N k).edgeFinset.card = N * k := by
  have h2 := (two_mul_card_edgeFinset_of_isRegularOfDegree (isRegularOfDegree_ringLattice hk)).trans
    (show N * (2 * k) = 2 * (N * k) by ring)
  omega

/-- Edge count of any noisy ring lattice `G` equals `N * k + (N * d_NG) / 2`. -/
theorem IsNoisyRingLattice.card_edgeFinset_eq {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} [Fintype G.edgeSet] (h : IsNoisyRingLattice k d_NG G_NG G) :
    G.edgeFinset.card = N * k + (N * d_NG) / 2 := by
  classical
  have hG0 := two_mul_card_edgeFinset_of_isRegularOfDegree h.isRegularOfDegree
  have hsame : G.edgeFinset = @SimpleGraph.edgeFinset _ G G.fintypeEdgeSet := by ext; simp
  rw [hsame]
  have hG : 2 * (@SimpleGraph.edgeFinset _ G G.fintypeEdgeSet).card = 2 * (N * k) + N * d_NG :=
    hG0.trans (by ring)
  have hNG := two_mul_card_edgeFinset_of_isRegularOfDegree h.isRegularOfDegree_nonGeometric
  omega

/-- **Deterministic chord-jump realization of `IsNoisyRingLattice`**: when `2 * (k + r) < N`,
`ringLattice N k ⊔ chordJumpGraph N k r` is a noisy ring lattice of degrees `2 * k` and `2 * r`. -/
theorem isNoisyRingLattice_chordJumpGraph {N k r : ℕ} (h : 2 * (k + r) < N) :
    IsNoisyRingLattice k (2 * r) (chordJumpGraph N k r)
      (ringLattice N k ⊔ chordJumpGraph N k r) := by
  refine ⟨by omega, fun v ↦ ?_, disjoint_ringLattice_chordJumpGraph N k r, rfl⟩
  rw [SimpleGraph.ncard_neighborSet]; exact degree_chordJumpGraph h v

/-- Concrete noisy ring lattice on `Fin 50` with $(d^{(G)}, d^{(NG)}) = (2, 2)$. -/
abbrev noisyRingLatticeFifty : SimpleGraph (Fin 50) := ringLattice 50 1 ⊔ chordJumpGraph 50 1 1

/-- `noisyRingLatticeFifty` satisfies `IsNoisyRingLattice 1 2`. -/
theorem isNoisyRingLattice_fifty :
    IsNoisyRingLattice 1 2 (chordJumpGraph 50 1 1) noisyRingLatticeFifty := by
  exact isNoisyRingLattice_chordJumpGraph (by omega)

/-- Every vertex of `noisyRingLatticeFifty` has total degree `4`. -/
theorem degree_noisyRingLatticeFifty (i : Fin 50) : noisyRingLatticeFifty.degree i = 4 := by
  exact isNoisyRingLattice_fifty.degree_eq i

/-- `chordJumpGraph 50 1 1` is $2$-regular with $(50 \times 2) / 2 = 50$ undirected edges. -/
theorem card_edgeFinset_chordJumpGraph_fifty : (chordJumpGraph 50 1 1).edgeFinset.card = 50 := by
  rw [card_edgeFinset_of_isRegularOfDegree (isRegularOfDegree_chordJumpGraph (by omega))]

/-- Total undirected edge count of `noisyRingLatticeFifty` is $50 + 50 = 100$. -/
theorem card_edgeFinset_noisyRingLatticeFifty : noisyRingLatticeFifty.edgeFinset.card = 100 := by
  rw [isNoisyRingLattice_fifty.card_edgeFinset_eq]

/-- Concrete noisy ring lattice on `Fin 400` with $(d^{(G)}, d^{(NG)}) = (6, 2)$. -/
abbrev noisyRingLatticeFourHundred : SimpleGraph (Fin 400) :=
  ringLattice 400 3 ⊔ chordJumpGraph 400 3 1

/-- `noisyRingLatticeFourHundred` satisfies `IsNoisyRingLattice 3 2`. -/
theorem isNoisyRingLattice_fourHundred :
    IsNoisyRingLattice 3 2 (chordJumpGraph 400 3 1) noisyRingLatticeFourHundred := by
  exact isNoisyRingLattice_chordJumpGraph (by omega)

/-- Every vertex of `noisyRingLatticeFourHundred` has total degree `8`. -/
theorem degree_noisyRingLatticeFourHundred (i : Fin 400) :
    noisyRingLatticeFourHundred.degree i = 8 := by exact isNoisyRingLattice_fourHundred.degree_eq i

/-- Total undirected edge count of `noisyRingLatticeFourHundred` is $1200 + 400 = 1600$. -/
theorem card_edgeFinset_noisyRingLatticeFourHundred :
    noisyRingLatticeFourHundred.edgeFinset.card = 1600 := by
  rw [isNoisyRingLattice_fourHundred.card_edgeFinset_eq]

/-! ### 6. Noisiness ratio $\alpha = d^{(NG)} / d^{(G)}$ -/

/-- The **noisiness ratio** $\alpha = d^{(NG)} / d^{(G)}$ of non-geometric to geometric degree. -/
noncomputable def noisiness (d_G d_NG : ℕ) : ℝ := (d_NG : ℝ) / (d_G : ℝ)

/-- Definitional unfolding of `noisiness`. -/
theorem noisiness_def : noisiness = fun d_G d_NG : ℕ ↦ (d_NG : ℝ) / (d_G : ℝ) := by rfl

/-- Evaluation of `noisiness d_G d_NG`. -/
@[simp, grind =]
theorem noisiness_apply (d_G d_NG : ℕ) : noisiness d_G d_NG = (d_NG : ℝ) / (d_G : ℝ) := by rfl

/-- Nonnegativity of `noisiness d_G d_NG`. -/
theorem noisiness_nonneg (d_G d_NG : ℕ) : 0 ≤ noisiness d_G d_NG := by
  rw [noisiness_apply]; positivity

/-- For `0 < d_G`, `noisiness d_G d_NG = 0` iff `d_NG = 0`. -/
theorem noisiness_eq_zero_iff {d_G d_NG : ℕ} (hd : 0 < d_G) :
    noisiness d_G d_NG = 0 ↔ d_NG = 0 := by
  have hd' : (d_G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [noisiness_apply, div_eq_zero_iff]; simp [hd']

/-- For `0 < d_G`, `0 < noisiness d_G d_NG` iff `0 < d_NG`. -/
theorem noisiness_pos_iff {d_G d_NG : ℕ} (hd : 0 < d_G) :
    0 < noisiness d_G d_NG ↔ 0 < d_NG := by
  rw [noisiness_apply, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hd), Nat.cast_pos]

/-- For `0 < d_G`, `noisiness d_G d_NG = 1` iff `d_NG = d_G`. -/
theorem noisiness_eq_one_iff {d_G d_NG : ℕ} (hd : 0 < d_G) :
    noisiness d_G d_NG = 1 ↔ d_NG = d_G := by
  rw [noisiness_apply, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hd.ne'), Nat.cast_inj]

/-- For `0 < d_G`, `noisiness d_G d_NG ≤ 1` iff `d_NG ≤ d_G`. -/
theorem noisiness_le_one_iff {d_G d_NG : ℕ} (hd : 0 < d_G) :
    noisiness d_G d_NG ≤ 1 ↔ d_NG ≤ d_G := by
  rw [noisiness_apply, div_le_one (Nat.cast_pos.mpr hd), Nat.cast_le]

/-- Benchmark noisiness value $\alpha = 2 / 2 = 1$ for $(d^{(G)}, d^{(NG)}) = (2, 2)$. -/
theorem noisiness_fifty_two_two : noisiness 2 2 = 1 := by norm_num [noisiness]

/-- Benchmark noisiness value $\alpha = 2 / 6 = 1 / 3$ for $(d^{(G)}, d^{(NG)}) = (6, 2)$. -/
theorem noisiness_six_two : noisiness 6 2 = 1 / 3 := by norm_num [noisiness]

/-- Total degree identity $(d^{(G)} + d^{(NG)}) = d^{(G)} (1 + \alpha)$ in `ℝ` for `0 < d_G`. -/
theorem total_degree_eq_mul_one_add_noisiness {d_G d_NG : ℕ} (hd : 0 < d_G) :
    ((d_G + d_NG : ℕ) : ℝ) = (d_G : ℝ) * (1 + noisiness d_G d_NG) := by
  have hd' : (d_G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [noisiness_apply, Nat.cast_add]; field_simp [hd']

/-- In any noisy ring lattice `IsNoisyRingLattice k d_NG G_NG G` with `0 < k`, each vertex's real
degree satisfies `(G.degree v : ℝ) = (2 * k : ℝ) * (1 + noisiness (2 * k) d_NG)`. -/
theorem IsNoisyRingLattice.cast_degree_eq_mul_one_add_noisiness {N k d_NG : ℕ}
    {G_NG G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (h : IsNoisyRingLattice k d_NG G_NG G) (hk : 0 < k) (v : Fin N) :
    (G.degree v : ℝ) = ((2 * k : ℕ) : ℝ) * (1 + noisiness (2 * k) d_NG) := by
  rw [h.degree_eq v]; exact total_degree_eq_mul_one_add_noisiness (by omega)

end Papers.arxiv_2203_01720
