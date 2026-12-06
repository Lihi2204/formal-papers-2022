module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BrooksStability.Defs
public import PaperLib.Combinatorics.SimpleGraph.BrooksStability.MolloyReed
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import PaperLib.Combinatorics.SimpleGraph.Degeneracy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Critical Subgraph Structure Near the Brooks Stability Threshold

Formalizes the `(c + 1)`-vertex-critical subgraph order, intersection, pairwise-intersection, and
connected-union bounds from Section 2 (lines 142–195) of Stijn Cambie, John Haslegrave, and Ross J.
Kang, *When removing an independent set is optimal for reducing the chromatic number*
(`arXiv:2203.13833v2`, *European J. Combin.* **115** (2024), 103781, source `ivs5.tex`).

For a finite simple graph $G$ of sufficiently large maximum degree $\Delta$ and chromatic number
$\chi(G) = c + 1$ with $c \ge \Delta + 1 - k_\Delta$
($k_\Delta = \lfloor \sqrt{\Delta + 1/4} - 3/2 \rfloor$), we establish:
1. Existence of a `(c + 1)`-vertex-critical subgraph of order at most $\Delta + 1$, and the bound
   $|H| \le \Delta + 1$ for every `(c + 1)`-vertex-critical subgraph $H$ of $G$ (Theorem 4).
2. The intersection and neighborhood bound $|H_2 \setminus H_1| \le k_\Delta$ and minimum
   cross-degree $c - k_\Delta + 1$ into $H_1$ whenever $H_1$ and $H_2$ are intersecting
   `(c + 1)`-vertex-critical subgraphs of $G$ (Claim 6), together with transitivity of
   non-disjointness.
3. Pairwise intersection of all `(c + 1)`-vertex-critical subgraphs $H_i, H_j$ in any connected
   union $\mathcal{C} = \bigcup_i H_i$ (Claim 7).
4. The strict upper bound $|\mathcal{C}| < \Delta + 1 + k_\Delta$ (hence
   $|\mathcal{C}| \le \Delta + 1 + k_\Delta$) for every connected union $\mathcal{C}$ of
   `(c + 1)`-vertex-critical subgraphs of $G$ (Proposition 5).

All declarations live in `namespace Papers.arxiv_2203_13833` and rely on standard Lean axioms
together with the Molloy–Reed Brooks-stability megatheorem
`PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin`.

## Main declarations

- **Thresholds and degree helpers**:
  `Papers.arxiv_2203_13833.molloyReedThreshold`,
  `Papers.arxiv_2203_13833.upperBoundThreshold`,
  `Papers.arxiv_2203_13833.le_of_chromaticNumber_eq_succ`,
  `Papers.arxiv_2203_13833.brooksThresholdK_bounds_of_thirty_three_le`.
- **Molloy–Reed critical-subgraph order bounds (Theorem 4)**:
  `Papers.arxiv_2203_13833.exists_induce_card_le_isVertexCritical_of_threshold`,
  `Papers.arxiv_2203_13833.exists_subgraph_isVertexCritical_of_maxDegree_le_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_subgraph_isVertexCritical_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_natCard_verts_le_of_subgraph_isVertexCritical`,
  `Papers.arxiv_2203_13833.exists_card_le_of_induce_isVertexCritical`.
- **Intersection structure of critical subgraphs (Claim 6)**:
  `Papers.arxiv_2203_13833.inter_nonempty_trans_of_threshold`,
  `Papers.arxiv_2203_13833.exists_le_ncard_neighbors_of_isVertexCritical_inter`,
  `Papers.arxiv_2203_13833.exists_ncard_sdiff_le_and_le_ncard_neighbors_of_isVertexCritical_inter`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_trans_of_isVertexCritical`.
- **Pairwise intersection in connected unions (Claim 7)**:
  `Papers.arxiv_2203_13833.inter_nonempty_iSup_isVertexCritical_of_threshold`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_iSup_isVertexCritical_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_iSup_isVertexCritical_of_maxDegree_le`.
- **Small connected unions of critical subgraphs (Proposition 5)**:
  `Papers.arxiv_2203_13833.isVertexCritical_connected`,
  `Papers.arxiv_2203_13833.natCard_iSup_isVertexCritical_lt_of_threshold`,
  `Papers.arxiv_2203_13833.exists_natCard_iSup_isVertexCritical_lt_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_natCard_iSup_isVertexCritical_lt_of_maxDegree_le`,
  `Papers.arxiv_2203_13833.exists_natCard_sSup_finset_isVertexCritical_lt_of_maxDegree_le`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 2 (lines 142–195):
- Theorem 4 (lines 145–152):
  `Papers.arxiv_2203_13833.exists_subgraph_isVertexCritical_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_subgraph_isVertexCritical_of_maxDegree_le_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_natCard_verts_le_of_subgraph_isVertexCritical`,
  `Papers.arxiv_2203_13833.exists_card_le_of_induce_isVertexCritical`.
- Claim 6 (lines 163–182):
  `Papers.arxiv_2203_13833.exists_le_ncard_neighbors_of_isVertexCritical_inter`,
  `Papers.arxiv_2203_13833.exists_ncard_sdiff_le_and_le_ncard_neighbors_of_isVertexCritical_inter`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_trans_of_isVertexCritical`.
- Claim 7 (lines 184–189):
  `Papers.arxiv_2203_13833.inter_nonempty_iSup_isVertexCritical_of_threshold`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_iSup_isVertexCritical_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_inter_nonempty_iSup_isVertexCritical_of_maxDegree_le`.
- Proposition 5 (lines 156–160, 190–195):
  `Papers.arxiv_2203_13833.exists_natCard_iSup_isVertexCritical_lt_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_natCard_iSup_isVertexCritical_lt_of_maxDegree_le`,
  `Papers.arxiv_2203_13833.exists_natCard_sSup_finset_isVertexCritical_lt_of_maxDegree_le`.

## Formalization notes

Proposition 5 in `ivs5.tex` states $|\mathcal{C}| \le \Delta + 1 + k_\Delta$; the Lean theorems
establish the strictly stronger bound $|\mathcal{C}| < \Delta + 1 + k_\Delta$, which directly
implies the manuscript's bound.
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open PaperLib.SimpleGraph (exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin)
open scoped Finset

/-! ### 1. Universe-Independent Molloy–Reed Threshold and Critical Subgraph Order Bounds -/

section MolloyReed

/-- Explicit maximum-degree threshold extracted from the Molloy–Reed Brooks-stability theorem on
canonical finite vertex types. -/
noncomputable def molloyReedThreshold : ℕ :=
  exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin.choose

lemma molloyReedThreshold_def :
    molloyReedThreshold =
      exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin.choose := by rfl

/-- Uniform maximum-degree threshold `max molloyReedThreshold 33` above which both the
Molloy–Reed critical-subgraph bound and the quadratic Brooks-threshold inequalities hold. -/
noncomputable def upperBoundThreshold : ℕ := max molloyReedThreshold 33

lemma upperBoundThreshold_def : upperBoundThreshold = max molloyReedThreshold 33 := by rfl

/-- The Molloy–Reed threshold does not exceed `upperBoundThreshold`. -/
theorem molloyReedThreshold_le_upperBoundThreshold :
    molloyReedThreshold ≤ upperBoundThreshold := le_max_left _ _

/-- The quadratic-regime threshold `33` does not exceed `upperBoundThreshold`. -/
theorem thirty_three_le_upperBoundThreshold :
    33 ≤ upperBoundThreshold := le_max_right _ _

private lemma maxDegree_comap_equiv_le {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ W)
    [DecidableRel (G.comap e.symm).Adj] {Δ : ℕ} (hdeg : G.maxDegree ≤ Δ) :
    (G.comap e.symm).maxDegree ≤ Δ :=
  maxDegree_le_of_forall_degree_le _ Δ fun w ↦
    ((card_neighborFinset_eq_degree _ w).symm.le.trans
      ((Finset.card_le_card_of_injOn e.symm
        (fun z hz ↦ Finset.mem_coe.mpr
          ((mem_neighborFinset G _ _).mpr ((mem_neighborFinset (G.comap e.symm) w z).mp hz)))
        (fun _ _ _ _ h ↦ e.symm.injective h)).trans
        (card_neighborFinset_eq_degree G (e.symm w)).le)).trans
      ((G.degree_le_maxDegree (e.symm w)).trans hdeg)

private lemma coe_maxDegree_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (H : G.Subgraph) [Fintype H.verts] [DecidableRel H.coe.Adj] :
    H.coe.maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ G.maxDegree fun v ↦
    ((card_neighborFinset_eq_degree _ v).symm.le.trans
      ((Finset.card_le_card_of_injOn Subtype.val
        (fun w hw ↦ Finset.mem_coe.mpr ((mem_neighborFinset G v.1 w.1).mpr
          (H.coe_adj_sub v w ((mem_neighborFinset H.coe v w).mp hw))))
        (fun _ _ _ _ h ↦ Subtype.ext h)).trans
        (card_neighborFinset_eq_degree G v.1).le)).trans (G.degree_le_maxDegree v.1)

private lemma colorable_iff_of_molloyReedThreshold {Δ : ℕ} (hΔ : molloyReedThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) :
    G.Colorable c ↔ ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by intro x y; simp }
  exact (colorable_congr φ).trans
    ((exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin.choose_spec hΔ
      (G.comap e.symm) (maxDegree_comap_equiv_le G e hdeg) hc).trans
      φ.forall_induce_card_le_colorable_iff.symm)

/-- Above `molloyReedThreshold`, every finite simple graph `G` with `G.maxDegree ≤ Δ`,
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `¬ G.Colorable c` has an induced `(c + 1)`-critical
subgraph on at most `Δ + 1` vertices. -/
theorem exists_induce_card_le_isVertexCritical_of_threshold {Δ : ℕ}
    (hΔ : molloyReedThreshold ≤ Δ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) (hnc : ¬ G.Colorable c) :
    ∃ S : Finset V, #S ≤ Δ + 1 ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1) := by
  have hnot : ¬ ∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).Colorable c :=
    fun hall ↦ hnc ((colorable_iff_of_molloyReedThreshold hΔ G hdeg hc).mpr hall)
  push Not at hnot; obtain ⟨S₀, hS₀, hnc₀⟩ := hnot
  obtain ⟨S, _, hSle, hcrit⟩ := exists_subset_card_le_isVertexCritical_of_not_colorable hS₀ hnc₀
  exact ⟨S, hSle, hcrit⟩

private lemma natCard_verts_le_of_threshold {Δ : ℕ} (hΔ : molloyReedThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c)
    {H : G.Subgraph} (hcrit : H.coe.IsVertexCritical (c + 1)) :
    Nat.card H.verts ≤ Δ + 1 := by
  classical
  simpa [Nat.card_eq_fintype_card] using hcrit.card_le_of_colorable_iff_forall_induce_card_le
    (colorable_iff_of_molloyReedThreshold hΔ H.coe ((coe_maxDegree_le H).trans hdeg) hc)

private lemma chromaticNumber_le_maxDegree_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.chromaticNumber ≤ (G.maxDegree + 1 : ℕ) :=
  G.chromaticNumber_le_degeneracy_add_one.trans
    (by have := G.degeneracy_le_maxDegree; exact_mod_cast Nat.add_le_add_right this 1)

/-- If a finite simple graph `G` satisfies `G.maxDegree ≤ Δ` and `G.chromaticNumber = c + 1`,
then `c ≤ Δ`. -/
theorem le_of_chromaticNumber_eq_succ {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {Δ c : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (hchi : G.chromaticNumber = (c + 1 : ℕ)) : c ≤ Δ :=
  Nat.succ_le_succ_iff.mp <| Nat.cast_le.mp <|
    hchi ▸ (chromaticNumber_le_maxDegree_add_one G).trans (Nat.cast_le.mpr (by omega))

/-- For sufficiently large `Δ`, every finite simple graph `G` with `G.maxDegree ≤ Δ`,
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `G.chromaticNumber = c + 1` contains a
`(c + 1)`-vertex-critical subgraph `H : G.Subgraph` satisfying `Nat.card H.verts ≤ Δ + 1`. -/
theorem exists_subgraph_isVertexCritical_of_maxDegree_le_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        ∃ H : G.Subgraph, Nat.card H.verts ≤ Δ + 1 ∧ H.coe.IsVertexCritical (c + 1) := by
  refine ⟨molloyReedThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi
  have hnc : ¬ G.Colorable c :=
    (chromaticNumber_eq_iff_colorable_not_colorable.mp (by simpa using hchi)).2
  exact exists_induce_card_le_isVertexCritical_iff_exists_subgraph.mp
    (exists_induce_card_le_isVertexCritical_of_threshold hΔ G hdeg hc hnc)

/-- **Molloy–Reed critical-subgraph theorem**: for sufficiently large `Δ`, every finite simple
graph `G` of maximum degree `Δ` and chromatic number `c + 1` with
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` contains a `(c + 1)`-vertex-critical subgraph `H` of order
at most `Δ + 1`. -/
theorem exists_subgraph_isVertexCritical_of_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        ∃ H : G.Subgraph, Nat.card H.verts ≤ Δ + 1 ∧ H.coe.IsVertexCritical (c + 1) := by
  obtain ⟨Δ₀, h⟩ := exists_subgraph_isVertexCritical_of_maxDegree_le_brooksThresholdK
  refine ⟨Δ₀, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi
  exact h hΔ G hdeg.le hc hchi

/-- For sufficiently large `Δ`, in any finite simple graph `G` with `G.maxDegree ≤ Δ` and
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, every `(c + 1)`-vertex-critical subgraph `H : G.Subgraph`
has at most `Δ + 1` vertices. -/
theorem exists_natCard_verts_le_of_subgraph_isVertexCritical :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ H : G.Subgraph, H.coe.IsVertexCritical (c + 1) → Nat.card H.verts ≤ Δ + 1 := by
  refine ⟨molloyReedThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc H hcrit
  exact natCard_verts_le_of_threshold hΔ G hdeg hc hcrit

/-- For sufficiently large `Δ`, in any finite simple graph `G` with `G.maxDegree ≤ Δ` and
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, every vertex subset `S : Finset V` whose induced subgraph
`G.induce S` is `(c + 1)`-vertex-critical satisfies `#S ≤ Δ + 1`. -/
theorem exists_card_le_of_induce_isVertexCritical :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ S : Finset V, (G.induce (S : Set V)).IsVertexCritical (c + 1) → #S ≤ Δ + 1 := by
  refine ⟨molloyReedThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc S hScrit
  simpa [Subgraph.induce_verts] using natCard_verts_le_of_threshold hΔ G hdeg hc
    (H := (⊤ : G.Subgraph).induce (S : Set V)) (G.induce_eq_coe_induce_top (S : Set V) ▸ hScrit)

end MolloyReed

/-! ### 2. Intersection Structure of `(c + 1)`-Vertex-Critical Subgraphs -/

section CriticalIntersection

/-- Whenever `33 ≤ Δ`, the Brooks threshold `brooksThresholdK Δ` is a natural number `k ≥ 4`
satisfying `(k + 1) * (k + 2) ≤ Δ` and `8 * k < Δ`. -/
theorem brooksThresholdK_bounds_of_thirty_three_le {Δ : ℕ} (hΔ : 33 ≤ Δ) :
    ∃ k : ℕ, 4 ≤ k ∧ (k : ℤ) = brooksThresholdK Δ ∧ (k + 1) * (k + 2) ≤ Δ ∧ 8 * k < Δ := by
  have h4 : (4 : ℤ) ≤ brooksThresholdK Δ :=
    (le_brooksThresholdK_iff (by omega : (-1 : ℤ) ≤ 4)).mpr (by omega)
  have hcast : ((brooksThresholdK Δ).toNat : ℤ) = brooksThresholdK Δ :=
    Int.toNat_of_nonneg (by omega)
  set k := (brooksThresholdK Δ).toNat
  have hquadZ : ((k : ℤ) + 1) * ((k : ℤ) + 2) ≤ (Δ : ℤ) :=
    hcast.symm ▸ mul_le_of_brooksThresholdK Δ
  have hquad : (k + 1) * (k + 2) ≤ Δ := by exact_mod_cast hquadZ
  exact ⟨k, by omega, hcast, hquad, by by_cases hk5 : 5 ≤ k <;> [nlinarith; omega]⟩

private lemma le_ncard_subgraph_adj_of_isVertexCritical {V : Type*} [Finite V]
    {G : SimpleGraph V} {H : G.Subgraph} {c : ℕ} (hcrit : H.coe.IsVertexCritical (c + 1))
    {u : V} (hu : u ∈ H.verts) : c ≤ {z ∈ H.verts | H.Adj u z}.ncard := by
  classical
  have := Fintype.ofFinite V
  have hdeg := hcrit.le_degree_of_succ ⟨u, hu⟩; rw [← ncard_neighborSet] at hdeg
  have himg : Subtype.val '' H.coe.neighborSet ⟨u, hu⟩ = {z ∈ H.verts | H.Adj u z} := by
    ext z; simp
  rwa [← Set.ncard_image_of_injective _ Subtype.val_injective, himg] at hdeg

private lemma parabola_le_of_mul_le {x y c k Δ : ℕ} (hc_nat : Δ + 1 ≤ c + k)
    (hquad : (k + 1) * (k + 2) ≤ Δ) (hx_lt_c : x < c) (hxy : x + y ≤ c + k)
    (hmul : x * (c - x) ≤ k * y) : x ≤ k := by
  by_contra hgt; push Not at hgt
  have hmZ : (x : ℤ) * ((c : ℤ) - x) ≤ (k : ℤ) * (y : ℤ) := by
    have hZ : ((x * (c - x) : ℕ) : ℤ) ≤ ((k * y : ℕ) : ℤ) := by exact_mod_cast hmul
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hx_lt_c.le] at hZ
  have hparab : ((x : ℤ) - k) * ((c : ℤ) - x) ≤ (k : ℤ) ^ 2 := by
    have hky : (k : ℤ) * (y : ℤ) ≤ (k : ℤ) * ((c : ℤ) + k - x) :=
      mul_le_mul_of_nonneg_left (by omega) (Nat.cast_nonneg k)
    have hid₁ : (k : ℤ) * ((c : ℤ) + k - x) - (x : ℤ) * ((c : ℤ) - x) =
        (k : ℤ) ^ 2 - ((x : ℤ) - k) * ((c : ℤ) - x) := by ring
    linarith
  have hconc : (c : ℤ) - k - 1 ≤ ((x : ℤ) - k) * ((c : ℤ) - x) := by
    have hprod : 0 ≤ ((x : ℤ) - (k + 1)) * ((c : ℤ) - 1 - x) := mul_nonneg (by omega) (by omega)
    have hid₂ : ((x : ℤ) - (k + 1)) * ((c : ℤ) - 1 - x) =
        ((x : ℤ) - k) * ((c : ℤ) - x) - ((c : ℤ) - k - 1) := by ring
    linarith
  have hquadZ : ((k : ℤ) + 1) * ((k : ℤ) + 2) ≤ (Δ : ℤ) := by exact_mod_cast hquad
  have hid₃ : ((k : ℤ) + 1) * ((k : ℤ) + 2) = (k : ℤ) ^ 2 + 3 * k + 2 := by ring
  have hcZ : (Δ : ℤ) + 1 ≤ (c : ℤ) + k := by exact_mod_cast hc_nat
  linarith

private lemma card_sdiff_insert_filter_le {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (H : G.Subgraph) [DecidableRel H.Adj] {S : Finset V} {v₀ : V} {Δ c k : ℕ}
    (hv₀ : v₀ ∈ S) (hS_le : #S ≤ Δ + 1) (hdeg_v₀ : c ≤ #(S.filter (fun z ↦ H.Adj v₀ z)))
    (hΔc : Δ - c ≤ k) :
    #(S \ insert v₀ (S.filter (fun z ↦ H.Adj v₀ z))) ≤ k := by
  let N₀ := S.filter (fun z ↦ H.Adj v₀ z)
  have hsub : insert v₀ N₀ ⊆ S := Finset.insert_subset_iff.mpr ⟨hv₀, Finset.filter_subset _ _⟩
  have hnot : v₀ ∉ N₀ := fun h ↦ H.loopless.irrefl v₀ (Finset.mem_filter.mp h).2
  have hc₀ : c ≤ #N₀ := hdeg_v₀
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem hnot]
  omega

private lemma card_union_verts_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H₁ H₂ : G.Subgraph} [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
    {S₁ S₂ : Finset V} {Δ c k : ℕ} (hdeg : G.maxDegree ≤ Δ) (hΔc : Δ - c ≤ k)
    (hS1 : #S₁ ≤ Δ + 1) (hS2 : #S₂ ≤ Δ + 1)
    (hdeg₁ : ∀ u ∈ S₁, c ≤ #(S₁.filter (fun z ↦ H₁.Adj u z)))
    (hdeg₂ : ∀ u ∈ S₂, c ≤ #(S₂.filter (fun z ↦ H₂.Adj u z)))
    {v₀ : V} (hv₀₁ : v₀ ∈ S₁) (hv₀₂ : v₀ ∈ S₂) :
    #(S₁ ∪ S₂) ≤ Δ + 1 + 2 * k := by
  let N₁₀ : Finset V := S₁.filter (fun z ↦ H₁.Adj v₀ z)
  let N₂₀ : Finset V := S₂.filter (fun z ↦ H₂.Adj v₀ z)
  have hsub_u : S₁ ∪ S₂ ⊆ insert v₀ (G.neighborFinset v₀) ∪
      (S₁ \ insert v₀ N₁₀) ∪ (S₂ \ insert v₀ N₂₀) := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hw₁ | hw₂
    · by_cases hmem : w ∈ insert v₀ N₁₀
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact (Finset.mem_insert.mp hmem).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) fun hwN ↦
          Finset.mem_insert_of_mem ((mem_neighborFinset G v₀ w).mpr
            (H₁.adj_sub (Finset.mem_filter.mp hwN).2))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw₁, hmem⟩))
    · by_cases hmem : w ∈ insert v₀ N₂₀
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact (Finset.mem_insert.mp hmem).elim (fun h ↦ h ▸ Finset.mem_insert_self _ _) fun hwN ↦
          Finset.mem_insert_of_mem ((mem_neighborFinset G v₀ w).mpr
            (H₂.adj_sub (Finset.mem_filter.mp hwN).2))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw₂, hmem⟩)
  have hcard_r₁ : #(S₁ \ insert v₀ N₁₀) ≤ k :=
    card_sdiff_insert_filter_le H₁ hv₀₁ hS1 (hdeg₁ v₀ hv₀₁) hΔc
  have hcard_r₂ : #(S₂ \ insert v₀ N₂₀) ≤ k :=
    card_sdiff_insert_filter_le H₂ hv₀₂ hS2 (hdeg₂ v₀ hv₀₂) hΔc
  have hdeg_v₀ : G.degree v₀ ≤ Δ := (G.degree_le_maxDegree v₀).trans hdeg
  have h₀ : #(insert v₀ (G.neighborFinset v₀)) ≤ Δ + 1 :=
    (Finset.card_insert_le _ _).trans (by rw [card_neighborFinset_eq_degree]; omega)
  calc #(S₁ ∪ S₂)
      ≤ #(insert v₀ (G.neighborFinset v₀) ∪ (S₁ \ insert v₀ N₁₀) ∪ (S₂ \ insert v₀ N₂₀)) :=
        Finset.card_le_card hsub_u
    _ ≤ #(insert v₀ (G.neighborFinset v₀)) + #(S₁ \ insert v₀ N₁₀) + #(S₂ \ insert v₀ N₂₀) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ Δ + 1 + 2 * k := by omega

private lemma ncard_sdiff_le_and_le_ncard_neighbors_of_le_delta {Δ : ℕ}
    (hΔ : upperBoundThreshold ≤ Δ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) (hc_le : c ≤ Δ)
    {H₁ H₂ : G.Subgraph} (h₁ : H₁.coe.IsVertexCritical (c + 1))
    (h₂ : H₂.coe.IsVertexCritical (c + 1)) (hne : (H₁.verts ∩ H₂.verts).Nonempty) :
    ((H₂.verts \ H₁.verts).ncard : ℤ) ≤ brooksThresholdK Δ ∧
      ∀ ⦃v : V⦄, v ∈ H₂.verts \ H₁.verts →
        (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | H₂.Adj v w}.ncard : ℤ) ∧
          (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | G.Adj v w}.ncard : ℤ) := by
  classical
  have hMR : molloyReedThreshold ≤ Δ := molloyReedThreshold_le_upperBoundThreshold.trans hΔ
  obtain ⟨k, hk4, hk_cast, hquad, h8k⟩ :=
    brooksThresholdK_bounds_of_thirty_three_le (thirty_three_le_upperBoundThreshold.trans hΔ)
  have hc_nat : Δ + 1 ≤ c + k := by omega
  set S₁ : Finset V := H₁.verts.toFinset
  set S₂ : Finset V := H₂.verts.toFinset
  have hS_le : ∀ {H : G.Subgraph},
      H.coe.IsVertexCritical (c + 1) → #(H.verts.toFinset) ≤ Δ + 1 :=
    fun {H} hH ↦ by
      have h := natCard_verts_le_of_threshold hMR G hdeg hc hH
      rwa [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h
  have hS₁_le : #S₁ ≤ Δ + 1 := hS_le h₁
  have hS₂_le : #S₂ ≤ Δ + 1 := hS_le h₂
  have hS₁_ge : c + 1 ≤ #S₁ := by rw [Set.toFinset_card]; exact h₁.le_card
  have hS₂_ge : c + 1 ≤ #S₂ := by rw [Set.toFinset_card]; exact h₂.le_card
  have hdeg_sub : ∀ (H : G.Subgraph), H.coe.IsVertexCritical (c + 1) →
      ∀ u ∈ H.verts.toFinset, c ≤ #(H.verts.toFinset.filter (fun z ↦ H.Adj u z)) :=
    fun H hH u hu ↦ by
      have h := le_ncard_subgraph_adj_of_isVertexCritical hH (Set.mem_toFinset.mp hu)
      have heq : {z ∈ H.verts | H.Adj u z} =
          ((H.verts.toFinset.filter (fun z ↦ H.Adj u z) : Finset V) : Set V) := by ext z; simp
      rwa [heq, Set.ncard_coe_finset] at h
  obtain ⟨v₀, hv₀₁, hv₀₂⟩ := hne
  have hcard_u : #(S₁ ∪ S₂) ≤ Δ + 1 + 2 * k :=
    card_union_verts_le hdeg (by omega) hS₁_le hS₂_le (hdeg_sub H₁ h₁) (hdeg_sub H₂ h₂)
      (Set.mem_toFinset.mpr hv₀₁) (Set.mem_toFinset.mpr hv₀₂)
  let A : Finset V := S₂ \ S₁
  let B : Finset V := S₁ ∩ S₂
  let x := #A; let y := #B
  have hxy_eq : x + y = #S₂ := by
    change #(S₂ \ S₁) + #(S₁ ∩ S₂) = #S₂
    rw [Finset.inter_comm S₁ S₂]; exact Finset.card_sdiff_add_card_inter S₂ S₁
  have hu_inter : #(S₁ ∪ S₂) + y = #S₁ + #S₂ := Finset.card_union_add_card_inter S₁ S₂
  have hx_lt_c : x < c := by omega
  have hA_deg : ∀ w ∈ A, c ≤ (x - 1) + #(B.filter (fun u ↦ H₂.Adj w u)) := fun w hwA ↦ by
    have hsub : S₂.filter (fun u ↦ H₂.Adj w u) ⊆
        A.erase w ∪ B.filter (fun u ↦ H₂.Adj w u) := fun u hu ↦ by
      obtain ⟨huS₂, hadj⟩ := Finset.mem_filter.mp hu
      by_cases huS₁ : u ∈ S₁
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨huS₁, huS₂⟩, hadj⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun heq ↦ H₂.loopless.irrefl w (heq ▸ hadj), Finset.mem_sdiff.mpr ⟨huS₂, huS₁⟩⟩)
    calc c ≤ #(S₂.filter (fun u ↦ H₂.Adj w u)) := hdeg_sub H₂ h₂ w (Finset.mem_sdiff.mp hwA).1
      _ ≤ #(A.erase w ∪ B.filter (fun u ↦ H₂.Adj w u)) := Finset.card_le_card hsub
      _ ≤ #(A.erase w) + #(B.filter (fun u ↦ H₂.Adj w u)) := Finset.card_union_le _ _
      _ = (x - 1) + #(B.filter (fun u ↦ H₂.Adj w u)) := by rw [Finset.card_erase_of_mem hwA]
  have hB_deg : ∀ u ∈ B, #(A.filter (fun w ↦ H₂.Adj u w)) ≤ k := fun u huB ↦ by
    have hdisj : Disjoint (A.filter (fun w ↦ H₂.Adj u w)) (S₁.filter (fun z ↦ H₁.Adj u z)) :=
      Finset.disjoint_left.mpr fun z hzA hzS₁ ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzA).1).2 (Finset.mem_filter.mp hzS₁).1
    have hsub : A.filter (fun w ↦ H₂.Adj u w) ∪ S₁.filter (fun z ↦ H₁.Adj u z) ⊆
        G.neighborFinset u := fun z hz ↦ (Finset.mem_union.mp hz).elim
      (fun hzA ↦ (mem_neighborFinset G u z).mpr (H₂.adj_sub (Finset.mem_filter.mp hzA).2))
      (fun hzS₁ ↦ (mem_neighborFinset G u z).mpr (H₁.adj_sub (Finset.mem_filter.mp hzS₁).2))
    have hsum : #(A.filter (fun w ↦ H₂.Adj u w)) + #(S₁.filter (fun z ↦ H₁.Adj u z)) ≤ Δ :=
      (Finset.card_union_of_disjoint hdisj).symm.le.trans ((Finset.card_le_card hsub).trans
        ((card_neighborFinset_eq_degree G u).le.trans ((G.degree_le_maxDegree u).trans hdeg)))
    have hge : c ≤ #(S₁.filter (fun z ↦ H₁.Adj u z)) :=
      hdeg_sub H₁ h₁ u (Finset.mem_inter.mp huB).1
    omega
  have hdouble : ∑ w ∈ A, #(B.filter (fun u ↦ H₂.Adj w u)) =
      ∑ u ∈ B, #(A.filter (fun w ↦ H₂.Adj u w)) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [H₂.adj_comm]
  have hmul_ineq : x * (c - x) ≤ k * y := by
    calc x * (c - x) = ∑ _w ∈ A, (c - x) := by simp [x]
      _ ≤ ∑ w ∈ A, #(B.filter (fun u ↦ H₂.Adj w u)) :=
          Finset.sum_le_sum fun w hw ↦ by have := hA_deg w hw; omega
      _ = ∑ u ∈ B, #(A.filter (fun w ↦ H₂.Adj u w)) := hdouble
      _ ≤ ∑ _u ∈ B, k := Finset.sum_le_sum fun u hu ↦ hB_deg u hu
      _ = k * y := by simp [y, Nat.mul_comm]
  have hx_le_k : x ≤ k := parabola_le_of_mul_le hc_nat hquad hx_lt_c (by omega) hmul_ineq
  have hncard_diff : (H₂.verts \ H₁.verts).ncard = x := by
    have heq : H₂.verts \ H₁.verts = (A : Set V) := by ext z; simp [A, S₁, S₂]
    rw [heq, Set.ncard_coe_finset]
  refine ⟨by rw [hncard_diff, ← hk_cast]; exact_mod_cast hx_le_k, fun v hv ↦ ?_⟩
  have hvA : v ∈ A := by simp only [A, S₁, S₂, Finset.mem_sdiff, Set.mem_toFinset]; exact hv
  have hx_pos : 1 ≤ x := Finset.card_pos.mpr ⟨v, hvA⟩
  have hB_v := hA_deg v hvA
  have heq₁ : {w ∈ H₁.verts | H₂.Adj v w} =
      ((S₁.filter (fun u ↦ H₂.Adj v u) : Finset V) : Set V) := by ext w; simp [S₁]
  have heq₂ : {w ∈ H₁.verts | G.Adj v w} =
      ((S₁.filter (fun u ↦ G.Adj v u) : Finset V) : Set V) := by ext w; simp [S₁]
  have hcard₁ : #(B.filter (fun u ↦ H₂.Adj v u)) ≤ ({w ∈ H₁.verts | H₂.Adj v w}.ncard) := by
    rw [heq₁, Set.ncard_coe_finset]
    exact Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
  have hcard₂ : ({w ∈ H₁.verts | H₂.Adj v w}.ncard) ≤ ({w ∈ H₁.verts | G.Adj v w}.ncard) := by
    rw [heq₁, heq₂, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact Finset.card_le_card fun u hu ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, H₂.adj_sub (Finset.mem_filter.mp hu).2⟩
  rw [← hk_cast]; exact ⟨by omega, by omega⟩

private lemma ncard_sdiff_le_and_le_ncard_neighbors_of_threshold {Δ : ℕ}
    (hΔ : upperBoundThreshold ≤ Δ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c)
    {H₁ H₂ : G.Subgraph} (h₁ : H₁.coe.IsVertexCritical (c + 1))
    (h₂ : H₂.coe.IsVertexCritical (c + 1)) (hne : (H₁.verts ∩ H₂.verts).Nonempty) :
    ((H₂.verts \ H₁.verts).ncard : ℤ) ≤ brooksThresholdK Δ ∧
      ∀ ⦃v : V⦄, v ∈ H₂.verts \ H₁.verts →
        (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | H₂.Adj v w}.ncard : ℤ) ∧
          (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | G.Adj v w}.ncard : ℤ) := by
  classical
  have hMR : molloyReedThreshold ≤ Δ := molloyReedThreshold_le_upperBoundThreshold.trans hΔ
  have hle : Nat.card H₁.verts ≤ Δ + 1 := natCard_verts_le_of_threshold hMR G hdeg hc h₁
  have hge : c + 1 ≤ Nat.card H₁.verts := by rw [Nat.card_eq_fintype_card]; exact h₁.le_card
  exact ncard_sdiff_le_and_le_ncard_neighbors_of_le_delta hΔ G hdeg hc (by omega) h₁ h₂ hne

/-- Above `upperBoundThreshold`, non-disjointness of `(c + 1)`-vertex-critical subgraphs is
transitive whenever `G.maxDegree ≤ Δ` and `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`. -/
theorem inter_nonempty_trans_of_threshold {Δ : ℕ} (hΔ : upperBoundThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c)
    {H₁ H₂ H₃ : G.Subgraph} (h₁ : H₁.coe.IsVertexCritical (c + 1))
    (h₂ : H₂.coe.IsVertexCritical (c + 1)) (h₃ : H₃.coe.IsVertexCritical (c + 1))
    (h₁₂ : (H₁.verts ∩ H₂.verts).Nonempty) (h₂₃ : (H₂.verts ∩ H₃.verts).Nonempty) :
    (H₁.verts ∩ H₃.verts).Nonempty := by
  classical
  by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
  obtain ⟨k, _, hk_cast, _, h8k⟩ :=
    brooksThresholdK_bounds_of_thirty_three_le (thirty_three_le_upperBoundThreshold.trans hΔ)
  have hdiff₁ : (H₂.verts \ H₁.verts).ncard ≤ k := by
    have h := (ncard_sdiff_le_and_le_ncard_neighbors_of_threshold hΔ G hdeg hc h₁ h₂ h₁₂).1
    rw [← hk_cast] at h; exact_mod_cast h
  have hdiff₃ : (H₂.verts \ H₃.verts).ncard ≤ k := by
    have h := (ncard_sdiff_le_and_le_ncard_neighbors_of_threshold hΔ G hdeg hc h₃ h₂
      (Set.inter_comm H₂.verts H₃.verts ▸ h₂₃)).1
    rw [← hk_cast] at h; exact_mod_cast h
  have hsub : H₂.verts ⊆ (H₂.verts \ H₁.verts) ∪ (H₂.verts \ H₃.verts) := fun v hv₂ ↦
    if hv₁ : v ∈ H₁.verts then Or.inr ⟨hv₂, fun hv₃ ↦ by
      have hm : v ∈ H₁.verts ∩ H₃.verts := ⟨hv₁, hv₃⟩; rw [hdisj] at hm; exact hm⟩
    else Or.inl ⟨hv₂, hv₁⟩
  have hH₂_card : c + 1 ≤ H₂.verts.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]; exact h₂.le_card
  have hle_2k : H₂.verts.ncard ≤ 2 * k :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (by omega))
  omega

/-- For sufficiently large `Δ`, in any finite simple graph `G` of maximum degree `Δ` and chromatic
number `c + 1` with `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, if `H₁` and `H₂` are two intersecting
`(c + 1)`-vertex-critical subgraphs of `G`, then every vertex in `H₂.verts \ H₁.verts` has at least
`c - brooksThresholdK Δ + 1` neighbors in `H₁.verts` (both in `H₂` and in `G`). -/
theorem exists_le_ncard_neighbors_of_isVertexCritical_inter :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        ∀ {H₁ H₂ : G.Subgraph},
          H₁.coe.IsVertexCritical (c + 1) → H₂.coe.IsVertexCritical (c + 1) →
          (H₁.verts ∩ H₂.verts).Nonempty →
          ∀ ⦃v : V⦄, v ∈ H₂.verts \ H₁.verts →
            (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | H₂.Adj v w}.ncard : ℤ) ∧
              (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | G.Adj v w}.ncard : ℤ) := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi H₁ H₂ h₁ h₂ hne
  exact (ncard_sdiff_le_and_le_ncard_neighbors_of_le_delta hΔ G hdeg.le hc
    (le_of_chromaticNumber_eq_succ hdeg.le hchi) h₁ h₂ hne).2

/-- Strengthened `G.maxDegree ≤ Δ` form of critical-subgraph intersection: for sufficiently large
`Δ`, any two intersecting `(c + 1)`-vertex-critical subgraphs `H₁, H₂` of a finite graph `G` with
`G.maxDegree ≤ Δ` and `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` satisfy
`((H₂.verts \ H₁.verts).ncard : ℤ) ≤ brooksThresholdK Δ`, and every vertex in
`H₂.verts \ H₁.verts` has at least `c - brooksThresholdK Δ + 1` neighbors in `H₁.verts`. -/
theorem exists_ncard_sdiff_le_and_le_ncard_neighbors_of_isVertexCritical_inter :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ {H₁ H₂ : G.Subgraph},
          H₁.coe.IsVertexCritical (c + 1) → H₂.coe.IsVertexCritical (c + 1) →
          (H₁.verts ∩ H₂.verts).Nonempty →
          ((H₂.verts \ H₁.verts).ncard : ℤ) ≤ brooksThresholdK Δ ∧
            ∀ ⦃v : V⦄, v ∈ H₂.verts \ H₁.verts →
              (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | H₂.Adj v w}.ncard : ℤ) ∧
                (c : ℤ) - brooksThresholdK Δ + 1 ≤ ({w ∈ H₁.verts | G.Adj v w}.ncard : ℤ) := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc H₁ H₂ h₁ h₂ hne
  exact ncard_sdiff_le_and_le_ncard_neighbors_of_threshold hΔ G hdeg hc h₁ h₂ hne

/-- Transitivity of non-disjointness for `(c + 1)`-vertex-critical subgraphs: for sufficiently
large `Δ`, if `G.maxDegree ≤ Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `H₁, H₂, H₃` are
`(c + 1)`-vertex-critical subgraphs of `G` with `(H₁.verts ∩ H₂.verts).Nonempty` and
`(H₂.verts ∩ H₃.verts).Nonempty`, then `(H₁.verts ∩ H₃.verts).Nonempty`. -/
theorem exists_inter_nonempty_trans_of_isVertexCritical :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ {H₁ H₂ H₃ : G.Subgraph},
          H₁.coe.IsVertexCritical (c + 1) → H₂.coe.IsVertexCritical (c + 1) →
          H₃.coe.IsVertexCritical (c + 1) →
          (H₁.verts ∩ H₂.verts).Nonempty → (H₂.verts ∩ H₃.verts).Nonempty →
          (H₁.verts ∩ H₃.verts).Nonempty := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc H₁ H₂ H₃ h₁ h₂ h₃ h₁₂ h₂₃
  exact inter_nonempty_trans_of_threshold hΔ G hdeg hc h₁ h₂ h₃ h₁₂ h₂₃

end CriticalIntersection

/-! ### 3. Small Connected Unions of `(c + 1)`-Vertex-Critical Subgraphs -/

section SmallComponents

/-- Every `(c + 1)`-vertex-critical simple graph is connected. -/
theorem isVertexCritical_connected {W : Type*} {K : SimpleGraph W} {c : ℕ}
    (hK : K.IsVertexCritical (c + 1)) : K.Connected := by
  classical
  obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hK
  have hne : Nonempty W := not_isEmpty_iff.mp fun _ ↦ hnc (Colorable.of_isEmpty c)
  rw [connected_iff]
  refine ⟨fun u w ↦ ?_, hne⟩
  by_contra hnr
  let S : Set W := {x | K.Reachable u x}
  obtain ⟨C₁⟩ : (K.induce S).Colorable c :=
    (hc w).of_hom { toFun := fun x ↦ ⟨x.1, fun hxw ↦ hnr (hxw ▸ x.2)⟩, map_rel' := id }
  obtain ⟨C₂⟩ : (K.induce Sᶜ).Colorable c :=
    (hc u).of_hom
      { toFun := fun x ↦ ⟨x.1, fun hxu ↦ x.2 (hxu ▸ Reachable.refl u)⟩, map_rel' := id }
  refine hnc ⟨Coloring.mk (fun x ↦ if hx : x ∈ S then C₁ ⟨x, hx⟩ else C₂ ⟨x, hx⟩) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [hx, hy, ↓reduceDIte]
  · exact C₁.valid hxy
  · exact (hy (hx.trans hxy.reachable)).elim
  · exact (hx (hy.trans hxy.symm.reachable)).elim
  · exact C₂.valid hxy

private lemma fin_cases_injective {W : Type*} {j : ℕ} {x : W} {a : Fin j → W} {M : Finset W}
    (hx_not : x ∉ M) (ha_in : ∀ i, a i ∈ M) (hinj : Function.Injective a) :
    Function.Injective (Fin.cases x a) := by
  refine Fin.cases (Fin.cases (fun _ ↦ rfl) fun i h ↦ ?_)
    (fun j₁ ↦ Fin.cases (fun h ↦ ?_) fun j₂ h ↦ ?_)
  · simp only [Fin.cases_zero, Fin.cases_succ] at h; exact (hx_not (h ▸ ha_in i)).elim
  · simp only [Fin.cases_zero, Fin.cases_succ] at h; exact (hx_not (h.symm ▸ ha_in j₁)).elim
  · simp only [Fin.cases_succ] at h; exact congrArg Fin.succ (hinj h)

private lemma exists_disjoint_edges_of_card_edgeFinset_gt {W : Type*} [Fintype W]
    {F : SimpleGraph W} [DecidableRel F.Adj] {r d : ℕ} (hdeg : ∀ u : W, F.degree u ≤ d)
    (hgt : 2 * r * d < #F.edgeFinset) :
    ∀ j ≤ r + 1, ∃ (a b : Fin j → W),
      (∀ i, F.Adj (a i) (b i)) ∧ Function.Injective a ∧ Function.Injective b ∧
      ∀ i₁ i₂, a i₁ ≠ b i₂ := by
  classical
  intro j; induction j with
  | zero =>
    exact fun _ ↦ ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩
  | succ j ih =>
    intro hj
    obtain ⟨a, b, hadj, hinja, hinjb, hdisj⟩ := ih (by omega)
    let M : Finset W := Finset.univ.image a ∪ Finset.univ.image b
    have hM_card : #M ≤ 2 * j := by
      have ha : #(Finset.univ.image a) ≤ j := by
        simpa using Finset.card_image_le (f := a) (s := Finset.univ)
      have hb : #(Finset.univ.image b) ≤ j := by
        simpa using Finset.card_image_le (f := b) (s := Finset.univ)
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add ha hb).trans_eq (by omega))
    let cov : Finset (Sym2 W) := M.biUnion (fun u ↦ (F.neighborFinset u).image (fun v ↦ s(u, v)))
    have hcov_card : #cov ≤ 2 * r * d := calc
      #cov ≤ ∑ u ∈ M, #((F.neighborFinset u).image (fun v ↦ s(u, v))) := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ M, d := Finset.sum_le_sum fun u _ ↦
          Finset.card_image_le.trans (by rw [card_neighborFinset_eq_degree]; exact hdeg u)
      _ = #M * d := by simp
      _ ≤ (2 * r) * d := Nat.mul_le_mul_right d (by omega)
    obtain ⟨e, heF, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcov_card.trans_lt hgt)
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : F.Adj x y := F.mem_edgeFinset.mp heF
      have hx_not : x ∉ M := fun hxM ↦ he_not (Finset.mem_biUnion.mpr
        ⟨x, hxM, Finset.mem_image.mpr ⟨y, (mem_neighborFinset F x y).mpr hxy, rfl⟩⟩)
      have hy_not : y ∉ M := fun hyM ↦ he_not (Finset.mem_biUnion.mpr
        ⟨y, hyM, Finset.mem_image.mpr ⟨x, (mem_neighborFinset F y x).mpr hxy.symm, Sym2.eq_swap⟩⟩)
      have ha_in : ∀ i, a i ∈ M := fun i ↦
        Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i))
      have hb_in : ∀ i, b i ∈ M := fun i ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))
      refine ⟨Fin.cases x a, Fin.cases y b, Fin.cases hxy hadj,
        fin_cases_injective hx_not ha_in hinja, fin_cases_injective hy_not hb_in hinjb, ?_⟩
      refine Fin.cases (Fin.cases hxy.ne fun i h ↦ ?_)
        (fun j₁ ↦ Fin.cases (fun h ↦ ?_) fun j₂ ↦ ?_)
      · simp only [Fin.cases_zero, Fin.cases_succ] at h; exact hx_not (h ▸ hb_in i)
      · simp only [Fin.cases_zero, Fin.cases_succ] at h; exact hy_not (h.symm ▸ ha_in j₁)
      · simp only [Fin.cases_succ]; exact hdisj j₁ j₂

private lemma colorable_of_disjoint_compl_edges {W : Type*} [Fintype W]
    {G₁ : SimpleGraph W} {k : ℕ} (hk : 2 * k ≤ Fintype.card W) {a b : Fin k → W}
    (hadj : ∀ i, G₁ᶜ.Adj (a i) (b i)) (hinja : Function.Injective a)
    (hinjb : Function.Injective b) (hdisj : ∀ i₁ i₂, a i₁ ≠ b i₂) :
    G₁.Colorable (Fintype.card W - k) := by
  classical
  let A : Finset W := Finset.univ.image a
  let B : Finset W := Finset.univ.image b
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hzA
    obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hzB
    exact hdisj i₁ i₂ heq.symm
  let M : Finset W := A ∪ B
  have hM_card : #M = 2 * k := by
    rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_image_of_injective _ hinja,
      Finset.card_image_of_injective _ hinjb, Finset.card_univ, Fintype.card_fin]; omega
  let R : Finset W := Finset.univ \ M
  have hR_card : Fintype.card R = Fintype.card W - 2 * k := by
    rw [Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hM_card]
  let dom := Fin k ⊕ Fin k ⊕ R
  let f : dom → W
    | .inl i => a i | .inr (.inl i) => b i | .inr (.inr r) => r.1
  have ha_not_R : ∀ i, a i ∉ R := fun i hR ↦ (Finset.mem_sdiff.mp hR).2
    (Finset.mem_union_left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
  have hb_not_R : ∀ i, b i ∉ R := fun i hR ↦ (Finset.mem_sdiff.mp hR).2
    (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
  have hf_inj : Function.Injective f := by
    rintro (i₁ | (i₁ | r₁)) (i₂ | (i₂ | r₂)) heq <;> dsimp only [f] at heq
    · exact congrArg Sum.inl (hinja heq)
    · exact (hdisj i₁ i₂ heq).elim
    · exact (ha_not_R i₁ (heq ▸ r₂.2)).elim
    · exact (hdisj i₂ i₁ heq.symm).elim
    · exact congrArg (Sum.inr ∘ Sum.inl) (hinjb heq)
    · exact (hb_not_R i₁ (heq ▸ r₂.2)).elim
    · exact (ha_not_R i₂ (heq.symm ▸ r₁.2)).elim
    · exact (hb_not_R i₂ (heq.symm ▸ r₁.2)).elim
    · exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext heq)
  have hf_card : Fintype.card dom = Fintype.card W := by
    simp only [dom, Fintype.card_sum, Fintype.card_fin, hR_card]; omega
  let e : dom ≃ W := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hf_card⟩)
  let merge : dom → Fin k ⊕ R
    | .inl i => .inl i | .inr (.inl i) => .inl i | .inr (.inr r) => .inr r
  let C : G₁.Coloring (Fin k ⊕ R) := Coloring.mk (merge ∘ e.symm) fun {u v} huv hcol ↦ by
    have heu : f (e.symm u) = u := e.apply_symm_apply u
    have hev : f (e.symm v) = v := e.apply_symm_apply v
    rcases hx : e.symm u with i₁ | (i₁ | r₁) <;> rcases hy : e.symm v with i₂ | (i₂ | r₂) <;>
      simp only [Function.comp_apply, hx, hy, merge, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq]
        at hcol <;> subst hcol <;> rw [hx] at heu <;> rw [hy] at hev <;> dsimp only [f] at heu hev
    · exact G₁.loopless.irrefl _ (heu ▸ hev ▸ huv)
    · exact (hadj i₁).2 (heu ▸ hev ▸ huv)
    · exact (hadj i₁).2 (hev ▸ heu ▸ huv.symm)
    · exact G₁.loopless.irrefl _ (heu ▸ hev ▸ huv)
    · exact G₁.loopless.irrefl _ (heu ▸ hev ▸ huv)
  exact C.colorable.mono (by simp only [Fintype.card_sum, Fintype.card_fin, hR_card]; omega)

private lemma degree_induce_finset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = #(G.neighborFinset v.1 ∩ S) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce (S : Set V)) v w).mp hw),
        w.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
      ⟨⟨w, (Finset.mem_inter.mp hw).2⟩, (mem_neighborFinset (G.induce (S : Set V)) v _).mpr
        ((mem_neighborFinset G v.1 w).mp (Finset.mem_inter.mp hw).1), rfl⟩

private lemma not_le_mul_of_le_delta {n Δ c k : ℕ} (hn : n ≤ Δ) (hc_le : c ≤ Δ)
    (hc_nat : Δ + 1 ≤ c + k) (hquad : (k + 1) * (k + 2) ≤ Δ) (hk4 : 4 ≤ k)
    (hsum : n * c + (k + 1) * (c + 1 - k) ≤ n * Δ) : False := by
  have h1 : (k + 1) * (Δ + 2 - 2 * k) ≤ (k + 1) * (c + 1 - k) :=
    Nat.mul_le_mul_left (k + 1) (by omega)
  have h2 : n * (Δ - c) ≤ Δ * (k - 1) := Nat.mul_le_mul hn (by omega)
  have h3 : n * Δ - n * c = n * (Δ - c) := (Nat.mul_sub_left_distrib n Δ c).symm
  have hle : (k + 1) * (Δ + 2 - 2 * k) ≤ Δ * (k - 1) := by omega
  have hleZ : ((k : ℤ) + 1) * ((Δ : ℤ) + 2 - 2 * k) ≤ (Δ : ℤ) * ((k : ℤ) - 1) := by
    have hZ : (((k + 1) * (Δ + 2 - 2 * k) : ℕ) : ℤ) ≤ ((Δ * (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast hle
    have h2k : 2 * k ≤ Δ + 2 := by nlinarith
    have hk1 : 1 ≤ k := by omega
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2k, Nat.cast_sub hk1,
      Nat.cast_ofNat, Nat.cast_one] using hZ
  have hquadZ : ((k : ℤ) + 1) * ((k : ℤ) + 2) ≤ (Δ : ℤ) := by exact_mod_cast hquad
  have hid : ((k : ℤ) + 1) * ((Δ : ℤ) + 2 - 2 * k) - (Δ : ℤ) * ((k : ℤ) - 1) =
      2 * ((Δ : ℤ) - ((k : ℤ) + 1) * ((k : ℤ) + 2)) + 6 * ((k : ℤ) + 1) := by ring
  linarith

private lemma not_mul_le_four_mul_sq {Δ c k : ℕ}
    (hc_nat : Δ + 1 ≤ c + k) (hquad : (k + 1) * (k + 2) ≤ Δ) (hk4 : 4 ≤ k)
    (hsum : k * (c + 1 - k) ≤ 4 * (k - 1) * (k - 1)) : False := by
  have hle : k * (Δ + 2 - 2 * k) ≤ 4 * (k - 1) * (k - 1) :=
    (Nat.mul_le_mul_left k (by omega)).trans hsum
  have h2k : 2 * k ≤ Δ + 2 := by nlinarith
  have hk1 : 1 ≤ k := by omega
  have hleZ : (k : ℤ) * ((Δ : ℤ) + 2 - 2 * k) ≤ 4 * ((k : ℤ) - 1) * ((k : ℤ) - 1) := by
    have hZ : ((k * (Δ + 2 - 2 * k) : ℕ) : ℤ) ≤ ((4 * (k - 1) * (k - 1) : ℕ) : ℤ) := by
      exact_mod_cast hle
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2k, Nat.cast_sub hk1,
      Nat.cast_ofNat, Nat.cast_one] using hZ
  have hquadZ : ((k : ℤ) + 1) * ((k : ℤ) + 2) ≤ (Δ : ℤ) := by exact_mod_cast hquad
  have hid₀ : ((k : ℤ) + 1) * ((k : ℤ) + 2) = (k : ℤ) ^ 2 + 3 * k + 2 := by ring
  have hlo : (k : ℤ) * ((k : ℤ) ^ 2 + k + 4) ≤ (k : ℤ) * ((Δ : ℤ) + 2 - 2 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg k)
  have hid : (k : ℤ) * ((k : ℤ) ^ 2 + k + 4) - 4 * ((k : ℤ) - 1) * ((k : ℤ) - 1) =
      (k : ℤ) ^ 2 * ((k : ℤ) - 3) + 12 * k - 4 := by ring
  have hpos : 0 ≤ (k : ℤ) ^ 2 * ((k : ℤ) - 3) := mul_nonneg (sq_nonneg _) (by omega)
  linarith

/-- Above `upperBoundThreshold`, if `⨆ i, H i` is a connected union of `(c + 1)`-vertex-critical
subgraphs of a finite simple graph `G` with `G.maxDegree ≤ Δ` and
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, then any two subgraphs `H i` and `H j` intersect
(Claim 7 of Cambie–Haslegrave–Kang, arXiv:2203.13833v2). -/
theorem inter_nonempty_iSup_isVertexCritical_of_threshold {Δ : ℕ}
    (hΔ : upperBoundThreshold ≤ Δ) {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : ℕ} (hdeg : G.maxDegree ≤ Δ)
    (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) {ι : Type*} (H : ι → G.Subgraph)
    (hcrit : ∀ i, (H i).coe.IsVertexCritical (c + 1)) (hconn : (⨆ i, H i).Connected) (i j : ι) :
    ((H i).verts ∩ (H j).verts).Nonempty := by
  classical
  set C : G.Subgraph := ⨆ k, H k
  have hv_pos : 0 < Fintype.card (H i).verts := by have := (hcrit i).le_card; omega
  obtain ⟨⟨v₀, hv₀i⟩⟩ := Fintype.card_pos_iff.mp hv_pos
  have hv₀C : v₀ ∈ C.verts := Subgraph.verts_iSup.symm ▸ Set.mem_iUnion.mpr ⟨i, hv₀i⟩
  have hw_pos : 0 < Fintype.card (H j).verts := by have := (hcrit j).le_card; omega
  obtain ⟨⟨w₀, hw₀j⟩⟩ := Fintype.card_pos_iff.mp hw_pos
  have hw₀C : w₀ ∈ C.verts := Subgraph.verts_iSup.symm ▸ Set.mem_iUnion.mpr ⟨j, hw₀j⟩
  obtain ⟨p⟩ := hconn ⟨v₀, hv₀C⟩ ⟨w₀, hw₀C⟩
  have hwalk : ∀ {x y : C.verts} (_ : C.coe.Walk x y),
      (∀ k, x.1 ∈ (H k).verts → ((H i).verts ∩ (H k).verts).Nonempty) →
      ∀ k, y.1 ∈ (H k).verts → ((H i).verts ∩ (H k).verts).Nonempty := by
    intro x y q; induction q with
    | nil => exact id
    | @cons x z y hxz _ ih =>
      intro hx k hyk; obtain ⟨l, hl⟩ := Subgraph.iSup_adj.mp hxz
      exact ih (fun m hzm ↦ inter_nonempty_trans_of_threshold hΔ G hdeg hc (hcrit i)
        (hcrit l) (hcrit m) (hx l ((H l).edge_vert hl)) ⟨z.1, (H l).edge_vert hl.symm, hzm⟩) k hyk
  exact hwalk p (fun k hvk ↦ ⟨v₀, hv₀i, hvk⟩) j hw₀j

/-- **Pairwise intersection of critical subgraphs in a connected union (Claim 7)**: for sufficiently
large `Δ`, in any finite simple graph `G` of maximum degree `Δ` and chromatic number `c + 1` with
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, if `⨆ i, H i` is a connected union of
`(c + 1)`-vertex-critical subgraphs `H i`, then `H i` and `H j` intersect for all `i, j`. -/
theorem exists_inter_nonempty_iSup_isVertexCritical_of_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        ∀ {ι : Type*} (H : ι → G.Subgraph),
          (∀ i, (H i).coe.IsVertexCritical (c + 1)) → (⨆ i, H i).Connected →
          ∀ i j : ι, ((H i).verts ∩ (H j).verts).Nonempty := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc _ ι H hcrit hconn i j
  exact inter_nonempty_iSup_isVertexCritical_of_threshold hΔ G hdeg.le hc H hcrit hconn i j

/-- Strengthened `G.maxDegree ≤ Δ` form of Claim 7: for sufficiently large `Δ`, if
`G.maxDegree ≤ Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `⨆ i, H i` is a connected union of
`(c + 1)`-vertex-critical subgraphs of `G`, then `H i` and `H j` intersect for all `i, j`. -/
theorem exists_inter_nonempty_iSup_isVertexCritical_of_maxDegree_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ {ι : Type*} (H : ι → G.Subgraph),
          (∀ i, (H i).coe.IsVertexCritical (c + 1)) → (⨆ i, H i).Connected →
          ∀ i j : ι, ((H i).verts ∩ (H j).verts).Nonempty := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc ι H hcrit hconn i j
  exact inter_nonempty_iSup_isVertexCritical_of_threshold hΔ G hdeg hc H hcrit hconn i j

private lemma natCard_iSup_isVertexCritical_lt_of_le_delta {Δ : ℕ} (hΔ : upperBoundThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) (hc_le : c ≤ Δ)
    {ι : Type*} (H : ι → G.Subgraph) (hcrit : ∀ i, (H i).coe.IsVertexCritical (c + 1))
    (hconn : (⨆ i, H i).Connected) :
    (Nat.card (⨆ i, H i).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ := by
  classical
  have hMR : molloyReedThreshold ≤ Δ := molloyReedThreshold_le_upperBoundThreshold.trans hΔ
  obtain ⟨k, hk4, hk_cast, hquad, h8k⟩ :=
    brooksThresholdK_bounds_of_thirty_three_le (thirty_three_le_upperBoundThreshold.trans hΔ)
  have hc_nat : Δ + 1 ≤ c + k := by omega
  set C : G.Subgraph := ⨆ i, H i
  obtain ⟨v₀, hv₀C⟩ := hconn.nonempty
  obtain ⟨i₁, _⟩ := Set.mem_iUnion.mp (Subgraph.verts_iSup ▸ hv₀C)
  set H₁ := H i₁
  have hmeet : ∀ i : ι, (H₁.verts ∩ (H i).verts).Nonempty := fun i ↦
    inter_nonempty_iSup_isVertexCritical_of_threshold hΔ G hdeg hc H hcrit hconn i₁ i
  let S₁ : Finset V := H₁.verts.toFinset
  let U : Finset V := C.verts.toFinset
  have hS₁_sub_U : S₁ ⊆ U := fun u hu ↦ Set.mem_toFinset.mpr
    (Subgraph.verts_iSup.symm ▸ Set.mem_iUnion.mpr ⟨i₁, Set.mem_toFinset.mp hu⟩)
  have hS₁_le : #S₁ ≤ Δ + 1 := by
    have h := natCard_verts_le_of_threshold hMR G hdeg hc (hcrit i₁)
    rwa [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h
  have hcross_deg : ∀ w ∈ U \ S₁, c + 1 - k ≤ #(G.neighborFinset w ∩ S₁) := fun w hw ↦ by
    obtain ⟨hwU, hw_not₁⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp (Subgraph.verts_iSup ▸ Set.mem_toFinset.mp hwU)
    have hw_diff : w ∈ (H i).verts \ H₁.verts := ⟨hwi, fun h ↦ hw_not₁ (Set.mem_toFinset.mpr h)⟩
    have hcl := ((ncard_sdiff_le_and_le_ncard_neighbors_of_le_delta hΔ G hdeg hc hc_le
      (hcrit i₁) (hcrit i) (hmeet i)).2 hw_diff).2
    have heq : {z ∈ H₁.verts | G.Adj w z} = ((G.neighborFinset w ∩ S₁ : Finset V) : Set V) := by
      ext z; simp [S₁, and_comm]
    rw [heq, Set.ncard_coe_finset, ← hk_cast] at hcl; omega
  have hsum_deg : (∑ u ∈ S₁, #(G.neighborFinset u ∩ S₁)) + #(U \ S₁) * (c + 1 - k) ≤ #S₁ * Δ := by
    have hpt : ∀ u ∈ S₁, #(G.neighborFinset u ∩ S₁) + #(G.neighborFinset u ∩ (U \ S₁)) ≤ Δ :=
      fun u _ ↦ by
        have hd := Finset.disjoint_sdiff.mono
          (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := S₁))
          (Finset.inter_subset_right (s₁ := G.neighborFinset u) (s₂ := U \ S₁))
        exact (Finset.card_union_of_disjoint hd).symm.le.trans
          ((Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)).trans
            ((card_neighborFinset_eq_degree G u).le.trans ((G.degree_le_maxDegree u).trans hdeg)))
    have hswap : ∑ u ∈ S₁, #(G.neighborFinset u ∩ (U \ S₁)) =
        ∑ w ∈ U \ S₁, #(G.neighborFinset w ∩ S₁) := by
      have hflt : ∀ (u : V) (T : Finset V), #(G.neighborFinset u ∩ T) =
          #(T.filter (fun w ↦ G.Adj u w)) := fun u T ↦ by
        congr 1; ext w; simp [mem_neighborFinset, and_comm]
      simp_rw [hflt, Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ ↦
        Finset.sum_congr rfl fun u _ ↦ by simp only [G.adj_comm]
    have hcross_sum : #(U \ S₁) * (c + 1 - k) ≤ ∑ u ∈ S₁, #(G.neighborFinset u ∩ (U \ S₁)) :=
      hswap ▸ (by simp : #(U \ S₁) * (c + 1 - k) = ∑ _w ∈ U \ S₁, (c + 1 - k)).le.trans
        (Finset.sum_le_sum hcross_deg)
    have htot := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at htot; omega
  have hU_eq : Nat.card C.verts = #U := by rw [Nat.card_eq_fintype_card, Set.toFinset_card]
  rw [hU_eq, ← hk_cast]; by_contra hge; push Not at hge
  have hU_ge : Δ + 1 + k ≤ #U := by omega
  have hdiff_card : #(U \ S₁) = #U - #S₁ := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS₁_sub_U]
  have hS₁_deg : ∀ u ∈ S₁, c ≤ #(G.neighborFinset u ∩ S₁) := fun u hu ↦ by
    have h := le_ncard_subgraph_adj_of_isVertexCritical (hcrit i₁) (Set.mem_toFinset.mp hu)
    have hsub : {z ∈ H₁.verts | H₁.Adj u z} ⊆ ((G.neighborFinset u ∩ S₁ : Finset V) : Set V) := by
      rintro z ⟨hz₁, hadj⟩
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
        ⟨(mem_neighborFinset G u z).mpr (H₁.adj_sub hadj), Set.mem_toFinset.mpr hz₁⟩)
    exact h.trans ((Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _))
  by_cases hn_lt : #S₁ ≤ Δ
  · have hint_sum : #S₁ * c ≤ ∑ u ∈ S₁, #(G.neighborFinset u ∩ S₁) :=
      (by simp : #S₁ * c = ∑ _u ∈ S₁, c).le.trans (Finset.sum_le_sum hS₁_deg)
    have hk1_le : (k + 1) * (c + 1 - k) ≤ #(U \ S₁) * (c + 1 - k) :=
      Nat.mul_le_mul_right _ (by omega)
    exact not_le_mul_of_le_delta hn_lt hc_le hc_nat hquad hk4 (by omega)
  · have hn_eq : #S₁ = Δ + 1 := by omega
    let W := (S₁ : Set V)
    have hW_card : Fintype.card W = Δ + 1 := by simp [W, hn_eq]
    let G₁ : SimpleGraph W := G.induce W
    have hG₁_nc : ¬ G₁.Colorable c := fun hcol ↦
      (isVertexCritical_succ_iff_colorable.mp (hcrit i₁)).1
        (hcol.of_hom { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
                       map_rel' := fun hadj ↦ H₁.coe_adj_sub _ _ hadj })
    have hG₁_deg : ∀ u : W, c ≤ G₁.degree u := fun u ↦
      (degree_induce_finset_eq G S₁ u).symm ▸ hS₁_deg u.1 u.2
    have hG₁c_deg : ∀ u : W, G₁ᶜ.degree u ≤ k - 1 := fun u ↦ by
      rw [G₁.degree_compl, hW_card]; have := hG₁_deg u; omega
    have hedges_le : #G₁ᶜ.edgeFinset ≤ 2 * (k - 1) * (k - 1) := by
      by_contra hgt_e; push Not at hgt_e
      obtain ⟨a, b, hadj, hinja, hinjb, hdisj⟩ :=
        exists_disjoint_edges_of_card_edgeFinset_gt hG₁c_deg hgt_e k (by omega)
      have hcol := colorable_of_disjoint_compl_edges (G₁ := G₁) (k := k)
        (by rw [hW_card]; omega) hadj hinja hinjb hdisj
      rw [hW_card] at hcol; exact hG₁_nc (hcol.mono (by omega))
    have hdeg_compl_sum : (∑ u : W, G₁.degree u) + (∑ u : W, G₁ᶜ.degree u) = (Δ + 1) * Δ := by
      rw [← Finset.sum_add_distrib]
      calc ∑ u : W, (G₁.degree u + G₁ᶜ.degree u)
          = ∑ _u : W, Δ := Finset.sum_congr rfl fun u _ ↦ by
              rw [G₁.degree_compl]; have := G₁.degree_lt_card_verts u; omega
        _ = (Δ + 1) * Δ := by simp [hW_card]
    have hsum_G₁ : ∑ u : W, G₁.degree u = ∑ u ∈ S₁, #(G.neighborFinset u ∩ S₁) := by
      rw [← S₁.sum_coe_sort (fun u ↦ #(G.neighborFinset u ∩ S₁))]
      exact Finset.sum_congr rfl fun u _ ↦ degree_induce_finset_eq G S₁ u
    have hcompl_twice : ∑ u : W, G₁ᶜ.degree u ≤ 4 * (k - 1) * (k - 1) := calc
      ∑ u : W, G₁ᶜ.degree u = 2 * #G₁ᶜ.edgeFinset := G₁ᶜ.sum_degrees_eq_twice_card_edges
      _ ≤ 2 * (2 * (k - 1) * (k - 1)) := Nat.mul_le_mul_left 2 hedges_le
      _ = 4 * (k - 1) * (k - 1) := by ring
    have hk_cross : k * (c + 1 - k) ≤ #(U \ S₁) * (c + 1 - k) := Nat.mul_le_mul_right _ (by omega)
    rw [hn_eq, ← hsum_G₁] at hsum_deg
    exact not_mul_le_four_mul_sq hc_nat hquad hk4 (by omega)

/-- Above `upperBoundThreshold`, every connected union `⨆ i, H i` of `(c + 1)`-vertex-critical
subgraphs of a finite simple graph `G` with `G.maxDegree ≤ Δ` and
`(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c` has strictly fewer than `(Δ : ℤ) + 1 + brooksThresholdK Δ`
vertices. -/
theorem natCard_iSup_isVertexCritical_lt_of_threshold {Δ : ℕ} (hΔ : upperBoundThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c)
    {ι : Type*} (H : ι → G.Subgraph) (hcrit : ∀ i, (H i).coe.IsVertexCritical (c + 1))
    (hconn : (⨆ i, H i).Connected) :
    (Nat.card (⨆ i, H i).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ := by
  classical
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  obtain ⟨i₁, _⟩ := Set.mem_iUnion.mp (Subgraph.verts_iSup ▸ hv₀)
  have hle := natCard_verts_le_of_threshold
    (molloyReedThreshold_le_upperBoundThreshold.trans hΔ) G hdeg hc (hcrit i₁)
  have hge : c + 1 ≤ Nat.card (H i₁).verts := by
    rw [Nat.card_eq_fintype_card]; exact (hcrit i₁).le_card
  exact natCard_iSup_isVertexCritical_lt_of_le_delta hΔ G hdeg hc (by omega) H hcrit hconn

/-- For sufficiently large `Δ`, in any finite simple graph `G` of maximum degree `Δ` and chromatic
number `c + 1` with `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, every connected subgraph `⨆ i, H i`
formed as a union of `(c + 1)`-vertex-critical subgraphs `H i` has strictly fewer than
`(Δ : ℤ) + 1 + brooksThresholdK Δ` vertices. -/
theorem exists_natCard_iSup_isVertexCritical_lt_of_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        ∀ {ι : Type*} (H : ι → G.Subgraph),
          (∀ i, (H i).coe.IsVertexCritical (c + 1)) → (⨆ i, H i).Connected →
          (Nat.card (⨆ i, H i).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi ι H hcrit hconn
  exact natCard_iSup_isVertexCritical_lt_of_le_delta hΔ G hdeg.le hc
    (le_of_chromaticNumber_eq_succ hdeg.le hchi) H hcrit hconn

/-- Strengthened `G.maxDegree ≤ Δ` form of small connected critical unions: for sufficiently large
`Δ`, if `G.maxDegree ≤ Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `(⨆ i, H i)` is a connected
union of `(c + 1)`-vertex-critical subgraphs of `G`, then
`(Nat.card (⨆ i, H i).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ`. -/
theorem exists_natCard_iSup_isVertexCritical_lt_of_maxDegree_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ {ι : Type*} (H : ι → G.Subgraph),
          (∀ i, (H i).coe.IsVertexCritical (c + 1)) → (⨆ i, H i).Connected →
          (Nat.card (⨆ i, H i).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc ι H hcrit hconn
  exact natCard_iSup_isVertexCritical_lt_of_threshold hΔ G hdeg hc H hcrit hconn

/-- `Finset` union form of small connected critical unions: for sufficiently large `Δ`, if
`G.maxDegree ≤ Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`, and `𝒮 : Finset G.Subgraph` is a finite
family of `(c + 1)`-vertex-critical subgraphs whose supremum `sSup (𝒮 : Set G.Subgraph)` is
connected, then
`(Nat.card (sSup (𝒮 : Set G.Subgraph)).verts : ℤ) < (Δ : ℤ) + 1 + brooksThresholdK Δ`. -/
theorem exists_natCard_sSup_finset_isVertexCritical_lt_of_maxDegree_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        ∀ (𝒮 : Finset G.Subgraph),
          (∀ H ∈ 𝒮, H.coe.IsVertexCritical (c + 1)) → (sSup (𝒮 : Set G.Subgraph)).Connected →
          (Nat.card (sSup (𝒮 : Set G.Subgraph)).verts : ℤ) <
            (Δ : ℤ) + 1 + brooksThresholdK Δ := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc 𝒮 hcrit hconn
  rw [sSup_eq_iSup'] at hconn ⊢
  exact natCard_iSup_isVertexCritical_lt_of_threshold hΔ G hdeg hc
    (fun x : (𝒮 : Set G.Subgraph) ↦ x.1) (fun x ↦ hcrit x.1 x.2) hconn

end SmallComponents

end Papers.arxiv_2203_13833
