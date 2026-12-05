module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.MCPBase
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Dimension, Vertex Adjacency, and Vertex-Graph Diameter of `P_MC^C`

Formalization of the dimension formula, vertex adjacency characterization (`PROP_MCP_vertex_adj`),
and vertex-graph diameter (`SE_MCP_flows`) on the Multiple Choice Polytope
$\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ and Fiorini's flow polytope
$\mathcal{F}(D_{\mathrm{LO}}^{\mathcal{C}})$ from Jean-Paul Doignon and Kota Saito,
*Adjacencies on random ordering polytopes and flow polytopes* (`arXiv:2207.06925v1`).

## Main declarations

- `Papers.«arxiv-2207.06925».isReduced_dloDigraph`,
  `Papers.«arxiv-2207.06925».redArcs_dloDigraph_eq_univ`,
  `Papers.«arxiv-2207.06925».redNodes_dloDigraph_eq_univ`:
  reduction of $D_{\mathrm{LO}}^{\mathcal{C}}$.
- `Papers.«arxiv-2207.06925».affineDim_mcp_int`, `Papers.«arxiv-2207.06925».affineDim_mcp`,
  `Papers.«arxiv-2207.06925».affineDim_mcp_of_card_le_one`,
  `Papers.«arxiv-2207.06925».card_extremePoints_mcp`,
  `Papers.«arxiv-2207.06925».mcp_card_two_segment`,
  `Papers.«arxiv-2207.06925».mcp_card_three_simplex`: dimension formula
  $\dim \mathcal{P}_{\mathrm{MC}}^{\mathcal{C}} = 2^{n-1}(n - 2) + 1$, extreme point count
  $|C|!$, and the $|C| = 2$ segment / $|C| = 3$ $5$-simplex specializations.
- `Papers.«arxiv-2207.06925».prop_MCP_vertex_adj`,
  `Papers.«arxiv-2207.06925».isAdjacentVertices_mcp_iff`,
  `Papers.«arxiv-2207.06925».prop_MCP_vertex_adj_witness`: combinatorial vertex adjacency on
  $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ and explicit `Fin 3` / `Fin 4` witness.
- `Papers.«arxiv-2207.06925».vertexGraph_mcp_eq_top_of_le_three`,
  `Papers.«arxiv-2207.06925».diam_dloDigraph_two_three`, `Papers.«arxiv-2207.06925».cor_diam_mcp`,
  `Papers.«arxiv-2207.06925».cor_diam_dloDigraph`: vertex-graph completeness for $|C| \le 3$ and
  diameter `2` for $|C| \ge 4$.

## Source correspondence

- `SE_MCP_flows` (dimension and vertex graph): `isReduced_dloDigraph`, `affineDim_mcp_int`,
  `affineDim_mcp`, `card_extremePoints_mcp`, `mcp_card_two_segment`, `mcp_card_three_simplex`,
  `prop_MCP_vertex_adj`, `prop_MCP_vertex_adj_witness`, `vertexGraph_mcp_eq_top_of_le_three`,
  `diam_dloDigraph_two_three`, `cor_diam_mcp`, `cor_diam_dloDigraph`.

## Formalization notes

None in this module (the counterexamples to `EQ_path_for_L` and the `cor_diam_mcp` proof are in
`Papers/arxiv-2207.06925/MCP.lean`).
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Linear-equivalence invariance helpers -/

section LinearTransfer

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

private lemma linearEquiv_mem_extremePoints_iff (e : E₁ ≃ₗ[ℝ] E₂) (P : Set E₁) (p : E₁) :
    e p ∈ (e '' P).extremePoints ℝ ↔ p ∈ P.extremePoints ℝ := by
  simp only [mem_extremePoints_iff_left, Set.mem_image]
  constructor
  · rintro ⟨⟨p', hp', hpp'⟩, hex⟩
    refine ⟨e.injective hpp' ▸ hp', fun x hx y hy hseg ↦ ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    exact e.injective <| hex (e x) ⟨x, hx, rfl⟩ (e y) ⟨y, hy, rfl⟩
      ⟨a, b, ha, hb, hab, by rw [← map_smul, ← map_smul, ← map_add]⟩
  · rintro ⟨hp, hex⟩
    refine ⟨⟨p, hp, rfl⟩, fun x' hx' y' hy' hseg ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := hx'; obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hcomb' : a • x + b • y = p := e.injective (by simpa [map_add, map_smul] using hcomb)
    exact congrArg e (hex x hx y hy ⟨a, b, ha, hb, hab, hcomb'⟩)

private lemma linearEquiv_isAdjacentVertices_iff [FiniteDimensional ℝ E₁]
    (e : E₁ ≃ₗ[ℝ] E₂) (P : Set E₁) (p q : E₁) :
    IsAdjacentVertices (e '' P) (e p) (e q) ↔ IsAdjacentVertices P p q := by
  rw [isAdjacentVertices_def, isAdjacentVertices_def, linearEquiv_mem_extremePoints_iff,
    linearEquiv_mem_extremePoints_iff, e.injective.ne_iff]
  have himg : convexHull ℝ ({e p, e q} : Set E₂) =
      e.toAffineEquiv '' convexHull ℝ ({p, q} : Set E₁) := by
    rw [show ({e p, e q} : Set E₂) = (e.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) '' {p, q} from by
      ext z; simp [Set.mem_insert_iff, Set.mem_singleton_iff]]
    exact (AffineMap.image_convexHull (e.toAffineEquiv : E₁ →ᵃ[ℝ] E₂) {p, q}).symm
  rw [himg, show e '' P = e.toAffineEquiv '' P from rfl,
    Convex.isEdge_image_affineEquiv_iff e.toAffineEquiv]

private lemma simpleGraph_diam_eq_two {V : Type*} {G : SimpleGraph V}
    (hle : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v)
    (hpair : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) : G.diam = 2 := by
  have hed : ∀ u v : V, G.edist u v ≤ 2 := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; simp
    · by_cases hadj : G.Adj u v
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
      · obtain ⟨w, huw, hwv⟩ := hle u v huv hadj
        calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
          _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr huw, SimpleGraph.edist_eq_one_iff_adj.mpr hwv]
          _ = 2 := rfl
  have hediam_le : G.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le hed
  have hne_top : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (by decide) hediam_le
  obtain ⟨u, v, huv, hnadj⟩ := hpair
  have h2_le : (2 : ℕ∞) ≤ G.edist u v := by
    by_contra hlt; push Not at hlt
    have hle1 : G.edist u v ≤ 1 := Order.le_of_lt_add_one hlt
    rcases (SimpleGraph.edist_le_one_iff_adj_or_eq).mp hle1 with hadj | heq
    · exact hnadj hadj
    · exact huv heq
  have hge2 : 2 ≤ G.diam := by
    have := ENat.toNat_le_toNat (h2_le.trans SimpleGraph.edist_le_ediam) hne_top
    simpa [SimpleGraph.diam] using this
  have hle2 : G.diam ≤ 2 := by
    have := ENat.toNat_le_toNat hediam_le (by decide)
    simpa [SimpleGraph.diam] using this
  exact Nat.le_antisymm hle2 hge2

end LinearTransfer

/-! ### Dimension, vertex adjacency, and diameter of `P_MC^C` (`SE_MCP_flows`) -/

section VertexAdjacencyAndDim

/-- For any `i ∈ T`, there exists a linear ordering `L` whose ending set at `i` equals `T`. -/
theorem exists_linearOrdering_endingSet {C : Type*} [Fintype C]
    (T : Finset C) {i : C} (hi : i ∈ T) :
    ∃ L : LinearOrdering C, L.endingSet i = T := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let key : C → ℕ := fun x ↦
    (if x ∈ T then (if x = i then 1 else 0) else 2) * (Fintype.card C + 1) + (e x).1
  have hkey_inj : Injective key := fun x y hxy ↦ by
    dsimp only [key] at hxy
    have hbx : (e x).1 < Fintype.card C + 1 := Nat.lt_succ_of_lt (e x).2
    have hby : (e y).1 < Fintype.card C + 1 := Nat.lt_succ_of_lt (e y).2
    have heq : (e x).1 = (e y).1 := by split_ifs at hxy <;> omega
    exact e.injective (Fin.ext heq)
  let L : LinearOrdering C :=
    ⟨fun x y ↦ key y < key x,
      { irrefl := fun _ h ↦ lt_irrefl _ h
        trans := fun _ _ _ h1 h2 ↦ h2.trans h1
        trichotomous := fun x y h1 h2 ↦ hkey_inj (le_antisymm
          (not_lt.mp h1) (not_lt.mp h2)) }⟩
  refine ⟨L, Finset.ext fun j ↦ ?_⟩
  rw [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def]
  have hle : (i = j ∨ key j < key i) ↔ key j ≤ key i := by
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
    · intro h; rcases eq_or_lt_of_le h with heq | hlt
      · exact Or.inl (hkey_inj heq).symm
      · exact Or.inr hlt
  rw [hle]
  have hki : key i = 1 * (Fintype.card C + 1) + (e i).1 := by simp [key, hi]
  dsimp only [key] at hki ⊢
  have hbi := (e i).2; have hbj := (e j).2
  by_cases hjT : j ∈ T
  · by_cases hji : j = i
    · subst hji; simp [hjT]
    · simp only [hjT, ↓reduceIte, hji, zero_mul, zero_add, hi, iff_true]; omega
  · simp only [hjT, ↓reduceIte, hi, iff_false]; omega

/-- Fiorini's network `D_LO^C` is reduced when `C` is nonempty. -/
theorem isReduced_dloDigraph (C : Type*) [Fintype C] [Nonempty C] :
    IsReduced (dloDigraph C) ∅ Finset.univ := by
  classical
  have harc : ∀ a : Arc (dloDigraph C), a ∈ redArcs (dloDigraph C) ∅ Finset.univ := fun a ↦ by
    obtain ⟨L, hL⟩ := exists_linearOrdering_endingSet a.1.2 (dloArcElem_mem a)
    exact ⟨endingSetPath C L, isSTPath_endingSetPath L, (mem_endingSetPath_iff L a).mpr hL.symm⟩
  refine ⟨fun S ↦ ?_, harc⟩
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · obtain ⟨c⟩ := ‹Nonempty C›
    let a₀ : Arc (dloDigraph C) := dloArc C {c} (Finset.mem_singleton_self c)
    exact ⟨a₀, harc a₀, Or.inl (Finset.sdiff_self {c})⟩
  · obtain ⟨c, hcS⟩ := hSne
    exact ⟨dloArc C S hcS, harc _, Or.inr rfl⟩

/-- Every arc of `dloDigraph C` lies on an `∅`–`C` path when `C` is nonempty. -/
theorem redArcs_dloDigraph_eq_univ (C : Type*) [Fintype C] [Nonempty C] :
    redArcs (dloDigraph C) ∅ Finset.univ = Set.univ :=
  Set.eq_univ_of_forall (isReduced_dloDigraph C).2

/-- Every subset of `C` is a reduced node of `dloDigraph C` when `C` is nonempty. -/
theorem redNodes_dloDigraph_eq_univ (C : Type*) [Fintype C] [Nonempty C] :
    redNodes (dloDigraph C) ∅ Finset.univ = Set.univ :=
  Set.eq_univ_of_forall (isReduced_dloDigraph C).1

/-- Dimension of $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ in `ℤ` for all nonempty `C`:
$\dim \mathcal{P}_{\mathrm{MC}}^{\mathcal{C}} = 2^{n - 1}(n - 2) + 1$. -/
theorem affineDim_mcp_int (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] :
    (Convex.affineDim (mcp C) : ℤ) =
      (2 : ℤ) ^ (Fintype.card C - 1) * ((Fintype.card C : ℤ) - 2) + 1 := by
  have hdim_img : Convex.affineDim (rhoMap C '' mcp C) = Convex.affineDim (mcp C) := by
    rw [show rhoMap C '' mcp C = (rhoLinearEquiv C).toAffineEquiv '' mcp C from rfl,
      Convex.affineDim_image_affineEquiv]
  rw [← hdim_img, rhoMap_image_mcp C]
  obtain ⟨c⟩ := ‹Nonempty C›
  let L₀ : LinearOrdering C := (exists_linearOrdering_endingSet ({c} : Finset C)
    (Finset.mem_singleton_self c)).choose
  have hdim := prop_dim (dloDigraph_isAcyclic C) ⟨endingSetPath C L₀, isSTPath_endingSetPath L₀⟩
  have hn_card : (redNodes (dloDigraph C) ∅ Finset.univ).ncard = 2 ^ Fintype.card C := by
    rw [redNodes_dloDigraph_eq_univ C, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_finset]
  have ha_card : (redArcs (dloDigraph C) ∅ Finset.univ).ncard =
      Fintype.card C * 2 ^ (Fintype.card C - 1) := by
    rw [redArcs_dloDigraph_eq_univ C, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_congr (arcEquivChoicePair C), card_choicePair]
  rw [hn_card, ha_card] at hdim
  have hpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨c⟩
  have hpow : (2 : ℤ) ^ Fintype.card C = 2 * (2 : ℤ) ^ (Fintype.card C - 1) := by
    conv_lhs =>
      rw [show Fintype.card C = Fintype.card C - 1 + 1 from (Nat.sub_add_cancel hpos).symm]
    rw [pow_succ, mul_comm]
  have hz : (Convex.affineDim (flowPolytope (dloDigraph C) ∅ Finset.univ) : ℤ) +
      (2 : ℤ) ^ Fintype.card C =
      (Fintype.card C : ℤ) * (2 : ℤ) ^ (Fintype.card C - 1) + 1 := by exact_mod_cast hdim
  linarith

/-- Dimension of $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ in `ℕ` for `2 ≤ |C|`. -/
theorem affineDim_mcp (C : Type*) [Fintype C] [DecidableEq C] (hn : 2 ≤ Fintype.card C) :
    Convex.affineDim (mcp C) = 2 ^ (Fintype.card C - 1) * (Fintype.card C - 2) + 1 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have hz := affineDim_mcp_int C
  have hz' : ((2 ^ (Fintype.card C - 1) * (Fintype.card C - 2) + 1 : ℕ) : ℤ) =
      (2 : ℤ) ^ (Fintype.card C - 1) * ((Fintype.card C : ℤ) - 2) + 1 := by
    push_cast [Nat.cast_sub hn]; rfl
  exact_mod_cast hz.trans hz'.symm

/-- Dimension of $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ is `0` when `|C| ≤ 1`. -/
theorem affineDim_mcp_of_card_le_one (C : Type*) [Fintype C] [DecidableEq C]
    (hn : Fintype.card C ≤ 1) : Convex.affineDim (mcp C) = 0 := by
  have hsub : Subsingleton (LinearOrdering C) := ⟨fun L₁ L₂ ↦ by
    ext x y
    have hxy : x = y := Fintype.card_le_one_iff.mp hn x y; subst hxy
    exact ⟨fun h ↦ absurd h (irrefl_of L₁.gt x), fun h ↦ absurd h (irrefl_of L₂.gt x)⟩⟩
  rcases isEmpty_or_nonempty C with hEmp | hNe
  · let L₀ : LinearOrdering C :=
      ⟨fun a _ ↦ hEmp.elim a,
        { irrefl := fun a ↦ hEmp.elim a, trans := fun a ↦ hEmp.elim a,
          trichotomous := fun a ↦ hEmp.elim a }⟩
    have hmcp : mcp C = {pointOfLinearOrdering C L₀} := by
      rw [mcp_eq_convexHull, show Set.range (pointOfLinearOrdering C) = {pointOfLinearOrdering C L₀}
        from Set.ext fun p ↦ ⟨fun ⟨L, hL⟩ ↦ hL ▸ congrArg _ (Subsingleton.elim L L₀),
          fun h ↦ ⟨L₀, h.symm⟩⟩, convexHull_singleton]
    rw [hmcp, Convex.affineDim_singleton]
  · obtain ⟨c⟩ := hNe
    have : Nonempty C := ⟨c⟩
    have hdim := affineDim_mcp_int C
    have hc1 : Fintype.card C = 1 := le_antisymm hn (Fintype.card_pos_iff.mpr ⟨c⟩)
    rw [hc1] at hdim; norm_num at hdim; exact_mod_cast hdim

/-- The number of extreme points (vertices) of $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ is
`|C|!`. -/
theorem card_extremePoints_mcp (C : Type*) [Fintype C] [DecidableEq C] :
    Nat.card ((mcp C).extremePoints ℝ) = Nat.factorial (Fintype.card C) := by
  rw [extremePoints_mcp, Nat.card_range_of_injective (pointOfLinearOrdering_injective C),
    Nat.card_eq_fintype_card, card_linearOrdering]

/-- For `|C| = 2`, $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ is a `1`-dimensional segment
with `2` extreme points (`SE_MCP_flows`). -/
theorem mcp_card_two_segment (C : Type*) [Fintype C] [DecidableEq C]
    (h : Fintype.card C = 2) :
    Convex.affineDim (mcp C) = 1 ∧ Nat.card ((mcp C).extremePoints ℝ) = 2 := by
  refine ⟨?_, ?_⟩
  · rw [affineDim_mcp C (by omega), h]; norm_num
  · rw [card_extremePoints_mcp C, h]; decide

/-- For `|C| = 3`, $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ is a `5`-dimensional simplex
with `6` extreme points (`SE_MCP_flows`). -/
theorem mcp_card_three_simplex (C : Type*) [Fintype C] [DecidableEq C]
    (h : Fintype.card C = 3) :
    Convex.affineDim (mcp C) = 5 ∧ Nat.card ((mcp C).extremePoints ℝ) = 6 := by
  refine ⟨?_, ?_⟩
  · rw [affineDim_mcp C (by omega), h]; norm_num
  · rw [card_extremePoints_mcp C, h]; decide

private lemma reflTransGen_dlo_iff {C : Type*} {U V : Finset C} :
    Relation.ReflTransGen (dloDigraph C).Adj U V ↔ U ⊆ V := by
  classical
  refine ⟨fun h ↦ by induction h with
      | refl => exact Finset.Subset.rfl
      | tail _ hadj ih => exact ih.trans ((dloDigraph_adj C _ _).mp hadj).1.1,
    fun hUV ↦ ?_⟩
  suffices h : ∀ (k : ℕ) (A : Finset C), A ⊆ V → (V \ A).card = k →
      Relation.ReflTransGen (dloDigraph C).Adj A V from h (V \ U).card U hUV rfl
  intro k; induction k with
  | zero =>
    intro A hAV hk
    have heq : A = V := Finset.Subset.antisymm hAV
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk))
    subst heq; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro A hAV hk
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (V \ A).card)
    obtain ⟨hxV, hxA⟩ := Finset.mem_sdiff.mp hx
    have hadj : (dloDigraph C).Adj A (insert x A) := by
      rw [dloDigraph_adj]
      exact ⟨Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_insert x A, fun h ↦
        hxA (h ▸ Finset.mem_insert_self x A)⟩, Finset.card_insert_of_notMem hxA⟩
    have hk' : (V \ insert x A).card = k := by
      have : V \ insert x A = (V \ A).erase x := by ext y; simp [Finset.mem_sdiff]; tauto
      rw [this, Finset.card_erase_of_mem hx, hk]; omega
    exact Relation.ReflTransGen.head hadj (ih (insert x A) (Finset.insert_subset hxV hAV) hk')

private lemma isEndingSet_of_mem_endingSetPath {C : Type*} [Fintype C] [DecidableEq C]
    {L : LinearOrdering C} {T : Finset C} (hT : ∃ a ∈ endingSetPath C L, a.1.1 = T ∨ a.1.2 = T) :
    L.IsEndingSet T := by
  obtain ⟨a, ⟨i, ha2, ha1⟩, rfl | rfl⟩ := hT
  · intro x hx y hxy
    rw [ha1, Finset.mem_sdiff, Finset.mem_singleton] at hx ⊢
    have hyi : y ∈ L.endingSet i := ((LinearOrdering.mem_endingSet_iff L i y).mpr
      (L.ge_trans ((LinearOrdering.mem_endingSet_iff L i x).mp hx.1) hxy))
    refine ⟨hyi, fun hyi' ↦ hx.2 (L.ge_antisymm ?_
      ((LinearOrdering.mem_endingSet_iff L i x).mp hx.1))⟩
    exact hyi' ▸ hxy
  · intro x hx y hxy
    rw [ha2, LinearOrdering.mem_endingSet_iff] at hx ⊢
    exact L.ge_trans hx hxy

private lemma endingSet_subset_of_isEndingSet {C : Type*} [Fintype C]
    {L : LinearOrdering C} {T : Finset C} (hT : L.IsEndingSet T) {x : C} (hx : x ∈ T) :
    L.endingSet x ⊆ T := fun y hy ↦ hT x hx y ((LinearOrdering.mem_endingSet_iff L x y).mp hy)

private lemma endingSet_superset_of_isEndingSet {C : Type*} [Fintype C] [DecidableEq C]
    {L : LinearOrdering C} {T : Finset C} (hT : L.IsEndingSet T) {x : C} (hx : x ∉ T) :
    T ⊆ L.endingSet x \ {x} := fun z hz ↦ Finset.mem_sdiff.mpr ⟨by
  rw [LinearOrdering.mem_endingSet_iff]
  rcases L.ge_total x z with hxz | hzx
  · exact hxz
  · exact absurd (hT z hz x hzx) hx, fun hzx ↦ hx (Finset.mem_singleton.mp hzx ▸ hz)⟩

private lemma pathAdjCond_endingSetPath_iff {C : Type*} [Fintype C] [DecidableEq C]
    (L₁ L₂ : LinearOrdering C) :
    PathAdjCond (dloDigraph C) ∅ Finset.univ (endingSetPath C L₁) (endingSetPath C L₂) ↔
      ∀ S : Finset C, S.Nonempty → S ≠ Finset.univ →
        L₁.IsBeginningSet S → L₂.IsBeginningSet S →
        L₁.CoincideOn L₂ S ∨ L₁.CoincideOn L₂ (Finset.univ \ S) := by
  classical
  constructor
  · intro hcond S hSne hSu hB₁ hB₂
    let T := Finset.univ \ S
    have hTne : T ≠ ∅ := fun h ↦ hSu (Finset.eq_univ_of_forall fun x ↦ by_contra fun hx ↦
      Finset.notMem_empty x (h ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
    have hTu : T ≠ Finset.univ := fun h ↦ by
      obtain ⟨c, hcS⟩ := hSne
      exact (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ c)).2 hcS
    have hE₁ : L₁.IsEndingSet T := (L₁.isEndingSet_sdiff_iff_isBeginningSet S).mpr hB₁
    have hE₂ : L₂.IsEndingSet T := (L₂.isEndingSet_sdiff_iff_isBeginningSet S).mpr hB₂
    obtain ⟨i₁, hi₁⟩ := (L₁.isEndingSet_iff_exists_endingSet
      (Finset.nonempty_iff_ne_empty.mpr hTne)).mp hE₁
    obtain ⟨i₂, hi₂⟩ := (L₂.isEndingSet_iff_exists_endingSet
      (Finset.nonempty_iff_ne_empty.mpr hTne)).mp hE₂
    have hm₁ : dloArc C T (hi₁ ▸ L₁.self_mem_endingSet i₁) ∈ endingSetPath C L₁ :=
      (dloArc_mem_endingSetPath_iff L₁ T _).mpr hi₁
    have hm₂ : dloArc C T (hi₂ ▸ L₂.self_mem_endingSet i₂) ∈ endingSetPath C L₂ :=
      (dloArc_mem_endingSetPath_iff L₂ T _).mpr hi₂
    rcases hcond T hTne hTu ⟨_, hm₁, Or.inr rfl⟩ ⟨_, hm₂, Or.inr rfl⟩ with hbef | haft
    · right; intro x hx y hy
      change x ∈ T at hx; change y ∈ T at hy
      have himp (A B : LinearOrdering C)
          (h : ∀ a : Arc (dloDigraph C), a.1.2 ⊆ T →
            (a ∈ endingSetPath C A ↔ a ∈ endingSetPath C B))
          (hxT : x ∈ T) (hyT : y ∈ T) (hA : A.IsEndingSet T) (hgt : A.gt x y) : B.gt x y := by
        let a := dloArc C (A.endingSet x) (A.self_mem_endingSet x)
        have haT : a.1.2 ⊆ T := endingSet_subset_of_isEndingSet hA hxT
        have haA : a ∈ endingSetPath C A := (dloArc_mem_endingSetPath_iff A _ _).mpr rfl
        have haB : a ∈ endingSetPath C B := (h a haT).mp haA
        rw [dloArc_mem_endingSetPath_iff] at haB
        have hy_mem : y ∈ B.endingSet x :=
          haB ▸ (LinearOrdering.mem_endingSet_iff A x y).mpr (Or.inr hgt)
        have hne : x ≠ y := fun heq ↦ irrefl_of A.gt x (heq ▸ hgt)
        exact ((LinearOrdering.mem_endingSet_iff B x y).mp hy_mem).resolve_left hne
      have hbef' : ∀ a : Arc (dloDigraph C), a.1.2 ⊆ T →
          (a ∈ endingSetPath C L₁ ↔ a ∈ endingSetPath C L₂) :=
        fun a ha ↦ hbef a (reflTransGen_dlo_iff.mpr ha)
      exact ⟨himp L₁ L₂ hbef' hx hy hE₁, himp L₂ L₁ (fun a ha ↦ (hbef' a ha).symm) hx hy hE₂⟩
    · left; intro x hx y hy
      have hxT : x ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
      have hyT : y ∉ T := fun h ↦ (Finset.mem_sdiff.mp h).2 hy
      have himp (A B : LinearOrdering C)
          (h : ∀ a : Arc (dloDigraph C), T ⊆ a.1.1 →
            (a ∈ endingSetPath C A ↔ a ∈ endingSetPath C B))
          (hxT' : x ∉ T) (hA : A.IsEndingSet T) (hgt : A.gt x y) : B.gt x y := by
        let a := dloArc C (A.endingSet x) (A.self_mem_endingSet x)
        have hTa : T ⊆ a.1.1 := endingSet_superset_of_isEndingSet hA hxT'
        have haA : a ∈ endingSetPath C A := (dloArc_mem_endingSetPath_iff A _ _).mpr rfl
        have haB : a ∈ endingSetPath C B := (h a hTa).mp haA
        rw [dloArc_mem_endingSetPath_iff] at haB
        have hy_mem : y ∈ B.endingSet x :=
          haB ▸ (LinearOrdering.mem_endingSet_iff A x y).mpr (Or.inr hgt)
        have hne : x ≠ y := fun heq ↦ irrefl_of A.gt x (heq ▸ hgt)
        exact ((LinearOrdering.mem_endingSet_iff B x y).mp hy_mem).resolve_left hne
      have haft' : ∀ a : Arc (dloDigraph C), T ⊆ a.1.1 →
          (a ∈ endingSetPath C L₁ ↔ a ∈ endingSetPath C L₂) :=
        fun a ha ↦ haft a (reflTransGen_dlo_iff.mpr ha)
      exact ⟨himp L₁ L₂ haft' hxT hE₁, himp L₂ L₁ (fun a ha ↦ (haft' a ha).symm) hxT hE₂⟩
  · intro hall T hTne hTu hTP₁ hTP₂
    have hE₁ : L₁.IsEndingSet T := isEndingSet_of_mem_endingSetPath hTP₁
    have hE₂ : L₂.IsEndingSet T := isEndingSet_of_mem_endingSetPath hTP₂
    let S := Finset.univ \ T
    have hSne : S.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      exact hTu (Finset.eq_univ_of_forall fun x ↦ by_contra fun hx ↦
        Finset.notMem_empty x (hem ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩))
    have hSu : S ≠ Finset.univ := fun h ↦ by
      obtain ⟨c, hcT⟩ := Finset.nonempty_iff_ne_empty.mpr hTne
      exact (Finset.mem_sdiff.mp (h ▸ Finset.mem_univ c)).2 hcT
    have hT_eq : Finset.univ \ S = T := by ext x; simp [S]
    have hB₁ : L₁.IsBeginningSet S := (L₁.isEndingSet_sdiff_iff_isBeginningSet S).mp (hT_eq ▸ hE₁)
    have hB₂ : L₂.IsBeginningSet S := (L₂.isEndingSet_sdiff_iff_isBeginningSet S).mp (hT_eq ▸ hE₂)
    rcases hall S hSne hSu hB₁ hB₂ with hcoS | hcoT
    · right; intro a ha; rw [reflTransGen_dlo_iff] at ha
      have ha_sub : a.1.2 ∩ S = a.1.2 \ T := by ext x; simp [S]
      have hx_ne : dloArcElem a ∉ T := fun hm ↦
        (Finset.mem_sdiff.mp (dloArcElem_mem_sdiff a)).2 (ha hm)
      have hxS : dloArcElem a ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_ne⟩
      have heq : L₁.endingSet (dloArcElem a) = L₂.endingSet (dloArcElem a) := by
        ext y; rw [LinearOrdering.mem_endingSet_iff, LinearOrdering.mem_endingSet_iff]
        by_cases hyT : y ∈ T
        · have hm (A : LinearOrdering C) (hEA : A.IsEndingSet T) : A.ge (dloArcElem a) y := by
            rcases A.ge_total (dloArcElem a) y with h | h
            · exact h
            · exact absurd (hEA y hyT (dloArcElem a) h) hx_ne
          exact iff_of_true (hm L₁ hE₁) (hm L₂ hE₂)
        · have hyS : y ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyT⟩
          simp only [LinearOrdering.ge_def, hcoS (dloArcElem a) hxS y hyS]
      rw [mem_endingSetPath_iff, mem_endingSetPath_iff, heq]
    · left; rw [hT_eq] at hcoT; intro a ha; rw [reflTransGen_dlo_iff] at ha
      have hxT : dloArcElem a ∈ T := ha (dloArcElem_mem a)
      have heq : L₁.endingSet (dloArcElem a) = L₂.endingSet (dloArcElem a) := by
        ext y; rw [LinearOrdering.mem_endingSet_iff, LinearOrdering.mem_endingSet_iff]
        by_cases hyT : y ∈ T
        · simp only [LinearOrdering.ge_def, hcoT (dloArcElem a) hxT y hyT]
        · exact iff_of_false (fun h ↦ hyT (hE₁ _ hxT y h)) (fun h ↦ hyT (hE₂ _ hxT y h))
      rw [mem_endingSetPath_iff, mem_endingSetPath_iff, heq]

/-- **Vertex adjacency on the Multiple Choice Polytope** (`PROP_MCP_vertex_adj`): for two distinct
linear orderings `L₁` and `L₂` of `C`, `p^{L₁}` and `p^{L₂}` are adjacent vertices of
$\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ iff whenever a nontrivial subset `S` of `C` is a
beginning set of both `L₁` and `L₂`, they coincide on `S` or on `C \ S`. -/
theorem prop_MCP_vertex_adj {C : Type*} [Fintype C] [DecidableEq C]
    {L₁ L₂ : LinearOrdering C} (hL : L₁ ≠ L₂) :
    IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂) ↔
      ∀ S : Finset C, S.Nonempty → S ≠ Finset.univ →
        L₁.IsBeginningSet S → L₂.IsBeginningSet S →
        L₁.CoincideOn L₂ S ∨ L₁.CoincideOn L₂ (Finset.univ \ S) := by
  have hne_c : Nonempty C := by
    by_contra hem; rw [not_nonempty_iff] at hem
    apply hL; ext x y; exact hem.elim x
  have hadj_tr := linearEquiv_isAdjacentVertices_iff (rhoLinearEquiv C) (mcp C)
    (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂)
  rw [← hadj_tr]
  change IsAdjacentVertices (rhoMap C '' mcp C) (rhoMap C (pointOfLinearOrdering C L₁))
    (rhoMap C (pointOfLinearOrdering C L₂)) ↔ _
  rw [rhoMap_image_mcp C, rhoMap_pointOfLinearOrdering L₁, rhoMap_pointOfLinearOrdering L₂,
    prop_path_adj (dloDigraph_isAcyclic C) (isSTPath_endingSetPath L₁)
      (isSTPath_endingSetPath L₂) (fun h ↦ hL (endingSetPath_injective C h))]
  exact pathAdjCond_endingSetPath_iff L₁ L₂

/-- Vertex adjacency on `mcp C` without pre-assuming `L₁ ≠ L₂`. -/
theorem isAdjacentVertices_mcp_iff {C : Type*} [Fintype C] [DecidableEq C]
    (L₁ L₂ : LinearOrdering C) :
    IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂) ↔
      L₁ ≠ L₂ ∧ ∀ S : Finset C, S.Nonempty → S ≠ Finset.univ →
        L₁.IsBeginningSet S → L₂.IsBeginningSet S →
        L₁.CoincideOn L₂ S ∨ L₁.CoincideOn L₂ (Finset.univ \ S) :=
  ⟨fun h ↦ ⟨fun heq ↦ h.2.2.1 (congrArg _ heq),
      (prop_MCP_vertex_adj (fun heq ↦ h.2.2.1 (congrArg _ heq))).mp h⟩,
   fun ⟨hL, hcond⟩ ↦ (prop_MCP_vertex_adj hL).mpr hcond⟩

private noncomputable def extremePointFlowEquivMcp (C : Type*) [Fintype C] [DecidableEq C]
    [Nonempty C] :
    ((flowPolytope (dloDigraph C) ∅ Finset.univ).extremePoints ℝ) ≃ ((mcp C).extremePoints ℝ) where
  toFun v := ⟨(rhoLinearEquiv C).symm v.1, (linearEquiv_mem_extremePoints_iff
    (rhoLinearEquiv C) (mcp C) _).mp (by
      change (rhoLinearEquiv C) ((rhoLinearEquiv C).symm v.1) ∈
        (rhoMap C '' mcp C).extremePoints ℝ
      rw [rhoMap_image_mcp C, LinearEquiv.apply_symm_apply]; exact v.2)⟩
  invFun u := ⟨rhoLinearEquiv C u.1, by
    rw [← rhoMap_image_mcp C]
    exact (linearEquiv_mem_extremePoints_iff (rhoLinearEquiv C) (mcp C) u.1).mpr u.2⟩
  left_inv v := Subtype.ext ((rhoLinearEquiv C).apply_symm_apply v.1)
  right_inv u := Subtype.ext ((rhoLinearEquiv C).symm_apply_apply u.1)

/-- For `|C| ≤ 3`, every two distinct vertices of `mcp C` are adjacent. -/
theorem vertexGraph_mcp_eq_top_of_le_three {C : Type*} [Fintype C] [DecidableEq C]
    (hn : Fintype.card C ≤ 3) : vertexGraph (mcp C) = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  change IsAdjacentVertices (mcp C) u v ↔ u ≠ v
  rw [extremePoints_mcp] at hu hv
  obtain ⟨L₁, rfl⟩ := hu; obtain ⟨L₂, rfl⟩ := hv
  refine ⟨fun h ↦ h.2.2.1, fun hne ↦ ?_⟩
  have hL : L₁ ≠ L₂ := fun h ↦ hne (h ▸ rfl)
  rw [prop_MCP_vertex_adj hL]
  intro S hSne hSu _ _
  have hcardS : 1 ≤ S.card := Finset.card_pos.mpr hSne
  have hcard_lt : S.card < Fintype.card C := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSu⟩)
  have hcard_c : (Finset.univ \ S).card = Fintype.card C - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  by_cases h1 : S.card ≤ 1
  · exact Or.inl (LinearOrdering.coincideOn_subsingleton h1)
  · exact Or.inr (LinearOrdering.coincideOn_subsingleton (by omega))

/-- For `|C| = 2` or `|C| = 3`, the vertex graphs of $\mathcal{F}(D_{\mathrm{LO}}^{\mathcal{C}})$
and $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ are complete on at least `2` vertices and hence have
diameter `1`. -/
theorem diam_dloDigraph_two_three (C : Type*) [Fintype C] [DecidableEq C]
    (hn : Fintype.card C = 2 ∨ Fintype.card C = 3) :
    (vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ)).diam = 1 ∧
      (vertexGraph (mcp C)).diam = 1 := by
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have htop : vertexGraph (mcp C) = ⊤ := vertexGraph_mcp_eq_top_of_le_three (by omega)
  have hnt_c : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne C
  let L₁ : LinearOrdering C :=
    (exists_linearOrdering_endingSet ({a} : Finset C) (Finset.mem_singleton_self a)).choose
  let L₂ : LinearOrdering C :=
    (exists_linearOrdering_endingSet ({b} : Finset C) (Finset.mem_singleton_self b)).choose
  have hL₁ : L₁.endingSet a = {a} :=
    (exists_linearOrdering_endingSet ({a} : Finset C) (Finset.mem_singleton_self a)).choose_spec
  have hL₂ : L₂.endingSet b = {b} :=
    (exists_linearOrdering_endingSet ({b} : Finset C) (Finset.mem_singleton_self b)).choose_spec
  have hL12 : L₁ ≠ L₂ := fun h ↦ by
    rcases L₂.ge_total a b with h2 | h2
    · have hm : b ∈ L₂.endingSet a := (LinearOrdering.mem_endingSet_iff L₂ a b).mpr h2
      rw [← h, hL₁, Finset.mem_singleton] at hm; exact hab hm.symm
    · have hm : a ∈ L₂.endingSet b := (LinearOrdering.mem_endingSet_iff L₂ b a).mpr h2
      rw [hL₂, Finset.mem_singleton] at hm; exact hab hm
  have hnt_v : Nontrivial ((mcp C).extremePoints ℝ) :=
    ⟨⟨⟨pointOfLinearOrdering C L₁, by rw [extremePoints_mcp]; exact ⟨L₁, rfl⟩⟩,
      ⟨pointOfLinearOrdering C L₂, by rw [extremePoints_mcp]; exact ⟨L₂, rfl⟩⟩,
      fun h ↦ hL12 (pointOfLinearOrdering_injective C (congrArg Subtype.val h))⟩⟩
  have hdiam_m : (vertexGraph (mcp C)).diam = 1 := by rw [htop]; exact SimpleGraph.diam_top
  have htop_f : vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ) = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
    change IsAdjacentVertices (flowPolytope (dloDigraph C) ∅ Finset.univ) u v ↔ u ≠ v
    let u' := (rhoLinearEquiv C).symm u; let v' := (rhoLinearEquiv C).symm v
    have hu' : rhoLinearEquiv C u' = u := (rhoLinearEquiv C).apply_symm_apply u
    have hv' : rhoLinearEquiv C v' = v := (rhoLinearEquiv C).apply_symm_apply v
    have hu'' : u' ∈ (mcp C).extremePoints ℝ := (linearEquiv_mem_extremePoints_iff
      (rhoLinearEquiv C) (mcp C) u').mp (by
        rw [show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
          rhoMap_image_mcp C, hu']; exact hu)
    have hv'' : v' ∈ (mcp C).extremePoints ℝ := (linearEquiv_mem_extremePoints_iff
      (rhoLinearEquiv C) (mcp C) v').mp (by
        rw [show (rhoLinearEquiv C : _ → _) '' mcp C = rhoMap C '' mcp C from rfl,
          rhoMap_image_mcp C, hv']; exact hv)
    have hadj := congrArg (fun G ↦ G.Adj ⟨u', hu''⟩ ⟨v', hv''⟩) htop
    change IsAdjacentVertices (mcp C) u' v' = ((⟨u', hu''⟩ : (mcp C).extremePoints ℝ) ≠
      ⟨v', hv''⟩) at hadj
    simp only [ne_eq, Subtype.mk.injEq] at hadj
    have htr : IsAdjacentVertices (flowPolytope (dloDigraph C) ∅ Finset.univ) u v ↔
        IsAdjacentVertices (mcp C) u' v' := by
      rw [← hu', ← hv', ← rhoMap_image_mcp C,
        show rhoMap C '' mcp C = rhoLinearEquiv C '' mcp C from rfl,
        linearEquiv_isAdjacentVertices_iff]
    have hne_uv : (u' ≠ v') ↔ (u ≠ v) := by
      rw [← hu', ← hv']; exact (rhoLinearEquiv C).injective.ne_iff.symm
    rw [htr, ← hne_uv]
    exact eq_iff_iff.mp hadj
  have hnt_f : Nontrivial ((flowPolytope (dloDigraph C) ∅ Finset.univ).extremePoints ℝ) :=
    Equiv.nontrivial (extremePointFlowEquivMcp C)
  exact ⟨by rw [htop_f]; exact SimpleGraph.diam_top, hdiam_m⟩

private lemma exists_linearOrdering_top_one {C : Type*} [Fintype C] (a : C) :
    ∃ L : LinearOrdering C, (∀ x, x ≠ a → L.gt a x) ∧ L.endingSet a = Finset.univ := by
  classical
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let key : C → ℕ := fun x ↦ (if x = a then 0 else 1) * (Fintype.card C + 1) + (e x).1
  have hinj : Injective key := fun x y hxy ↦ by
    dsimp only [key] at hxy
    have hx := (e x).2; have hy := (e y).2
    exact e.injective (Fin.ext (by split_ifs at hxy <;> omega))
  let L : LinearOrdering C :=
    ⟨fun x y ↦ key x < key y,
      { irrefl := fun _ h ↦ lt_irrefl _ h, trans := fun _ _ _ h1 h2 ↦ h1.trans h2
        trichotomous := fun x y h1 h2 ↦ hinj (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
  refine ⟨L, fun x hx ↦ ?_, Finset.ext fun x ↦ ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩⟩
  · change key a < key x; dsimp only [key]; have := (e a).2; simp [hx]; omega
  · rw [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def]
    by_cases hxa : x = a
    · exact Or.inl hxa.symm
    · exact Or.inr (by change key a < key x; dsimp only [key]; have := (e a).2; simp [hxa]; omega)

private lemma exists_linearOrdering_top_two {C : Type*} [Finite C]
    {a b : C} (hab : a ≠ b) :
    ∃ L : LinearOrdering C, (∀ x, x ≠ a → L.gt a x) ∧
      (∀ x, x ≠ a → x ≠ b → L.gt b x) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let key : C → ℕ := fun x ↦
    (if x = a then 0 else if x = b then 1 else 2) * (Fintype.card C + 1) + (e x).1
  have hinj : Injective key := fun x y hxy ↦ by
    dsimp only [key] at hxy
    have hx := (e x).2; have hy := (e y).2
    exact e.injective (Fin.ext (by split_ifs at hxy <;> omega))
  let L : LinearOrdering C :=
    ⟨fun x y ↦ key x < key y,
      { irrefl := fun _ h ↦ lt_irrefl _ h, trans := fun _ _ _ h1 h2 ↦ h1.trans h2
        trichotomous := fun x y h1 h2 ↦ hinj (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
  refine ⟨L, fun x hxa ↦ ?_, fun x hxa hxb ↦ ?_⟩
  · change key a < key x; dsimp only [key]; have := (e a).2
    by_cases hxb : x = b <;> simp [hxa, hxb, hab.symm] <;> omega
  · change key b < key x; dsimp only [key]; have := (e b).2; simp [hxa, hxb, hab.symm]; omega

/-- **Diameter of the MCP vertex graph** (`cor_diam_mcp`): for `4 ≤ |C|`, the vertex graph of
$\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$ has diameter `2`. -/
theorem cor_diam_mcp (C : Type*) [Fintype C] [DecidableEq C] (hn : 4 ≤ Fintype.card C) :
    (vertexGraph (mcp C)).diam = 2 := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine simpleGraph_diam_eq_two ?_ ?_
  · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv _
    rw [extremePoints_mcp] at hu hv
    obtain ⟨L₁, rfl⟩ := hu; obtain ⟨L₂, rfl⟩ := hv
    obtain ⟨i₁, ⟨_, hi₁_min⟩, _⟩ := L₁.existsUnique_min_of_nonempty Finset.univ_nonempty
    obtain ⟨j₁, ⟨_, hj₁_min⟩, _⟩ := L₂.existsUnique_min_of_nonempty Finset.univ_nonempty
    have hnot_top (L : LinearOrdering C) (m : C) (hm : ∀ j : C, L.ge j m) :
        ¬ ∀ x : C, x ≠ m → L.gt m x := fun hall ↦ by
      obtain ⟨y, hy⟩ := exists_ne m
      exact absurd (hall y hy) (L.ge_iff_not_gt.mp (hm y))
    by_cases hij : i₁ = j₁
    · subst hij
      obtain ⟨L₃, htop⟩ := exists_linearOrdering_top_one i₁
      have h13 : L₁ ≠ L₃ := fun h ↦ hnot_top L₁ i₁ (fun j ↦ hi₁_min j (Finset.mem_univ j))
        (h ▸ htop.1)
      have h23 : L₂ ≠ L₃ := fun h ↦ hnot_top L₂ i₁ (fun j ↦ hj₁_min j (Finset.mem_univ j))
        (h ▸ htop.1)
      have hadj (L : LinearOrdering C) (hmin : ∀ j : C, L.ge j i₁) (hL : L ≠ L₃) :
          IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L) (pointOfLinearOrdering C L₃) := by
        rw [prop_MCP_vertex_adj hL]
        intro S hSne hSu hB hB₃
        exfalso
        have hi₁_in_S : i₁ ∈ S := by
          obtain ⟨x, hx⟩ := hSne; exact hB₃ x hx i₁ (by
            by_cases hxi : i₁ = x
            · exact Or.inl hxi
            · exact Or.inr (htop.1 x (Ne.symm hxi)))
        exact hSu (Finset.eq_univ_of_forall fun y ↦ hB i₁ hi₁_in_S y (hmin y))
      refine ⟨⟨pointOfLinearOrdering C L₃, by rw [extremePoints_mcp]; exact ⟨L₃, rfl⟩⟩,
        hadj L₁ (fun j ↦ hi₁_min j (Finset.mem_univ j)) h13,
        isAdjacentVertices_symm (hadj L₂ (fun j ↦ hj₁_min j (Finset.mem_univ j)) h23)⟩
    · obtain ⟨L₃, htop1, htop2⟩ := exists_linearOrdering_top_two hij
      have h13 : L₁ ≠ L₃ := fun h ↦ hnot_top L₁ i₁ (fun j ↦ hi₁_min j (Finset.mem_univ j))
        (h ▸ htop1)
      have h23 : L₂ ≠ L₃ := fun h ↦ by
        have hlt : ({i₁, j₁} : Finset C).card < (Finset.univ : Finset C).card := by
          rw [Finset.card_univ]; exact Finset.card_le_two.trans_lt (by omega)
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        have h1 := htop2 z hz.1 hz.2
        rw [← h] at h1
        exact absurd h1 (L₂.ge_iff_not_gt.mp (hj₁_min z (Finset.mem_univ z)))
      have hadj13 : IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁)
          (pointOfLinearOrdering C L₃) := by
        rw [prop_MCP_vertex_adj h13]
        intro S hSne hSu hB₁ hB₃
        exfalso
        have hi₁S : i₁ ∈ S := by
          obtain ⟨x, hx⟩ := hSne; exact hB₃ x hx i₁ (by
            by_cases hxi : i₁ = x
            · exact Or.inl hxi
            · exact Or.inr (htop1 x (Ne.symm hxi)))
        exact hSu (Finset.eq_univ_of_forall fun y ↦ hB₁ i₁ hi₁S y (hi₁_min y (Finset.mem_univ y)))
      have hadj23 : IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₂)
          (pointOfLinearOrdering C L₃) := by
        rw [prop_MCP_vertex_adj h23]
        intro S hSne hSu hB₂ hB₃
        by_cases hj₁S : j₁ ∈ S
        · exfalso; exact hSu (Finset.eq_univ_of_forall fun y ↦ hB₂ j₁ hj₁S y
            (hj₁_min y (Finset.mem_univ y)))
        · have hsub : S ⊆ {i₁} := fun x hx ↦ by
            rw [Finset.mem_singleton]
            by_contra hxi₁
            have hxj₁ : x ≠ j₁ := fun h ↦ hj₁S (h ▸ hx)
            exact hj₁S (hB₃ x hx j₁ (Or.inr (htop2 x hxi₁ hxj₁)))
          exact Or.inl (LinearOrdering.coincideOn_subsingleton
            ((Finset.card_le_card hsub).trans (Finset.card_singleton i₁).le))
      exact ⟨⟨pointOfLinearOrdering C L₃, by rw [extremePoints_mcp]; exact ⟨L₃, rfl⟩⟩,
        hadj13, isAdjacentVertices_symm hadj23⟩
  · let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
    let keyA : C → ℕ := fun x ↦ (e x).1
    let keyB : C → ℕ := fun x ↦
      if (e x).1 = 0 then 1 else if (e x).1 = 1 then 0 else
        if (e x).1 = 2 then 3 else if (e x).1 = 3 then 2 else (e x).1
    have hinjA : Injective keyA := fun _ _ h ↦ e.injective (Fin.ext h)
    have hinjB : Injective keyB := fun x y h ↦ e.injective (Fin.ext (by
      dsimp only [keyB] at h; split_ifs at h <;> omega))
    let LA : LinearOrdering C :=
      ⟨fun x y ↦ keyA x < keyA y,
        { irrefl := fun _ h ↦ lt_irrefl _ h, trans := fun _ _ _ h1 h2 ↦ h1.trans h2
          trichotomous := fun x y h1 h2 ↦
            hinjA (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
    let LB : LinearOrdering C :=
      ⟨fun x y ↦ keyB x < keyB y,
        { irrefl := fun _ h ↦ lt_irrefl _ h, trans := fun _ _ _ h1 h2 ↦ h1.trans h2
          trichotomous := fun x y h1 h2 ↦
            hinjB (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
    let x0 := e.symm ⟨0, by omega⟩; let x1 := e.symm ⟨1, by omega⟩
    let x2 := e.symm ⟨2, by omega⟩; let x3 := e.symm ⟨3, by omega⟩
    have hneAB : LA ≠ LB := fun h ↦ by
      have hgt : LA.gt x0 x1 := by change keyA x0 < keyA x1; simp [keyA, x0, x1]
      have hngt : ¬ LB.gt x0 x1 := by change ¬ keyB x0 < keyB x1; simp [keyB, x0, x1]
      exact hngt (h ▸ hgt)
    refine ⟨⟨pointOfLinearOrdering C LA, by rw [extremePoints_mcp]; exact ⟨LA, rfl⟩⟩,
      ⟨pointOfLinearOrdering C LB, by rw [extremePoints_mcp]; exact ⟨LB, rfl⟩⟩,
      fun h ↦ hneAB (pointOfLinearOrdering_injective C (congrArg Subtype.val h)), fun hadj ↦ ?_⟩
    rw [SimpleGraph.adj_comm] at hadj
    change IsAdjacentVertices (mcp C) (pointOfLinearOrdering C LB)
      (pointOfLinearOrdering C LA) at hadj
    rw [prop_MCP_vertex_adj hneAB.symm] at hadj
    let U : Finset C := {x0, x1}
    have hUne : U.Nonempty := ⟨x0, Finset.mem_insert_self x0 _⟩
    have hUu : U ≠ Finset.univ := fun h ↦ by
      have : x2 ∈ U := h ▸ Finset.mem_univ x2
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h0 | h1
      · exact absurd (congrArg e h0) (by simp [x0, x2])
      · exact absurd (congrArg e h1) (by simp [x1, x2])
    have hBA : LA.IsBeginningSet U := fun i hi j hji ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      have hki : keyA i ≤ 1 := hi.elim (· ▸ by simp [keyA, x0]) (· ▸ by simp [keyA, x1])
      have hkj : keyA j ≤ 1 := (hji.elim (· ▸ le_rfl) le_of_lt).trans hki
      have hej : (e j).1 = 0 ∨ (e j).1 = 1 := by dsimp [keyA] at hkj; omega
      exact hej.elim (fun h0 ↦ Or.inl (e.injective (Fin.ext (by simp [x0, h0]))))
        (fun h1 ↦ Or.inr (e.injective (Fin.ext (by simp [x1, h1]))))
    have hBB : LB.IsBeginningSet U := fun i hi j hji ↦ by
      simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      have hki : keyB i ≤ 1 := hi.elim (· ▸ by simp [keyB, x0]) (· ▸ by simp [keyB, x1])
      have hkj : keyB j ≤ 1 := (hji.elim (· ▸ le_rfl) le_of_lt).trans hki
      have hej : (e j).1 = 0 ∨ (e j).1 = 1 := by dsimp [keyB] at hkj; split_ifs at hkj <;> omega
      exact hej.elim (fun h0 ↦ Or.inl (e.injective (Fin.ext (by simp [x0, h0]))))
        (fun h1 ↦ Or.inr (e.injective (Fin.ext (by simp [x1, h1]))))
    rcases hadj U hUne hUu hBB hBA with hU | hUc
    · have := (hU x0 (Finset.mem_insert_self x0 _) x1 (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self x1))).mpr (by change keyA x0 < keyA x1; simp [keyA, x0, x1])
      change keyB x0 < keyB x1 at this; simp [keyB, x0, x1] at this
    · have hx2 : x2 ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h0 | h1
        · exact absurd (congrArg e h0) (by simp [x0, x2])
        · exact absurd (congrArg e h1) (by simp [x1, x2])⟩
      have hx3 : x3 ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ by
        simp only [U, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h0 | h1
        · exact absurd (congrArg e h0) (by simp [x0, x3])
        · exact absurd (congrArg e h1) (by simp [x1, x3])⟩
      have := (hUc x2 hx2 x3 hx3).mpr (by change keyA x2 < keyA x3; simp [keyA, x2, x3])
      change keyB x2 < keyB x3 at this; simp [keyB, x2, x3] at this

/-- For `4 ≤ |C|`, the vertex graph of $\mathcal{F}(D_{\mathrm{LO}}^{\mathcal{C}})$ has
diameter `2`. -/
theorem cor_diam_dloDigraph (C : Type*) [Fintype C] (hn : 4 ≤ Fintype.card C) :
    (vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ)).diam = 2 := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let eqv := extremePointFlowEquivMcp C
  have hadj : ∀ u v, (vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ)).Adj u v ↔
      (vertexGraph (mcp C)).Adj (eqv u) (eqv v) := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
    let u' := (rhoLinearEquiv C).symm u; let v' := (rhoLinearEquiv C).symm v
    have hu' : rhoLinearEquiv C u' = u := (rhoLinearEquiv C).apply_symm_apply u
    have hv' : rhoLinearEquiv C v' = v := (rhoLinearEquiv C).apply_symm_apply v
    change IsAdjacentVertices (flowPolytope (dloDigraph C) ∅ Finset.univ) u v ↔
      IsAdjacentVertices (mcp C) u' v'
    rw [← hu', ← hv', ← rhoMap_image_mcp C,
      show rhoMap C '' mcp C = rhoLinearEquiv C '' mcp C from rfl,
      linearEquiv_isAdjacentVertices_iff]
  have hiso : vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ) ≃g vertexGraph (mcp C) :=
    ⟨eqv, fun {u v} ↦ (hadj u v).symm⟩
  rw [← cor_diam_mcp C hn]
  have hed : ∀ u v, (vertexGraph (flowPolytope (dloDigraph C) ∅ Finset.univ)).edist u v =
      (vertexGraph (mcp C)).edist (hiso u) (hiso v) := fun u v ↦ (hiso.edist_eq u v).symm
  rw [SimpleGraph.diam, SimpleGraph.diam, SimpleGraph.ediam_def, SimpleGraph.ediam_def]
  congr 1; apply le_antisymm
  · refine iSup_le fun ⟨u, v⟩ ↦ ?_; rw [hed]; exact le_iSup_of_le (hiso u, hiso v) le_rfl
  · refine iSup_le fun ⟨u', v'⟩ ↦ ?_
    rw [← hiso.apply_symm_apply u', ← hiso.apply_symm_apply v', ← hed]
    exact le_iSup_of_le (hiso.symm u', hiso.symm v') le_rfl

/-- Unconditional non-degenerate witness for `prop_MCP_vertex_adj`: distinct linear orderings
on `Fin 3` whose MCP vertices are adjacent, and distinct linear orderings on `Fin 4` whose
MCP vertices are non-adjacent. -/
theorem prop_MCP_vertex_adj_witness :
    (∃ L₁ L₂ : LinearOrdering (Fin 3), L₁ ≠ L₂ ∧
      IsAdjacentVertices (mcp (Fin 3))
        (pointOfLinearOrdering (Fin 3) L₁) (pointOfLinearOrdering (Fin 3) L₂)) ∧
    (∃ M₁ M₂ : LinearOrdering (Fin 4), M₁ ≠ M₂ ∧
      ¬ IsAdjacentVertices (mcp (Fin 4))
        (pointOfLinearOrdering (Fin 4) M₁) (pointOfLinearOrdering (Fin 4) M₂)) := by
  refine ⟨?_, ?_⟩
  · let L₁ : LinearOrdering (Fin 3) :=
      ⟨fun i j ↦ i < j,
        { irrefl := fun _ h ↦ lt_irrefl _ h
          trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
          trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1) }⟩
    let L₂ : LinearOrdering (Fin 3) :=
      ⟨fun i j ↦ j < i,
        { irrefl := fun _ h ↦ lt_irrefl _ h
          trans := fun _ _ _ h1 h2 ↦ lt_trans h2 h1
          trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2) }⟩
    have hne : L₁ ≠ L₂ := fun h ↦ by
      have h01 : L₁.gt 0 1 := by decide
      have hn01 : ¬ L₂.gt 0 1 := by decide
      exact hn01 (h ▸ h01)
    have htop : vertexGraph (mcp (Fin 3)) = ⊤ :=
      vertexGraph_mcp_eq_top_of_le_three (by decide)
    have hadj := congrArg (fun G ↦ G.Adj
      ⟨pointOfLinearOrdering (Fin 3) L₁, by rw [extremePoints_mcp]; exact ⟨L₁, rfl⟩⟩
      ⟨pointOfLinearOrdering (Fin 3) L₂, by rw [extremePoints_mcp]; exact ⟨L₂, rfl⟩⟩) htop
    change IsAdjacentVertices (mcp (Fin 3))
      (pointOfLinearOrdering (Fin 3) L₁) (pointOfLinearOrdering (Fin 3) L₂) =
      ((⟨pointOfLinearOrdering (Fin 3) L₁, _⟩ : (mcp (Fin 3)).extremePoints ℝ) ≠
        ⟨pointOfLinearOrdering (Fin 3) L₂, _⟩) at hadj
    refine ⟨L₁, L₂, hne, hadj.mpr fun h ↦
      hne (pointOfLinearOrdering_injective (Fin 3) (congrArg Subtype.val h))⟩
  · let M₁ : LinearOrdering (Fin 4) :=
      ⟨fun i j ↦ i < j,
        { irrefl := fun _ h ↦ lt_irrefl _ h
          trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
          trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1) }⟩
    let key₂ : Fin 4 → ℕ := fun i ↦
      if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2
    have hinj₂ : Injective key₂ := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> revert h <;> decide
    let M₂ : LinearOrdering (Fin 4) :=
      ⟨fun i j ↦ key₂ i < key₂ j,
        { irrefl := fun _ h ↦ lt_irrefl _ h
          trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
          trichotomous := fun a b h1 h2 ↦ hinj₂ (le_antisymm (not_lt.mp h2) (not_lt.mp h1)) }⟩
    have hne : M₁ ≠ M₂ := fun h ↦ by
      have h01 : M₁.gt 0 1 := by rw [LinearOrdering.gt_def]; decide
      have hn01 : ¬ M₂.gt 0 1 := by rw [LinearOrdering.gt_def]; dsimp [M₂, key₂]; decide
      exact hn01 (h ▸ h01)
    refine ⟨M₁, M₂, hne, fun hadj ↦ ?_⟩
    rw [prop_MCP_vertex_adj hne] at hadj
    let S : Finset (Fin 4) := {0, 1}
    have hB₁ : M₁.IsBeginningSet S := fun i hi j hji ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [S, M₁, LinearOrdering.ge_def, LinearOrdering.gt_def]
    have hB₂ : M₂.IsBeginningSet S := fun i hi j hji ↦ by
      fin_cases i <;> fin_cases j <;>
        simp_all [S, M₂, key₂, LinearOrdering.ge_def, LinearOrdering.gt_def]
    rcases hadj S (by decide) (by decide) hB₁ hB₂ with hS | hSc
    · have h01 : M₁.gt 0 1 := by rw [LinearOrdering.gt_def]; decide
      have hn01 : ¬ M₂.gt 0 1 := by rw [LinearOrdering.gt_def]; dsimp [M₂, key₂]; decide
      exact hn01 ((hS 0 (by decide) 1 (by decide)).mp h01)
    · have h23 : M₁.gt 2 3 := by rw [LinearOrdering.gt_def]; decide
      have hn23 : ¬ M₂.gt 2 3 := by rw [LinearOrdering.gt_def]; dsimp [M₂, key₂]; decide
      exact hn23 ((hSc 2 (by decide) 3 (by decide)).mp h23)

end VertexAdjacencyAndDim

end Papers.arxiv_2207_06925
